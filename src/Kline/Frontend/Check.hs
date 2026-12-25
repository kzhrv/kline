-- | Static checker for @.kl@ scripts.
--
-- Produces a phase-separated, lexically checked IR:
--
-- * 'CheckedClosed' guarantees a well-formed continuation ending in a valid
--   terminal action (with implicit @exec@ on a final bare command) and zero
--   dead code after terminal actions.
-- * '[CheckedOpen]' guarantees strictly open @K -> K@ prefixes (no @exec@,
--   @exit@, @or@, or @repeat@ inside @splice@ branches).
-- * Every @$scalar@ and @\@list@ reference is verified to be in scope with the
--   right kind, and all @def@ thunks are verified non-recursive.
module Kline.Frontend.Check
  ( VarKind (..)
  , DefParam (..)
  , DefBinding (..)
  , PrivState (..)
  , SecState (..)
  , FdTag (..)
  , FdEntry (..)
  , FdState (..)
  , Typestate (..)
  , CheckedVal (..)
  , CheckedList (..)
  , CheckedArg (..)
  , CheckedCond (..)
  , CheckedScalarRhs (..)
  , CheckedListRhs (..)
  , CheckedOpen (..)
  , CheckedTerm (..)
  , CheckedClosed (..)
  , CheckedModule (..)
  , CheckEnv (..)
  , initialEnv
  , initialSecState
  , initialFdState
  , initialTypestate
  , registerDef
  , secStateAfterOpens
  , fdStateAfterOpens
  , checkScript
  , checkModule
  , checkPrefixScript
  , checkOpenSeq
  , checkClosed
  , checkLetBindings
  , selectEntry
  ) where

import Control.Monad (foldM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import System.Posix.Types (Fd, FileMode)

import Kline.Frontend.AST
import Kline.Frontend.Meta (Meta, metaText, metaTextList)
import Kline.Frontend.Span (Diag (..), Located (..), Span)
import Kline.Types
import Kline.Typestate

-- | Statically captured lexical @def@ thunk with optional typed @$x@ / @\@xs@
-- formal parameters.
data DefBinding = DefBinding
  { dbParams :: ![DefParam]
  , dbBody   :: ![Located Stmt]
  , dbVars   :: !(Map Text VarKind)
  , dbRename :: !(Map Text Text)
  , dbDefs   :: !(Map Text DefBinding)
  , dbMeta   :: !Meta
  }
  deriving (Eq, Show)

-- | Advance the monotonic Linux security typestate across a single checked
-- open operation (single source of truth shared by 'checkOneOpen' and
-- 'secStateAfterOpens').
stepSecState :: SecState -> CheckedOpen -> SecState
stepSecState sec = \case
  ONoNewPrivs ->
    stepNoNewPrivs sec
  OLandlock rules ->
    either (const sec) id (checkStepLandlock rules sec)
  OUidGid _ _ ->
    stepUidGid sec
  OCapDrop keep ->
    either (const sec) id (checkStepCapDrop keep sec)
  OSeccomp spec ->
    either (const sec) id (checkStepSeccomp spec sec)
  OUnshare nss _ ->
    either (const sec) id (checkStepUnshare nss sec)
  OSplice _ thn els ->
    joinSec (secStateAfterOpens sec thn) (secStateAfterOpens sec els)
  OSpliceMatch _ arms def ->
    foldl (\acc (_, ops) -> joinSec acc (secStateAfterOpens sec ops))
      (secStateAfterOpens sec def)
      arms
  _ -> sec

-- | Replay the monotonic Linux security typestate transition of a checked open
-- sequence (used e.g. by interactive @scope from-entry@).
secStateAfterOpens :: SecState -> [CheckedOpen] -> SecState
secStateAfterOpens = foldl stepSecState

-- | Advance static file-descriptor typestate across a single checked open op.
stepFdState :: FdState -> CheckedOpen -> FdState
stepFdState fdSt = \case
  OFdOpen fd _ _ _      -> either (const fdSt) id (checkStepFdOpen fd fdSt)
  OFdCopy dst src       -> either (const fdSt) id (checkStepFdCopy dst src fdSt)
  OFdMove dst src       -> either (const fdSt) id (checkStepFdMove dst src fdSt)
  OFdSwap a b           -> either (const fdSt) id (checkStepFdSwap a b fdSt)
  OFdClose fd           -> either (const fdSt) id (checkStepFdClose fd fdSt)
  OFdCloseFrom fd       -> either (const fdSt) id (checkStepFdCloseFrom fd fdSt)
  OFdHeredoc fd _       -> either (const fdSt) id (checkStepFdHeredoc fd fdSt)
  OFdLock fd _ _        -> either (const fdSt) id (checkStepFdLock fd fdSt)
  OFdListenTcp fd _ _ _ -> either (const fdSt) id (checkStepFdListenUnix fd fdSt)
  OFdListenUnix fd _ _  -> either (const fdSt) id (checkStepFdListenUnix fd fdSt)
  OSplice _ thn els ->
    joinFd (fdStateAfterOpens fdSt thn) (fdStateAfterOpens fdSt els)
  OSpliceMatch _ arms def ->
    foldl (\acc (_, ops) -> joinFd acc (fdStateAfterOpens fdSt ops))
      (fdStateAfterOpens fdSt def)
      arms
  _ -> fdSt

-- | Replay the static file-descriptor typestate transition of a checked open
-- sequence.
fdStateAfterOpens :: FdState -> [CheckedOpen] -> FdState
fdStateAfterOpens = foldl stepFdState

data CheckedVal
  = CValLit !Text
  | CValVar !Text
  | CValConcat ![CheckedVal]
  deriving (Eq, Show)

data CheckedList
  = CListLit ![CheckedVal]
  | CListVar !Text
  | CListConcat ![CheckedList]
  deriving (Eq, Show)

data CheckedArg
  = CArgVal !CheckedVal
  | CArgSplice !CheckedList
  deriving (Eq, Show)

data CheckedCond
  = CCondBlock !CheckedClosed
  | CCondEq !CheckedVal !CheckedVal
  | CCondNeq !CheckedVal !CheckedVal
  | CCondExists !CheckedVal
  | CCondIsFile !CheckedVal
  | CCondIsDir !CheckedVal
  | CCondNot !CheckedCond
  deriving (Eq, Show)

data CheckedScalarRhs
  = CRhsVal !CheckedVal
  | CRhsEnvGet !Text !(Maybe CheckedVal) !Bool
  | CRhsCapture !CaptureOpts !CheckedClosed
  | CRhsReadStdin !Bool
  | CRhsCwd
  | CRhsPid
  deriving (Eq, Show)

data CheckedListRhs
  = CRhsList !CheckedList
  | CRhsGlob !CheckedVal !Bool
  | CRhsSplit !CheckedVal !CheckedVal
  deriving (Eq, Show)

-- | Strictly open @K -> K@ operations (valid anywhere, including inside @splice@).
data CheckedOpen
  = OCd !CheckedVal
  | OUmask !FileMode
  | OFsMkdir !CheckedVal !FileMode
  | OFsWrite !CheckedVal !CheckedVal !FileMode !Bool
  | OEnvSet !Text !CheckedVal
  | OEnvUnset !Text
  | OEnvClear ![Text]
  | OEnvLoad !CheckedVal !Bool
  | OFdOpen !Fd !OpenMode !OpenOpts !CheckedVal
  | OFdCopy !Fd !Fd
  | OFdMove !Fd !Fd
  | OFdSwap !Fd !Fd
  | OFdClose !Fd
  | OFdCloseFrom !Fd
  | OFdHeredoc !Fd !CheckedVal
  | OFdLock !Fd !LockMode !Bool
  | OFdListenTcp !Fd !CheckedVal !Int !Int
  | OFdListenUnix !Fd !CheckedVal !Int
  | ONoNewPrivs
  | OLandlock ![LandlockRule CheckedVal]
  | ORlimit ![(RlimitKind, Word64)]
  | OUidGid !CheckedVal !CheckedVal
  | OCapDrop ![Cap]
  | OSeccomp !(SeccompSpec CheckedVal)
  | OUnshare ![NsKind] !Bool
  | OHostname !CheckedVal
  | OMountTmpfs !CheckedVal !(Maybe Word64)
  | OMountBind !CheckedVal !CheckedVal !Bool
  | OMountSymlink !CheckedVal !CheckedVal
  | OPivotRoot !CheckedVal
  | OMountRemountRo !CheckedVal
  | OMountProc !CheckedVal
  | OPdeathsig !Sig
  | OSubreaper
  | OCgroupEnter !CheckedVal
  | OCgroupKill !CheckedVal
  | OLetScalar !Text !CheckedScalarRhs
  | OLetList !Text !CheckedListRhs
  | OGuard !Bool !CheckedClosed
  | OTry !(Maybe Text) !CheckedClosed
  | OBranch !(Maybe Text) !CheckedCond !CheckedClosed !CheckedClosed
  | OSplice !CheckedCond ![CheckedOpen] ![CheckedOpen]
  | OMatch !(Maybe Text) !CheckedVal ![([CheckedVal], CheckedClosed)] !CheckedClosed
  | OSpliceMatch !CheckedVal ![([CheckedVal], [CheckedOpen])] ![CheckedOpen]
  | OPipe !(Maybe Text) !CheckedClosed
  | OSpawn !(Maybe Text) !CheckedClosed
  | OWait !(Maybe Text) !CheckedVal
  | OEach !(Maybe Int) !Text !CheckedList
  | OEachLine !Text !CheckedVal
  | ODefer !CheckedClosed
  | OTimeout !Int !Sig !CheckedClosed
  | OTryExec !CheckedClosed
  | OChain !CheckedVal ![CheckedArg]
  deriving (Eq, Show)

-- | Terminal 0-shot actions ending a closed block.
data CheckedTerm
  = TExec !CheckedVal ![CheckedArg]
  | TExit !Int
  | TOrElse !CheckedClosed !CheckedClosed
  | TBranchTail !CheckedCond !CheckedClosed !CheckedClosed
  | TMatchTail !CheckedVal ![([CheckedVal], CheckedClosed)] !CheckedClosed
  | TRepeatWhile !(Maybe Int) ![Int] !CheckedClosed
  | TPipeAll ![CheckedClosed]
  | TForList !(Maybe Int) !Text !CheckedList !CheckedClosed
  | TForStdin !Text !CheckedVal !CheckedClosed
  | TTimeout !Int !Sig !CheckedClosed
  deriving (Eq, Show)

data CheckedClosed = CheckedClosed ![CheckedOpen] !CheckedTerm
  deriving (Eq, Show)

-- | Result of checking a full @.kl@ file: static metadata plus either a
-- single top-level continuation ('cmDefault') or named @entry@ blocks in
-- source declaration order ('cmEntryOrder').
data CheckedModule = CheckedModule
  { cmMeta       :: !Meta
  , cmEntries    :: !(Map Text CheckedClosed)
  , cmEntryOrder :: ![Text]
  , cmDefault    :: !(Maybe CheckedClosed)
  }
  deriving (Eq, Show)

data CheckEnv = CheckEnv
  { ceVars       :: !(Map Text VarKind)
  , ceRename     :: !(Map Text Text)
  , ceFresh      :: !Int
  , ceInDef      :: !Bool
  , ceDefs       :: !(Map Text DefBinding)
  , ceActiveDefs :: !(Set Text)
  , ceMeta       :: !Meta
  , ceSec        :: !SecState
  , ceFd         :: !FdState
  }

initialEnv :: CheckEnv
initialEnv = CheckEnv
  { ceVars       = Map.singleton "args" KindList
  , ceRename     = Map.empty
  , ceFresh      = 1
  , ceInDef      = False
  , ceDefs       = Map.empty
  , ceActiveDefs = Set.empty
  , ceMeta       = Map.empty
  , ceSec        = initialSecState
  , ceFd         = initialFdState
  }

-- | Validate formal parameter uniqueness and capture lexical scope for a @def@.
registerDef :: Text -> [DefParam] -> [Located Stmt] -> CheckEnv -> Either Diag CheckEnv
registerDef name params body env = do
  checkUniqueParams Set.empty params
  let db = DefBinding
        { dbParams = params
        , dbBody   = body
        , dbVars   = ceVars env
        , dbRename = ceRename env
        , dbDefs   = ceDefs env
        , dbMeta   = ceMeta env
        }
  Right env { ceDefs = Map.insert name db (ceDefs env) }
  where
    checkUniqueParams _ [] = Right ()
    checkUniqueParams seen (DefParam psp pk pn : ps)
      | Set.member pn seen =
          let sig = case pk of KindScalar -> "$"; KindList -> "@"
          in Left (Diag psp ("duplicate parameter '" <> sig <> pn <> "' in def '" <> name <> "'"))
      | otherwise = checkUniqueParams (Set.insert pn seen) ps

childCheckEnv :: CheckEnv -> CheckEnv
childCheckEnv env = env { ceFd = fdForChild (ceFd env) }

-- | Typecheck and phase-check a parsed single-entry @.kl@ script.
checkScript :: Script -> Either Diag CheckedClosed
checkScript sc = do
  m <- checkModule sc
  case selectEntry Nothing m of
    Right c  -> Right c
    Left msg -> case scriptStmts sc of
      (Located sp _ : _) -> Left (Diag sp msg)
      []                 -> Right (CheckedClosed [] (TExit 0))

-- | Typecheck a @.kl@ recipe/module: collects static @meta { ... }@ blocks,
-- shared @def@ thunks, and validates either top-level statements or all
-- @entry <name> { ... }@ blocks.
checkModule :: Script -> Either Diag CheckedModule
checkModule (Script stmts) = do
  (metaMap, rawDefs, entries, topStmts) <- partitionTop stmts
  let envMeta = initialEnv { ceMeta = metaMap }
  case (entries, topStmts) of
    ([], []) -> do
      _ <- foldM (\e (nm, ps, bd) -> registerDef nm ps bd e) envMeta rawDefs
      Right (CheckedModule metaMap Map.empty [] (Just (CheckedClosed [] (TExit 0))))
    ([], Located sp _ : _) -> do
      -- In a flat script (no `entry` blocks), keep `StmtDef` in-place so
      -- `def` lexically captures preceding top-level `let` bindings.
      let flatStmts = [ls | ls@(Located _ s) <- stmts, case s of StmtMeta _ -> False; _ -> True]
      c <- checkClosed sp envMeta flatStmts
      Right (CheckedModule metaMap Map.empty [] (Just c))
    (_, Located sp _ : _) ->
      Left (Diag sp "cannot mix top-level executable statements with 'entry' blocks (place top-level code inside 'entry default { ... }')")
    (_, []) -> do
      env0 <- foldM (\e (nm, ps, bd) -> registerDef nm ps bd e) envMeta rawDefs
      checkedEntries <- foldM (checkOneEntry env0) Map.empty entries
      let entryOrder = map (locVal . fst) entries
          mDef       = Map.lookup "default" checkedEntries
      Right (CheckedModule metaMap checkedEntries entryOrder mDef)
  where
    checkOneEntry env acc (Located sp name, body)
      | Map.member name acc =
          Left (Diag sp ("duplicate entry '" <> name <> "'"))
      | otherwise = do
          c <- checkClosed sp env body
          Right (Map.insert name c acc)

    partitionTop = go Map.empty [] [] []
      where
        go m ds es ts [] = Right (m, reverse ds, reverse es, reverse ts)
        go m ds es ts (Located sp s : rest) = case s of
          StmtMeta fields ->
            let m' = Map.union (fmap locVal fields) m
            in go m' ds es ts rest
          StmtDef (Located _ name) params body ->
            go m ((name, params, body) : ds) es ts rest
          StmtEntry name body ->
            go m ds ((name, body) : es) ts rest
          StmtInclude _ ->
            Left (Diag sp "'include' must be expanded with loadScriptFile before checking")
          _ ->
            go m ds es (Located sp s : ts) rest

-- | Select an entrypoint from a 'CheckedModule' (defaulting to top-level code,
-- @entry default@, or the sole entry when unambiguous).
selectEntry :: Maybe Text -> CheckedModule -> Either Text CheckedClosed
selectEntry (Just name) m =
  case Map.lookup name (cmEntries m) of
    Just c  -> Right c
    Nothing ->
      let avail = if null (cmEntryOrder m) then Map.keys (cmEntries m) else cmEntryOrder m
          hint  = if null avail
                    then "this script has no named 'entry' blocks"
                    else "available entries: " <> T.intercalate ", " avail
      in Left ("unknown entry '" <> name <> "' (" <> hint <> ")")
selectEntry Nothing m =
  case cmDefault m of
    Just c  -> Right c
    Nothing -> case Map.toList (cmEntries m) of
      [(_, single)] -> Right single
      []            -> Right (CheckedClosed [] (TExit 0))
      _             ->
        let avail = if null (cmEntryOrder m) then Map.keys (cmEntries m) else cmEntryOrder m
        in Left ("multi-entry recipe requires --entry=<name> (available: " <> T.intercalate ", " avail <> ")")

-- | Check a @.kl@ file strictly in the open @K -> K@ ('Prefix') phase
-- (used for @env:*@ hooks and open fragments). Rejects @exec@, @exit@, @or@,
-- @repeat@, and @entry@ blocks.
checkPrefixScript :: Script -> Either Diag (Meta, [CheckedOpen])
checkPrefixScript (Script stmts) = do
  (metaMap, body) <- extractMeta stmts
  let env0 = initialEnv { ceMeta = metaMap }
  (opens, _) <- checkOpenSeq env0 body
  Right (metaMap, opens)
  where
    extractMeta = go Map.empty []
      where
        go m acc [] = Right (m, reverse acc)
        go m acc (Located sp s : rest) = case s of
          StmtMeta fields -> go (Map.union (fmap locVal fields) m) acc rest
          StmtEntry _ _   -> Left (Diag sp "'entry' blocks are not allowed in an open prefix hook")
          StmtInclude _   -> Left (Diag sp "'include' must be expanded with loadScriptFile before checking")
          _               -> go m (Located sp s : acc) rest

-- ---------------------------------------------------------------------------
-- Closed block checking (must end in a terminal action, no dead code after)

checkClosed :: Span -> CheckEnv -> [Located Stmt] -> Either Diag CheckedClosed
checkClosed blockSp env0 stmts0 = go env0 stmts0 []
  where
    go _ [] [] = Left (Diag blockSp "empty command block")
    go _ [] acc = Right (CheckedClosed (reverse acc) (TExit 0))
    go env (Located sp stmt : rest) acc = case stmt of
      StmtDef (Located _ name) params body -> do
        env' <- registerDef name params body env
        go env' rest acc

      -- Expand lexically-scoped calls to a `def` thunk with arity/kind & cycle checking
      StmtBare (Located wsp (ValLit name)) args
        | Just defB <- Map.lookup name (ceDefs env) -> do
            (paramOps, bodyEnv) <- prepareDefCall wsp name defB args env
            case rest of
              [] -> do
                CheckedClosed subOpens subTerm <- checkClosed wsp bodyEnv (dbBody defB)
                Right (CheckedClosed (reverse acc ++ paramOps ++ subOpens) subTerm)
              _ -> do
                (subOpens, envAfter) <- checkOpenSeq bodyEnv (dbBody defB)
                let envNext = env
                      { ceSec   = ceSec envAfter
                      , ceFd    = ceFd envAfter
                      , ceFresh = ceFresh envAfter
                      }
                go envNext rest (reverse (paramOps ++ subOpens) ++ acc)

      -- Terminal statements (must be final!)
      StmtExec prog args -> do
        ensureFinal sp "exec" rest
        p <- checkVal env prog
        as <- mapM (checkArg env) args
        Right (CheckedClosed (reverse acc) (TExec p as))

      StmtExit code -> do
        ensureFinal sp "exit" rest
        Right (CheckedClosed (reverse acc) (TExit code))

      StmtOr blocks -> do
        ensureFinal sp "or" rest
        let checkOrBlocks []       = Right []
            checkOrBlocks [lastB]  = (: []) <$> checkClosed sp env lastB
            checkOrBlocks (b : bs) = (:) <$> checkClosed sp (childCheckEnv env) b <*> checkOrBlocks bs
        cs <- checkOrBlocks blocks
        case cs of
          [a, b] -> Right (CheckedClosed (reverse acc) (TOrElse a b))
          (a : b : more) ->
            let folded = foldr (\x y -> CheckedClosed [] (TOrElse x y)) (last (b : more)) (a : init (b : more))
            in case folded of
                 CheckedClosed [] term -> Right (CheckedClosed (reverse acc) term)
                 _                     -> Right (CheckedClosed (reverse acc) (TOrElse a b))
          _ -> Left (Diag sp "'or' requires at least two blocks")

      StmtRepeat mMax okCodes body -> do
        ensureFinal sp "repeat" rest
        case mMax of
          Just n | n < 1 -> Left (Diag sp ("'repeat max' must be >= 1, got " <> T.pack (show n)))
          _              -> pure ()
        c <- checkClosed sp (childCheckEnv env) body
        Right (CheckedClosed (reverse acc) (TRepeatWhile mMax okCodes c))

      -- Final bare command => implicit `exec`! Non-final bare command => error!
      StmtBare prog args -> case rest of
        [] -> do
          p <- checkVal env prog
          as <- mapM (checkArg env) args
          Right (CheckedClosed (reverse acc) (TExec p as))
        _ ->
          let nameHint = case locVal prog of
                ValLit w -> " '" <> w <> "'"
                _        -> ""
          in Left (Diag sp ("non-final external command" <> nameHint <> ": prefix with 'run' (spawn and wait) or 'chain' (external chain-loader), or make it the final command"))

      -- `if` in tail position => tail-call conditional (no extra child)!
      StmtIf cond thn mels | null rest -> do
        c <- checkCond env cond
        t <- checkClosed sp env thn
        e <- case mels of
          Nothing -> Right (CheckedClosed [] (TExit 0))
          Just bs -> checkClosed sp env bs
        Right (CheckedClosed (reverse acc) (TBranchTail c t e))

      -- `match` in tail position => tail-call multi-way dispatch!
      StmtMatch scrut arms | null rest -> do
        cScrut <- checkVal env scrut
        (valArms, mDef) <- splitMatchArms arms
        cArms <- mapM (\(ps, bs) -> (,) <$> mapM (checkVal env) ps <*> checkClosed sp env bs) valArms
        cDef <- case mDef of
          Nothing -> Right (CheckedClosed [] (TExit 0))
          Just bs -> checkClosed sp env bs
        Right (CheckedClosed (reverse acc) (TMatchTail cScrut cArms cDef))

      -- `pipe` with 2+ blocks in tail position => variadic pipeline
      StmtPipe Nothing blocks | length blocks >= 2 && null rest -> do
        let checkStages []       = Right []
            checkStages [finalB] = (: []) <$> checkClosed sp env finalB
            checkStages (b : bs) = (:) <$> checkClosed sp (childCheckEnv env) b <*> checkStages bs
        cs <- checkStages blocks
        Right (CheckedClosed (reverse acc) (TPipeAll cs))

      -- `for` in tail position => tail loop
      StmtForList (Located _ var) lst mjobs body | null rest -> do
        cl <- checkList env lst
        checkJobs sp mjobs
        let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
        cb <- checkClosed sp env' body
        Right (CheckedClosed (reverse acc) (TForList mjobs uVar cl cb))

      StmtForStdin (Located _ var) delim body | null rest -> do
        cd <- checkVal env delim
        let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
        cb <- checkClosed sp env' body
        Right (CheckedClosed (reverse acc) (TForStdin uVar cd cb))

      StmtTimeout ms sig body | null rest -> do
        cb <- checkClosed sp (childCheckEnv env) body
        Right (CheckedClosed (reverse acc) (TTimeout ms sig cb))

      -- Open `each` / `each_line` must have a continuation!
      StmtEach _ _ _ | null rest ->
        Left (Diag sp "'each' requires a continuation after it (or use 'for ... { ... }')")
      StmtEachLine _ _ | null rest ->
        Left (Diag sp "'each_line' requires a continuation after it (or use 'for ... in stdin { ... }')")

      -- All other statements are open K -> K combinators
      _ -> do
        (opens, env') <- checkOneOpen sp env stmt
        go env' rest (reverse opens ++ acc)

ensureFinal :: Span -> Text -> [Located Stmt] -> Either Diag ()
ensureFinal _ _ [] = Right ()
ensureFinal _ label (Located nextSp _ : _) =
  Left (Diag nextSp ("unreachable statement after terminal '" <> label <> "'"))

-- ---------------------------------------------------------------------------
-- Open prefix checking (strictly K -> K; terminals rejected!)

checkOpenSeq :: CheckEnv -> [Located Stmt] -> Either Diag ([CheckedOpen], CheckEnv)
checkOpenSeq env0 = foldM step ([], env0)
  where
    step (acc, env) (Located sp stmt) = case stmt of
      StmtDef (Located _ name) params body -> do
        env' <- registerDef name params body env
        Right (acc, env')

      StmtBare (Located wsp (ValLit name)) args
        | Just defB <- Map.lookup name (ceDefs env) -> do
            (paramOps, bodyEnv) <- prepareDefCall wsp name defB args env
            (subOpens, envAfter) <- checkOpenSeq bodyEnv (dbBody defB)
            let envNext = env
                  { ceSec   = ceSec envAfter
                  , ceFd    = ceFd envAfter
                  , ceFresh = ceFresh envAfter
                  }
            Right (acc ++ paramOps ++ subOpens, envNext)

      _ -> do
        (opens, env') <- checkOneOpen sp env stmt
        Right (acc ++ opens, env')

prepareDefCall
  :: Span
  -> Text
  -> DefBinding
  -> [ArgExpr]
  -> CheckEnv
  -> Either Diag ([CheckedOpen], CheckEnv)
prepareDefCall wsp name defB args env
  | Set.member name (ceActiveDefs env) =
      Left (Diag wsp ("recursive def cycle involving '" <> name <> "'"))
  | length args /= length (dbParams defB) =
      Left (Diag wsp
        ("def '" <> name <> "' expects " <> T.pack (show (length (dbParams defB)))
          <> " argument(s), got " <> T.pack (show (length args))))
  | otherwise = do
      checkedPairs <- zipWithM checkParamArg (dbParams defB) args
      let (ops, vars', ren', fresh') =
            foldl bindParam ([], dbVars defB, dbRename defB, ceFresh env) checkedPairs
          bodyEnv = CheckEnv
            { ceVars       = vars'
            , ceRename     = ren'
            , ceFresh      = fresh'
            , ceInDef      = True
            , ceDefs       = Map.union (dbDefs defB) (ceDefs env)
            , ceActiveDefs = Set.insert name (ceActiveDefs env)
            , ceMeta       = dbMeta defB
            , ceSec        = ceSec env
            , ceFd         = ceFd env
            }
      Right (reverse ops, bodyEnv)
  where
    zipWithM _ [] []             = Right []
    zipWithM f (x : xs) (y : ys) = (:) <$> f x y <*> zipWithM f xs ys
    zipWithM _ _ _               = Right []

    checkParamArg (DefParam _ KindScalar pn) = \case
      ArgExprVal lv -> do
        cv <- checkVal env lv
        Right (pn, Left cv)
      ArgExprSplice (Located asp _) ->
        Left (Diag asp ("argument for scalar parameter '$" <> pn <> "' in def '" <> name <> "' must be a scalar value, not a list"))
    checkParamArg (DefParam _ KindList pn) = \case
      ArgExprSplice ll -> do
        cl <- checkList env ll
        Right (pn, Right cl)
      ArgExprVal (Located asp _) ->
        Left (Diag asp ("argument for list parameter '@" <> pn <> "' in def '" <> name <> "' must be a list ('[...]' or '@list')"))

    bindParam (opsAcc, vs, rn, n) (pn, eVal) =
      let unique = pn <> "__" <> T.pack (show n)
      in case eVal of
           Left cv ->
             ( OLetScalar unique (CRhsVal cv) : opsAcc
             , Map.insert pn KindScalar vs
             , Map.insert pn unique rn
             , n + 1
             )
           Right cl ->
             ( OLetList unique (CRhsList cl) : opsAcc
             , Map.insert pn KindList vs
             , Map.insert pn unique rn
             , n + 1
             )

checkOneOpen :: Span -> CheckEnv -> Stmt -> Either Diag ([CheckedOpen], CheckEnv)
checkOneOpen sp env = \case
  StmtCd v         -> (\c -> ([OCd c], env)) <$> checkVal env v
  StmtUmask m      -> Right ([OUmask m], env)
  StmtFsMkdir p m  -> (\c -> ([OFsMkdir c m], env)) <$> checkVal env p
  StmtFsWrite p v m a -> do
    cp <- checkVal env p
    cv <- checkVal env v
    Right ([OFsWrite cp cv m a], env)
  StmtEnvSet k v   -> (\c -> ([OEnvSet k c], env)) <$> checkVal env v
  StmtEnvUnset k   -> Right ([OEnvUnset k], env)
  StmtEnvClear ks  -> Right ([OEnvClear ks], env)
  StmtEnvLoad p o  -> (\c -> ([OEnvLoad c o], env)) <$> checkVal env p
  StmtFdOpen f m o p -> do
    fd' <- liftTypestate sp (checkStepFdOpen f (ceFd env))
    c   <- checkVal env p
    Right ([OFdOpen f m o c], env { ceFd = fd' })
  StmtFdCopy d s -> do
    fd' <- liftTypestate sp (checkStepFdCopy d s (ceFd env))
    Right ([OFdCopy d s], env { ceFd = fd' })
  StmtFdMove d s -> do
    fd' <- liftTypestate sp (checkStepFdMove d s (ceFd env))
    Right ([OFdMove d s], env { ceFd = fd' })
  StmtFdSwap a b -> do
    fd' <- liftTypestate sp (checkStepFdSwap a b (ceFd env))
    Right ([OFdSwap a b], env { ceFd = fd' })
  StmtFdClose f -> do
    fd' <- liftTypestate sp (checkStepFdClose f (ceFd env))
    Right ([OFdClose f], env { ceFd = fd' })
  StmtFdCloseFrom f -> do
    fd' <- liftTypestate sp (checkStepFdCloseFrom f (ceFd env))
    Right ([OFdCloseFrom f], env { ceFd = fd' })
  StmtFdHeredoc f v -> do
    fd' <- liftTypestate sp (checkStepFdHeredoc f (ceFd env))
    c   <- checkVal env v
    Right ([OFdHeredoc f c], env { ceFd = fd' })
  StmtFdLock f m nb -> do
    fd' <- liftTypestate sp (checkStepFdLock f (ceFd env))
    Right ([OFdLock f m nb], env { ceFd = fd' })

  StmtFdListenTcp fd host port backlog -> do
    ts' <- liftTypestate sp (checkStepFdListenTcp fd port (Typestate (ceSec env) (ceFd env)))
    ch  <- checkVal env host
    Right ([OFdListenTcp fd ch port backlog], env { ceSec = tsSec ts', ceFd = tsFd ts' })

  StmtFdListenUnix fd path backlog -> do
    fd' <- liftTypestate sp (checkStepFdListenUnix fd (ceFd env))
    cp  <- checkVal env path
    Right ([OFdListenUnix fd cp backlog], env { ceFd = fd' })

  StmtNoNewPrivs ->
    Right ([ONoNewPrivs], env { ceSec = stepNoNewPrivs (ceSec env) })

  StmtLandlock rules -> do
    sec'   <- liftTypestate sp (checkStepLandlock rules (ceSec env))
    crules <- mapM (checkLandlockRule env) rules
    Right ([OLandlock crules], env { ceSec = sec' })

  StmtRlimit lims -> Right ([ORlimit lims], env)

  StmtUidGid u g -> do
    cu <- checkVal env u
    cg <- checkVal env g
    Right ([OUidGid cu cg], env { ceSec = stepUidGid (ceSec env) })

  StmtCapDrop keep -> do
    sec' <- liftTypestate sp (checkStepCapDrop keep (ceSec env))
    Right ([OCapDrop keep], env { ceSec = sec' })

  StmtSeccomp spec -> do
    sec'  <- liftTypestate sp (checkStepSeccomp spec (ceSec env))
    cspec <- case spec of
      SeccompByProfile p    -> Right (SeccompByProfile p)
      SeccompByFile fp      -> SeccompByFile <$> checkVal env fp
      SeccompComposed mp ds -> Right (SeccompComposed mp ds)
    Right ([OSeccomp cspec], env { ceSec = sec' })

  StmtUnshare nss mapRoot -> do
    sec' <- liftTypestate sp (checkStepUnshare nss (ceSec env))
    Right ([OUnshare nss mapRoot], env { ceSec = sec' })

  StmtHostname h -> do
    sec' <- liftTypestate sp (checkStepHostname (ceSec env))
    ch   <- checkVal env h
    Right ([OHostname ch], env { ceSec = sec' })

  StmtMountTmpfs target msz -> do
    sec' <- liftTypestate sp (checkStepMountOp "ns.tmpfs" (ceSec env))
    ct   <- checkVal env target
    Right ([OMountTmpfs ct msz], env { ceSec = sec' })

  StmtMountBind src dst ro -> do
    let opName = if ro then "ns.bind_ro" else "ns.bind_rw"
    sec' <- liftTypestate sp (checkStepMountOp opName (ceSec env))
    cs   <- checkVal env src
    cd   <- checkVal env dst
    Right ([OMountBind cs cd ro], env { ceSec = sec' })

  StmtMountSymlink tgt lnk -> do
    sec' <- liftTypestate sp (checkStepMountSymlink (ceSec env))
    ct   <- checkVal env tgt
    cl   <- checkVal env lnk
    Right ([OMountSymlink ct cl], env { ceSec = sec' })

  StmtPivotRoot nr -> do
    sec' <- liftTypestate sp (checkStepMountOp "ns.pivot_root" (ceSec env))
    cn   <- checkVal env nr
    Right ([OPivotRoot cn], env { ceSec = sec' })

  StmtMountRemountRo tgt -> do
    sec' <- liftTypestate sp (checkStepMountOp "ns.remount_ro" (ceSec env))
    ct   <- checkVal env tgt
    Right ([OMountRemountRo ct], env { ceSec = sec' })

  StmtMountProc tgt -> do
    sec' <- liftTypestate sp (checkStepMountProc (ceSec env))
    ct   <- checkVal env tgt
    Right ([OMountProc ct], env { ceSec = sec' })

  StmtMeta _    -> Left (Diag sp "'meta' blocks must appear at the top level of a script")
  StmtEntry _ _ -> Left (Diag sp "'entry' blocks must appear at the top level of a script")
  StmtInclude _ -> Left (Diag sp "'include' must be expanded with loadScriptFile before checking")

  StmtPdeathsig sig -> Right ([OPdeathsig sig], env)
  StmtSubreaper -> Right ([OSubreaper], env)
  StmtCgroupEnter d -> (\c -> ([OCgroupEnter c], env)) <$> checkVal env d
  StmtCgroupKill d  -> (\c -> ([OCgroupKill c], env)) <$> checkVal env d

  StmtLet binds -> checkLetBindings env binds

  StmtGuard neg body -> do
    cb <- checkClosed sp (childCheckEnv env) body
    Right ([OGuard neg cb], env)

  StmtRun prog args -> do
    p <- checkVal env prog
    as <- mapM (checkArg env) args
    Right ([OGuard False (CheckedClosed [] (TExec p as))], env)

  StmtTry mvar body -> do
    cb <- checkClosed sp (childCheckEnv env) body
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OTry mn cb], env')

  StmtIf cond thn mels -> do
    c <- checkCond env cond
    t <- checkClosed sp (childCheckEnv env) thn
    e <- case mels of
      Nothing -> Right (CheckedClosed [] (TExit 0))
      Just bs -> checkClosed sp (childCheckEnv env) bs
    Right ([OBranch Nothing c t e], env)

  StmtSplice cond thn mels -> do
    c <- checkCond env cond
    (tOpens, envT) <- checkOpenSeq env thn
    (eOpens, envE) <- case mels of
      Nothing -> Right ([], env)
      Just bs -> checkOpenSeq env bs
    let mergedSec = joinSec (ceSec envT) (ceSec envE)
        mergedFd  = joinFd  (ceFd envT)  (ceFd envE)
    Right ([OSplice c tOpens eOpens], env { ceSec = mergedSec, ceFd = mergedFd })

  StmtMatch scrut arms -> do
    cScrut <- checkVal env scrut
    (valArms, mDef) <- splitMatchArms arms
    cArms <- mapM (\(ps, bs) -> (,) <$> mapM (checkVal env) ps <*> checkClosed sp (childCheckEnv env) bs) valArms
    cDef <- case mDef of
      Nothing -> Right (CheckedClosed [] (TExit 0))
      Just bs -> checkClosed sp (childCheckEnv env) bs
    Right ([OMatch Nothing cScrut cArms cDef], env)

  StmtSpliceMatch scrut arms -> do
    cScrut <- checkVal env scrut
    (valArms, mDef) <- splitMatchArms arms
    checkedArms <- mapM (\(ps, bs) -> do
      cps <- mapM (checkVal env) ps
      (opens, envArm) <- checkOpenSeq env bs
      Right (cps, opens, ceSec envArm, ceFd envArm)) valArms
    (defOpens, baseSec, baseFd) <- case mDef of
      Just bs -> do
        (opens, envDef) <- checkOpenSeq env bs
        Right (opens, ceSec envDef, ceFd envDef)
      Nothing ->
        -- No `_` arm => unmatched values fall through with pre-match SecState/FdState!
        Right ([], ceSec env, ceFd env)
    let mergedSec = foldl (\acc (_, _, s, _) -> joinSec acc s) baseSec checkedArms
        mergedFd  = foldl (\acc (_, _, _, f) -> joinFd  acc f) baseFd  checkedArms
        cArms     = [(cps, opens) | (cps, opens, _, _) <- checkedArms]
    Right ([OSpliceMatch cScrut cArms defOpens], env { ceSec = mergedSec, ceFd = mergedFd })

  StmtPipe mvar [prod] -> do
    cp <- checkClosed sp (childCheckEnv env) prod
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OPipe mn cp], env')
  StmtPipe Nothing blocks -> do
    cs <- mapM (checkClosed sp (childCheckEnv env)) blocks
    Right ([OGuard False (CheckedClosed [] (TPipeAll cs))], env)
  StmtPipe (Just (Located vsp _)) _ ->
    Left (Diag vsp "'pipe VAR = { ... }' binds a single producer PID and accepts only one block")

  StmtSpawn mvar body -> do
    cb <- checkClosed sp (childCheckEnv env) body
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OSpawn mn cb], env')

  StmtWait mvar pidVal -> do
    cp <- checkVal env pidVal
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OWait mn cp], env')

  StmtForList (Located _ var) lst mjobs body -> do
    cl <- checkList env lst
    checkJobs sp mjobs
    let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
    cb <- checkClosed sp env' body
    Right ([OGuard False (CheckedClosed [] (TForList mjobs uVar cl cb))], env)

  StmtForStdin (Located _ var) delim body -> do
    cd <- checkVal env delim
    let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
    cb <- checkClosed sp env' body
    Right ([OGuard False (CheckedClosed [] (TForStdin uVar cd cb))], env)

  StmtEach (Located _ var) lst mjobs -> do
    cl <- checkList env lst
    checkJobs sp mjobs
    let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
    Right ([OEach mjobs uVar cl], env')

  StmtEachLine (Located _ var) delim -> do
    cd <- checkVal env delim
    let (uVar, env') = allocVar var KindScalar (childCheckEnv env)
    Right ([OEachLine uVar cd], env')

  StmtDefer cleanup -> do
    cc <- checkClosed sp (childCheckEnv env) cleanup
    Right ([ODefer cc], env)

  StmtTimeout ms sig body -> do
    cb <- checkClosed sp (childCheckEnv env) body
    Right ([OTimeout ms sig cb], env)

  StmtTryExec sub -> do
    cs <- checkClosed sp env sub
    Right ([OTryExec cs], env)

  StmtChain prog args -> do
    p <- checkVal env prog
    as <- mapM (checkArg env) args
    Right ([OChain p as], env)

  -- Terminals forbidden in strictly open prefix contexts (e.g. inside `splice`)
  StmtExec _ _     -> Left (Diag sp "'exec' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtExit _       -> Left (Diag sp "'exit' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtOr _         -> Left (Diag sp "'or' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtRepeat _ _ _ -> Left (Diag sp "'repeat' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtBare prog _ ->
    let hint = case locVal prog of
          ValLit w -> " '" <> w <> "'"
          _        -> ""
    in Left (Diag sp ("external command" <> hint <> " inside an open prefix must use 'run' or 'chain'"))
  StmtDef _ _ _  -> Right ([], env)

-- ---------------------------------------------------------------------------
-- Let bindings, conditions, values, lists

checkLetBindings :: CheckEnv -> [LetBinding] -> Either Diag ([CheckedOpen], CheckEnv)
checkLetBindings env0 = foldM step ([], env0)
  where
    step (acc, env) (LetBinding (Located _ name) (Located sp rhs)) = case rhs of
      RhsVal v -> do
        cv <- checkVal env v
        let (u, env') = allocVar name KindScalar env
        Right (acc ++ [OLetScalar u (CRhsVal cv)], env')
      RhsList l -> do
        cl <- checkList env l
        let (u, env') = allocVar name KindList env
        Right (acc ++ [OLetList u (CRhsList cl)], env')
      RhsEnvGet ev mdef doTake -> do
        md <- traverse (checkVal env) mdef
        let (u, env') = allocVar name KindScalar env
        Right (acc ++ [OLetScalar u (CRhsEnvGet ev md doTake)], env')
      RhsCapture opts body -> do
        cb <- checkClosed sp (childCheckEnv env) body
        let (u, env') = allocVar name KindScalar env
        Right (acc ++ [OLetScalar u (CRhsCapture opts cb)], env')
      RhsReadStdin chomp ->
        let (u, env') = allocVar name KindScalar env
        in Right (acc ++ [OLetScalar u (CRhsReadStdin chomp)], env')
      RhsGlob pat allowEmpty -> do
        cp <- checkVal env pat
        let (u, env') = allocVar name KindList env
        Right (acc ++ [OLetList u (CRhsGlob cp allowEmpty)], env')
      RhsSplit delim target -> do
        cd <- checkVal env delim
        ct <- checkVal env target
        let (u, env') = allocVar name KindList env
        Right (acc ++ [OLetList u (CRhsSplit cd ct)], env')
      RhsMetaGet key ->
        case metaText key (ceMeta env) of
          Just t ->
            let (u, env') = allocVar name KindScalar env
            in Right (acc ++ [OLetScalar u (CRhsVal (CValLit t))], env')
          Nothing -> Left (Diag sp ("metadata key '" <> key <> "' is missing or not a scalar in 'meta { ... }'"))
      RhsMetaList key ->
        case metaTextList key (ceMeta env) of
          Just ts ->
            let (u, env') = allocVar name KindList env
            in Right (acc ++ [OLetList u (CRhsList (CListLit (map CValLit ts)))], env')
          Nothing -> Left (Diag sp ("metadata key '" <> key <> "' is missing or not a scalar list in 'meta { ... }'"))
      RhsCwd ->
        let (u, env') = allocVar name KindScalar env
        in Right (acc ++ [OLetScalar u CRhsCwd], env')
      RhsPid ->
        let (u, env') = allocVar name KindScalar env
        in Right (acc ++ [OLetScalar u CRhsPid], env')

checkCond :: CheckEnv -> Located CondExpr -> Either Diag CheckedCond
checkCond env (Located sp c) = case c of
  CondExprBlock bs -> CCondBlock <$> checkClosed sp (childCheckEnv env) bs
  CondExprEq a b   -> CCondEq <$> checkVal env a <*> checkVal env b
  CondExprNeq a b  -> CCondNeq <$> checkVal env a <*> checkVal env b
  CondExprExists p -> CCondExists <$> checkVal env p
  CondExprIsFile p -> CCondIsFile <$> checkVal env p
  CondExprIsDir p  -> CCondIsDir <$> checkVal env p
  CondExprNot sub  -> CCondNot <$> checkCond env sub

checkVal :: CheckEnv -> Located ValExpr -> Either Diag CheckedVal
checkVal env (Located sp expr) = case expr of
  ValLit t -> Right (CValLit t)
  ValVar v -> checkScalarVar sp env v
  ValInterp parts -> CValConcat <$> mapM checkPart parts
  ValConcat xs -> CValConcat <$> mapM (\e -> checkVal env (Located sp e)) xs
  where
    checkPart (PartLit t) = Right (CValLit t)
    checkPart (PartVar v) = checkScalarVar sp env v

checkScalarVar :: Span -> CheckEnv -> Text -> Either Diag CheckedVal
checkScalarVar sp env v = case Map.lookup v (ceVars env) of
  Just KindScalar -> Right (CValVar (Map.findWithDefault v v (ceRename env)))
  Just KindList   -> Left (Diag sp ("'" <> v <> "' is a list; splice it with '@" <> v <> "' instead of '$" <> v <> "'"))
  Nothing         -> Left (Diag sp ("unbound variable '$" <> v <> "'"))

checkList :: CheckEnv -> Located ListExpr -> Either Diag CheckedList
checkList env (Located sp expr) = case expr of
  ListLit items -> do
    cargs <- mapM (checkArg env) items
    pure (groupListArgs cargs)
  ListVar v  -> case Map.lookup v (ceVars env) of
    Just KindList   -> Right (CListVar (Map.findWithDefault v v (ceRename env)))
    Just KindScalar -> Left (Diag sp ("'" <> v <> "' is a scalar; reference it with '$" <> v <> "' instead of '@" <> v <> "'"))
    Nothing         -> Left (Diag sp ("unbound list variable '@" <> v <> "'"))
  where
    groupListArgs xs
      | all (\case CArgVal _ -> True; _ -> False) xs =
          CListLit [v | CArgVal v <- xs]
      | otherwise =
          case coalesce [] xs of
            [single] -> single
            parts    -> CListConcat parts

    coalesce acc [] =
      if null acc then [] else [CListLit (reverse acc)]
    coalesce acc (CArgVal v : rest) =
      coalesce (v : acc) rest
    coalesce acc (CArgSplice cl : rest) =
      let prefixLit = if null acc then [] else [CListLit (reverse acc)]
      in prefixLit ++ [cl] ++ coalesce [] rest

liftTypestate :: Span -> Either Text a -> Either Diag a
liftTypestate sp = either (Left . Diag sp) Right

checkArg :: CheckEnv -> ArgExpr -> Either Diag CheckedArg
checkArg env (ArgExprVal v)    = CArgVal <$> checkVal env v
checkArg env (ArgExprSplice l) = CArgSplice <$> checkList env l

checkJobs :: Span -> Maybe Int -> Either Diag ()
checkJobs _ Nothing = Right ()
checkJobs sp (Just n)
  | n >= 1    = Right ()
  | otherwise = Left (Diag sp ("'jobs' must be >= 1, got " <> T.pack (show n)))

checkLandlockRule :: CheckEnv -> LandlockRule (Located ValExpr) -> Either Diag (LandlockRule CheckedVal)
checkLandlockRule env = \case
  LLPath acc v  -> LLPath acc <$> checkVal env v
  LLNet nk port -> Right (LLNet nk port)
  LLNetNone     -> Right LLNetNone
  LLScope sc    -> Right (LLScope sc)

splitMatchArms :: [MatchArm] -> Either Diag ([([Located ValExpr], [Located Stmt])], Maybe [Located Stmt])
splitMatchArms = go [] Nothing
  where
    go acc mdef [] = Right (reverse acc, mdef)
    go acc mdef (MatchArm armSp pat body : rest) = case mdef of
      Just _ -> Left (Diag armSp "unreachable match arm after wildcard '_'")
      Nothing -> case pat of
        PatWildcard -> go acc (Just body) rest
        PatVals ps  -> go ((ps, body) : acc) Nothing rest

allocVar :: Text -> VarKind -> CheckEnv -> (Text, CheckEnv)
allocVar v kind env
  | ceInDef env || Map.member v (ceVars env) =
      let n = ceFresh env
          u = v <> "__" <> T.pack (show n)
      in ( u
         , env
             { ceVars   = Map.insert v kind (ceVars env)
             , ceRename = Map.insert v u (ceRename env)
             , ceFresh  = n + 1
             }
         )
  | otherwise =
      ( v
      , env
          { ceVars   = Map.insert v kind (ceVars env)
          , ceRename = Map.delete v (ceRename env)
          }
      )

bindOptionalScalar :: Maybe (Located Text) -> CheckEnv -> (Maybe Text, CheckEnv)
bindOptionalScalar Nothing env = (Nothing, env)
bindOptionalScalar (Just (Located _ v)) env =
  let (u, env') = allocVar v KindScalar env
  in (Just u, env')
