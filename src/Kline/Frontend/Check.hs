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
  , PrivState (..)
  , SecState (..)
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
  , secStateAfterOpens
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

data VarKind = KindScalar | KindList
  deriving (Eq, Show)

data PrivState = PrivNormal | PrivUnpriv
  deriving (Eq, Show)

-- | Monotonic Linux security typestate tracked statically along every
-- continuation path and joined conservatively across @splice@ branches.
data SecState = SecState
  { secNoNewPrivs   :: !Bool
  , secPriv         :: !PrivState
  , secKeptNetBind  :: !Bool
  , secHasUtsNs     :: !Bool
  , secHasMountNs   :: !Bool
  , secHasNetNs     :: !Bool
  , secUserNsCaps   :: !Bool
  , secCapsDropped  :: !Bool
  , secLandlocked   :: !Bool
  , secNetDenied    :: !Bool
  , secSeccomped    :: !Bool
  , secMountBlocked :: !Bool
  }
  deriving (Eq, Show)

initialSecState :: SecState
initialSecState = SecState
  { secNoNewPrivs   = False
  , secPriv         = PrivNormal
  , secKeptNetBind  = False
  , secHasUtsNs     = False
  , secHasMountNs   = False
  , secHasNetNs     = False
  , secUserNsCaps   = False
  , secCapsDropped  = False
  , secLandlocked   = False
  , secNetDenied    = False
  , secSeccomped    = False
  , secMountBlocked = False
  }

joinSec :: SecState -> SecState -> SecState
joinSec a b = SecState
  { secNoNewPrivs   = secNoNewPrivs a && secNoNewPrivs b
  , secPriv         = if secPriv a == PrivUnpriv || secPriv b == PrivUnpriv then PrivUnpriv else PrivNormal
  , secKeptNetBind  = secKeptNetBind a && secKeptNetBind b
  , secHasUtsNs     = secHasUtsNs a && secHasUtsNs b
  , secHasMountNs   = secHasMountNs a && secHasMountNs b
  , secHasNetNs     = secHasNetNs a && secHasNetNs b
  , secUserNsCaps   = secUserNsCaps a && secUserNsCaps b
  , secCapsDropped  = secCapsDropped a || secCapsDropped b
  , secLandlocked   = secLandlocked a && secLandlocked b
  , secNetDenied    = secNetDenied a || secNetDenied b
  , secSeccomped    = secSeccomped a && secSeccomped b
  , secMountBlocked = secMountBlocked a || secMountBlocked b
  }

-- | Replay the monotonic Linux security typestate transition of a checked open
-- sequence (used e.g. by interactive @scope from-entry@).
secStateAfterOpens :: SecState -> [CheckedOpen] -> SecState
secStateAfterOpens = foldl step
  where
    step sec = \case
      ONoNewPrivs ->
        sec { secNoNewPrivs = True }
      OLandlock rules ->
        let hasNetNone = any (\case LLNetNone -> True; _ -> False) rules
            hasTcpBind = any (\case LLNet LLBindTcp _ -> True; _ -> False) rules
        in sec
          { secLandlocked = True
          , secNetDenied  = secNetDenied sec || (hasNetNone && not hasTcpBind)
          }
      OUidGid _ _ ->
        sec { secPriv = PrivUnpriv, secUserNsCaps = False }
      OCapDrop keep ->
        sec
          { secKeptNetBind = (secPriv sec == PrivNormal || secHasNetNs sec) && (CapNetBindService `elem` keep)
          , secUserNsCaps  = False
          , secCapsDropped = CapSysAdmin `notElem` keep
          }
      OSeccomp spec ->
        let blocksMount = case spec of
              SeccompByProfile SeccompHardened -> True
              _                                -> False
        in sec
          { secSeccomped    = True
          , secMountBlocked = secMountBlocked sec || blocksMount
          }
      OUnshare nss _ ->
        let enteredUser = NsUser `elem` nss
        in sec
          { secHasUtsNs    = secHasUtsNs sec || (NsUts `elem` nss)
          , secHasMountNs  = secHasMountNs sec || (NsMount `elem` nss)
          , secHasNetNs    = secHasNetNs sec || (NsNet `elem` nss)
          , secUserNsCaps  = if enteredUser then True else secUserNsCaps sec
          , secCapsDropped = if enteredUser then False else secCapsDropped sec
          }
      OSplice _ thn els ->
        joinSec (secStateAfterOpens sec thn) (secStateAfterOpens sec els)
      OSpliceMatch _ arms def ->
        foldl (\acc (_, ops) -> joinSec acc (secStateAfterOpens sec ops))
          (secStateAfterOpens sec def)
          arms
      _ -> sec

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
  | TRepeatWhile ![Int] !CheckedClosed
  | TPipeAll ![CheckedClosed]
  | TForList !(Maybe Int) !Text !CheckedList !CheckedClosed
  | TForStdin !Text !CheckedVal !CheckedClosed
  | TTimeout !Int !Sig !CheckedClosed
  deriving (Eq, Show)

data CheckedClosed = CheckedClosed ![CheckedOpen] !CheckedTerm
  deriving (Eq, Show)

-- | Result of checking a full @.kl@ file: static metadata plus either a
-- single top-level continuation ('cmDefault') or named @entry@ blocks.
data CheckedModule = CheckedModule
  { cmMeta    :: !Meta
  , cmEntries :: !(Map Text CheckedClosed)
  , cmDefault :: !(Maybe CheckedClosed)
  }
  deriving (Eq, Show)

data CheckEnv = CheckEnv
  { ceVars       :: !(Map Text VarKind)
  , ceDefs       :: !(Map Text [Located Stmt])
  , ceActiveDefs :: !(Set Text)
  , ceMeta       :: !Meta
  , ceSec        :: !SecState
  }

initialEnv :: CheckEnv
initialEnv = CheckEnv
  { ceVars       = Map.singleton "args" KindList
  , ceDefs       = Map.empty
  , ceActiveDefs = Set.empty
  , ceMeta       = Map.empty
  , ceSec        = initialSecState
  }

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
  (metaMap, defs, entries, topStmts) <- partitionTop stmts
  let env0 = initialEnv { ceMeta = metaMap, ceDefs = defs }
  case (entries, topStmts) of
    ([], []) ->
      Right (CheckedModule metaMap Map.empty (Just (CheckedClosed [] (TExit 0))))
    ([], Located sp _ : _) -> do
      c <- checkClosed sp env0 topStmts
      Right (CheckedModule metaMap Map.empty (Just c))
    (_, Located sp _ : _) ->
      Left (Diag sp "cannot mix top-level executable statements with 'entry' blocks (place top-level code inside 'entry default { ... }')")
    (_, []) -> do
      checkedEntries <- foldM (checkOneEntry env0) Map.empty entries
      let mDef = Map.lookup "default" checkedEntries
      Right (CheckedModule metaMap checkedEntries mDef)
  where
    checkOneEntry env acc (Located sp name, body)
      | Map.member name acc =
          Left (Diag sp ("duplicate entry '" <> name <> "'"))
      | otherwise = do
          c <- checkClosed sp env body
          Right (Map.insert name c acc)

    partitionTop = go Map.empty Map.empty [] []
      where
        go m d es ts [] = Right (m, d, reverse es, reverse ts)
        go m d es ts (Located sp s : rest) = case s of
          StmtMeta fields ->
            let m' = Map.union (fmap locVal fields) m
            in go m' d es ts rest
          StmtDef (Located _ name) body ->
            go m (Map.insert name body d) es ts rest
          StmtEntry name body ->
            go m d ((name, body) : es) ts rest
          StmtInclude _ ->
            Left (Diag sp "'include' must be expanded with loadScriptFile before checking")
          _ ->
            go m d es (Located sp s : ts) rest

-- | Select an entrypoint from a 'CheckedModule' (defaulting to top-level code,
-- @entry default@, or the sole entry when unambiguous).
selectEntry :: Maybe Text -> CheckedModule -> Either Text CheckedClosed
selectEntry (Just name) m =
  case Map.lookup name (cmEntries m) of
    Just c  -> Right c
    Nothing ->
      let avail = Map.keys (cmEntries m)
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
      manyEntries   ->
        Left ("multi-entry recipe requires --entry=<name> (available: " <> T.intercalate ", " (map fst manyEntries) <> ")")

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
      StmtDef (Located _ name) body ->
        go env { ceDefs = Map.insert name body (ceDefs env) } rest acc

      -- Expand zero-arg calls to a `def` thunk with cycle checking
      StmtBare (Located wsp (ValLit name)) []
        | Just body <- Map.lookup name (ceDefs env) ->
            if Set.member name (ceActiveDefs env)
              then Left (Diag wsp ("recursive def cycle involving '" <> name <> "'"))
              else do
                let env' = env { ceActiveDefs = Set.insert name (ceActiveDefs env) }
                case rest of
                  [] -> do
                    CheckedClosed subOpens subTerm <- checkClosed wsp env' body
                    Right (CheckedClosed (reverse acc ++ subOpens) subTerm)
                  _ -> do
                    (subOpens, envAfter) <- checkOpenSeq env' body
                    go envAfter { ceActiveDefs = ceActiveDefs env } rest (reverse subOpens ++ acc)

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
        cs <- mapM (checkClosed sp env) blocks
        case cs of
          [a, b] -> Right (CheckedClosed (reverse acc) (TOrElse a b))
          (a : b : more) ->
            let folded = foldr (\x y -> CheckedClosed [] (TOrElse x y)) (last (b : more)) (a : init (b : more))
            in case folded of
                 CheckedClosed [] term -> Right (CheckedClosed (reverse acc) term)
                 _                     -> Right (CheckedClosed (reverse acc) (TOrElse a b))
          _ -> Left (Diag sp "'or' requires at least two blocks")

      StmtRepeat okCodes body -> do
        ensureFinal sp "repeat" rest
        c <- checkClosed sp env body
        Right (CheckedClosed (reverse acc) (TRepeatWhile okCodes c))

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
        cs <- mapM (checkClosed sp env) blocks
        Right (CheckedClosed (reverse acc) (TPipeAll cs))

      -- `for` in tail position => tail loop
      StmtForList (Located _ var) lst mjobs body | null rest -> do
        cl <- checkList env lst
        checkJobs sp mjobs
        let env' = bindScalar var env
        cb <- checkClosed sp env' body
        Right (CheckedClosed (reverse acc) (TForList mjobs var cl cb))

      StmtForStdin (Located _ var) delim body | null rest -> do
        cd <- checkVal env delim
        let env' = bindScalar var env
        cb <- checkClosed sp env' body
        Right (CheckedClosed (reverse acc) (TForStdin var cd cb))

      StmtTimeout ms sig body | null rest -> do
        cb <- checkClosed sp env body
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
      StmtDef (Located _ name) body ->
        Right (acc, env { ceDefs = Map.insert name body (ceDefs env) })

      StmtBare (Located wsp (ValLit name)) []
        | Just body <- Map.lookup name (ceDefs env) ->
            if Set.member name (ceActiveDefs env)
              then Left (Diag wsp ("recursive def cycle involving '" <> name <> "'"))
              else do
                let env' = env { ceActiveDefs = Set.insert name (ceActiveDefs env) }
                (subOpens, envAfter) <- checkOpenSeq env' body
                Right (acc ++ subOpens, envAfter { ceActiveDefs = ceActiveDefs env })

      _ -> do
        (opens, env') <- checkOneOpen sp env stmt
        Right (acc ++ opens, env')

checkOneOpen :: Span -> CheckEnv -> Stmt -> Either Diag ([CheckedOpen], CheckEnv)
checkOneOpen sp env = \case
  StmtCd v         -> (\c -> ([OCd c], env)) <$> checkVal env v
  StmtUmask m      -> Right ([OUmask m], env)
  StmtEnvSet k v   -> (\c -> ([OEnvSet k c], env)) <$> checkVal env v
  StmtEnvUnset k   -> Right ([OEnvUnset k], env)
  StmtEnvClear ks  -> Right ([OEnvClear ks], env)
  StmtEnvLoad p o  -> (\c -> ([OEnvLoad c o], env)) <$> checkVal env p
  StmtFdOpen f m o p -> (\c -> ([OFdOpen f m o c], env)) <$> checkVal env p
  StmtFdCopy d s   -> Right ([OFdCopy d s], env)
  StmtFdMove d s   -> Right ([OFdMove d s], env)
  StmtFdSwap a b   -> Right ([OFdSwap a b], env)
  StmtFdClose f    -> Right ([OFdClose f], env)
  StmtFdCloseFrom f -> Right ([OFdCloseFrom f], env)
  StmtFdHeredoc f v -> (\c -> ([OFdHeredoc f c], env)) <$> checkVal env v
  StmtFdLock f m nb -> Right ([OFdLock f m nb], env)

  StmtFdListenTcp fd host port backlog -> do
    let sec = ceSec env
    if secNetDenied sec
      then Left (Diag sp "typestate error: 'fd.listen_tcp' cannot appear after 'sec.landlock { net none }' (pre-bind sockets before locking down networking)")
      else if port > 0 && port < 1024 && (secPriv sec == PrivUnpriv || secCapsDropped sec) && not (secKeptNetBind sec) && not (secHasNetNs sec)
        then Left (Diag sp "typestate error: 'fd.listen_tcp' on privileged port <1024 cannot appear after 'sec.uidgid' or 'sec.cap_drop' (bind before dropping privileges or keep NET_BIND_SERVICE)")
        else do
          ch <- checkVal env host
          Right ([OFdListenTcp fd ch port backlog], env)

  StmtFdListenUnix fd path backlog -> do
    cp <- checkVal env path
    Right ([OFdListenUnix fd cp backlog], env)

  StmtNoNewPrivs ->
    let s' = (ceSec env) { secNoNewPrivs = True }
    in Right ([ONoNewPrivs], env { ceSec = s' })

  StmtLandlock rules -> do
    if not (secNoNewPrivs (ceSec env))
      then Left (Diag sp "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first")
      else if null rules
        then Left (Diag sp "'sec.landlock' requires at least one rule")
        else do
          crules <- mapM (checkLandlockRule env) rules
          let hasNetNone = any (\case LLNetNone -> True; _ -> False) rules
              hasTcpBind = any (\case LLNet LLBindTcp _ -> True; _ -> False) rules
              s' = (ceSec env)
                { secLandlocked = True
                , secNetDenied  = secNetDenied (ceSec env) || (hasNetNone && not hasTcpBind)
                }
          Right ([OLandlock crules], env { ceSec = s' })

  StmtRlimit lims -> Right ([ORlimit lims], env)

  StmtUidGid u g -> do
    cu <- checkVal env u
    cg <- checkVal env g
    let s' = (ceSec env) { secPriv = PrivUnpriv, secUserNsCaps = False }
    Right ([OUidGid cu cg], env { ceSec = s' })

  StmtCapDrop keep ->
    let sec = ceSec env
    in if secPriv sec == PrivUnpriv && not (secUserNsCaps sec)
         then Left (Diag sp "typestate error: 'sec.cap_drop' cannot appear after 'sec.uidgid'")
         else
           let s' = sec
                 { secKeptNetBind = (secPriv sec == PrivNormal || secHasNetNs sec) && (CapNetBindService `elem` keep)
                 , secUserNsCaps  = False
                 , secCapsDropped = CapSysAdmin `notElem` keep
                 }
           in Right ([OCapDrop keep], env { ceSec = s' })

  StmtSeccomp spec ->
    if not (secNoNewPrivs (ceSec env))
      then Left (Diag sp "typestate error: 'sec.seccomp' requires 'sec.no_new_privs' first")
      else do
        cspec <- case spec of
          SeccompByProfile p -> Right (SeccompByProfile p)
          SeccompByFile fp   -> SeccompByFile <$> checkVal env fp
        let blocksMount = case spec of
              SeccompByProfile SeccompHardened -> True
              _                                -> False
            s' = (ceSec env)
              { secSeccomped    = True
              , secMountBlocked = secMountBlocked (ceSec env) || blocksMount
              }
        Right ([OSeccomp cspec], env { ceSec = s' })

  StmtUnshare nss mapRoot ->
    let sec = ceSec env
    in if (secPriv sec == PrivUnpriv || secCapsDropped sec) && not (secUserNsCaps sec) && NsUser `notElem` nss
         then Left (Diag sp "typestate error: unprivileged 'ns.unshare' requires including 'user' namespace")
         else
           let enteredUser = NsUser `elem` nss
               s' = sec
                 { secHasUtsNs    = secHasUtsNs sec || (NsUts `elem` nss)
                 , secHasMountNs  = secHasMountNs sec || (NsMount `elem` nss)
                 , secHasNetNs    = secHasNetNs sec || (NsNet `elem` nss)
                 , secUserNsCaps  = if enteredUser then True else secUserNsCaps sec
                 , secCapsDropped = if enteredUser then False else secCapsDropped sec
                 }
           in Right ([OUnshare nss mapRoot], env { ceSec = s' })

  StmtHostname h ->
    let sec = ceSec env
    in if secPriv sec == PrivUnpriv && not (secHasUtsNs sec)
         then Left (Diag sp "typestate error: 'ns.hostname' after 'sec.uidgid' requires 'ns.unshare ... uts'")
         else if secCapsDropped sec
           then Left (Diag sp "typestate error: 'ns.hostname' cannot appear after 'sec.cap_drop' without SYS_ADMIN")
           else do
             ch <- checkVal env h
             Right ([OHostname ch], env)

  StmtMountTmpfs target msz -> do
    checkMountOp "ns.tmpfs" sp (ceSec env)
    ct <- checkVal env target
    Right ([OMountTmpfs ct msz], env)

  StmtMountBind src dst ro -> do
    let opName = if ro then "ns.bind_ro" else "ns.bind_rw"
    checkMountOp opName sp (ceSec env)
    cs <- checkVal env src
    cd <- checkVal env dst
    Right ([OMountBind cs cd ro], env)

  StmtMountSymlink tgt lnk ->
    if not (secHasMountNs (ceSec env))
      then Left (Diag sp "typestate error: 'ns.symlink' requires 'ns.unshare ... mount' first")
      else do
        ct <- checkVal env tgt
        cl <- checkVal env lnk
        Right ([OMountSymlink ct cl], env)

  StmtPivotRoot nr -> do
    checkMountOp "ns.pivot_root" sp (ceSec env)
    cn <- checkVal env nr
    Right ([OPivotRoot cn], env)

  StmtMountRemountRo tgt -> do
    checkMountOp "ns.remount_ro" sp (ceSec env)
    ct <- checkVal env tgt
    Right ([OMountRemountRo ct], env)

  StmtMeta _    -> Left (Diag sp "'meta' blocks must appear at the top level of a script")
  StmtEntry _ _ -> Left (Diag sp "'entry' blocks must appear at the top level of a script")
  StmtInclude _ -> Left (Diag sp "'include' must be expanded with loadScriptFile before checking")

  StmtPdeathsig sig -> Right ([OPdeathsig sig], env)
  StmtSubreaper -> Right ([OSubreaper], env)
  StmtCgroupEnter d -> (\c -> ([OCgroupEnter c], env)) <$> checkVal env d
  StmtCgroupKill d  -> (\c -> ([OCgroupKill c], env)) <$> checkVal env d

  StmtLet binds -> checkLetBindings env binds

  StmtGuard neg body -> do
    cb <- checkClosed sp env body
    Right ([OGuard neg cb], env)

  StmtRun prog args -> do
    p <- checkVal env prog
    as <- mapM (checkArg env) args
    Right ([OGuard False (CheckedClosed [] (TExec p as))], env)

  StmtTry mvar body -> do
    cb <- checkClosed sp env body
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OTry mn cb], env')

  StmtIf cond thn mels -> do
    c <- checkCond env cond
    t <- checkClosed sp env thn
    e <- case mels of
      Nothing -> Right (CheckedClosed [] (TExit 0))
      Just bs -> checkClosed sp env bs
    Right ([OBranch Nothing c t e], env)

  StmtSplice cond thn mels -> do
    c <- checkCond env cond
    (tOpens, envT) <- checkOpenSeq env thn
    (eOpens, envE) <- case mels of
      Nothing -> Right ([], env)
      Just bs -> checkOpenSeq env bs
    let mergedSec = joinSec (ceSec envT) (ceSec envE)
    Right ([OSplice c tOpens eOpens], env { ceSec = mergedSec })

  StmtMatch scrut arms -> do
    cScrut <- checkVal env scrut
    (valArms, mDef) <- splitMatchArms arms
    cArms <- mapM (\(ps, bs) -> (,) <$> mapM (checkVal env) ps <*> checkClosed sp env bs) valArms
    cDef <- case mDef of
      Nothing -> Right (CheckedClosed [] (TExit 0))
      Just bs -> checkClosed sp env bs
    Right ([OMatch Nothing cScrut cArms cDef], env)

  StmtSpliceMatch scrut arms -> do
    cScrut <- checkVal env scrut
    (valArms, mDef) <- splitMatchArms arms
    checkedArms <- mapM (\(ps, bs) -> do
      cps <- mapM (checkVal env) ps
      (opens, envArm) <- checkOpenSeq env bs
      Right (cps, opens, ceSec envArm)) valArms
    (defOpens, baseSec) <- case mDef of
      Just bs -> do
        (opens, envDef) <- checkOpenSeq env bs
        Right (opens, ceSec envDef)
      Nothing ->
        -- No `_` arm => unmatched values fall through with pre-match SecState!
        Right ([], ceSec env)
    let mergedSec = foldl (\acc (_, _, s) -> joinSec acc s) baseSec checkedArms
        cArms     = [(cps, opens) | (cps, opens, _) <- checkedArms]
    Right ([OSpliceMatch cScrut cArms defOpens], env { ceSec = mergedSec })

  StmtPipe mvar [prod] -> do
    cp <- checkClosed sp env prod
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OPipe mn cp], env')
  StmtPipe Nothing blocks -> do
    cs <- mapM (checkClosed sp env) blocks
    Right ([OGuard False (CheckedClosed [] (TPipeAll cs))], env)
  StmtPipe (Just (Located vsp _)) _ ->
    Left (Diag vsp "'pipe VAR = { ... }' binds a single producer PID and accepts only one block")

  StmtSpawn mvar body -> do
    cb <- checkClosed sp env body
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OSpawn mn cb], env')

  StmtWait mvar pidVal -> do
    cp <- checkVal env pidVal
    let (mn, env') = bindOptionalScalar mvar env
    Right ([OWait mn cp], env')

  StmtForList (Located _ var) lst mjobs body -> do
    cl <- checkList env lst
    checkJobs sp mjobs
    cb <- checkClosed sp (bindScalar var env) body
    Right ([OGuard False (CheckedClosed [] (TForList mjobs var cl cb))], env)

  StmtForStdin (Located _ var) delim body -> do
    cd <- checkVal env delim
    cb <- checkClosed sp (bindScalar var env) body
    Right ([OGuard False (CheckedClosed [] (TForStdin var cd cb))], env)

  StmtEach (Located _ var) lst mjobs -> do
    cl <- checkList env lst
    checkJobs sp mjobs
    Right ([OEach mjobs var cl], bindScalar var env)

  StmtEachLine (Located _ var) delim -> do
    cd <- checkVal env delim
    Right ([OEachLine var cd], bindScalar var env)

  StmtDefer cleanup -> do
    cc <- checkClosed sp env cleanup
    Right ([ODefer cc], env)

  StmtTimeout ms sig body -> do
    cb <- checkClosed sp env body
    Right ([OTimeout ms sig cb], env)

  StmtTryExec sub -> do
    cs <- checkClosed sp env sub
    Right ([OTryExec cs], env)

  StmtChain prog args -> do
    p <- checkVal env prog
    as <- mapM (checkArg env) args
    Right ([OChain p as], env)

  -- Terminals forbidden in strictly open prefix contexts (e.g. inside `splice`)
  StmtExec _ _   -> Left (Diag sp "'exec' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtExit _     -> Left (Diag sp "'exit' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtOr _       -> Left (Diag sp "'or' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtRepeat _ _ -> Left (Diag sp "'repeat' is a terminal action and cannot appear inside an open prefix (such as 'splice')")
  StmtBare prog _ ->
    let hint = case locVal prog of
          ValLit w -> " '" <> w <> "'"
          _        -> ""
    in Left (Diag sp ("external command" <> hint <> " inside an open prefix must use 'run' or 'chain'"))
  StmtDef _ _    -> Right ([], env)

-- ---------------------------------------------------------------------------
-- Let bindings, conditions, values, lists

checkLetBindings :: CheckEnv -> [LetBinding] -> Either Diag ([CheckedOpen], CheckEnv)
checkLetBindings env0 = foldM step ([], env0)
  where
    step (acc, env) (LetBinding (Located _ name) (Located sp rhs)) = case rhs of
      RhsVal v -> do
        cv <- checkVal env v
        Right (acc ++ [OLetScalar name (CRhsVal cv)], bindScalar name env)
      RhsList l -> do
        cl <- checkList env l
        Right (acc ++ [OLetList name (CRhsList cl)], bindList name env)
      RhsEnvGet ev mdef doTake -> do
        md <- traverse (checkVal env) mdef
        Right (acc ++ [OLetScalar name (CRhsEnvGet ev md doTake)], bindScalar name env)
      RhsCapture opts body -> do
        cb <- checkClosed sp env body
        Right (acc ++ [OLetScalar name (CRhsCapture opts cb)], bindScalar name env)
      RhsReadStdin chomp ->
        Right (acc ++ [OLetScalar name (CRhsReadStdin chomp)], bindScalar name env)
      RhsGlob pat allowEmpty -> do
        cp <- checkVal env pat
        Right (acc ++ [OLetList name (CRhsGlob cp allowEmpty)], bindList name env)
      RhsSplit delim target -> do
        cd <- checkVal env delim
        ct <- checkVal env target
        Right (acc ++ [OLetList name (CRhsSplit cd ct)], bindList name env)
      RhsMetaGet key ->
        case metaText key (ceMeta env) of
          Just t  -> Right (acc ++ [OLetScalar name (CRhsVal (CValLit t))], bindScalar name env)
          Nothing -> Left (Diag sp ("metadata key '" <> key <> "' is missing or not a scalar in 'meta { ... }'"))
      RhsMetaList key ->
        case metaTextList key (ceMeta env) of
          Just ts -> Right (acc ++ [OLetList name (CRhsList (CListLit (map CValLit ts)))], bindList name env)
          Nothing -> Left (Diag sp ("metadata key '" <> key <> "' is missing or not a scalar list in 'meta { ... }'"))
      RhsCwd ->
        Right (acc ++ [OLetScalar name CRhsCwd], bindScalar name env)
      RhsPid ->
        Right (acc ++ [OLetScalar name CRhsPid], bindScalar name env)

checkCond :: CheckEnv -> Located CondExpr -> Either Diag CheckedCond
checkCond env (Located sp c) = case c of
  CondExprBlock bs -> CCondBlock <$> checkClosed sp env bs
  CondExprEq a b   -> CCondEq <$> checkVal env a <*> checkVal env b
  CondExprNeq a b  -> CCondNeq <$> checkVal env a <*> checkVal env b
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
  Just KindScalar -> Right (CValVar v)
  Just KindList   -> Left (Diag sp ("'" <> v <> "' is a list; splice it with '@" <> v <> "' instead of '$" <> v <> "'"))
  Nothing         -> Left (Diag sp ("unbound variable '$" <> v <> "'"))

checkList :: CheckEnv -> Located ListExpr -> Either Diag CheckedList
checkList env (Located sp expr) = case expr of
  ListLit items -> do
    cargs <- mapM (checkArg env) items
    pure (groupListArgs cargs)
  ListVar v  -> case Map.lookup v (ceVars env) of
    Just KindList   -> Right (CListVar v)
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

checkMountOp :: Text -> Span -> SecState -> Either Diag ()
checkMountOp opName sp sec
  | not (secHasMountNs sec) =
      Left (Diag sp ("typestate error: '" <> opName <> "' requires 'ns.unshare ... mount' first"))
  | secMountBlocked sec =
      Left (Diag sp ("typestate error: '" <> opName <> "' cannot appear after 'sec.seccomp profile=hardened' (which denies mount/pivot_root syscalls)"))
  | secCapsDropped sec =
      Left (Diag sp ("typestate error: '" <> opName <> "' cannot appear after 'sec.cap_drop' without SYS_ADMIN"))
  | otherwise = Right ()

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

bindScalar :: Text -> CheckEnv -> CheckEnv
bindScalar v env = env { ceVars = Map.insert v KindScalar (ceVars env) }

bindList :: Text -> CheckEnv -> CheckEnv
bindList v env = env { ceVars = Map.insert v KindList (ceVars env) }

bindOptionalScalar :: Maybe (Located Text) -> CheckEnv -> (Maybe Text, CheckEnv)
bindOptionalScalar Nothing env                = (Nothing, env)
bindOptionalScalar (Just (Located _ v)) env   = (Just v, bindScalar v env)
