-- | External @.kl@ fragment inclusion (@include@) and phase-checked hook
-- loading/composition ('Kline.Hooks').
--
-- Supports:
--
-- * Recursive @include <path>@ expansion with relative path resolution and
--   stack-based cycle detection (allowing diamond includes while rejecting
--   cyclic includes).
-- * Discovering, statically verifying, and sorting external @hooks.d/*.kl@
--   scripts by @meta { stage = ..., priority = ..., targets = [...] }@.
-- * Enforcing the 'Open' (@Prefix@) phase for @env:<stage>@ hooks so an
--   environment hook can never smuggle @exec@ or @exit@ into the host stage,
--   and the 'Closed' phase for @pre:@/@post:@/@finally:@ hooks.
-- * Composing a stage and all its matching hooks into a single delimited
--   continuation ('runStageWithHooks') that runs polymorphically over
--   @Posix@, @Sim@, and @Plan@.
module Kline.Hooks
  ( HookKind (..)
  , LoadedHook (..)
  , loadScriptFile
  , loadModuleFile
  , loadPrefixFile
  , loadHookFile
  , loadHookDir
  , selectHooks
  , runStageWithHooks
  ) where

import Control.Exception (IOException, displayException, try)
import Data.List (sort, sortBy)
import Data.Map.Strict qualified as Map
import Data.Ord (comparing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import System.Directory (canonicalizePath, doesDirectoryExist, listDirectory)
import System.FilePath (takeDirectory, takeExtension, (</>))

import Kline.Algebra (KlineTerm, defer, exit, guard)
import Kline.Backend.Posix (matchGlob)
import Kline.Cont (Closed, Prefix, closed, liftAbort, prefix)
import Kline.Frontend.AST
import Kline.Frontend.Check
  ( CheckedClosed
  , CheckedModule
  , CheckedOpen
  , checkModule
  , checkPrefixScript
  , selectEntry
  )
import Kline.Frontend.Lower (lowerPrefixScript, lowerScript)
import Kline.Frontend.Meta (Meta, MetaVal (..), metaText, metaToText)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag (..), Located (..), Pos (..), Span (..))

-- | Statically verified phase payload of a loaded hook script.
data HookKind
  = HookPrefix ![CheckedOpen]   -- ^ Strictly open @K -> K@ prefix (@env:*@)
  | HookClosed !CheckedClosed   -- ^ Closed @K@ continuation (@pre:*@, @post:*@, @finally:*@)
  deriving (Eq, Show)

-- | A statically validated external hook loaded from disk.
data LoadedHook = LoadedHook
  { hookPath     :: !FilePath
  , hookMeta     :: !Meta
  , hookStage    :: !Text
  , hookPriority :: !Int
  , hookTargets  :: ![Text]
  , hookKind     :: !HookKind
  }
  deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- Recursive file loading & `include` expansion

fileStartSpan :: FilePath -> Span
fileStartSpan fp = Span fp (Pos 1 1) (Pos 1 1)

-- | Read, parse, and recursively expand all @include@ statements in a @.kl@
-- file, resolving relative paths against the including file's directory and
-- rejecting cyclic include chains.
loadScriptFile :: FilePath -> IO (Either Diag Script)
loadScriptFile path = loadWithStack Set.empty (fileStartSpan path) path

loadWithStack :: Set FilePath -> Span -> FilePath -> IO (Either Diag Script)
loadWithStack stack callSp path = do
  eSrc <- try @IOException $ do
    canon <- canonicalizePath path
    src <- TIO.readFile canon
    pure (canon, src)
  case eSrc of
    Left err ->
      pure $ Left $ Diag callSp
        ("cannot read '" <> T.pack path <> "': " <> T.pack (displayException err))
    Right (canon, src)
      | Set.member canon stack ->
          pure $ Left $ Diag callSp ("include cycle detected: '" <> T.pack path <> "'")
      | otherwise ->
          case parseScript path src of
            Left diag -> pure (Left diag)
            Right (Script stmts) -> do
              let stack' = Set.insert canon stack
              fmap Script <$> expandStmts stack' path stmts

expandStmts :: Set FilePath -> FilePath -> [Located Stmt] -> IO (Either Diag [Located Stmt])
expandStmts stack curFile = go []
  where
    go acc [] = pure (Right (concat (reverse acc)))
    go acc (ls : rest) = do
      eres <- expandStmt stack curFile ls
      case eres of
        Left d   -> pure (Left d)
        Right xs -> go (xs : acc) rest

expandStmt :: Set FilePath -> FilePath -> Located Stmt -> IO (Either Diag [Located Stmt])
expandStmt stack curFile (Located sp stmt) = case stmt of
  StmtInclude (Located incSp rawRel) -> do
    let target = takeDirectory curFile </> T.unpack rawRel
    eres <- loadWithStack stack incSp target
    pure (scriptStmts <$> eres)

  StmtEntry name body ->
    wrap1 (StmtEntry name) <$> expandStmts stack curFile body
  StmtDef name params body ->
    wrap1 (StmtDef name params) <$> expandStmts stack curFile body
  StmtLet binds ->
    wrap1 StmtLet <$> mapEitherM (expandLetBinding stack curFile) binds
  StmtGuard neg body ->
    wrap1 (StmtGuard neg) <$> expandStmts stack curFile body
  StmtTry mv body ->
    wrap1 (StmtTry mv) <$> expandStmts stack curFile body
  StmtOr blocks ->
    wrap1 StmtOr <$> mapEitherM (expandStmts stack curFile) blocks
  StmtIf cond thn mels ->
    expandIfLike StmtIf cond thn mels
  StmtSplice cond thn mels ->
    expandIfLike StmtSplice cond thn mels
  StmtMatch scrut arms ->
    wrap1 (StmtMatch scrut) <$> mapEitherM (expandArm stack curFile) arms
  StmtSpliceMatch scrut arms ->
    wrap1 (StmtSpliceMatch scrut) <$> mapEitherM (expandArm stack curFile) arms
  StmtPipe mvar blocks ->
    wrap1 (StmtPipe mvar) <$> mapEitherM (expandStmts stack curFile) blocks
  StmtSpawn mv body ->
    wrap1 (StmtSpawn mv) <$> expandStmts stack curFile body
  StmtForList v l mj body ->
    wrap1 (StmtForList v l mj) <$> expandStmts stack curFile body
  StmtForStdin v d body ->
    wrap1 (StmtForStdin v d) <$> expandStmts stack curFile body
  StmtRepeat mMax cs body ->
    wrap1 (StmtRepeat mMax cs) <$> expandStmts stack curFile body
  StmtDefer body ->
    wrap1 StmtDefer <$> expandStmts stack curFile body
  StmtTimeout ms sig body ->
    wrap1 (StmtTimeout ms sig) <$> expandStmts stack curFile body
  StmtTryExec body ->
    wrap1 StmtTryExec <$> expandStmts stack curFile body

  -- Leaf statements (explicitly listed so any future nested-block AST node
  -- triggers -Wincomplete-patterns)
  StmtMeta _          -> leaf
  StmtCd _            -> leaf
  StmtUmask _         -> leaf
  StmtFsMkdir _ _     -> leaf
  StmtFsWrite {}      -> leaf
  StmtEnvSet _ _      -> leaf
  StmtEnvUnset _      -> leaf
  StmtEnvClear _      -> leaf
  StmtEnvLoad _ _     -> leaf
  StmtFdOpen {}       -> leaf
  StmtFdCopy _ _      -> leaf
  StmtFdMove _ _      -> leaf
  StmtFdSwap _ _      -> leaf
  StmtFdClose _       -> leaf
  StmtFdCloseFrom _   -> leaf
  StmtFdHeredoc _ _   -> leaf
  StmtFdLock {}       -> leaf
  StmtFdListenTcp {}  -> leaf
  StmtFdListenUnix {} -> leaf
  StmtNoNewPrivs      -> leaf
  StmtLandlock _      -> leaf
  StmtRlimit _        -> leaf
  StmtUidGid _ _      -> leaf
  StmtCapDrop _       -> leaf
  StmtSeccomp _       -> leaf
  StmtUnshare _ _     -> leaf
  StmtHostname _      -> leaf
  StmtMountTmpfs _ _    -> leaf
  StmtMountBind {}      -> leaf
  StmtMountSymlink _ _  -> leaf
  StmtPivotRoot _       -> leaf
  StmtMountRemountRo _  -> leaf
  StmtMountProc _       -> leaf
  StmtPdeathsig _       -> leaf
  StmtSubreaper       -> leaf
  StmtCgroupEnter _   -> leaf
  StmtCgroupKill _    -> leaf
  StmtRun _ _         -> leaf
  StmtWait _ _        -> leaf
  StmtEach {}         -> leaf
  StmtEachLine _ _    -> leaf
  StmtChain _ _       -> leaf
  StmtExec _ _        -> leaf
  StmtExit _          -> leaf
  StmtBare _ _        -> leaf
  where
    leaf = pure (Right [Located sp stmt])
    wrap1 :: (a -> Stmt) -> Either Diag a -> Either Diag [Located Stmt]
    wrap1 f = fmap (\x -> [Located sp (f x)])

    expandIfLike ctor cond thn mels = do
      ec <- expandCond stack curFile cond
      case ec of
        Left d -> pure (Left d)
        Right cond' -> do
          et <- expandStmts stack curFile thn
          case et of
            Left d -> pure (Left d)
            Right thn' -> case mels of
              Nothing -> pure (Right [Located sp (ctor cond' thn' Nothing)])
              Just els -> do
                ee <- expandStmts stack curFile els
                pure ((\els' -> [Located sp (ctor cond' thn' (Just els'))]) <$> ee)

expandLetBinding :: Set FilePath -> FilePath -> LetBinding -> IO (Either Diag LetBinding)
expandLetBinding stack curFile (LetBinding nm (Located rsp rhs)) = case rhs of
  RhsCapture opts body -> do
    eb <- expandStmts stack curFile body
    pure ((\b -> LetBinding nm (Located rsp (RhsCapture opts b))) <$> eb)
  _ -> pure (Right (LetBinding nm (Located rsp rhs)))

expandCond :: Set FilePath -> FilePath -> Located CondExpr -> IO (Either Diag (Located CondExpr))
expandCond stack curFile (Located sp c) = case c of
  CondExprBlock bs ->
    fmap (Located sp . CondExprBlock) <$> expandStmts stack curFile bs
  CondExprNot sub ->
    fmap (Located sp . CondExprNot) <$> expandCond stack curFile sub
  CondExprEq _ _     -> pure (Right (Located sp c))
  CondExprNeq _ _    -> pure (Right (Located sp c))
  CondExprExists _   -> pure (Right (Located sp c))
  CondExprIsFile _   -> pure (Right (Located sp c))
  CondExprIsDir _    -> pure (Right (Located sp c))

expandArm :: Set FilePath -> FilePath -> MatchArm -> IO (Either Diag MatchArm)
expandArm stack curFile (MatchArm asp pat body) =
  fmap (MatchArm asp pat) <$> expandStmts stack curFile body

mapEitherM :: (a -> IO (Either e b)) -> [a] -> IO (Either e [b])
mapEitherM f = go []
  where
    go acc [] = pure (Right (reverse acc))
    go acc (x : xs) = do
      ey <- f x
      case ey of
        Left e  -> pure (Left e)
        Right y -> go (y : acc) xs

-- ---------------------------------------------------------------------------
-- Module, prefix, and hook loading

-- | Load, expand @include@s, and statically check a full @.kl@ module/recipe.
loadModuleFile :: FilePath -> IO (Either Diag CheckedModule)
loadModuleFile path = fmap (>>= checkModule) (loadScriptFile path)

-- | Load, expand @include@s, and statically check a strictly open @K -> K@
-- prefix script (such as an @env:*@ fragment).
loadPrefixFile :: FilePath -> IO (Either Diag (Meta, [CheckedOpen]))
loadPrefixFile path = fmap (>>= checkPrefixScript) (loadScriptFile path)

-- | Load, expand @include@s, parse hook metadata, and statically verify a
-- single hook @.kl@ file in its required phase ('Open' for @env:*@, 'Closed'
-- for @pre:*@/@post:*@/@finally:*@).
loadHookFile :: FilePath -> IO (Either Diag LoadedHook)
loadHookFile path = do
  eScript <- loadScriptFile path
  pure $ do
    sc <- eScript
    let sp0     = fileStartSpan path
        rawMeta = collectTopMeta sc
    stage <- case metaText "stage" rawMeta of
      Just s | not (T.null s) -> Right s
      _ -> Left (Diag sp0 "hook is missing required non-empty string field 'stage' in 'meta { ... }'")
    prio <- parsePriority sp0 rawMeta
    targets <- parseTargets sp0 rawMeta
    isPrefix <- resolveHookPhase sp0 stage rawMeta
    kind <- if isPrefix
      then HookPrefix . snd <$> checkPrefixScript sc
      else do
        m <- checkModule sc
        case selectEntry Nothing m of
          Right c  -> Right (HookClosed c)
          Left msg -> Left (Diag sp0 msg)
    Right LoadedHook
      { hookPath     = path
      , hookMeta     = rawMeta
      , hookStage    = stage
      , hookPriority = prio
      , hookTargets  = targets
      , hookKind     = kind
      }

collectTopMeta :: Script -> Meta
collectTopMeta (Script stmts) = foldl step Map.empty stmts
  where
    step acc (Located _ (StmtMeta fields)) = Map.union (fmap locVal fields) acc
    step acc _                             = acc

parsePriority :: Span -> Meta -> Either Diag Int
parsePriority sp m = case Map.lookup "priority" m of
  Nothing          -> Right 50
  Just (MetaInt n) -> Right n
  Just _           -> Left (Diag sp "hook metadata field 'priority' must be an integer")

parseTargets :: Span -> Meta -> Either Diag [Text]
parseTargets sp m =
  let raw = case Map.lookup "targets" m of
        Just v  -> Just v
        Nothing -> Map.lookup "packages" m
  in case raw of
    Nothing -> Right ["*"]
    Just (MetaList xs) ->
      case traverse metaToText xs of
        Just ts -> Right ts
        Nothing -> Left (Diag sp "hook metadata field 'targets' must contain scalar glob patterns")
    Just scalar ->
      case metaToText scalar of
        Just t  -> Right [t]
        Nothing -> Left (Diag sp "hook metadata field 'targets' must be a string or list of strings")

resolveHookPhase :: Span -> Text -> Meta -> Either Diag Bool
resolveHookPhase sp stage m =
  let isEnvStage = "env:" `T.isPrefixOf` stage
      isClosedStage =
        "pre:" `T.isPrefixOf` stage
          || "post:" `T.isPrefixOf` stage
          || "finally:" `T.isPrefixOf` stage
  in case Map.lookup "mode" m of
    Nothing -> Right isEnvStage
    Just (MetaStr "prefix")
      | isClosedStage ->
          Left (Diag sp ("hook stage '" <> stage <> "' must be a closed script (cannot set mode = \"prefix\")"))
      | otherwise -> Right True
    Just (MetaStr "closed")
      | isEnvStage ->
          Left (Diag sp ("hook stage '" <> stage <> "' must be an open prefix (cannot set mode = \"closed\")"))
      | otherwise -> Right False
    Just _ ->
      Left (Diag sp "hook metadata field 'mode' must be \"prefix\" or \"closed\"")

-- | Load and statically verify every @*.kl@ hook in a directory, sorted by
-- @(hookPriority, hookPath)@. Returns @Right []@ if the directory does not exist.
loadHookDir :: FilePath -> IO (Either Diag [LoadedHook])
loadHookDir dir = do
  exists <- doesDirectoryExist dir
  if not exists
    then pure (Right [])
    else do
      entries <- listDirectory dir
      let files = sort [dir </> f | f <- entries, takeExtension f == ".kl"]
      eHooks <- mapEitherM loadHookFile files
      pure (sortBy (comparing (\h -> (hookPriority h, hookPath h))) <$> eHooks)

-- | Select all hooks matching an exact @stage@ name and at least one glob
-- pattern in 'hookTargets' against @target@, preserving priority order.
selectHooks :: Text -> Text -> [LoadedHook] -> [LoadedHook]
selectHooks stage target = filter matches
  where
    targetStr = T.unpack target
    matches h =
      hookStage h == stage
        && any (\pat -> matchGlob (T.unpack pat) targetStr) (hookTargets h)

-- | Compose a pipeline stage with all matching external hooks into a single
-- delimited continuation across any 'KlineTerm' backend (@Posix@, @Sim@, @Plan@).
--
-- Execution order for a stage @S@ and target @T@:
--
-- 1. @finally:S@ hooks are registered via 'defer' (each runs in priority order
--    even if @pre:S@, @S@, @post:S@, or an earlier @finally:S@ fails).
-- 2. @pre:S@ hooks run via 'guard' in priority order (non-zero aborts stage).
-- 3. @env:S@ open-prefix hooks splice directly before @sandbox@ and @stageBody@.
-- 4. @stageBody@ runs under @env:S@ + @sandbox@ (directly in tail position when
--    no @post:S@ hooks match, or guarded in a child when @post:S@ hooks exist so
--    stage sandboxing does not leak into @post:S@).
-- 5. @post:S@ hooks run in priority order (final one in tail position).
runStageWithHooks
  :: KlineTerm r
  => [LoadedHook]
  -> Text       -- ^ Stage name (e.g. @"fetch"@, @"build"@, @"package"@)
  -> Text       -- ^ Target identifier matched against hook @targets@ globs
  -> Prefix r   -- ^ Stage sandbox / setup prefix applied after @env:@ hooks
  -> Closed r   -- ^ Stage body
  -> Closed r
runStageWithHooks hooks stage target sandbox stageBody =
  let finallyCloseds = [lowerScript c       | h <- selectHooks ("finally:" <> stage) target hooks, HookClosed c  <- [hookKind h]]
      preCloseds     = [lowerScript c       | h <- selectHooks ("pre:"     <> stage) target hooks, HookClosed c  <- [hookKind h]]
      envPrefixes    = [lowerPrefixScript o | h <- selectHooks ("env:"     <> stage) target hooks, HookPrefix o  <- [hookKind h]]
      postCloseds    = [lowerScript c       | h <- selectHooks ("post:"    <> stage) target hooks, HookClosed c  <- [hookKind h]]
      fullStage      = prefix (sequence_ envPrefixes >> sandbox) stageBody
  in closed $ do
       mapM_ defer (reverse finallyCloseds)
       mapM_ guard preCloseds
       case postCloseds of
         [] -> liftAbort fullStage
         ps -> do
           guard fullStage
           runTailChain ps
  where
    runTailChain []       = exit 0
    runTailChain [lastP]  = liftAbort lastP
    runTailChain (p : ps) = guard p >> runTailChain ps
