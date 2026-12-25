-- | Interactive Linux sandbox & supervision shell for @kline@.
--
-- Architecture:
--
-- * Session state splits cleanly into reversible host state (when no scope is
--   active) and a transactional stack of checked 'Prefix' frames
--   ('ScopeFrame').
-- * When a scope is active, @cd@/@fs.cd@, @env.set@/@env.unset@, @umask@, and
--   @let@ append to the top scope frame (surviving @env.clear@ and working
--   inside @ns.pivot_root@) and automatically revert on @scope pop@.
-- * Every command runs in a forked job with proper @setpgid@ / @tcsetpgrp@
--   handoff, @Ctrl-Z@ / @jobs@ / @fg@ / @bg@ / @&@ POSIX job control, and
--   resumable @seccomp_unotify@ auditing while the parent shell stays alive.
-- * On interactive TTYs, uses the zero-dep raw-termios line editor
--   ('Kline.Repl.LineEdit') with persistent history, @Ctrl-R@ search,
--   kind-aware Tab completion, and live inline typestate previews
--   ('Kline.Repl.Complete').
module Kline.Repl
  ( ReplBinding (..)
  , ScopeFrame (..)
  , JobStatus (..)
  , JobEntry (..)
  , ReplConfig (..)
  , StepConfig (..)
  , ExportMode (..)
  , ReplStepResult (..)
  , ReplState (..)
  , defaultReplConfig
  , defaultStepConfig
  , initReplState
  , cleanupReplState
  , effectiveScopeCwd
  , formatPrompt
  , summarizeScopeTags
  , extractSetupPrefix
  , stripTrailingBg
  , reapJobs
  , renderExportScript
  , resolveModuleSteps
  , replEvalLine
  , runRepl
  , runStep
  ) where

import Control.Exception (IOException, bracket, finally, try)
import Control.Monad (forM_, unless, void, when)
import Data.Char (isSpace)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef, writeIORef)
import Data.List (nub, sortOn)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import System.Directory
  ( doesFileExist
  , getCurrentDirectory
  , getHomeDirectory
  , getTemporaryDirectory
  , removeDirectoryRecursive
  , setCurrentDirectory
  )
import System.FilePath (normalise, (</>))
import System.IO (hFlush, hIsEOF, stderr, stdin, stdout)
import System.IO.Error (isAlreadyExistsError)
import System.Posix.Directory qualified as PosixDir
import System.Posix.Env (setEnv, unsetEnv)
import System.Posix.Files (setFileCreationMask)
import System.Posix.Process (getProcessID)
import System.Posix.Signals (sigTERM, signalProcessGroup)
import System.Posix.Types (Fd (..), ProcessID)

import Kline.Algebra (KlineOpen (..), KlineTerm (..), lit, litList)
import Kline.Backend.Plan (Plan, planSha256, renderPlan)
import Kline.Backend.Verify (diffVerifySummaries, renderCapDelta, renderVerifySummary, verifyReport)
import Kline.Backend.Posix
  ( AuditEvent (..)
  , AuditSession
  , JobWaitStatus (..)
  , SavedTermios
  , auditSessionClose
  , auditSessionReadEvents
  , evalPosixList
  , evalPosixVal
  , pollJobPid
  , resumePosixJobBg
  , resumePosixJobFg
  , spawnPosixJob
  , termiosFree
  , ttyInitShell
  , ttyRestoreShell
  , waitPosixJob
  )
import Kline.Cont (Closed)
import Kline.Frontend.AST (Script (..), Stmt (..))
import Kline.Frontend.Check
  ( CheckEnv (..)
  , CheckedArg (..)
  , CheckedClosed (..)
  , CheckedCond (..)
  , CheckedList (..)
  , CheckedListRhs (..)
  , CheckedModule (..)
  , CheckedOpen (..)
  , CheckedScalarRhs (..)
  , CheckedTerm (..)
  , CheckedVal (..)
  , DefBinding (..)
  , SecState (..)
  , VarKind (..)
  , checkClosed
  , checkLetBindings
  , checkOpenSeq
  , fdStateAfterOpens
  , initialEnv
  , initialFdState
  , initialSecState
  , registerDef
  , secStateAfterOpens
  , selectEntry
  )
import Kline.Frontend.Lower
  ( LowerEnv (..)
  , emptyLowerEnv
  , lowerListRhs
  , lowerScalarRhs
  , lowerScript
  , lowerVal
  , lowerWithPrefix
  , putList
  , putScalar
  )
import Kline.Frontend.Meta (Meta, metaTextList)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag, Located (..), Pos (..), Span (..), formatDiag)
import Kline.Hooks (loadModuleFile, loadScriptFile)
import Kline.Repl.Complete (CompletionResult (..), LiveHint (..), completeAt, computeLiveHint)
import Kline.Repl.LineEdit
  ( History
  , LineEditHooks (..)
  , ReadLineOutcome (..)
  , appendHistory
  , emptyHistory
  , loadHistory
  , readLineRaw
  )
import Kline.Types (LandlockRule (..), NsKind (..), SeccompSpec (..))

-- | One host-level @let@ binding, preserving both its original AST RHS (for
-- @:export --replay@) and its evaluated value (for fast execution & @:export --snapshot@).
data ReplBinding
  = ReplScalar !CheckedScalarRhs !Text
  | ReplList   !CheckedListRhs   ![Text]
  deriving (Eq, Show)

-- | One transactional scope frame pushed onto the REPL's active prefix stack.
data ScopeFrame = ScopeFrame
  { sfName        :: !Text
  , sfOps         :: ![CheckedOpen]
  , sfSecAfter    :: !SecState
  , sfCheckEnv    :: !CheckEnv
  , sfScratchDirs :: ![FilePath]
  }

-- | Configuration for launching 'runRepl' (either standalone or embedded).
data ReplConfig = ReplConfig
  { rcInitialModule :: !(Maybe (FilePath, CheckedModule))
  , rcInitialScope  :: !(Maybe (Text, [CheckedOpen]))
  , rcBanner        :: !(Maybe Text)
  }

defaultReplConfig :: ReplConfig
defaultReplConfig = ReplConfig
  { rcInitialModule = Nothing
  , rcInitialScope  = Nothing
  , rcBanner        = Nothing
  }

-- | Configuration for standalone @kline step@ execution.
data StepConfig = StepConfig
  { scModule  :: !(FilePath, CheckedModule)
  , scEntries :: ![Text]
  , scOpMode  :: !Bool
  }

defaultStepConfig :: (FilePath, CheckedModule) -> StepConfig
defaultStepConfig m = StepConfig
  { scModule  = m
  , scEntries = []
  , scOpMode  = False
  }

-- | Mode for @:export@ when serializing host @let@ bindings.
data ExportMode
  = ExportSnapshot -- ^ Inline evaluated literal values (default)
  | ExportReplay   -- ^ Emit original @let@ RHS expressions (@fs.glob@, @env.get@, @capture@)
  deriving (Eq, Show)

-- | Result of evaluating one complete REPL statement/directive.
data ReplStepResult
  = ReplContinue !ReplState
  | ReplExit !Int !ReplState

-- | Lifecycle status of a background or stopped REPL job.
data JobStatus
  = StatusRunning
  | StatusStopped !Int -- ^ Stop signal (e.g. @SIGTSTP@ = 20)
  deriving (Eq, Show)

-- | One active background or stopped job tracked by the REPL job table.
data JobEntry = JobEntry
  { jeId      :: !Int
  , jePid     :: !ProcessID
  , jeCmdText :: !Text
  , jeStatus  :: !JobStatus
  , jeAudit   :: !(Maybe AuditSession)
  , jeTermios :: !(Maybe SavedTermios)
  }

-- | Live interactive session state.
data ReplState = ReplState
  { rsHostEnv       :: !(Map Text ReplBinding)
  , rsHostBindOrder :: ![Text]
  , rsHostDefs      :: !(Map Text DefBinding)
  , rsHostMeta      :: !Meta
  , rsLoadedModule  :: !(Maybe (FilePath, CheckedModule))
  , rsScopes        :: ![ScopeFrame]      -- ^ Head = innermost (top) active scope
  , rsJobs          :: ![JobEntry]        -- ^ Head = most recently launched/stopped job
  , rsNextJobId     :: !Int
  , rsLastCmd       :: !(Maybe CheckedClosed)
  , rsLastRc        :: !Int
  , rsIsTty         :: !Bool
  , rsNextScopeNum  :: !Int
  }

-- ---------------------------------------------------------------------------
-- Lifecycle & state helpers

initReplState :: Bool -> ReplConfig -> ReplState
initReplState isTty cfg =
  let baseMeta = maybe Map.empty (cmMeta . snd) (rcInitialModule cfg)
      st0 = ReplState
        { rsHostEnv       = Map.singleton "LAST_RC" (ReplScalar (CRhsVal (CValLit "0")) "0")
        , rsHostBindOrder = []
        , rsHostDefs      = Map.empty
        , rsHostMeta      = baseMeta
        , rsLoadedModule  = rcInitialModule cfg
        , rsScopes        = []
        , rsJobs          = []
        , rsNextJobId     = 1
        , rsLastCmd       = Nothing
        , rsLastRc        = 0
        , rsIsTty         = isTty
        , rsNextScopeNum  = 1
        }
  in case rcInitialScope cfg of
       Nothing -> st0
       Just (nm, ops) ->
         let frame = mkScopeFrameFromOps nm ops (currentCheckEnv st0) []
         in st0 { rsScopes = [frame], rsNextScopeNum = 2 }

-- | Remove all temporary host directories allocated by @scope scratch@ and
-- close any remaining background 'AuditSession' / 'SavedTermios' handles.
cleanupReplState :: ReplState -> IO ()
cleanupReplState = cleanupOwnedState Set.empty

-- | Cleanup helper for nested debug sessions that preserves any scratch
-- directories belonging to an enclosing REPL session.
cleanupOwnedState :: Set FilePath -> ReplState -> IO ()
cleanupOwnedState protectedScratch st = do
  forM_ (concatMap sfScratchDirs (rsScopes st)) $ \d ->
    unless (Set.member d protectedScratch) $
      void (try @IOException (removeDirectoryRecursive d))
  forM_ (rsJobs st) $ \j -> do
    maybe (pure ()) auditSessionClose (jeAudit j)
    maybe (pure ()) termiosFree (jeTermios j)

allScratchDirs :: ReplState -> Set FilePath
allScratchDirs st = Set.fromList (concatMap sfScratchDirs (rsScopes st))

activeAuditSessions :: ReplState -> [AuditSession]
activeAuditSessions st = [a | j <- rsJobs st, Just a <- [jeAudit j]]

hostCheckEnv :: ReplState -> CheckEnv
hostCheckEnv st = initialEnv
  { ceVars = Map.insert "args" KindList (Map.map bindingKind (rsHostEnv st))
  , ceDefs = rsHostDefs st
  , ceMeta = rsHostMeta st
  , ceSec  = initialSecState
  , ceFd   = initialFdState
  }
  where
    bindingKind (ReplScalar _ _) = KindScalar
    bindingKind (ReplList _ _)   = KindList

currentCheckEnv :: ReplState -> CheckEnv
currentCheckEnv st = case rsScopes st of
  (top : _) -> (sfCheckEnv top)
    { ceDefs = Map.union (rsHostDefs st) (ceDefs (sfCheckEnv top))
    , ceMeta = Map.union (rsHostMeta st) (ceMeta (sfCheckEnv top))
    }
  [] -> hostCheckEnv st

currentSecState :: ReplState -> SecState
currentSecState st = case rsScopes st of
  (top : _) -> sfSecAfter top
  []        -> initialSecState

allScopeOps :: ReplState -> [CheckedOpen]
allScopeOps st = concatMap sfOps (reverse (rsScopes st))

hostLowerEnv :: KlineOpen r => ReplState -> LowerEnv r
hostLowerEnv st =
  let go env (k, ReplScalar _ v) = putScalar k (lit v) env
      go env (k, ReplList _ vs)  = putList k (litList (map lit vs)) env
      baseEnv = emptyLowerEnv { leLists = Map.singleton "args" (litList []) }
  in foldl go baseEnv (Map.toList (rsHostEnv st))

setLastRc :: Int -> ReplState -> ReplState
setLastRc rc st =
  let txt = T.pack (show rc)
  in st
    { rsLastRc  = rc
    , rsHostEnv = Map.insert "LAST_RC" (ReplScalar (CRhsVal (CValLit txt)) txt) (rsHostEnv st)
    }

bindHostVar :: Text -> ReplBinding -> ReplState -> ReplState
bindHostVar k b st =
  let ord' = filter (/= k) (rsHostBindOrder st) ++ [k]
  in st
    { rsHostEnv       = Map.insert k b (rsHostEnv st)
    , rsHostBindOrder = ord'
    }

envAfterOpens :: CheckEnv -> [CheckedOpen] -> CheckEnv
envAfterOpens env0 ops =
  let sec' = secStateAfterOpens (ceSec env0) ops
      fd'  = fdStateAfterOpens (ceFd env0) ops
      vars' = foldl stepVar (ceVars env0) ops
  in env0 { ceVars = vars', ceSec = sec', ceFd = fd' }
  where
    stepVar vs = \case
      OLetScalar n _     -> Map.insert n KindScalar vs
      OLetList n _       -> Map.insert n KindList vs
      OTry (Just n) _    -> Map.insert n KindScalar vs
      OBranch (Just n) _ _ _ -> Map.insert n KindScalar vs
      OMatch (Just n) _ _ _  -> Map.insert n KindScalar vs
      OPipe (Just n) _   -> Map.insert n KindScalar vs
      OSpawn (Just n) _  -> Map.insert n KindScalar vs
      OWait (Just n) _   -> Map.insert n KindScalar vs
      OEach _ n _        -> Map.insert n KindScalar vs
      OEachLine n _      -> Map.insert n KindScalar vs
      _                  -> vs

mkScopeFrameFromOps :: Text -> [CheckedOpen] -> CheckEnv -> [FilePath] -> ScopeFrame
mkScopeFrameFromOps name ops baseEnv scratchDirs =
  let env' = envAfterOpens baseEnv ops
  in ScopeFrame
    { sfName        = name
    , sfOps         = ops
    , sfSecAfter    = ceSec env'
    , sfCheckEnv    = env'
    , sfScratchDirs = scratchDirs
    }

-- | Extract the leading declarative/sandbox setup prefix of an @entry@ (all
-- @env.*@, @fs.*@, @fd.*@, @ns.*@, @sec.*@, @proc.*@, and pure @let@ ops)
-- stopping before side-effecting imperative blocks (@guard@/@run@/@try@/@defer@).
-- Returns @(prefixOps, strippedCount)@.
extractSetupPrefix :: [CheckedOpen] -> ([CheckedOpen], Int)
extractSetupPrefix ops =
  let (pre, rest) = span isSetupOpen ops
  in (pre, length rest)
  where
    isSetupOpen = \case
      OCd _             -> True
      OUmask _          -> True
      OEnvSet _ _       -> True
      OEnvUnset _       -> True
      OEnvClear _       -> True
      OEnvLoad _ _      -> True
      OFdOpen {}        -> True
      OFdCopy _ _       -> True
      OFdMove _ _       -> True
      OFdSwap _ _       -> True
      OFdClose _        -> True
      OFdCloseFrom _    -> True
      OFdHeredoc _ _    -> True
      OFdLock {}        -> True
      OFdListenTcp {}   -> True
      OFdListenUnix {}  -> True
      ONoNewPrivs       -> True
      OLandlock _       -> True
      ORlimit _         -> True
      OUidGid _ _       -> True
      OCapDrop _        -> True
      OSeccomp _        -> True
      OUnshare _ _      -> True
      OHostname _       -> True
      OMountTmpfs _ _   -> True
      OMountBind {}     -> True
      OMountSymlink _ _ -> True
      OPivotRoot _      -> True
      OMountRemountRo _ -> True
      OMountProc _      -> True
      OPdeathsig _      -> True
      OSubreaper        -> True
      OCgroupEnter _    -> True
      OCgroupKill _     -> True
      OLetScalar _ (CRhsCapture _ _) -> False
      OLetScalar _ (CRhsReadStdin _) -> False
      OLetScalar _ _    -> True
      OLetList _ _      -> True
      _                 -> False

-- ---------------------------------------------------------------------------
-- Live SecState + scope prompt formatting

summarizeOpsTags :: SecState -> [CheckedOpen] -> Bool -> [Text]
summarizeOpsTags sec ops hasScratch =
  let hasPivot   = any (\case OPivotRoot _ -> True; _ -> False) ops
      hasTmpfs   = any (\case OMountTmpfs _ _ -> True; _ -> False) ops
      hasMapRoot = any (\case OUnshare nss True -> NsUser `elem` nss; _ -> False) ops
      lockTags   = nub ["lock:fd" <> T.pack (show n) | OFdLock (Fd n) _ _ <- ops]
      sealedTags = nub ["sealed:fd" <> T.pack (show n) | OFdHeredoc (Fd n) _ <- ops, n >= 3]
      nsParts =
        ["mnt" | secHasMountNs sec]
          ++ ["pid" | secHasPidNs sec]
          ++ ["net" | secHasNetNs sec]
          ++ ["uts" | secHasUtsNs sec]
      nsTag = if null nsParts then [] else ["ns:" <> T.intercalate "," nsParts]
  in ["nnp" | secNoNewPrivs sec]
       ++ ["ll" | secLandlocked sec]
       ++ ["net:none" | secNetDenied sec]
       ++ ["sc" | secSeccomped sec]
       ++ ["pivot" | hasPivot]
       ++ nsTag
       ++ ["map_root" | hasMapRoot]
       ++ lockTags
       ++ sealedTags
       ++ ["tmpfs:ephemeral" | hasTmpfs && not hasPivot]
       ++ ["scratch" | hasScratch]

summarizeScopeTags :: [ScopeFrame] -> [Text]
summarizeScopeTags [] = []
summarizeScopeTags frames@(top : _) =
  let ops        = concatMap sfOps (reverse frames)
      sec        = sfSecAfter top
      hasScratch = any (not . null . sfScratchDirs) frames
  in summarizeOpsTags sec ops hasScratch

-- | Compute the effective working directory for prompt display by replaying
-- @ns.pivot_root@ (which resets CWD to @/@) and transactional @fs.cd@ ops
-- across the active scope stack over the host CWD.
effectiveScopeCwd :: ReplState -> FilePath -> FilePath
effectiveScopeCwd st hostCwd = foldl step hostCwd (allScopeOps st)
  where
    step _   (OPivotRoot _) = "/"
    step cur (OCd cv)       = case resolveStaticVal (rsHostEnv st) cv of
      Just d | not (T.null d) ->
        let s = T.unpack d
        in if "/" `T.isPrefixOf` d then normalise s else normalise (cur </> s)
      _ -> cur
    step cur _ = cur

    resolveStaticVal env = \case
      CValLit t     -> Just t
      CValVar v     -> case Map.lookup v env of
        Just (ReplScalar _ t) -> Just t
        _                     -> Nothing
      CValConcat vs -> T.concat <$> traverse (resolveStaticVal env) vs

formatPrompt :: ReplState -> FilePath -> FilePath -> Text
formatPrompt st homeDir hostCwd =
  let effCwd = effectiveScopeCwd st hostCwd
      shortCwd =
        case T.stripPrefix (T.pack homeDir) (T.pack effCwd) of
          Just rest | T.null rest              -> "~"
                    | "/" `T.isPrefixOf` rest  -> "~" <> rest
          _                                    -> T.pack effCwd
      rcTag = if rsLastRc st /= 0 then "!" <> T.pack (show (rsLastRc st)) <> " " else ""
  in case rsScopes st of
       [] ->
         rcTag <> "kline:" <> shortCwd <> "> "
       frames ->
         let names = T.intercalate "/" (map sfName (reverse frames))
             tags  = summarizeScopeTags frames
             badge = if null tags then names else names <> "|" <> T.intercalate "+" tags
         in rcTag <> "kline[" <> badge <> "]:" <> shortCwd <> "> "

-- ---------------------------------------------------------------------------
-- Main REPL loop & raw-termios / piped input reader

runRepl :: ReplConfig -> IO Int
runRepl cfg =
  bracket ttyInitShell (\_ -> ttyRestoreShell) $ \isTty ->
    runReplFromState (initReplState isTty cfg) [] Set.empty (rcBanner cfg) True

-- | Run an interactive REPL loop inside an already-initialized TTY/sigchld
-- session (reused by both top-level 'runRepl' and nested @[d]ebug@ sub-shells
-- launched from @:step@ so 'ttyRestoreShell' is never called prematurely).
runReplFromState
  :: ReplState
  -> [AuditSession]
  -> Set FilePath
  -> Maybe Text
  -> Bool
  -> IO Int
runReplFromState stInit outerBgAuds protectedScratch mBanner isTopLevel = do
  stRef <- newIORef stInit
  hist0 <- if rsIsTty stInit then loadHistory else pure emptyHistory
  bracket (pure stRef) (\r -> readIORef r >>= cleanupOwnedState protectedScratch) $ \_ -> do
    homeDir <- either (const "") id <$> try @IOException getHomeDirectory
    case mBanner of
      Just b | rsIsTty stInit || not isTopLevel -> TIO.putStrLn b
      Nothing | rsIsTty stInit && isTopLevel ->
        TIO.putStrLn "kline interactive sandbox shell (:help for commands, :quit or Ctrl-D to exit)"
      _ -> pure ()
    loop homeDir stRef hist0
  where
    loop :: FilePath -> IORef ReplState -> History -> IO Int
    loop homeDir stRef hist = do
      st0 <- readIORef stRef
      (st, notices) <- reapJobs st0
      writeIORef stRef st
      forM_ notices TIO.putStrLn
      cwdPath <- either (const ".") id <$> try @IOException getCurrentDirectory
      mInput <-
        if rsIsTty st
          then readLogicalRaw homeDir cwdPath stRef hist
          else readLogicalPiped
      case mInput of
        Nothing -> do
          stEnd <- readIORef stRef
          pure (rsLastRc stEnd)
        Just raw -> do
          hist' <- if rsIsTty st then appendHistory raw hist else pure hist
          stNow <- readIORef stRef
          res <- replEvalLine stNow raw
          case res of
            ReplContinue st' -> do
              writeIORef stRef st'
              loop homeDir stRef hist'
            ReplExit code st' -> do
              writeIORef stRef st'
              pure code

    readLogicalRaw :: FilePath -> FilePath -> IORef ReplState -> History -> IO (Maybe Text)
    readLogicalRaw homeDir cwdPath stRef hist = go []
      where
        go acc = do
          st <- readIORef stRef
          let priorTxt = T.intercalate "\n" (reverse acc)
              promptTxt = if null acc then formatPrompt st homeDir cwdPath else "... "
              hooks = LineEditHooks
                { lehComplete = \buf cur -> do
                    stCur <- readIORef stRef
                    completeAt (currentCheckEnv stCur) (snd <$> rsLoadedModule stCur) (map jeId (rsJobs stCur)) cwdPath buf cur
                , lehHint = \buf -> computeLiveHint (currentCheckEnv st) priorTxt buf
                , lehGetAuditSessions = (\stCur -> activeAuditSessions stCur ++ outerBgAuds) <$> readIORef stRef
                , lehOnSigChld = do
                    stCur <- readIORef stRef
                    (stNext, notices) <- reapJobs stCur
                    writeIORef stRef stNext
                    pure notices
                }
          outcome <- readLineRaw hooks hist promptTxt
          case outcome of
            LineEOF ->
              if null acc
                then pure Nothing
                else pure (Just (T.unlines (reverse acc)))
            LineCancelled ->
              if null acc
                then pure (Just "")
                else go []
            LineEntered ln ->
              let acc' = ln : acc
                  combined = T.unlines (reverse acc')
              in if braceBalance combined <= 0
                   then pure (Just combined)
                   else go acc'

-- | Plain line reader for non-TTY (piped) input, continuing across lines while
-- @{ ... }@ braces or triple-quoted strings remain unclosed.
readLogicalPiped :: IO (Maybe Text)
readLogicalPiped = do
  eof <- hIsEOF stdin
  if eof
    then pure Nothing
    else do
      ln <- TIO.getLine
      go [ln] (braceBalance ln)
  where
    go acc depth
      | depth <= 0 = pure (Just (T.unlines (reverse acc)))
      | otherwise = do
          eof <- hIsEOF stdin
          if eof
            then pure (Just (T.unlines (reverse acc)))
            else do
              ln <- TIO.getLine
              let acc' = ln : acc
                  combined = T.unlines (reverse acc')
              go acc' (braceBalance combined)

braceBalance :: Text -> Int
braceBalance = go 0 . T.unpack
  where
    go d [] = d
    go d ('"' : '"' : '"' : cs)    = goTripleDouble d False cs
    go d ('\'' : '\'' : '\'' : cs) = goTripleSingle d cs
    go d ('"' : cs)                = goDouble d False cs
    go d ('\'' : cs)               = goSingle d cs
    go d ('#' : cs)                = go d (dropWhile (/= '\n') cs)
    go d ('{' : cs)                = go (d + 1) cs
    go d ('}' : cs)                = go (d - 1) cs
    go d (_ : cs)                  = go d cs

    goDouble d _ []            = d
    goDouble d True (_ : cs)   = goDouble d False cs
    goDouble d False ('\\' : cs) = goDouble d True cs
    goDouble d False ('"' : cs)  = go d cs
    goDouble d False (_ : cs)    = goDouble d False cs

    goSingle d []          = d
    goSingle d ('\'' : cs) = go d cs
    goSingle d (_ : cs)    = goSingle d cs

    goTripleDouble d _ []                      = d + 1
    goTripleDouble d True (_ : cs)             = goTripleDouble d False cs
    goTripleDouble d False ('\\' : cs)         = goTripleDouble d True cs
    goTripleDouble d False ('"' : '"' : '"' : cs) = go d cs
    goTripleDouble d False (_ : cs)            = goTripleDouble d False cs

    goTripleSingle d []                        = d + 1
    goTripleSingle d ('\'' : '\'' : '\'' : cs) = go d cs
    goTripleSingle d (_ : cs)                  = goTripleSingle d cs

-- ---------------------------------------------------------------------------
-- REPL command & statement evaluator

replEvalLine :: ReplState -> Text -> IO ReplStepResult
replEvalLine st rawInput =
  let trimmed = T.strip rawInput
  in if T.null trimmed || "#" `T.isPrefixOf` trimmed
       then pure (ReplContinue st)
       else if trimmed == ":quit" || trimmed == ":q"
         then pure (ReplExit (rsLastRc st) st)
       else if trimmed == ":help" || trimmed == ":h"
         then printReplHelp >> pure (ReplContinue st)
       else if trimmed == ":vars"
         then printVars st >> pure (ReplContinue st)
       else if trimmed == ":entries"
         then printEntries st >> pure (ReplContinue st)
       else if ":load" `isCmdWord` trimmed
         then handleLoad st (T.strip (T.drop 5 trimmed))
       else if ":run" `isCmdWord` trimmed
         then handleRunEntry st (T.strip (T.drop 4 trimmed))
       else if ":step" `isCmdWord` trimmed
         then handleStep st (T.strip (T.drop 5 trimmed))
       else if ":plan" `isCmdWord` trimmed
         then handlePlan st (T.strip (T.drop 5 trimmed))
       else if ":verify" `isCmdWord` trimmed
         then handleVerify st (T.strip (T.drop 7 trimmed))
       else if ":audit" `isCmdWord` trimmed
         then handleAudit st (T.strip (T.drop 6 trimmed))
       else if ":export" `isCmdWord` trimmed
         then handleExport st (T.strip (T.drop 7 trimmed))
       else if "scope" `isCmdWord` trimmed
         then handleScope st (T.strip (T.drop 5 trimmed))
       else if "jobs" `isCmdWord` trimmed && not (T.isInfixOf "|" trimmed) && not (T.isInfixOf ";" trimmed)
         then handleJobs st
       else if "fg" `isCmdWord` trimmed && not (T.isInfixOf "|" trimmed) && not (T.isInfixOf ";" trimmed)
         then handleFg st (T.strip (T.drop 2 trimmed))
       else if "bg" `isCmdWord` trimmed && not (T.isInfixOf "|" trimmed) && not (T.isInfixOf ";" trimmed)
         then handleBg st (T.strip (T.drop 2 trimmed))
       else if "exit" `isCmdWord` trimmed && not (T.isInfixOf "|" trimmed) && not (T.isInfixOf ";" trimmed)
         then handleReplExit st (T.strip (T.drop 4 trimmed))
       else handleKlineInput st trimmed

isCmdWord :: Text -> Text -> Bool
isCmdWord kw line =
  case T.stripPrefix kw line of
    Nothing   -> False
    Just rest -> T.null rest || isSpace (T.head rest)

handleReplExit :: ReplState -> Text -> IO ReplStepResult
handleReplExit st arg
  | T.null arg = pure (ReplExit (rsLastRc st) st)
  | otherwise = case reads (T.unpack arg) of
      [(n, "")] -> pure (ReplExit n st)
      _ -> do
        TIO.hPutStrLn stderr ("kline: exit expects an integer status, got: " <> arg)
        pure (ReplContinue (setLastRc 2 st))

-- ---------------------------------------------------------------------------
-- Scope management (`scope push/pop/list/show/load/from-entry/scratch`)

handleScope :: ReplState -> Text -> IO ReplStepResult
handleScope st rest
  | T.null rest || rest == "list" = do
      printScopeList st
      pure (ReplContinue st)
  | rest == "show" = do
      if null (rsScopes st)
        then TIO.putStrLn "(no active scopes)"
        else do
          printScopeList st
          let planTxt = renderPlan (composeForRun st (CheckedClosed [] (TExit 0)))
          TIO.putStrLn "--- Active prefix plan ---"
          TIO.putStr planTxt
      pure (ReplContinue st)
  | rest == "pop" =
      case rsScopes st of
        [] -> do
          TIO.hPutStrLn stderr "kline: scope stack is empty"
          pure (ReplContinue (setLastRc 1 st))
        (top : below) -> do
          forM_ (sfScratchDirs top) $ \d ->
            void (try @IOException (removeDirectoryRecursive d))
          TIO.putStrLn ("popped scope '" <> sfName top <> "'")
          pure (ReplContinue st { rsScopes = below })
  | "push" `isCmdWord` rest =
      handleScopePush st (T.strip (T.drop 4 rest))
  | "load" `isCmdWord` rest =
      handleScopeLoad st (T.strip (T.drop 4 rest))
  | "from-entry" `isCmdWord` rest =
      handleScopeFromEntry st (T.strip (T.drop 10 rest))
  | "scratch" `isCmdWord` rest =
      handleScopeScratch st (T.strip (T.drop 7 rest))
  | otherwise = do
      TIO.hPutStrLn stderr "kline: unknown scope subcommand (use: push, pop, list, show, load, from-entry, scratch)"
      pure (ReplContinue (setLastRc 2 st))

printScopeList :: ReplState -> IO ()
printScopeList st =
  if null (rsScopes st)
    then TIO.putStrLn "(no active scopes)"
    else do
      let ordered = zip [1 :: Int ..] (reverse (rsScopes st))
      forM_ ordered $ \(idx, fr) -> do
        let tags = summarizeScopeTags [fr]
            tagTxt = if null tags then "" else " [" <> T.intercalate "+" tags <> "]"
            scrTxt = if null (sfScratchDirs fr) then "" else " scratch=" <> T.intercalate "," (map T.pack (sfScratchDirs fr))
        TIO.putStrLn $
          "  " <> T.pack (show idx) <> ". " <> sfName fr
            <> " (" <> T.pack (show (length (sfOps fr))) <> " op(s))"
            <> tagTxt <> scrTxt

handleScopePush :: ReplState -> Text -> IO ReplStepResult
handleScopePush st arg =
  case T.breakOn "{" arg of
    (_, after) | T.null after -> do
      TIO.hPutStrLn stderr "kline: usage: scope push [name] { <open prefix statements...> }"
      pure (ReplContinue (setLastRc 2 st))
    (before, braceAndBody) ->
      case extractBracedBody braceAndBody of
        Nothing -> do
          TIO.hPutStrLn stderr "kline: scope push block must be enclosed in '{ ... }'"
          pure (ReplContinue (setLastRc 2 st))
        Just bodyTxt -> do
          let nmRaw = T.strip before
              nm = if T.null nmRaw then "scope" <> T.pack (show (rsNextScopeNum st)) else nmRaw
          case parseScript "<scope>" bodyTxt of
            Left d -> do
              TIO.hPutStrLn stderr (formatDiag d)
              pure (ReplContinue (setLastRc 100 st))
            Right (Script stmts) ->
              case checkOpenSeq (currentCheckEnv st) stmts of
                Left d -> do
                  TIO.hPutStrLn stderr (formatDiag d)
                  pure (ReplContinue (setLastRc 100 st))
                Right (opens, env') -> do
                  let hasTmpfs = any (\case OMountTmpfs _ _ -> True; _ -> False) opens
                      hasPivot = any (\case OPivotRoot _ -> True; _ -> False) opens
                  when (hasTmpfs && not hasPivot) $
                    TIO.putStrLn "note: ns.tmpfs is ephemeral per command; use 'scope scratch <mountpoint>' for persistent scratch across commands"
                  let fr = ScopeFrame
                        { sfName        = nm
                        , sfOps         = opens
                        , sfSecAfter    = ceSec env'
                        , sfCheckEnv    = env'
                        , sfScratchDirs = []
                        }
                  pure (ReplContinue st
                    { rsScopes       = fr : rsScopes st
                    , rsNextScopeNum = rsNextScopeNum st + 1
                    })

-- | Extract the body inside @{ ... }@, respecting quotes, nested braces, and
-- optional trailing whitespace or @# ...@ comment after the closing @}@.
extractBracedBody :: Text -> Maybe Text
extractBracedBody raw = case T.unpack raw of
  ('{' : cs) -> go 1 [] cs
  _          -> Nothing
  where
    trailingOk rest =
      let s = dropWhile isSpace rest
      in null s || case s of ('#' : _) -> True; _ -> False

    go :: Int -> String -> String -> Maybe Text
    go _ _ [] = Nothing
    go d acc ('"' : '"' : '"' : cs) = goTripleDouble d ('"' : '"' : '"' : acc) False cs
    go d acc ('\'' : '\'' : '\'' : cs) = goTripleSingle d ('\'' : '\'' : '\'' : acc) cs
    go d acc ('"' : cs) = goDouble d ('"' : acc) False cs
    go d acc ('\'' : cs) = goSingle d ('\'' : acc) cs
    go d acc ('#' : cs) =
      let (cmt, rest) = break (== '\n') cs
      in go d (reverse cmt ++ ('#' : acc)) rest
    go d acc ('{' : cs) = go (d + 1) ('{' : acc) cs
    go 1 acc ('}' : cs) = if trailingOk cs then Just (T.pack (reverse acc)) else Nothing
    go d acc ('}' : cs) = go (d - 1) ('}' : acc) cs
    go d acc (c : cs)   = go d (c : acc) cs

    goDouble _ _ _ [] = Nothing
    goDouble d acc True (c : cs) = goDouble d (c : acc) False cs
    goDouble d acc False ('\\' : cs) = goDouble d ('\\' : acc) True cs
    goDouble d acc False ('"' : cs) = go d ('"' : acc) cs
    goDouble d acc False (c : cs) = goDouble d (c : acc) False cs

    goSingle _ _ [] = Nothing
    goSingle d acc ('\'' : cs) = go d ('\'' : acc) cs
    goSingle d acc (c : cs) = goSingle d (c : acc) cs

    goTripleDouble _ _ _ [] = Nothing
    goTripleDouble d acc True (c : cs) = goTripleDouble d (c : acc) False cs
    goTripleDouble d acc False ('\\' : cs) = goTripleDouble d ('\\' : acc) True cs
    goTripleDouble d acc False ('"' : '"' : '"' : cs) = go d ('"' : '"' : '"' : acc) cs
    goTripleDouble d acc False (c : cs) = goTripleDouble d (c : acc) False cs

    goTripleSingle _ _ [] = Nothing
    goTripleSingle d acc ('\'' : '\'' : '\'' : cs) = go d ('\'' : '\'' : '\'' : acc) cs
    goTripleSingle d acc (c : cs) = goTripleSingle d (c : acc) cs

splitReplArgs :: Text -> [Text]
splitReplArgs = go [] . T.stripStart
  where
    go acc t
      | T.null t  = reverse acc
      | otherwise =
          let (tok, rest) = readTok [] t
          in go (tok : acc) (T.stripStart rest)

    readTok acc t = case T.uncons t of
      Nothing -> (T.pack (reverse acc), "")
      Just (c, rest)
        | isSpace c -> (T.pack (reverse acc), rest)
        | c == '"'  -> readQuoted '"' acc rest
        | c == '\'' -> readQuoted '\'' acc rest
        | c == '\\' -> case T.uncons rest of
            Just (c2, rest2) -> readTok (c2 : acc) rest2
            Nothing          -> (T.pack (reverse ('\\' : acc)), "")
        | otherwise -> readTok (c : acc) rest

    readQuoted q acc t = case T.uncons t of
      Nothing -> (T.pack (reverse acc), "")
      Just (c, rest)
        | c == q -> readTok acc rest
        | c == '\\' && q == '"' -> case T.uncons rest of
            Just (c2, rest2) -> readQuoted q (c2 : acc) rest2
            Nothing          -> (T.pack (reverse acc), "")
        | otherwise -> readQuoted q (c : acc) rest

handleScopeLoad :: ReplState -> Text -> IO ReplStepResult
handleScopeLoad st arg =
  case splitReplArgs arg of
    [] -> do
      TIO.hPutStrLn stderr "kline: usage: scope load [name] <prefix.kl>"
      pure (ReplContinue (setLastRc 2 st))
    ws -> do
      let (nm, path) = case ws of
            [p]    -> (p, T.unpack p)
            (n:p:_) -> (n, T.unpack p)
      eSc <- loadScriptFile path
      case eSc of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right (Script stmts) -> do
          let (fileMeta, revNonMeta) = foldl splitMeta (Map.empty, []) stmts
              splitMeta (m, xs) (Located _ (StmtMeta fs)) = (Map.union (fmap locVal fs) m, xs)
              splitMeta (m, xs) x                         = (m, x : xs)
              nonMeta = reverse revNonMeta
              baseEnv = currentCheckEnv st
              envWithMeta = baseEnv { ceMeta = Map.union fileMeta (ceMeta baseEnv) }
          case checkOpenSeq envWithMeta nonMeta of
            Left d -> do
              TIO.hPutStrLn stderr (formatDiag d)
              pure (ReplContinue (setLastRc 100 st))
            Right (opens, env') -> do
              let fr = ScopeFrame nm opens (ceSec env') env' []
              TIO.putStrLn ("pushed scope '" <> nm <> "' (" <> T.pack (show (length opens)) <> " op(s))")
              pure (ReplContinue st
                { rsScopes       = fr : rsScopes st
                , rsNextScopeNum = rsNextScopeNum st + 1
                })

handleScopeFromEntry :: ReplState -> Text -> IO ReplStepResult
handleScopeFromEntry st arg = do
  let rawWs = splitReplArgs arg
      (keepFull, ws) = case rawWs of
        ("--full" : rest) -> (True, rest)
        _                 -> (False, rawWs)
  case ws of
    [] -> do
      TIO.hPutStrLn stderr "kline: usage: scope from-entry [--full] <file.kl> [entry]  (or <entry> after :load)"
      pure (ReplContinue (setLastRc 2 st))
    [one] -> do
      exists <- doesFileExist (T.unpack one)
      if exists
        then loadAndPushFromFile keepFull (T.unpack one) Nothing
        else case rsLoadedModule st of
          Just (_, cm) -> pushFromModule keepFull cm (Just one)
          Nothing -> do
            TIO.hPutStrLn stderr ("kline: file not found and no module loaded: " <> one)
            pure (ReplContinue (setLastRc 1 st))
    (fileTxt : entryTxt : _) ->
      loadAndPushFromFile keepFull (T.unpack fileTxt) (Just entryTxt)
  where
    loadAndPushFromFile keepFull fp mEntry = do
      eMod <- loadModuleFile fp
      case eMod of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cm -> pushFromModule keepFull cm mEntry

    pushFromModule keepFull cm mEntry =
      case selectEntry mEntry cm of
        Left err -> do
          TIO.hPutStrLn stderr ("kline: " <> err)
          pure (ReplContinue (setLastRc 100 st))
        Right (CheckedClosed ops _) -> do
          let (selectedOps, stripped) = if keepFull then (ops, 0) else extractSetupPrefix ops
              nm = fromMaybe "entry" mEntry
              fr = mkScopeFrameFromOps nm selectedOps (currentCheckEnv st) []
          when (stripped > 0) $
            TIO.putStrLn ("note: extracted " <> T.pack (show (length selectedOps))
              <> " setup op(s), omitted " <> T.pack (show stripped)
              <> " imperative step(s) (pass --full to keep all)")
          TIO.putStrLn ("pushed scope '" <> nm <> "' from entry (" <> T.pack (show (length selectedOps)) <> " op(s))")
          pure (ReplContinue st
            { rsScopes       = fr : rsScopes st
            , rsNextScopeNum = rsNextScopeNum st + 1
            })

handleScopeScratch :: ReplState -> Text -> IO ReplStepResult
handleScopeScratch st arg =
  case splitReplArgs arg of
    [] -> do
      TIO.hPutStrLn stderr "kline: usage: scope scratch <mountpoint> [name]"
      pure (ReplContinue (setLastRc 2 st))
    (mp : rest) -> do
      let sec = currentSecState st
      if secMountBlocked sec || secCapsDropped sec || secLandlocked sec
        then do
          TIO.hPutStrLn stderr
            "kline: cannot push 'scope scratch' after lockdown (cap_drop/landlock/seccomp); push 'scope scratch' before locking down"
          pure (ReplContinue (setLastRc 100 st))
        else do
          eDir <- try @IOException allocateScratchDir
          case eDir of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: failed allocating scratch dir: " <> T.pack (show err))
              pure (ReplContinue (setLastRc 1 st))
            Right hostDir -> do
              let nm = case rest of
                         (n : _) -> n
                         []      -> "scratch"
                  unshareOp = [OUnshare [NsUser, NsMount] False | not (secHasMountNs sec)]
                  ops = unshareOp ++ [OMountBind (CValLit (T.pack hostDir)) (CValLit mp) False]
                  fr = mkScopeFrameFromOps nm ops (currentCheckEnv st) [hostDir]
              TIO.putStrLn ("pushed scratch scope '" <> nm <> "': " <> T.pack hostDir <> " -> " <> mp)
              pure (ReplContinue st
                { rsScopes       = fr : rsScopes st
                , rsNextScopeNum = rsNextScopeNum st + 1
                })

allocateScratchDir :: IO FilePath
allocateScratchDir = do
  tmpBase <- getTemporaryDirectory
  pid <- getProcessID
  go tmpBase pid (0 :: Int)
  where
    go tmpBase pid n
      | n > 1024 = ioError (userError "failed to allocate scratch directory")
      | otherwise = do
          let dir = tmpBase </> ("kline-scratch-" <> show pid <> "-" <> show n)
          eOk <- try @IOException (PosixDir.createDirectory dir 0o700)
          case eOk of
            Right () -> pure dir
            Left err | isAlreadyExistsError err -> go tmpBase pid (n + 1)
                     | otherwise                -> ioError err

-- ---------------------------------------------------------------------------
-- Module inspection, :plan, :audit, :export

handleLoad :: ReplState -> Text -> IO ReplStepResult
handleLoad st arg =
  case splitReplArgs arg of
    [] -> do
      TIO.hPutStrLn stderr "kline: usage: :load <file.kl>"
      pure (ReplContinue (setLastRc 2 st))
    (fpTxt : _) -> do
      let fp = T.unpack fpTxt
      eMod <- loadModuleFile fp
      case eMod of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cm -> do
          let entryNames = if null (cmEntryOrder cm) then Map.keys (cmEntries cm) else cmEntryOrder cm
              summary = if null entryNames
                then "default script"
                else "entries: " <> T.intercalate ", " entryNames
          TIO.putStrLn ("loaded " <> fpTxt <> " (" <> summary <> ")")
          pure (ReplContinue st
            { rsLoadedModule = Just (fp, cm)
            , rsHostMeta     = Map.union (cmMeta cm) (rsHostMeta st)
            })

printEntries :: ReplState -> IO ()
printEntries st = case rsLoadedModule st of
  Nothing -> TIO.putStrLn "(no module loaded; use :load <file.kl>)"
  Just (fp, cm) -> do
    TIO.putStrLn ("module: " <> T.pack fp)
    let entryNames = if null (cmEntryOrder cm) then Map.keys (cmEntries cm) else cmEntryOrder cm
    if null entryNames
      then TIO.putStrLn "  default"
      else forM_ entryNames (\e -> TIO.putStrLn ("  " <> e))

-- ---------------------------------------------------------------------------
-- Job control: trailing &, reaping, jobs / fg / bg, and resumable :audit

-- | Detect and strip a single unquoted trailing @&@ background marker.
stripTrailingBg :: Text -> (Text, Bool)
stripTrailingBg raw =
  let stripped = stripOuterComment (T.stripEnd raw)
  in case T.stripSuffix "&" stripped of
       Just pre | not (T.null (T.strip pre)) && not (T.isSuffixOf "&" pre) ->
         (T.stripEnd pre, True)
       _ -> (raw, False)
  where
    stripOuterComment t = T.stripEnd (T.pack (go False False (T.unpack t)))
    go _ _ [] = []
    go True esc (c : cs)
      | esc       = c : go True False cs
      | c == '\\' = c : go True True cs
      | c == '"'  = c : go False False cs
      | otherwise = c : go True False cs
    go False _ (c : cs) = case c of
      '"'  -> c : go True False cs
      '\'' -> c : takeSingle cs
      '#'  -> []
      _    -> c : go False False cs
    takeSingle [] = []
    takeSingle ('\'' : cs) = '\'' : go False False cs
    takeSingle (c : cs)    = c : takeSingle cs

formatAuditSummary :: Int -> [AuditEvent] -> [Text]
formatAuditSummary rc events =
  if null events
    then ["[audit] exit=" <> T.pack (show rc) <> ", 0 kernel denials captured"]
    else
      ("[audit] exit=" <> T.pack (show rc) <> ", " <> T.pack (show (length events)) <> " kernel denial(s):")
        : map formatOne events
  where
    formatOne (AuditSeccomp sname nr comm) =
      "  seccomp(" <> comm <> "): " <> sname <> " (#" <> T.pack (show nr) <> ")"
    formatOne (AuditNetConnect comm mAddr) = case mAddr of
      Just a | Just rest <- T.stripPrefix "bind:" a ->
        "  net:none(" <> comm <> "): bind " <> rest
      Just a | Just rest <- T.stripPrefix "sendto:" a ->
        "  net:none(" <> comm <> "): sendto " <> rest
      _ ->
        "  net:none(" <> comm <> "): connect " <> fromMaybe "<addr>" mAddr

-- | Reap any background/stopped jobs tracked in 'rsJobs' (never calling
-- @waitpid(-1)@ so unrelated children of an embedder are never stolen).
reapJobs :: ReplState -> IO (ReplState, [Text])
reapJobs st = do
  (revKept, revNotices) <- go (rsJobs st) [] []
  pure (st { rsJobs = reverse revKept }, concat (reverse revNotices))
  where
    go [] kept notices = pure (kept, notices)
    go (j : js) kept notices = do
      mSt <- pollJobPid (jePid j)
      case mSt of
        Nothing -> go js (j : kept) notices
        Just (JobStopped sig) ->
          let j' = j { jeStatus = StatusStopped sig }
              msg = ["[" <> T.pack (show (jeId j)) <> "]+ Stopped (sig " <> T.pack (show sig) <> ")  " <> jeCmdText j]
          in go js (j' : kept) (msg : notices)
        Just (JobExited rc) -> do
          auditLs <- case jeAudit j of
            Nothing -> pure []
            Just aud -> do
              evs <- auditSessionReadEvents aud
              auditSessionClose aud
              pure (formatAuditSummary rc evs)
          maybe (pure ()) termiosFree (jeTermios j)
          let doneLine =
                "[" <> T.pack (show (jeId j)) <> "]+ Done (" <> T.pack (show rc) <> ")  " <> jeCmdText j
          go js kept ((doneLine : auditLs) : notices)

runJob :: ReplState -> Bool -> Bool -> Text -> CheckedClosed -> IO ReplStepResult
runJob st isBg isAudited cmdLabel cmd = do
  let bgAuds = activeAuditSessions st
  (pid, mAud) <- spawnPosixJob (rsIsTty st) (not isBg) isAudited bgAuds [] (composeForRun st cmd)
  if isBg
    then do
      let jid = rsNextJobId st
          job = JobEntry
            { jeId      = jid
            , jePid     = pid
            , jeCmdText = cmdLabel
            , jeStatus  = StatusRunning
            , jeAudit   = mAud
            , jeTermios = Nothing
            }
          audTag = if isAudited then " [audit]" else ""
      TIO.putStrLn ("[" <> T.pack (show jid) <> "] " <> T.pack (show pid) <> audTag)
      pure (ReplContinue (setLastRc 0 st
        { rsJobs      = job : rsJobs st
        , rsNextJobId = jid + 1
        , rsLastCmd   = Just cmd
        }))
    else do
      (waitSt, mTerm) <- waitPosixJob (rsIsTty st) pid mAud bgAuds
      case waitSt of
        JobExited rc -> do
          maybe (pure ()) termiosFree mTerm
          case mAud of
            Nothing -> pure ()
            Just aud -> do
              evs <- auditSessionReadEvents aud
              auditSessionClose aud
              forM_ (formatAuditSummary rc evs) TIO.putStrLn
          pure (ReplContinue (setLastRc rc st { rsLastCmd = Just cmd }))
        JobStopped sig -> do
          let jid = rsNextJobId st
              job = JobEntry
                { jeId      = jid
                , jePid     = pid
                , jeCmdText = cmdLabel
                , jeStatus  = StatusStopped sig
                , jeAudit   = mAud
                , jeTermios = mTerm
                }
              audTag = if isAudited then " [audit]" else ""
          TIO.putStrLn ("\n[" <> T.pack (show jid) <> "]+ Stopped  " <> cmdLabel <> audTag)
          pure (ReplContinue (setLastRc (128 + sig) st
            { rsJobs      = job : rsJobs st
            , rsNextJobId = jid + 1
            , rsLastCmd   = Just cmd
            }))

parseJobSpec :: Text -> Either Text (Maybe Int)
parseJobSpec raw
  | T.null (T.strip raw) = Right Nothing
  | otherwise =
      let s = fromMaybe (T.strip raw) (T.stripPrefix "%" (T.strip raw))
      in case reads (T.unpack s) of
           [(n, "")] | n >= 1 -> Right (Just n)
           _ -> Left ("invalid job spec: '" <> raw <> "' (expected %<id>)")

pickJob :: Maybe Int -> Bool -> [JobEntry] -> Maybe (JobEntry, [JobEntry])
pickJob (Just jid) _ js = extract (\j -> jeId j == jid) js
pickJob Nothing preferStopped js =
  if preferStopped
    then case extract isStopped js of
           Just hit -> Just hit
           Nothing  -> extract (const True) js
    else extract (const True) js
  where
    isStopped j = case jeStatus j of StatusStopped _ -> True; StatusRunning -> False

extract :: (a -> Bool) -> [a] -> Maybe (a, [a])
extract _ [] = Nothing
extract p (x : xs)
  | p x       = Just (x, xs)
  | otherwise = fmap (\(hit, rest) -> (hit, x : rest)) (extract p xs)

handleJobs :: ReplState -> IO ReplStepResult
handleJobs st0 = do
  (st, notices) <- reapJobs st0
  forM_ notices TIO.putStrLn
  if null (rsJobs st)
    then TIO.putStrLn "(no active jobs)"
    else forM_ (sortOn jeId (rsJobs st)) $ \j -> do
      let stTxt = case jeStatus j of
            StatusRunning     -> "Running"
            StatusStopped sig -> "Stopped (sig " <> T.pack (show sig) <> ")"
          audTxt = case jeAudit j of Just _ -> " [audit]"; Nothing -> ""
      TIO.putStrLn $
        "[" <> T.pack (show (jeId j)) <> "] " <> stTxt
          <> "  " <> jeCmdText j
          <> " (pid " <> T.pack (show (jePid j)) <> ")" <> audTxt
  pure (ReplContinue (setLastRc 0 st))

handleFg :: ReplState -> Text -> IO ReplStepResult
handleFg st0 arg = do
  (st, notices) <- reapJobs st0
  forM_ notices TIO.putStrLn
  case parseJobSpec arg of
    Left err -> do
      TIO.hPutStrLn stderr ("kline: fg: " <> err)
      pure (ReplContinue (setLastRc 2 st))
    Right mId ->
      case pickJob mId True (rsJobs st) of
        Nothing -> do
          TIO.hPutStrLn stderr "kline: fg: no matching job"
          pure (ReplContinue (setLastRc 1 st))
        Just (j, restJobs) -> do
          let bgAuds = [a | r <- restJobs, Just a <- [jeAudit r]]
          TIO.putStrLn (jeCmdText j)
          (waitSt, mNewTerm) <- resumePosixJobFg (rsIsTty st) (jePid j) (jeTermios j) (jeAudit j) bgAuds
          maybe (pure ()) termiosFree (jeTermios j)
          case waitSt of
            JobExited rc -> do
              maybe (pure ()) termiosFree mNewTerm
              case jeAudit j of
                Nothing -> pure ()
                Just aud -> do
                  evs <- auditSessionReadEvents aud
                  auditSessionClose aud
                  forM_ (formatAuditSummary rc evs) TIO.putStrLn
              pure (ReplContinue (setLastRc rc st { rsJobs = restJobs }))
            JobStopped sig -> do
              let j' = j { jeStatus = StatusStopped sig, jeTermios = mNewTerm }
              TIO.putStrLn ("\n[" <> T.pack (show (jeId j)) <> "]+ Stopped  " <> jeCmdText j)
              pure (ReplContinue (setLastRc (128 + sig) st { rsJobs = j' : restJobs }))

handleBg :: ReplState -> Text -> IO ReplStepResult
handleBg st0 arg = do
  (st, notices) <- reapJobs st0
  forM_ notices TIO.putStrLn
  case parseJobSpec arg of
    Left err -> do
      TIO.hPutStrLn stderr ("kline: bg: " <> err)
      pure (ReplContinue (setLastRc 2 st))
    Right mId ->
      case pickJob mId True (rsJobs st) of
        Nothing -> do
          TIO.hPutStrLn stderr "kline: bg: no matching job"
          pure (ReplContinue (setLastRc 1 st))
        Just (j, restJobs) -> do
          maybe (pure ()) termiosFree (jeTermios j)
          resumePosixJobBg (jePid j)
          let j' = j { jeStatus = StatusRunning, jeTermios = Nothing }
          TIO.putStrLn ("[" <> T.pack (show (jeId j)) <> "]+ " <> jeCmdText j <> " &")
          pure (ReplContinue (setLastRc 0 st { rsJobs = j' : restJobs }))

handleRunEntry :: ReplState -> Text -> IO ReplStepResult
handleRunEntry st arg = case rsLoadedModule st of
  Nothing -> do
    TIO.hPutStrLn stderr "kline: no module loaded (use :load <file.kl>)"
    pure (ReplContinue (setLastRc 1 st))
  Just (_, cm) -> do
    let (cleanArg, isBg) = stripTrailingBg arg
        mEntry = if T.null cleanArg then Nothing else Just cleanArg
    case selectEntry mEntry cm of
      Left err -> do
        TIO.hPutStrLn stderr ("kline: " <> err)
        pure (ReplContinue (setLastRc 100 st))
      Right cmd ->
        runJob st isBg False (":run " <> fromMaybe "default" mEntry) cmd

-- ---------------------------------------------------------------------------
-- Interactive audited entry & op-level continuation stepper (:step / kline step)

-- | Resolve the ordered list of @(entryName, body)@ steps for a 'CheckedModule':
--
-- 1. If explicit entry names are requested, validate each via 'selectEntry'.
-- 2. Else if @meta.steps@ is a non-empty list of strings matching at least one
--    named entry, run matching entries in that workflow order.
-- 3. Else if named @entry@ blocks exist, run them in source declaration order
--    ('cmEntryOrder').
-- 4. Else step the single top-level continuation as @default@.
resolveModuleSteps :: CheckedModule -> [Text] -> Either Text [(Text, CheckedClosed)]
resolveModuleSteps cm requested
  | not (null requested) =
      mapM (\nm -> (nm,) <$> selectEntry (Just nm) cm) requested
  | Just metaSteps <- metaTextList "steps" (cmMeta cm)
  , not (null metaSteps)
  , let matched = [(nm, c) | nm <- metaSteps, Just c <- [Map.lookup nm (cmEntries cm)]]
  , not (null matched) =
      Right matched
  | not (null (cmEntryOrder cm)) =
      Right [(nm, c) | nm <- cmEntryOrder cm, Just c <- [Map.lookup nm (cmEntries cm)]]
  | not (Map.null (cmEntries cm)) =
      Right (Map.toAscList (cmEntries cm))
  | otherwise =
      Right [("default", fromMaybe (CheckedClosed [] (TExit 0)) (cmDefault cm))]

-- | Standalone entrypoint for @kline step [--ops] <file.kl> [entries...]@.
-- Initializes TTY ownership and @signalfd(SIGCHLD)@ once for the entire
-- stepping session (including any nested @[d]ebug@ sub-shells).
runStep :: StepConfig -> IO Int
runStep cfg =
  bracket ttyInitShell (\_ -> ttyRestoreShell) $ \isTty -> do
    let st0 = initReplState isTty defaultReplConfig { rcInitialModule = Just (scModule cfg) }
    stRef <- newIORef st0
    bracket (pure stRef) (\r -> readIORef r >>= cleanupReplState) $ \_ -> do
      let (_, cm) = scModule cfg
      if scOpMode cfg
        then do
          let mEnt = case scEntries cfg of
                []      -> Nothing
                (e : _) -> Just e
          case selectEntry mEnt cm of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: " <> err)
              pure 100
            Right cmd -> do
              let defLabel = case cmEntryOrder cm of
                    (firstE : _) -> firstE
                    []           -> "script"
                  label = fromMaybe defLabel mEnt
              (rc, _) <- stepClosedOps st0 [] label cmd
              pure rc
        else
          case resolveModuleSteps cm (scEntries cfg) of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: " <> err)
              pure 100
            Right steps ->
              stepModuleEntries st0 [] steps

handleStep :: ReplState -> Text -> IO ReplStepResult
handleStep st0 rawArg = do
  (st, notices) <- reapJobs st0
  forM_ notices TIO.putStrLn
  let trimmed = T.strip rawArg
      (isOps, restRaw) = case T.stripPrefix "--ops" trimmed of
        Just r | T.null r || isSpace (T.head r) -> (True, T.strip r)
        _                                       -> (False, trimmed)
  if isOps
    then handleStepOps st restRaw
    else handleStepEntries st (splitReplArgs restRaw)

handleStepEntries :: ReplState -> [Text] -> IO ReplStepResult
handleStepEntries st ws = case ws of
  [] -> case rsLoadedModule st of
    Nothing -> do
      TIO.hPutStrLn stderr "kline: no module loaded (use :load <file.kl> or :step <file.kl>)"
      pure (ReplContinue (setLastRc 1 st))
    Just (_, cm) -> runStepsFor st cm []
  (firstArg : restArgs) ->
    case rsLoadedModule st of
      Just (_, cm) | Map.member firstArg (cmEntries cm) ->
        runStepsFor st cm ws
      _ -> do
        exists <- doesFileExist (T.unpack firstArg)
        if exists
          then do
            let fp = T.unpack firstArg
            eMod <- loadModuleFile fp
            case eMod of
              Left d -> do
                TIO.hPutStrLn stderr (formatDiag d)
                pure (ReplContinue (setLastRc 100 st))
              Right cm ->
                let stWithMod = st
                      { rsLoadedModule = Just (fp, cm)
                      , rsHostMeta     = Map.union (cmMeta cm) (rsHostMeta st)
                      }
                in runStepsFor stWithMod cm restArgs
          else case rsLoadedModule st of
            Just (_, cm) -> runStepsFor st cm ws
            Nothing -> do
              TIO.hPutStrLn stderr ("kline: no module loaded and file not found: " <> firstArg)
              pure (ReplContinue (setLastRc 1 st))
  where
    runStepsFor stepSt cm reqs =
      case resolveModuleSteps cm reqs of
        Left err -> do
          TIO.hPutStrLn stderr ("kline: " <> err)
          pure (ReplContinue (setLastRc 100 st))
        Right steps -> do
          rc <- stepModuleEntries stepSt (activeAuditSessions st) steps
          pure (ReplContinue (setLastRc rc st))

handleStepOps :: ReplState -> Text -> IO ReplStepResult
handleStepOps st restRaw
  | T.null restRaw = case rsLoadedModule st of
      Nothing -> do
        TIO.hPutStrLn stderr "kline: usage: :step --ops [entry | file.kl [entry] | <cmd>]"
        pure (ReplContinue (setLastRc 2 st))
      Just (_, cm) ->
        case selectEntry Nothing cm of
          Left err -> do
            TIO.hPutStrLn stderr ("kline: " <> err)
            pure (ReplContinue (setLastRc 100 st))
          Right cmd -> do
            let label = case cmEntryOrder cm of (e : _) -> e; [] -> "script"
            (rc, _) <- stepClosedOps st (activeAuditSessions st) label cmd
            pure (ReplContinue (setLastRc rc st))
  | otherwise = case splitReplArgs restRaw of
      [one] -> case rsLoadedModule st of
        Just (_, cm) | Map.member one (cmEntries cm) ->
          case selectEntry (Just one) cm of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: " <> err)
              pure (ReplContinue (setLastRc 100 st))
            Right cmd -> do
              (rc, _) <- stepClosedOps st (activeAuditSessions st) one cmd
              pure (ReplContinue (setLastRc rc st))
        _ -> do
          exists <- doesFileExist (T.unpack one)
          if exists
            then stepFileEntryOp (T.unpack one) Nothing
            else stepInlineOrModuleErr one
      [fpTxt, entTxt] -> do
        exists <- doesFileExist (T.unpack fpTxt)
        if exists
          then stepFileEntryOp (T.unpack fpTxt) (Just entTxt)
          else stepInlineOnly
      _ -> stepInlineOnly
  where
    stepFileEntryOp fp mEnt = do
      eMod <- loadModuleFile fp
      case eMod of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cm ->
          case selectEntry mEnt cm of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: " <> err)
              pure (ReplContinue (setLastRc 100 st))
            Right cmd -> do
              let defLabel = case cmEntryOrder cm of (e : _) -> e; [] -> "script"
                  label = fromMaybe defLabel mEnt
                  stWithMod = st
                    { rsLoadedModule = Just (fp, cm)
                    , rsHostMeta     = Map.union (cmMeta cm) (rsHostMeta st)
                    }
              (rc, _) <- stepClosedOps stWithMod (activeAuditSessions st) label cmd
              pure (ReplContinue (setLastRc rc st))

    stepInlineOrModuleErr one =
      case compileReplCmd st restRaw of
        Right cmd -> do
          (rc, _) <- stepClosedOps st (activeAuditSessions st) "inline" cmd
          pure (ReplContinue (setLastRc rc st))
        Left d -> case rsLoadedModule st of
          Just (_, cm) -> case selectEntry (Just one) cm of
            Left err -> do
              TIO.hPutStrLn stderr ("kline: " <> err)
              pure (ReplContinue (setLastRc 100 st))
            Right _ -> do
              TIO.hPutStrLn stderr (formatDiag d)
              pure (ReplContinue (setLastRc 100 st))
          Nothing -> do
            TIO.hPutStrLn stderr (formatDiag d)
            pure (ReplContinue (setLastRc 100 st))

    stepInlineOnly =
      case compileReplCmd st restRaw of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cmd -> do
          (rc, _) <- stepClosedOps st (activeAuditSessions st) "inline" cmd
          pure (ReplContinue (setLastRc rc st))

readStepChoice :: Bool -> IO [AuditSession] -> IO [Text] -> Text -> IO (Maybe Text)
readStepChoice isTty getBgAuds onSigChld promptTxt
  | isTty = do
      let hooks = LineEditHooks
            { lehComplete = \_ cur -> pure (CompletionResult cur [] False)
            , lehHint = \_ -> HintNone
            , lehGetAuditSessions = getBgAuds
            , lehOnSigChld = onSigChld
            }
      outcome <- readLineRaw hooks emptyHistory promptTxt
      case outcome of
        LineEOF       -> pure Nothing
        LineCancelled -> pure (Just "q")
        LineEntered t -> pure (Just (T.toLower (T.strip t)))
  | otherwise = do
      TIO.putStr promptTxt
      hFlush stdout
      eof <- hIsEOF stdin
      if eof
        then TIO.putStrLn "" >> pure Nothing
        else Just . T.toLower . T.strip <$> TIO.getLine

runStepJobAudited
  :: ReplState
  -> [AuditSession]
  -> Text
  -> CheckedClosed
  -> IO (Int, [AuditEvent])
runStepJobAudited st extraBgAuds label cmd = do
  let bgAuds = activeAuditSessions st ++ extraBgAuds
  (jobPid, mAud) <- spawnPosixJob (rsIsTty st) True True bgAuds [] (composeForRun st cmd)
  let finish aud mTerm rc = do
        maybe (pure ()) termiosFree mTerm
        evs <- case aud of
          Nothing -> pure []
          Just a -> do
            es <- auditSessionReadEvents a
            auditSessionClose a
            pure es
        pure (rc, evs)
      waitLoop curWait curTerm = case curWait of
        JobExited rc -> finish mAud curTerm rc
        JobStopped sig -> do
          TIO.putStrLn ("\n[step] '" <> label <> "' stopped (sig " <> T.pack (show sig) <> ")")
          mAns <- readStepChoice (rsIsTty st) (pure bgAuds) (pure [])
            "Stopped: [R]esume / [k]ill? "
          case mAns of
            Just "k" -> do
              maybe (pure ()) termiosFree curTerm
              void (try @IOException (signalProcessGroup sigTERM jobPid))
              resumePosixJobBg jobPid
              (w2, mT2) <- waitPosixJob (rsIsTty st) jobPid mAud bgAuds
              let rc = case w2 of JobExited c -> c; JobStopped s -> 128 + s
              finish mAud mT2 rc
            _ -> do
              (w2, mT2) <- resumePosixJobFg (rsIsTty st) jobPid curTerm mAud bgAuds
              maybe (pure ()) termiosFree curTerm
              waitLoop w2 mT2
  (w0, mT0) <- waitPosixJob (rsIsTty st) jobPid mAud bgAuds
  waitLoop w0 mT0

launchNestedDebug
  :: ReplState
  -> [AuditSession]
  -> Set FilePath
  -> Text
  -> IO ()
launchNestedDebug debugSt extraBgAuds protectedScratch bannerTxt =
  void (runReplFromState debugSt { rsJobs = [] } extraBgAuds protectedScratch (Just bannerTxt) False)

stepModuleEntries
  :: ReplState
  -> [AuditSession]
  -> [(Text, CheckedClosed)]
  -> IO Int
stepModuleEntries st extraBgAuds steps =
  go (zip [1 :: Int ..] steps)
  where
    total = length steps
    bgAuds = activeAuditSessions st ++ extraBgAuds
    protectedScratch = allScratchDirs st

    go [] = pure 0
    go ((idx, (entryName, cmd@(CheckedClosed ops _))) : rest) = do
      let effectiveOps = allScopeOps st ++ ops
          secAfter = secStateAfterOpens (currentSecState st) ops
          tags = summarizeOpsTags secAfter effectiveOps (not (Set.null protectedScratch))
          tagBadge = if null tags then "" else "  [" <> T.intercalate "+" tags <> "]"
          hdr = "==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] "
                  <> entryName <> tagBadge
                  <> " (" <> T.pack (show (length ops)) <> " op(s))"
      TIO.putStrLn hdr
      promptStep idx entryName cmd ops rest

    promptStep idx entryName cmd ops rest = do
      mAns <- readStepChoice (rsIsTty st) (pure bgAuds) (pure [])
        ("Step [" <> entryName <> "]: [R]un / [v]iew / [d]ebug / [o]ps / [s]kip / [q]uit? ")
      case mAns of
        Nothing -> pure 0
        Just a
          | a == "" || a == "r" || a == "run" ->
              execEntry idx entryName cmd ops rest
          | a == "v" || a == "view" -> do
              TIO.putStr (renderPlan (composeForRun st cmd))
              promptStep idx entryName cmd ops rest
          | a == "d" || a == "debug" -> do
              launchEntryDebug entryName ops
              promptStep idx entryName cmd ops rest
          | a == "o" || a == "ops" -> do
              (rc, completed) <- stepClosedOps st extraBgAuds entryName cmd
              if completed && rc == 0
                then do
                  TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": ok (exit 0, via op-stepper)")
                  go rest
                else promptStep idx entryName cmd ops rest
          | a == "s" || a == "skip" -> do
              TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": skipped")
              go rest
          | a == "q" || a == "quit" ->
              pure 0
          | otherwise -> do
              TIO.putStrLn "Choose: [R]un, [v]iew, [d]ebug, [o]ps, [s]kip, or [q]uit"
              promptStep idx entryName cmd ops rest

    execEntry idx entryName cmd ops rest = do
      (rc, evs) <- runStepJobAudited st extraBgAuds entryName cmd
      if rc == 0
        then do
          unless (null evs) $ forM_ (formatAuditSummary 0 evs) TIO.putStrLn
          TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": ok (exit 0)")
          go rest
        else do
          TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": FAILED (exit " <> T.pack (show rc) <> ")")
          forM_ (formatAuditSummary rc evs) TIO.putStrLn
          failLoop idx entryName cmd ops rest rc

    failLoop idx entryName cmd ops rest failRc = do
      mAns <- readStepChoice (rsIsTty st) (pure bgAuds) (pure [])
        ("Failed [" <> entryName <> "] (exit " <> T.pack (show failRc) <> "): [r]etry / [d]ebug / [o]ps / [v]iew / [s]kip / [q]uit? ")
      case mAns of
        Nothing -> pure failRc
        Just a
          | a == "r" || a == "retry" ->
              execEntry idx entryName cmd ops rest
          | a == "d" || a == "debug" -> do
              launchEntryDebug entryName ops
              failLoop idx entryName cmd ops rest failRc
          | a == "o" || a == "ops" -> do
              (rc, completed) <- stepClosedOps st extraBgAuds entryName cmd
              if completed && rc == 0
                then do
                  TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": ok (exit 0, via op-stepper)")
                  go rest
                else failLoop idx entryName cmd ops rest failRc
          | a == "v" || a == "view" -> do
              TIO.putStr (renderPlan (composeForRun st cmd))
              failLoop idx entryName cmd ops rest failRc
          | a == "s" || a == "skip" -> do
              TIO.putStrLn ("==> [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> entryName <> ": skipped")
              go rest
          | a == "q" || a == "quit" ->
              pure failRc
          | otherwise -> do
              TIO.putStrLn "Choose: [r]etry, [d]ebug, [o]ps, [v]iew, [s]kip, or [q]uit"
              failLoop idx entryName cmd ops rest failRc

    launchEntryDebug entryName ops = do
      let (setupOps, stripped) = extractSetupPrefix ops
          debugSt = if null setupOps
            then st
            else
              let fr = mkScopeFrameFromOps entryName setupOps (currentCheckEnv st) []
              in st { rsScopes = fr : rsScopes st, rsNextScopeNum = rsNextScopeNum st + 1 }
      when (stripped > 0) $
        TIO.putStrLn ("note: extracted " <> T.pack (show (length setupOps))
          <> " setup op(s); use [o]ps to step through imperative ops one-by-one")
      launchNestedDebug debugSt bgAuds protectedScratch
        ("kline debug shell [entry: " <> entryName <> "] (:quit or Ctrl-D to return to stepper)")

-- | Op-level continuation debugger: walks a 'CheckedClosed' one 'CheckedOpen'
-- at a time, advancing the live stepping 'ScopeFrame' & 'SecState', freezing
-- host-level @let@ bindings, deferring @defer@ cleanups in LIFO order until
-- exit, and supporting @[d]ebug@ / @[c]ontinue@ at any continuation boundary.
stepClosedOps
  :: ReplState
  -> [AuditSession]
  -> Text
  -> CheckedClosed
  -> IO (Int, Bool)
stepClosedOps st0 extraBgAuds label (CheckedClosed opens0 term0) = do
  pendingDefersRef <- newIORef ([] :: [(ReplState, CheckedClosed)])
  let total = length opens0 + 1
      bgAuds = activeAuditSessions st0 ++ extraBgAuds
      protectedScratch = allScratchDirs st0
      initSt = st0 { rsJobs = [] }

      runPendingDefers = do
        defers <- readIORef pendingDefersRef
        forM_ defers $ \(snapSt, cleanup) -> do
          TIO.putStrLn "[step] running deferred cleanup..."
          (rc, evs) <- runStepJobAudited snapSt bgAuds "defer" cleanup
          when (rc /= 0 || not (null evs)) $
            forM_ (formatAuditSummary rc evs) TIO.putStrLn

      secBadge curSt =
        let tags = summarizeScopeTags (rsScopes curSt)
        in if null tags then "" else "  [" <> T.intercalate "+" tags <> "]"

      appendStepOp hasOwn curSt op
        | hasOwn, (top : below) <- rsScopes curSt =
            let env' = envAfterOpens (sfCheckEnv top) [op]
                top' = top
                  { sfOps      = sfOps top ++ [op]
                  , sfSecAfter = ceSec env'
                  , sfCheckEnv = env'
                  }
            in (True, curSt { rsScopes = top' : below })
        | otherwise =
            let fr = mkScopeFrameFromOps ("step:" <> label) [op] (currentCheckEnv curSt) []
            in (True, curSt { rsScopes = fr : rsScopes curSt, rsNextScopeNum = rsNextScopeNum curSt + 1 })

      bindStepFrozenScalar hasOwn curSt name val
        | null (rsScopes curSt) =
            (hasOwn, bindHostVar name (ReplScalar (CRhsVal (CValLit val)) val) curSt)
        | otherwise =
            appendStepOp hasOwn curSt (OLetScalar name (CRhsVal (CValLit val)))

      bindStepFrozenList hasOwn curSt name vals
        | null (rsScopes curSt) =
            (hasOwn, bindHostVar name (ReplList (CRhsList (CListLit (map CValLit vals))) vals) curSt)
        | otherwise =
            appendStepOp hasOwn curSt (OLetList name (CRhsList (CListLit (map CValLit vals))))

      hasEphemeralTmpfs curSt =
        any (\case OMountTmpfs _ _ -> True; _ -> False) (allScopeOps curSt)

      warnTmpfsIfNeeded curSt =
        when (hasEphemeralTmpfs curSt) $
          TIO.putStrLn "note: ns.tmpfs mounts are fresh per stepped child; use [c]ontinue to run remaining ops in one process"

      runRemainder curSt remOpens = do
        (rc, evs) <- runStepJobAudited curSt bgAuds label (CheckedClosed remOpens term0)
        if rc == 0
          then do
            unless (null evs) $ forM_ (formatAuditSummary 0 evs) TIO.putStrLn
            TIO.putStrLn ("  -> completed (exit 0)")
            pure (0, True)
          else do
            TIO.putStrLn ("  -> FAILED (exit " <> T.pack (show rc) <> ")")
            forM_ (formatAuditSummary rc evs) TIO.putStrLn
            remFailLoop curSt remOpens rc

      remFailLoop curSt remOpens failRc = do
        mAns <- readStepChoice (rsIsTty curSt) (pure bgAuds) (pure [])
          ("Failed (exit " <> T.pack (show failRc) <> "): [r]etry / [d]ebug / [v]iew / [q]uit? ")
        case mAns of
          Nothing -> pure (failRc, False)
          Just a
            | a == "r" || a == "retry" -> runRemainder curSt remOpens
            | a == "d" || a == "debug" -> do
                launchNestedDebug curSt bgAuds protectedScratch
                  ("kline debug shell [step:" <> label <> "] (:quit or Ctrl-D to return to op-stepper)")
                remFailLoop curSt remOpens failRc
            | a == "v" || a == "view" -> do
                TIO.putStr (renderPlan (composeForRun curSt (CheckedClosed remOpens term0)))
                remFailLoop curSt remOpens failRc
            | a == "q" || a == "quit" -> pure (failRc, False)
            | otherwise -> do
                TIO.putStrLn "Choose: [r]etry, [d]ebug, [v]iew, or [q]uit"
                remFailLoop curSt remOpens failRc

      goOps :: Int -> Bool -> ReplState -> [CheckedOpen] -> IO (Int, Bool)
      goOps idx _hasOwn curSt [] = goTerm idx curSt
      goOps idx hasOwn curSt (op : rest) = do
        let preview = renderStepOp curSt op
        TIO.putStrLn ("[" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> preview <> secBadge curSt)
        promptOp idx hasOwn curSt op rest

      promptOp idx hasOwn curSt op rest = do
        mAns <- readStepChoice (rsIsTty curSt) (pure bgAuds) (pure [])
          ("Op [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "]: [S]tep / [c]ontinue / [d]ebug / [v]iew / [k]ip / [q]uit? ")
        case mAns of
          Nothing -> pure (0, False)
          Just a
            | a == "" || a == "s" || a == "step" || a == "r" || a == "run" ->
                execOneOp idx hasOwn curSt op rest
            | a == "c" || a == "continue" ->
                runRemainder curSt (op : rest)
            | a == "d" || a == "debug" -> do
                launchNestedDebug curSt bgAuds protectedScratch
                  ("kline debug shell [step:" <> label <> " before op " <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] (:quit or Ctrl-D to return)")
                promptOp idx hasOwn curSt op rest
            | a == "v" || a == "view" -> do
                TIO.putStr (renderPlan (composeForRun curSt (CheckedClosed (op : rest) term0)))
                promptOp idx hasOwn curSt op rest
            | a == "k" || a == "kip" || a == "skip" -> do
                case op of
                  ONoNewPrivs ->
                    TIO.putStrLn "note: skipping 'sec.no_new_privs' may cause downstream landlock/seccomp ops to fail"
                  OUnshare _ _ ->
                    TIO.putStrLn "note: skipping 'ns.unshare' may cause downstream mount/pivot_root ops to fail"
                  _ -> pure ()
                TIO.putStrLn ("  -> skipped op " <> T.pack (show idx))
                goOps (idx + 1) hasOwn curSt rest
            | a == "q" || a == "quit" ->
                pure (0, False)
            | otherwise -> do
                TIO.putStrLn "Choose: [S]tep, [c]ontinue, [d]ebug, [v]iew, [k]ip, or [q]uit"
                promptOp idx hasOwn curSt op rest

      opFailLoop idx hasOwn curSt op rest failRc = do
        mAns <- readStepChoice (rsIsTty curSt) (pure bgAuds) (pure [])
          ("Op [" <> T.pack (show idx) <> "] failed (exit " <> T.pack (show failRc) <> "): [r]etry / [d]ebug / [k]ip / [q]uit? ")
        case mAns of
          Nothing -> pure (failRc, False)
          Just a
            | a == "r" || a == "retry" ->
                execOneOp idx hasOwn curSt op rest
            | a == "d" || a == "debug" -> do
                launchNestedDebug curSt bgAuds protectedScratch
                  ("kline debug shell [step:" <> label <> " at op " <> T.pack (show idx) <> "] (:quit or Ctrl-D to return)")
                opFailLoop idx hasOwn curSt op rest failRc
            | a == "k" || a == "kip" || a == "skip" ->
                goOps (idx + 1) hasOwn curSt rest
            | a == "q" || a == "quit" ->
                pure (failRc, False)
            | otherwise -> do
                TIO.putStrLn "Choose: [r]etry, [d]ebug, [k]ip, or [q]uit"
                opFailLoop idx hasOwn curSt op rest failRc

      execOneOp idx hasOwn curSt op rest = case op of
        ODefer cleanup -> do
          modifyIORef' pendingDefersRef ((curSt, cleanup) :)
          TIO.putStrLn "  -> registered defer cleanup (will run on op-stepper exit)"
          goOps (idx + 1) hasOwn curSt rest

        OLetScalar name rhs
          | null (allScopeOps curSt) && not (isReadStdinRhs rhs && rsIsTty curSt) -> do
              eVal <- evalPosixVal (lowerScalarRhs (hostLowerEnv curSt) rhs)
              case eVal of
                Right v -> do
                  let (own', st') = bindStepFrozenScalar hasOwn curSt name v
                  TIO.putStrLn ("  -> bound $" <> name <> " = " <> T.pack (show v))
                  goOps (idx + 1) own' st' rest
                Left rc -> do
                  TIO.putStrLn ("  -> binding $" <> name <> " failed (exit " <> T.pack (show rc) <> ")")
                  opFailLoop idx hasOwn curSt op rest rc
          | otherwise -> do
              let (own', st') = appendStepOp hasOwn curSt op
              TIO.putStrLn ("  -> added binding $" <> name <> " to stepping prefix")
              goOps (idx + 1) own' st' rest

        OLetList name rhs
          | null (allScopeOps curSt) -> do
              eVals <- evalPosixList (lowerListRhs (hostLowerEnv curSt) rhs)
              case eVals of
                Right vs -> do
                  let (own', st') = bindStepFrozenList hasOwn curSt name vs
                  TIO.putStrLn ("  -> bound @" <> name <> " = [" <> T.intercalate ", " (map (T.pack . show) vs) <> "]")
                  goOps (idx + 1) own' st' rest
                Left rc -> do
                  TIO.putStrLn ("  -> list binding @" <> name <> " failed (exit " <> T.pack (show rc) <> ")")
                  opFailLoop idx hasOwn curSt op rest rc
          | otherwise -> do
              let (own', st') = appendStepOp hasOwn curSt op
              TIO.putStrLn ("  -> added list binding @" <> name <> " to stepping prefix")
              goOps (idx + 1) own' st' rest

        OGuard neg sub -> do
          warnTmpfsIfNeeded curSt
          (rc, evs) <- runStepJobAudited curSt bgAuds label sub
          let ok = if neg then rc /= 0 else rc == 0
          if ok
            then do
              unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
              TIO.putStrLn ("  -> guard ok (exit " <> T.pack (show rc) <> ")")
              goOps (idx + 1) hasOwn curSt rest
            else do
              TIO.putStrLn ("  -> guard FAILED (exit " <> T.pack (show rc) <> ")")
              forM_ (formatAuditSummary rc evs) TIO.putStrLn
              opFailLoop idx hasOwn curSt op rest (if rc == 0 then 1 else rc)

        OTry mname sub -> do
          warnTmpfsIfNeeded curSt
          (rc, evs) <- runStepJobAudited curSt bgAuds label sub
          unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
          let (own', st') = case mname of
                Nothing -> (hasOwn, curSt)
                Just n  -> bindStepFrozenScalar hasOwn curSt n (T.pack (show rc))
              bNote = maybe "" (\n -> ", bound $" <> n <> "=" <> T.pack (show rc)) mname
          TIO.putStrLn ("  -> try exit=" <> T.pack (show rc) <> bNote)
          goOps (idx + 1) own' st' rest

        OBranch mname cond thn els -> do
          warnTmpfsIfNeeded curSt
          (rc, evs) <- runStepJobAudited curSt bgAuds label (CheckedClosed [] (TBranchTail cond thn els))
          unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
          let (own', st') = case mname of
                Nothing -> (hasOwn, curSt)
                Just n  -> bindStepFrozenScalar hasOwn curSt n (T.pack (show rc))
          TIO.putStrLn ("  -> if exit=" <> T.pack (show rc))
          goOps (idx + 1) own' st' rest

        OMatch mname scrut arms def -> do
          warnTmpfsIfNeeded curSt
          (rc, evs) <- runStepJobAudited curSt bgAuds label (CheckedClosed [] (TMatchTail scrut arms def))
          unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
          let (own', st') = case mname of
                Nothing -> (hasOwn, curSt)
                Just n  -> bindStepFrozenScalar hasOwn curSt n (T.pack (show rc))
          TIO.putStrLn ("  -> match exit=" <> T.pack (show rc))
          goOps (idx + 1) own' st' rest

        OTimeout ms sig sub -> do
          warnTmpfsIfNeeded curSt
          (rc, evs) <- runStepJobAudited curSt bgAuds label (CheckedClosed [] (TTimeout ms sig sub))
          if rc == 0
            then do
              unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
              TIO.putStrLn "  -> timeout block ok (exit 0)"
              goOps (idx + 1) hasOwn curSt rest
            else do
              TIO.putStrLn ("  -> timeout block FAILED (exit " <> T.pack (show rc) <> ")")
              forM_ (formatAuditSummary rc evs) TIO.putStrLn
              opFailLoop idx hasOwn curSt op rest rc

        OTryExec sub -> do
          (rc, evs) <- runStepJobAudited curSt bgAuds label sub
          unless (null evs) $ forM_ (formatAuditSummary rc evs) TIO.putStrLn
          if rc == 0
            then do
              TIO.putStrLn "  -> try_exec succeeded (exit 0)"
              pure (0, True)
            else do
              TIO.putStrLn ("  -> try_exec exited " <> T.pack (show rc) <> ", continuing to fallback")
              goOps (idx + 1) hasOwn curSt rest

        OPipe {} -> attachGraphOp idx hasOwn curSt op rest
        OSpawn {} -> attachGraphOp idx hasOwn curSt op rest
        OWait {} -> attachGraphOp idx hasOwn curSt op rest
        OEach {} -> attachGraphOp idx hasOwn curSt op rest
        OEachLine {} -> attachGraphOp idx hasOwn curSt op rest

        _ -> do
          let oldTags = summarizeScopeTags (rsScopes curSt)
              (own', st') = appendStepOp hasOwn curSt op
              newTags = summarizeScopeTags (rsScopes st')
          when (newTags /= oldTags && not (null newTags)) $
            TIO.putStrLn ("  -> sec: [" <> T.intercalate "+" newTags <> "]")
          goOps (idx + 1) own' st' rest

      attachGraphOp idx hasOwn curSt op rest = do
        let (own', st') = appendStepOp hasOwn curSt op
        TIO.putStrLn "  -> attached to stepping prefix (runs together with remainder on [c]ontinue or terminal)"
        goOps (idx + 1) own' st' rest

      goTerm idx curSt = do
        let preview = renderStepTerm curSt term0
        TIO.putStrLn ("[" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "] " <> preview <> secBadge curSt)
        promptTerm idx curSt

      promptTerm idx curSt = do
        mAns <- readStepChoice (rsIsTty curSt) (pure bgAuds) (pure [])
          ("Term [" <> T.pack (show idx) <> "/" <> T.pack (show total) <> "]: [S]tep / [d]ebug / [v]iew / [k]ip / [q]uit? ")
        case mAns of
          Nothing -> pure (0, False)
          Just a
            | a == "" || a == "s" || a == "step" || a == "r" || a == "run" || a == "c" || a == "continue" ->
                execTerm idx curSt
            | a == "d" || a == "debug" -> do
                launchNestedDebug curSt bgAuds protectedScratch
                  ("kline debug shell [step:" <> label <> " before terminal] (:quit or Ctrl-D to return)")
                promptTerm idx curSt
            | a == "v" || a == "view" -> do
                TIO.putStr (renderPlan (composeForRun curSt (CheckedClosed [] term0)))
                promptTerm idx curSt
            | a == "k" || a == "kip" || a == "skip" -> do
                TIO.putStrLn "  -> skipped terminal action"
                pure (0, True)
            | a == "q" || a == "quit" ->
                pure (0, False)
            | otherwise -> do
                TIO.putStrLn "Choose: [S]tep, [d]ebug, [v]iew, [k]ip, or [q]uit"
                promptTerm idx curSt

      execTerm idx curSt = do
        (rc, evs) <- runStepJobAudited curSt bgAuds label (CheckedClosed [] term0)
        if rc == 0
          then do
            unless (null evs) $ forM_ (formatAuditSummary 0 evs) TIO.putStrLn
            TIO.putStrLn "  -> terminal ok (exit 0)"
            pure (0, True)
          else do
            TIO.putStrLn ("  -> terminal FAILED (exit " <> T.pack (show rc) <> ")")
            forM_ (formatAuditSummary rc evs) TIO.putStrLn
            termFailLoop idx curSt rc

      termFailLoop idx curSt failRc = do
        mAns <- readStepChoice (rsIsTty curSt) (pure bgAuds) (pure [])
          ("Term failed (exit " <> T.pack (show failRc) <> "): [r]etry / [d]ebug / [k]ip / [q]uit? ")
        case mAns of
          Nothing -> pure (failRc, False)
          Just a
            | a == "r" || a == "retry" -> execTerm idx curSt
            | a == "d" || a == "debug" -> do
                launchNestedDebug curSt bgAuds protectedScratch
                  ("kline debug shell [step:" <> label <> " at terminal] (:quit or Ctrl-D to return)")
                termFailLoop idx curSt failRc
            | a == "k" || a == "kip" || a == "skip" -> pure (0, True)
            | a == "q" || a == "quit" -> pure (failRc, False)
            | otherwise -> do
                TIO.putStrLn "Choose: [r]etry, [d]ebug, [k]ip, or [q]uit"
                termFailLoop idx curSt failRc

  goOps 1 False initSt opens0 `finally` runPendingDefers
  where
    isReadStdinRhs (CRhsReadStdin _) = True
    isReadStdinRhs _                 = False

renderStepOp :: ReplState -> CheckedOpen -> Text
renderStepOp st = \case
  OLetScalar name (CRhsVal cv) ->
    "let { " <> name <> " = " <> renderValInState st cv <> " }"
  OLetList name (CRhsList cl) ->
    "let { " <> name <> " = " <> renderListInState st cl <> " }"
  op ->
    let baseLs = dropSentinel (T.lines (renderPlan (composeForRun st (CheckedClosed [] (TExit 0)))))
        fullLs = dropSentinel (T.lines (renderPlan (lowerWithPrefix (hostLowerEnv st) (allScopeOps st ++ [op]) (CheckedClosed [] (TExit 0)))))
        opLs   = drop (length baseLs) fullLs
    in summarizePlanLines opLs

renderStepTerm :: ReplState -> CheckedTerm -> Text
renderStepTerm st term =
  let baseLs = dropSentinel (T.lines (renderPlan (composeForRun st (CheckedClosed [] (TExit 0)))))
      fullLs = T.lines (renderPlan (composeForRun st (CheckedClosed [] term)))
      termLs = drop (length baseLs) fullLs
  in summarizePlanLines termLs

renderValInState :: ReplState -> CheckedVal -> Text
renderValInState st cv =
  let ls = T.lines (renderPlan (composeForRun st (CheckedClosed [] (TExec (CValLit "__v") [CArgVal cv]))))
  in case reverse ls of
       (lastL : _) -> fromMaybe lastL (T.stripPrefix "exec __v " lastL)
       []          -> "\"\""

renderListInState :: ReplState -> CheckedList -> Text
renderListInState st cl =
  let ls = T.lines (renderPlan (composeForRun st (CheckedClosed [] (TExec (CValLit "__l") [CArgSplice cl]))))
  in case reverse ls of
       (lastL : _) -> fromMaybe lastL (T.stripPrefix "exec __l " lastL)
       []          -> "[]"

dropSentinel :: [Text] -> [Text]
dropSentinel ls = case reverse ls of
  ("exit 0" : revInit) -> reverse revInit
  _                    -> ls

summarizePlanLines :: [Text] -> Text
summarizePlanLines []         = "(noop)"
summarizePlanLines [single]   = single
summarizePlanLines (l : rest) = l <> "  (+" <> T.pack (show (length rest)) <> " line(s))"

handlePlan :: ReplState -> Text -> IO ReplStepResult
handlePlan st arg
  | T.null arg = do
      let planTxt = renderPlan (composeForRun st (CheckedClosed [] (TExit 0)))
      TIO.putStr planTxt
      pure (ReplContinue st)
  | "--hash" `isCmdWord` arg = do
      let rest = T.strip (T.drop 6 arg)
      if T.null rest
        then do
          TIO.putStrLn (planSha256 (composeForRun st (CheckedClosed [] (TExit 0))))
          pure (ReplContinue st)
        else case compileReplCmd st rest of
          Left d -> do
            TIO.hPutStrLn stderr (formatDiag d)
            pure (ReplContinue (setLastRc 100 st))
          Right cmd -> do
            TIO.putStrLn (planSha256 (composeForRun st cmd))
            pure (ReplContinue st)
  | "--diff" `isCmdWord` arg =
      case splitReplArgs (T.strip (T.drop 6 arg)) of
        [e1, e2] -> case rsLoadedModule st of
          Nothing -> do
            TIO.hPutStrLn stderr "kline: :plan --diff requires a loaded module (:load <file.kl>)"
            pure (ReplContinue (setLastRc 1 st))
          Just (_, cm) -> case (selectEntry (Just e1) cm, selectEntry (Just e2) cm) of
            (Left err, _) -> TIO.hPutStrLn stderr ("kline: " <> err) >> pure (ReplContinue (setLastRc 100 st))
            (_, Left err) -> TIO.hPutStrLn stderr ("kline: " <> err) >> pure (ReplContinue (setLastRc 100 st))
            (Right c1, Right c2) ->
              case (verifyReport (lowerScript c1), verifyReport (lowerScript c2)) of
                (Left errs, _) -> mapM_ (\e -> TIO.hPutStrLn stderr ("kline: " <> e)) errs >> pure (ReplContinue (setLastRc 100 st))
                (_, Left errs) -> mapM_ (\e -> TIO.hPutStrLn stderr ("kline: " <> e)) errs >> pure (ReplContinue (setLastRc 100 st))
                (Right s1, Right s2) -> do
                  let deltas = diffVerifySummaries s1 s2
                  if null deltas
                    then TIO.putStrLn "no capability changes"
                    else mapM_ (TIO.putStrLn . renderCapDelta) deltas
                  pure (ReplContinue (setLastRc 0 st))
        _ -> do
          TIO.hPutStrLn stderr "kline: usage: :plan --diff <entry1> <entry2>"
          pure (ReplContinue (setLastRc 2 st))
  | otherwise =
      case compileReplCmd st arg of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cmd -> do
          TIO.putStr (renderPlan (composeForRun st cmd))
          pure (ReplContinue st)

handleVerify :: ReplState -> Text -> IO ReplStepResult
handleVerify st arg =
  let eProg =
        if T.null arg
          then Right (composeForRun st (CheckedClosed [] (TExit 0)))
          else composeForRun st <$> compileReplCmd st arg
  in case eProg of
       Left d -> do
         TIO.hPutStrLn stderr (formatDiag d)
         pure (ReplContinue (setLastRc 100 st))
       Right prog -> case verifyReport prog of
         Left errs -> do
           mapM_ (\e -> TIO.hPutStrLn stderr ("kline: verify: " <> e)) errs
           pure (ReplContinue (setLastRc 100 st))
         Right summary -> do
           TIO.putStr (renderVerifySummary summary)
           pure (ReplContinue (setLastRc 0 st))

handleAudit :: ReplState -> Text -> IO ReplStepResult
handleAudit st arg
  | T.null arg = do
      TIO.hPutStrLn stderr "kline: usage: :audit <command> [&]"
      pure (ReplContinue (setLastRc 2 st))
  | otherwise =
      let (cleanCmd, isBg) = stripTrailingBg arg
      in case compileReplCmd st cleanCmd of
           Left d -> do
             TIO.hPutStrLn stderr (formatDiag d)
             pure (ReplContinue (setLastRc 100 st))
           Right cmd ->
             runJob st isBg True (":audit " <> cleanCmd) cmd

handleExport :: ReplState -> Text -> IO ReplStepResult
handleExport st arg =
  let (mode, mPath) = parseExportArgs (splitReplArgs arg)
      scriptTxt = renderExportScript mode st
  in case mPath of
       Nothing -> do
         TIO.putStr scriptTxt
         pure (ReplContinue st)
       Just fp -> do
         eWr <- try @IOException (TIO.writeFile fp scriptTxt)
         case eWr of
           Left err -> do
             TIO.hPutStrLn stderr ("kline: export failed: " <> T.pack (show err))
             pure (ReplContinue (setLastRc 1 st))
           Right () -> do
             TIO.putStrLn ("exported to " <> T.pack fp)
             pure (ReplContinue st)
  where
    parseExportArgs [] = (ExportSnapshot, Nothing)
    parseExportArgs ("--snapshot" : rest) = let (_, p) = parseExportArgs rest in (ExportSnapshot, p)
    parseExportArgs ("--replay" : rest)   = let (_, p) = parseExportArgs rest in (ExportReplay, p)
    parseExportArgs (p : _)               = (ExportSnapshot, Just (T.unpack p))

-- | Render the active prefix stack + referenced host bindings + last executed
-- command into a canonical, self-contained, round-trippable @.kl@ script.
renderExportScript :: ExportMode -> ReplState -> Text
renderExportScript mode st =
  let cmd        = fromMaybe (CheckedClosed [] (TExit 0)) (rsLastCmd st)
      scopeOps   = allScopeOps st
      directRefs = Set.union (varsInOpens scopeOps) (varsInClosed cmd)
      neededVars = case mode of
        ExportSnapshot -> directRefs
        ExportReplay   -> transitiveHostRefs (rsHostEnv st) directRefs
      orderedNeeded =
        [ k
        | k <- rsHostBindOrder st ++ ["LAST_RC" | Set.member "LAST_RC" neededVars]
        , Set.member k neededVars
        , Map.member k (rsHostEnv st)
        ]
      prog :: Closed Plan
      prog = case mode of
        ExportSnapshot ->
          -- Frozen literals inline cleanly via hostLowerEnv!
          lowerWithPrefix (hostLowerEnv st) scopeOps cmd
        ExportReplay ->
          let letOps = concatMap emitReplayBind orderedNeeded
              env0   = emptyLowerEnv { leLists = Map.singleton "args" (litList []) }
          in lowerWithPrefix env0 (letOps ++ scopeOps) cmd
  in renderPlan prog
  where
    emitReplayBind k = case Map.lookup k (rsHostEnv st) of
      Just (ReplScalar rhs _) -> [OLetScalar k rhs]
      Just (ReplList rhs _)   -> [OLetList k rhs]
      Nothing                 -> []

    transitiveHostRefs env = go
      where
        go seen =
          let extra = Set.unions
                [ case Map.lookup v env of
                    Just (ReplScalar rhs _) -> varsInScalarRhs rhs
                    Just (ReplList rhs _)   -> varsInListRhs rhs
                    Nothing                 -> Set.empty
                | v <- Set.toList seen
                ]
              next = Set.union seen extra
          in if Set.size next == Set.size seen then seen else go next

-- ---------------------------------------------------------------------------
-- Normal kline statement / command execution (transactional when scoped!)

handleKlineInput :: ReplState -> Text -> IO ReplStepResult
handleKlineInput st rawInput =
  let (input, isBg) = stripTrailingBg rawInput
  in case parseScript "<repl>" input of
    Left d -> do
      TIO.hPutStrLn stderr (formatDiag d)
      pure (ReplContinue (setLastRc 100 st))
    Right (Script stmts) ->
      case stmts of
        [] -> pure (ReplContinue st)
        [Located _ (StmtDef (Located _ name) params body)] ->
          case registerDef name params body (hostCheckEnv st) of
            Left d -> do
              TIO.hPutStrLn stderr (formatDiag d)
              pure (ReplContinue (setLastRc 100 st))
            Right env' -> do
              TIO.putStrLn ("defined '" <> name <> "'")
              pure (ReplContinue st { rsHostDefs = ceDefs env' })
        [Located _ (StmtMeta fields)] ->
          pure (ReplContinue st { rsHostMeta = Map.union (fmap locVal fields) (rsHostMeta st) })
        _ | not isBg && all isReversibleStateStmt stmts ->
              handleStateStmts st stmts
          | not isBg && all isPrefixOnlyStmt stmts -> do
              let kw = firstPrefixOnlyName stmts
              TIO.hPutStrLn stderr
                ("kline: '" <> kw <> "' is an irreversible process transition; wrap it in 'scope push <name> { ... }' (or follow it with a command to run in a child)")
              pure (ReplContinue (setLastRc 100 st))
          | otherwise ->
              let sp0 = case stmts of (Located sp _ : _) -> sp
              in case checkClosed sp0 (currentCheckEnv st) stmts of
                   Left d -> do
                     TIO.hPutStrLn stderr (formatDiag d)
                     pure (ReplContinue (setLastRc 100 st))
                   Right cmd ->
                     runJob st isBg False input cmd

compileReplCmd :: ReplState -> Text -> Either Diag CheckedClosed
compileReplCmd st src = do
  Script stmts <- parseScript "<repl>" src
  let sp0 = case stmts of (Located sp _ : _) -> sp; [] -> Span "<repl>" (Pos 1 1) (Pos 1 1)
  checkClosed sp0 (currentCheckEnv st) stmts

composeForRun :: KlineTerm r => ReplState -> CheckedClosed -> Closed r
composeForRun st cmd =
  lowerWithPrefix (hostLowerEnv st) (allScopeOps st) cmd

isReversibleStateStmt :: Located Stmt -> Bool
isReversibleStateStmt (Located _ s) = case s of
  StmtCd _        -> True
  StmtUmask _     -> True
  StmtEnvSet _ _  -> True
  StmtEnvUnset _  -> True
  StmtLet _       -> True
  _               -> False

isPrefixOnlyStmt :: Located Stmt -> Bool
isPrefixOnlyStmt (Located _ s) = case s of
  StmtCd _            -> True
  StmtUmask _         -> True
  StmtEnvSet _ _      -> True
  StmtEnvUnset _      -> True
  StmtEnvClear _      -> True
  StmtEnvLoad _ _     -> True
  StmtFdOpen {}       -> True
  StmtFdCopy _ _      -> True
  StmtFdMove _ _      -> True
  StmtFdSwap _ _      -> True
  StmtFdClose _       -> True
  StmtFdCloseFrom _   -> True
  StmtFdHeredoc _ _   -> True
  StmtFdLock {}       -> True
  StmtFdListenTcp {}  -> True
  StmtFdListenUnix {} -> True
  StmtNoNewPrivs      -> True
  StmtLandlock _      -> True
  StmtRlimit _        -> True
  StmtUidGid _ _      -> True
  StmtCapDrop _       -> True
  StmtSeccomp _       -> True
  StmtUnshare _ _     -> True
  StmtHostname _      -> True
  StmtMountTmpfs _ _  -> True
  StmtMountBind {}    -> True
  StmtMountSymlink {} -> True
  StmtPivotRoot _     -> True
  StmtMountRemountRo _ -> True
  StmtMountProc _      -> True
  StmtPdeathsig _     -> True
  StmtSubreaper       -> True
  StmtCgroupEnter _   -> True
  StmtCgroupKill _    -> True
  StmtLet _           -> True
  _                   -> False

firstPrefixOnlyName :: [Located Stmt] -> Text
firstPrefixOnlyName [] = "prefix"
firstPrefixOnlyName (Located _ s : rest) = case s of
  StmtEnvClear _      -> "env.clear"
  StmtEnvLoad _ _     -> "env.load"
  StmtFdOpen {}       -> "fd.open"
  StmtFdCopy _ _      -> "fd.copy"
  StmtFdMove _ _      -> "fd.move"
  StmtFdSwap _ _      -> "fd.swap"
  StmtFdClose _       -> "fd.close"
  StmtFdCloseFrom _   -> "fd.close_from"
  StmtFdHeredoc _ _   -> "fd.heredoc"
  StmtFdLock {}       -> "fd.lock"
  StmtFdListenTcp {}  -> "fd.listen_tcp"
  StmtFdListenUnix {} -> "fd.listen_unix"
  StmtNoNewPrivs      -> "sec.no_new_privs"
  StmtLandlock _      -> "sec.landlock"
  StmtRlimit _        -> "sec.rlimit"
  StmtUidGid _ _      -> "sec.uidgid"
  StmtCapDrop _       -> "sec.cap_drop"
  StmtSeccomp _       -> "sec.seccomp"
  StmtUnshare _ _     -> "ns.unshare"
  StmtHostname _      -> "ns.hostname"
  StmtMountTmpfs _ _  -> "ns.tmpfs"
  StmtMountBind _ _ True  -> "ns.bind_ro"
  StmtMountBind _ _ False -> "ns.bind_rw"
  StmtMountSymlink {} -> "ns.symlink"
  StmtPivotRoot _     -> "ns.pivot_root"
  StmtMountRemountRo _ -> "ns.remount_ro"
  StmtMountProc _      -> "ns.proc"
  StmtPdeathsig _     -> "proc.pdeathsig"
  StmtSubreaper       -> "proc.subreaper"
  StmtCgroupEnter _   -> "proc.cgroup"
  StmtCgroupKill _    -> "proc.cgroup_kill"
  _                   -> firstPrefixOnlyName rest

-- | Apply reversible state statements (@cd@, @env.set@, @env.unset@, @umask@,
-- @let@): mutates the host shell directly when no scope is active, or appends
-- transactionally onto the top 'ScopeFrame' when scoped.
handleStateStmts :: ReplState -> [Located Stmt] -> IO ReplStepResult
handleStateStmts st stmts =
  case rsScopes st of
    (top : below) ->
      case checkOpenSeq (currentCheckEnv st) stmts of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right (newOps, env') ->
          let top' = top
                { sfOps      = sfOps top ++ newOps
                , sfSecAfter = ceSec env'
                , sfCheckEnv = env'
                }
          in pure (ReplContinue (setLastRc 0 st { rsScopes = top' : below }))
    [] ->
      applyHostStmts st stmts

applyHostStmts :: ReplState -> [Located Stmt] -> IO ReplStepResult
applyHostStmts st [] = pure (ReplContinue (setLastRc 0 st))
applyHostStmts st (s@(Located _ stmt) : rest) = case stmt of
  StmtLet binds ->
    case checkLetBindings (hostCheckEnv st) binds of
      Left d -> do
        TIO.hPutStrLn stderr (formatDiag d)
        pure (ReplContinue (setLastRc 100 st))
      Right (letOps, _) -> do
        eSt' <- evalHostLets st letOps
        case eSt' of
          Left rc   -> pure (ReplContinue (setLastRc rc st))
          Right st' -> applyHostStmts st' rest
  _ ->
    case checkOpenSeq (hostCheckEnv st) [s] of
      Left d -> do
        TIO.hPutStrLn stderr (formatDiag d)
        pure (ReplContinue (setLastRc 100 st))
      Right (ops, _) -> do
        eSt' <- evalHostOps st ops
        case eSt' of
          Left rc   -> pure (ReplContinue (setLastRc rc st))
          Right st' -> applyHostStmts st' rest

evalHostLets :: ReplState -> [CheckedOpen] -> IO (Either Int ReplState)
evalHostLets st [] = pure (Right st)
evalHostLets st (op : rest) = case op of
  OLetScalar name rhs -> do
    eVal <- evalPosixVal (lowerScalarRhs (hostLowerEnv st) rhs)
    case eVal of
      Left rc -> pure (Left rc)
      Right v -> evalHostLets (bindHostVar name (ReplScalar rhs v) st) rest
  OLetList name rhs -> do
    eVals <- evalPosixList (lowerListRhs (hostLowerEnv st) rhs)
    case eVals of
      Left rc  -> pure (Left rc)
      Right vs -> evalHostLets (bindHostVar name (ReplList rhs vs) st) rest
  _ -> evalHostLets st rest

evalHostOps :: ReplState -> [CheckedOpen] -> IO (Either Int ReplState)
evalHostOps st [] = pure (Right st)
evalHostOps st (op : rest) = case op of
  OCd cv -> do
    eDir <- evalPosixVal (pure (lowerVal (hostLowerEnv st) cv))
    case eDir of
      Left rc -> pure (Left rc)
      Right d -> do
        eRes <- try @IOException (setCurrentDirectory (T.unpack d))
        case eRes of
          Left err -> do
            TIO.hPutStrLn stderr ("kline: cd " <> d <> ": " <> T.pack (show err))
            pure (Left 1)
          Right () -> evalHostOps st rest
  OUmask mode -> do
    void (setFileCreationMask mode)
    evalHostOps st rest
  OEnvSet k cv -> do
    eVal <- evalPosixVal (pure (lowerVal (hostLowerEnv st) cv))
    case eVal of
      Left rc -> pure (Left rc)
      Right v -> do
        setEnv (T.unpack k) (T.unpack v) True
        evalHostOps st rest
  OEnvUnset k -> do
    unsetEnv (T.unpack k)
    evalHostOps st rest
  _ -> evalHostOps st rest

-- ---------------------------------------------------------------------------
-- Display helpers (:vars, :help)

printVars :: ReplState -> IO ()
printVars st = do
  TIO.putStrLn "Host bindings:"
  forM_ (Map.toAscList (rsHostEnv st)) $ \(k, b) -> case b of
    ReplScalar _ v ->
      TIO.putStrLn ("  $" <> k <> " = " <> T.pack (show v))
    ReplList _ vs ->
      TIO.putStrLn ("  @" <> k <> " = [" <> T.intercalate ", " (map (T.pack . show) vs) <> "]")
  unless (null (rsScopes st)) $ do
    let scopeVars = Map.difference (ceVars (currentCheckEnv st)) (ceVars (hostCheckEnv st))
    unless (Map.null scopeVars) $ do
      TIO.putStrLn "Active scope bindings:"
      forM_ (Map.toAscList scopeVars) $ \(k, kind) ->
        let pfx = case kind of KindScalar -> "$"; KindList -> "@"
        in TIO.putStrLn ("  " <> pfx <> k <> " (evaluated in scope)")

printReplHelp :: IO ()
printReplHelp = mapM_ TIO.putStrLn
  [ "kline interactive sandbox & supervision shell:"
  , ""
  , "  Scopes (transactional prefix stack — cd/env.set/umask/let revert on pop):"
  , "    scope push [name] { ... }          Push checked open prefix (e.g. sec.landlock, ns.unshare)"
  , "    scope pop                          Pop top scope and clean up any scratch dirs"
  , "    scope list | scope show            Show active scope stack (and composed prefix Plan)"
  , "    scope load [name] <prefix.kl>      Load & push an open .kl prefix file"
  , "    scope from-entry [--full] <f> [e]  Push sandbox prefix of a recipe/plan.kl entry"
  , "    scope scratch <mountpoint> [name]  Allocate persistent host temp dir bound to <mountpoint>"
  , ""
  , "  Job control & line editing:"
  , "    <cmd> &                            Launch command (or :audit <cmd> &) in background"
  , "    jobs                               List active/stopped jobs (reaping finished ones)"
  , "    fg [%id]                           Resume stopped/background job in foreground"
  , "    bg [%id]                           Resume stopped job in background (drains :audit)"
  , "    Tab / Ctrl-R / Ctrl-Z              Kind-aware completion, reverse history search, suspend"
  , ""
  , "  Inspection, auditing & export:"
  , "    :load <file.kl>                    Load a .kl module/recipe (meta + entries)"
  , "    :entries                           List named entries in the loaded module"
  , "    :run [entry] [&]                   Run a loaded module entry under active scopes"
  , "    :step [--ops] [file|entries...]    Interactive audited entry or op-level continuation debugger"
  , "    :plan [--hash] [cmd]               Render composed Plan (or SHA-256) without executing"
  , "    :plan --diff <entry1> <entry2>     Semantic capability diff between two loaded module entries"
  , "    :verify [cmd]                      Print static VerifySummary capability manifest"
  , "    :audit <cmd> [&]                   Run under seccomp_unotify and report kernel denials"
  , "    :export [--snapshot|--replay] [f]  Emit self-contained round-trippable .kl script"
  , "    :vars                              List host & scope $scalar/@list bindings"
  , "    :quit | :q | exit [code]           Clean up scratch dirs, close audit handles, and exit"
  ]

-- ---------------------------------------------------------------------------
-- Free variable collector for minimal :export

varsInVal :: CheckedVal -> Set Text
varsInVal = \case
  CValLit _     -> Set.empty
  CValVar v     -> Set.singleton v
  CValConcat vs -> Set.unions (map varsInVal vs)

varsInList :: CheckedList -> Set Text
varsInList = \case
  CListLit vs    -> Set.unions (map varsInVal vs)
  CListVar v     -> Set.singleton v
  CListConcat ls -> Set.unions (map varsInList ls)

varsInArg :: CheckedArg -> Set Text
varsInArg = \case
  CArgVal v    -> varsInVal v
  CArgSplice l -> varsInList l

varsInCond :: CheckedCond -> Set Text
varsInCond = \case
  CCondBlock c  -> varsInClosed c
  CCondEq a b   -> Set.union (varsInVal a) (varsInVal b)
  CCondNeq a b  -> Set.union (varsInVal a) (varsInVal b)
  CCondExists p -> varsInVal p
  CCondIsFile p -> varsInVal p
  CCondIsDir p  -> varsInVal p
  CCondNot c    -> varsInCond c

varsInScalarRhs :: CheckedScalarRhs -> Set Text
varsInScalarRhs = \case
  CRhsVal v           -> varsInVal v
  CRhsEnvGet _ md _   -> maybe Set.empty varsInVal md
  CRhsCapture _ b     -> varsInClosed b
  CRhsReadStdin _     -> Set.empty
  CRhsCwd             -> Set.empty
  CRhsPid             -> Set.empty

varsInListRhs :: CheckedListRhs -> Set Text
varsInListRhs = \case
  CRhsList l        -> varsInList l
  CRhsGlob p _      -> varsInVal p
  CRhsSplit d v     -> Set.union (varsInVal d) (varsInVal v)

varsInLLRule :: LandlockRule CheckedVal -> Set Text
varsInLLRule = \case
  LLPath _ v -> varsInVal v
  _          -> Set.empty

varsInOpens :: [CheckedOpen] -> Set Text
varsInOpens = fst . foldl step (Set.empty, Set.empty)
  where
    step (refs, bound) op =
      let (used, added) = case op of
            OCd v              -> (varsInVal v, Set.empty)
            OUmask _           -> (Set.empty, Set.empty)
            OFsMkdir p _       -> (varsInVal p, Set.empty)
            OFsWrite p v _ _   -> (Set.union (varsInVal p) (varsInVal v), Set.empty)
            OEnvSet _ v        -> (varsInVal v, Set.empty)
            OEnvUnset _        -> (Set.empty, Set.empty)
            OEnvClear _        -> (Set.empty, Set.empty)
            OEnvLoad p _       -> (varsInVal p, Set.empty)
            OFdOpen _ _ _ p    -> (varsInVal p, Set.empty)
            OFdCopy _ _        -> (Set.empty, Set.empty)
            OFdMove _ _        -> (Set.empty, Set.empty)
            OFdSwap _ _        -> (Set.empty, Set.empty)
            OFdClose _         -> (Set.empty, Set.empty)
            OFdCloseFrom _     -> (Set.empty, Set.empty)
            OFdHeredoc _ v     -> (varsInVal v, Set.empty)
            OFdLock {}         -> (Set.empty, Set.empty)
            OFdListenTcp _ h _ _ -> (varsInVal h, Set.empty)
            OFdListenUnix _ p _  -> (varsInVal p, Set.empty)
            ONoNewPrivs        -> (Set.empty, Set.empty)
            OLandlock rs       -> (Set.unions (map varsInLLRule rs), Set.empty)
            ORlimit _          -> (Set.empty, Set.empty)
            OUidGid u g        -> (Set.union (varsInVal u) (varsInVal g), Set.empty)
            OCapDrop _         -> (Set.empty, Set.empty)
            OSeccomp (SeccompByProfile _)  -> (Set.empty, Set.empty)
            OSeccomp (SeccompByFile fp)    -> (varsInVal fp, Set.empty)
            OSeccomp (SeccompComposed _ _) -> (Set.empty, Set.empty)
            OUnshare _ _       -> (Set.empty, Set.empty)
            OHostname h        -> (varsInVal h, Set.empty)
            OMountTmpfs t _    -> (varsInVal t, Set.empty)
            OMountBind s d _   -> (Set.union (varsInVal s) (varsInVal d), Set.empty)
            OMountSymlink t l  -> (Set.union (varsInVal t) (varsInVal l), Set.empty)
            OPivotRoot nr      -> (varsInVal nr, Set.empty)
            OMountRemountRo t  -> (varsInVal t, Set.empty)
            OMountProc t       -> (varsInVal t, Set.empty)
            OPdeathsig _       -> (Set.empty, Set.empty)
            OSubreaper         -> (Set.empty, Set.empty)
            OCgroupEnter d     -> (varsInVal d, Set.empty)
            OCgroupKill d      -> (varsInVal d, Set.empty)
            OLetScalar n rhs   -> (varsInScalarRhs rhs, Set.singleton n)
            OLetList n rhs     -> (varsInListRhs rhs, Set.singleton n)
            OGuard _ c         -> (varsInClosed c, Set.empty)
            OTry mn c          -> (varsInClosed c, maybe Set.empty Set.singleton mn)
            OBranch mn c t e   -> (Set.unions [varsInCond c, varsInClosed t, varsInClosed e], maybe Set.empty Set.singleton mn)
            OSplice c t e      -> (Set.unions [varsInCond c, varsInOpens t, varsInOpens e], Set.empty)
            OMatch mn s as d   -> (Set.unions ([varsInVal s, varsInClosed d] ++ [Set.union (Set.unions (map varsInVal ps)) (varsInClosed b) | (ps, b) <- as]), maybe Set.empty Set.singleton mn)
            OSpliceMatch s as d -> (Set.unions ([varsInVal s, varsInOpens d] ++ [Set.union (Set.unions (map varsInVal ps)) (varsInOpens b) | (ps, b) <- as]), Set.empty)
            OPipe mn c         -> (varsInClosed c, maybe Set.empty Set.singleton mn)
            OSpawn mn c        -> (varsInClosed c, maybe Set.empty Set.singleton mn)
            OWait mn v         -> (varsInVal v, maybe Set.empty Set.singleton mn)
            OEach _ n l        -> (varsInList l, Set.singleton n)
            OEachLine n d      -> (varsInVal d, Set.singleton n)
            ODefer c           -> (varsInClosed c, Set.empty)
            OTimeout _ _ c     -> (varsInClosed c, Set.empty)
            OTryExec c         -> (varsInClosed c, Set.empty)
            OChain p as        -> (Set.union (varsInVal p) (Set.unions (map varsInArg as)), Set.empty)
      in (Set.union refs (Set.difference used bound), Set.union bound added)

varsInClosed :: CheckedClosed -> Set Text
varsInClosed (CheckedClosed opens term) =
  let openRefs  = varsInOpens opens
      openBound = Set.fromList (concatMap boundByOpen opens)
      termRefs  = case term of
        TExec p as         -> Set.union (varsInVal p) (Set.unions (map varsInArg as))
        TExit _            -> Set.empty
        TOrElse a b        -> Set.union (varsInClosed a) (varsInClosed b)
        TBranchTail c t e  -> Set.unions [varsInCond c, varsInClosed t, varsInClosed e]
        TMatchTail s as d  -> Set.unions ([varsInVal s, varsInClosed d] ++ [Set.union (Set.unions (map varsInVal ps)) (varsInClosed b) | (ps, b) <- as])
        TRepeatWhile _ _ c -> varsInClosed c
        TPipeAll cs        -> Set.unions (map varsInClosed cs)
        TForList _ v l c   -> Set.union (varsInList l) (Set.delete v (varsInClosed c))
        TForStdin v d c    -> Set.union (varsInVal d) (Set.delete v (varsInClosed c))
        TTimeout _ _ c     -> varsInClosed c
  in Set.union openRefs (Set.difference termRefs openBound)
  where
    boundByOpen = \case
      OLetScalar n _         -> [n]
      OLetList n _           -> [n]
      OTry (Just n) _        -> [n]
      OBranch (Just n) _ _ _ -> [n]
      OMatch (Just n) _ _ _  -> [n]
      OPipe (Just n) _       -> [n]
      OSpawn (Just n) _      -> [n]
      OWait (Just n) _       -> [n]
      OEach _ n _            -> [n]
      OEachLine n _          -> [n]
      _                      -> []
