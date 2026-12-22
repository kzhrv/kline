-- | Interactive Linux sandbox & supervision shell (Phase 1 REPL) for @kline@.
--
-- Architecture:
--
-- * Session state splits cleanly into reversible host state (when no scope is
--   active) and a transactional stack of checked 'Prefix' frames
--   ('ScopeFrame').
-- * When a scope is active, @cd@/@fs.cd@, @env.set@/@env.unset@, @umask@, and
--   @let@ append to the top scope frame (surviving @env.clear@ and working
--   inside @ns.pivot_root@) and automatically revert on @scope pop@.
-- * Every command runs in a forked foreground child with proper @setpgid@ /
--   @tcsetpgrp@ handoff before any @ns.unshare@ / @execve@, while the parent
--   shell remains alive and un-sandboxed.
-- * Built-in @:plan@, @:audit@ (@seccomp_unotify@), @:load@, @scope from-entry@
--   (extracting sandbox prefixes from multi-entry @.kl@ recipes or plan modules),
--   @scope scratch@, and lossless @:export [--snapshot|--replay]@.
module Kline.Repl
  ( ReplBinding (..)
  , ScopeFrame (..)
  , ReplConfig (..)
  , ExportMode (..)
  , ReplStepResult (..)
  , ReplState (..)
  , defaultReplConfig
  , initReplState
  , cleanupReplState
  , effectiveScopeCwd
  , formatPrompt
  , summarizeScopeTags
  , extractSetupPrefix
  , renderExportScript
  , replEvalLine
  , runRepl
  ) where

import Control.Exception (IOException, bracket, try)
import Control.Monad (forM_, unless, void, when)
import Data.Char (isSpace)
import Data.IORef (newIORef, readIORef, writeIORef)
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

import Kline.Algebra (KlineOpen (..), KlineTerm (..), lit, litList)
import Kline.Backend.Plan (Plan, renderPlan)
import Kline.Backend.Posix
  ( AuditEvent (..)
  , evalPosixList
  , evalPosixVal
  , runPosixAuditedForeground
  , runPosixForeground
  , ttyInitShell
  , ttyRestoreShell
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
  , SecState (..)
  , VarKind (..)
  , checkClosed
  , checkLetBindings
  , checkOpenSeq
  , initialEnv
  , initialSecState
  , secStateAfterOpens
  , selectEntry
  )
import Kline.Frontend.Lower
  ( LowerEnv (..)
  , emptyLowerEnv
  , lowerListRhs
  , lowerScalarRhs
  , lowerVal
  , lowerWithPrefix
  , putList
  , putScalar
  )
import Kline.Frontend.Meta (Meta)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag, Located (..), Pos (..), Span (..), formatDiag)
import Kline.Hooks (loadModuleFile, loadScriptFile)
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

-- | Mode for @:export@ when serializing host @let@ bindings.
data ExportMode
  = ExportSnapshot -- ^ Inline evaluated literal values (default)
  | ExportReplay   -- ^ Emit original @let@ RHS expressions (@fs.glob@, @env.get@, @capture@)
  deriving (Eq, Show)

-- | Result of evaluating one complete REPL statement/directive.
data ReplStepResult
  = ReplContinue !ReplState
  | ReplExit !Int !ReplState

-- | Live interactive session state.
data ReplState = ReplState
  { rsHostEnv       :: !(Map Text ReplBinding)
  , rsHostBindOrder :: ![Text]
  , rsHostDefs      :: !(Map Text [Located Stmt])
  , rsHostMeta      :: !Meta
  , rsLoadedModule  :: !(Maybe (FilePath, CheckedModule))
  , rsScopes        :: ![ScopeFrame]      -- ^ Head = innermost (top) active scope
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

-- | Remove all temporary host directories allocated by @scope scratch@.
cleanupReplState :: ReplState -> IO ()
cleanupReplState st =
  forM_ (concatMap sfScratchDirs (rsScopes st)) $ \d ->
    void (try @IOException (removeDirectoryRecursive d))

hostCheckEnv :: ReplState -> CheckEnv
hostCheckEnv st = initialEnv
  { ceVars = Map.insert "args" KindList (Map.map bindingKind (rsHostEnv st))
  , ceDefs = rsHostDefs st
  , ceMeta = rsHostMeta st
  , ceSec  = initialSecState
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
      vars' = foldl stepVar (ceVars env0) ops
  in env0 { ceVars = vars', ceSec = sec' }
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

summarizeScopeTags :: [ScopeFrame] -> [Text]
summarizeScopeTags [] = []
summarizeScopeTags frames@(top : _) =
  let ops = concatMap sfOps (reverse frames)
      sec = sfSecAfter top
      hasPivot = any (\case OPivotRoot _ -> True; _ -> False) ops
      hasTmpfs = any (\case OMountTmpfs _ _ -> True; _ -> False) ops
      hasScratch = any (not . null . sfScratchDirs) frames
      nsParts =
        ["mnt" | secHasMountNs sec]
          ++ ["net" | secHasNetNs sec]
          ++ ["uts" | secHasUtsNs sec]
      nsTag = if null nsParts then [] else ["ns:" <> T.intercalate "," nsParts]
  in ["nnp" | secNoNewPrivs sec]
       ++ ["ll" | secLandlocked sec]
       ++ ["net:none" | secNetDenied sec]
       ++ ["sc" | secSeccomped sec]
       ++ ["pivot" | hasPivot]
       ++ nsTag
       ++ ["tmpfs:ephemeral" | hasTmpfs && not hasPivot]
       ++ ["scratch" | hasScratch]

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
-- Main REPL loop & multiline brace reader

runRepl :: ReplConfig -> IO Int
runRepl cfg =
  bracket ttyInitShell (\_ -> ttyRestoreShell) $ \isTty -> do
    stRef <- newIORef (initReplState isTty cfg)
    bracket (pure stRef) (\r -> readIORef r >>= cleanupReplState) $ \_ -> do
      homeDir <- either (const "") id <$> try @IOException getHomeDirectory
      case rcBanner cfg of
        Just b | isTty -> TIO.putStrLn b
        _              -> pure ()
      when (isTty && maybe True (const False) (rcBanner cfg)) $
        TIO.putStrLn "kline interactive sandbox shell (:help for commands, :quit or Ctrl-D to exit)"
      loop homeDir stRef
  where
    loop homeDir stRef = do
      st <- readIORef stRef
      cwdPath <- either (const ".") id <$> try @IOException getCurrentDirectory
      when (rsIsTty st) $ do
        TIO.putStr (formatPrompt st homeDir cwdPath)
        hFlush stdout
      mInput <- readLogicalInput (rsIsTty st)
      case mInput of
        Nothing -> do
          when (rsIsTty st) (TIO.putStrLn "")
          pure (rsLastRc st)
        Just raw -> do
          res <- replEvalLine st raw
          case res of
            ReplContinue st' -> do
              writeIORef stRef st'
              loop homeDir stRef
            ReplExit code st' -> do
              writeIORef stRef st'
              pure code

-- | Read one logical REPL entry, continuing across lines while @{ ... }@ braces
-- remain unclosed (ignoring braces inside quotes and @#@ comments).
readLogicalInput :: Bool -> IO (Maybe Text)
readLogicalInput isTty = do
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
              when isTty $ do
                TIO.putStr "... "
                hFlush stdout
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
       else if ":plan" `isCmdWord` trimmed
         then handlePlan st (T.strip (T.drop 5 trimmed))
       else if ":audit" `isCmdWord` trimmed
         then handleAudit st (T.strip (T.drop 6 trimmed))
       else if ":export" `isCmdWord` trimmed
         then handleExport st (T.strip (T.drop 7 trimmed))
       else if "scope" `isCmdWord` trimmed
         then handleScope st (T.strip (T.drop 5 trimmed))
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
          let entryNames = Map.keys (cmEntries cm)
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
    if Map.null (cmEntries cm)
      then TIO.putStrLn "  default"
      else forM_ (Map.keys (cmEntries cm)) (\e -> TIO.putStrLn ("  " <> e))

handleRunEntry :: ReplState -> Text -> IO ReplStepResult
handleRunEntry st arg = case rsLoadedModule st of
  Nothing -> do
    TIO.hPutStrLn stderr "kline: no module loaded (use :load <file.kl>)"
    pure (ReplContinue (setLastRc 1 st))
  Just (_, cm) -> do
    let mEntry = if T.null arg then Nothing else Just arg
    case selectEntry mEntry cm of
      Left err -> do
        TIO.hPutStrLn stderr ("kline: " <> err)
        pure (ReplContinue (setLastRc 100 st))
      Right cmd -> do
        rc <- runPosixForeground (rsIsTty st) [] (composeForRun st cmd)
        pure (ReplContinue (setLastRc rc st { rsLastCmd = Just cmd }))

handlePlan :: ReplState -> Text -> IO ReplStepResult
handlePlan st arg
  | T.null arg = do
      let planTxt = renderPlan (composeForRun st (CheckedClosed [] (TExit 0)))
      TIO.putStr planTxt
      pure (ReplContinue st)
  | otherwise =
      case compileReplCmd st arg of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cmd -> do
          TIO.putStr (renderPlan (composeForRun st cmd))
          pure (ReplContinue st)

handleAudit :: ReplState -> Text -> IO ReplStepResult
handleAudit st arg
  | T.null arg = do
      TIO.hPutStrLn stderr "kline: usage: :audit <command>"
      pure (ReplContinue (setLastRc 2 st))
  | otherwise =
      case compileReplCmd st arg of
        Left d -> do
          TIO.hPutStrLn stderr (formatDiag d)
          pure (ReplContinue (setLastRc 100 st))
        Right cmd -> do
          (rc, events) <- runPosixAuditedForeground (rsIsTty st) [] (composeForRun st cmd)
          if null events
            then TIO.putStrLn ("[audit] exit=" <> T.pack (show rc) <> ", 0 kernel denials captured")
            else do
              TIO.putStrLn ("[audit] exit=" <> T.pack (show rc) <> ", " <> T.pack (show (length events)) <> " kernel denial(s):")
              forM_ events $ \ev -> case ev of
                AuditSeccomp sname nr comm ->
                  TIO.putStrLn ("  seccomp(" <> comm <> "): " <> sname <> " (#" <> T.pack (show nr) <> ")")
                AuditNetConnect comm mAddr ->
                  TIO.putStrLn ("  net:none(" <> comm <> "): connect " <> fromMaybe "<addr>" mAddr)
          pure (ReplContinue (setLastRc rc st { rsLastCmd = Just cmd }))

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
handleKlineInput st input =
  case parseScript "<repl>" input of
    Left d -> do
      TIO.hPutStrLn stderr (formatDiag d)
      pure (ReplContinue (setLastRc 100 st))
    Right (Script stmts) ->
      case stmts of
        [] -> pure (ReplContinue st)
        [Located _ (StmtDef (Located _ name) body)] -> do
          TIO.putStrLn ("defined '" <> name <> "'")
          pure (ReplContinue st { rsHostDefs = Map.insert name body (rsHostDefs st) })
        [Located _ (StmtMeta fields)] ->
          pure (ReplContinue st { rsHostMeta = Map.union (fmap locVal fields) (rsHostMeta st) })
        _ | all isReversibleStateStmt stmts ->
              handleStateStmts st stmts
          | all isPrefixOnlyStmt stmts -> do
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
                   Right cmd -> do
                     rc <- runPosixForeground (rsIsTty st) [] (composeForRun st cmd)
                     pure (ReplContinue (setLastRc rc st { rsLastCmd = Just cmd }))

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
  , "  Inspection, auditing & export:"
  , "    :load <file.kl>                    Load a .kl module/recipe (meta + entries)"
  , "    :entries                           List named entries in the loaded module"
  , "    :run [entry]                       Run a loaded module entry under active scopes"
  , "    :plan [cmd]                        Render exact composed Plan without executing"
  , "    :audit <cmd>                       Run under seccomp_unotify and report kernel denials"
  , "    :export [--snapshot|--replay] [f]  Emit self-contained round-trippable .kl script"
  , "    :vars                              List host & scope $scalar/@list bindings"
  , "    :quit | :q | exit [code]           Clean up scratch dirs and exit"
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
  CCondBlock c -> varsInClosed c
  CCondEq a b  -> Set.union (varsInVal a) (varsInVal b)
  CCondNeq a b -> Set.union (varsInVal a) (varsInVal b)
  CCondNot c   -> varsInCond c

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
            OSeccomp (SeccompByProfile _) -> (Set.empty, Set.empty)
            OSeccomp (SeccompByFile fp)   -> (varsInVal fp, Set.empty)
            OUnshare _ _       -> (Set.empty, Set.empty)
            OHostname h        -> (varsInVal h, Set.empty)
            OMountTmpfs t _    -> (varsInVal t, Set.empty)
            OMountBind s d _   -> (Set.union (varsInVal s) (varsInVal d), Set.empty)
            OMountSymlink t l  -> (Set.union (varsInVal t) (varsInVal l), Set.empty)
            OPivotRoot nr      -> (varsInVal nr, Set.empty)
            OMountRemountRo t  -> (varsInVal t, Set.empty)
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
        TRepeatWhile _ c   -> varsInClosed c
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
