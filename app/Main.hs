-- | CLI entrypoint for @kline@.
--
-- Usage:
--
-- @
--   kline                                      # interactive sandbox REPL (when stdin is a TTY)
--   kline repl [options]                       # interactive sandbox & supervision shell
--   kline step [--ops] <script.kl> [entries..] # interactive audited entry / op-level debugger
--   kline <script.kl> [args...]                # direct execution (shebang-friendly)
--   kline run [--entry=<name>] <script.kl> ... # run via Posix fusing backend
--   kline -c '<script>' [args...]              # run inline script
--   kline check [--prefix] <script.kl|->       # static check only (- reads stdin)
--   kline plan [--entry=<name>] <script.kl|->  # print continuation plan (- reads stdin)
--   kline meta [--kv] <script.kl|->            # inspect static meta { ... }
--   kline entries <script.kl|->                # list named entry blocks
-- @
module Main (main) where

import Data.List (stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hIsTerminalDevice, hPutStrLn, stderr, stdin)

import Kline.Algebra (KlineTerm)
import Kline.Backend.Plan (planSha256, renderPlan)
import Kline.Backend.Posix (runPosix)
import Kline.Backend.Verify
  ( VerifySummary (..)
  , diffVerifySummaries
  , hasCapWidening
  , renderCapDelta
  , renderVerifyJson
  , renderVerifySummary
  , verifyReport
  )
import Kline.Cont (Closed)
import Kline.Frontend.AST (Script (..), Stmt (..))
import Kline.Frontend.Check
  ( CheckedClosed (..)
  , CheckedModule (..)
  , checkModule
  , checkPrefixScript
  , checkScript
  , selectEntry
  )
import Kline.Frontend.Lower (lowerScript)
import Kline.Frontend.Meta (Meta, renderMetaJson, renderMetaKV)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag, Located (..), formatDiag)
import Kline.Hooks (LoadedHook, loadHookDir, loadModuleFile, loadPrefixFile, loadScriptFile, runStageWithHooks)
import Kline.Repl
  ( ReplConfig (..)
  , StepConfig (..)
  , defaultReplConfig
  , defaultStepConfig
  , extractSetupPrefix
  , runRepl
  , runStep
  )

usage :: String
usage = unlines
  [ "Usage:"
  , "  kline                                                      Interactive sandbox REPL (when stdin is a TTY)"
  , "  kline repl [--load=<f>] [--scope-entry=<f>:<e>]            Start interactive sandbox & supervision REPL"
  , "  kline step [--ops] [--entry=<e>] <f> [entries..]           Interactive audited entry / op-level debugger"
  , "  kline <script.kl> [args...]                                Run a .kl script (shebang-compatible)"
  , "  kline run [--entry=<e>] [--hooks-dir=<d> --stage=<S>] <f>  Run a .kl script or recipe entry"
  , "  kline -c <script> [args...]                                Run an inline .kl script"
  , "  kline check [--prefix|--bounded] <script.kl|->             Parse and statically verify a script/prefix"
  , "  kline verify [--json] [--entry=<e>] [--hooks-dir=...] <f>  Extract and print static capability manifest"
  , "  kline diff [--fail-on-widening] [--entry=<e>] <old> <new>  Semantic capability diff between two scripts"
  , "  kline plan [--hash] [--entry=<e>] [--hooks-dir=...] <f|->  Show the continuation plan (or SHA-256)"
  , "  kline meta [--kv] <script.kl|->                            Print static meta { ... } (JSON or --kv)"
  , "  kline entries <script.kl|->                                List named entry blocks in a recipe"
  ]

dieDiag :: Diag -> IO a
dieDiag diag = do
  TIO.hPutStrLn stderr (formatDiag diag)
  exitWith (ExitFailure 100)

dieMsg :: Text -> IO a
dieMsg msg = do
  TIO.hPutStrLn stderr ("kline: " <> msg)
  exitWith (ExitFailure 100)

compileSource :: FilePath -> Text -> IO CheckedClosed
compileSource file src =
  case parseScript file src >>= checkScript of
    Left diag     -> dieDiag diag
    Right checked -> pure checked

compileModule :: FilePath -> IO CheckedModule
compileModule "-" = do
  src <- TIO.getContents
  case parseScript "<stdin>" src >>= checkModule of
    Left diag -> dieDiag diag
    Right m   -> pure m
compileModule path =
  loadModuleFile path >>= either dieDiag pure

compileFileEntry :: Maybe Text -> FilePath -> IO CheckedClosed
compileFileEntry mEntry path = do
  m <- compileModule path
  case selectEntry mEntry m of
    Left msg -> dieMsg msg
    Right c  -> pure c

extractStaticMeta :: FilePath -> IO Meta
extractStaticMeta path = do
  Script stmts <- case path of
    "-" -> do
      src <- TIO.getContents
      either dieDiag pure (parseScript "<stdin>" src)
    _ -> loadScriptFile path >>= either dieDiag pure
  pure $ foldl step Map.empty stmts
  where
    step acc (Located _ (StmtMeta fields)) = Map.union (fmap locVal fields) acc
    step acc _                             = acc

data ExecOpts = ExecOpts
  { eoHash            :: !Bool
  , eoJson            :: !Bool
  , eoFailOnWidening  :: !Bool
  , eoEntry           :: !(Maybe Text)
  , eoHooksDir        :: !(Maybe FilePath)
  , eoStage           :: !(Maybe Text)
  , eoTarget          :: !(Maybe Text)
  }

defaultExecOpts :: ExecOpts
defaultExecOpts = ExecOpts
  { eoHash           = False
  , eoJson           = False
  , eoFailOnWidening = False
  , eoEntry          = Nothing
  , eoHooksDir       = Nothing
  , eoStage          = Nothing
  , eoTarget         = Nothing
  }

parseExecOpts :: [String] -> Either String (ExecOpts, [String])
parseExecOpts = go defaultExecOpts
  where
    go o ("--hash" : rest)             = go o { eoHash = True } rest
    go o ("--json" : rest)             = go o { eoJson = True } rest
    go o ("--fail-on-widening" : rest) = go o { eoFailOnWidening = True } rest
    go o ("--entry" : name : rest)     = go o { eoEntry = Just (T.pack name) } rest
    go _ ["--entry"]                   = Left "--entry requires a name"
    go o ("--hooks-dir" : d : rest)    = go o { eoHooksDir = Just d } rest
    go _ ["--hooks-dir"]               = Left "--hooks-dir requires a directory"
    go o ("--stage" : s : rest)        = go o { eoStage = Just (T.pack s) } rest
    go _ ["--stage"]                   = Left "--stage requires a stage name"
    go o ("--target" : t : rest)       = go o { eoTarget = Just (T.pack t) } rest
    go _ ["--target"]                  = Left "--target requires a target name"
    go o (arg : rest)
      | Just name <- stripPrefix "--entry=" arg =
          if null name then Left "--entry= requires a non-empty name" else go o { eoEntry = Just (T.pack name) } rest
      | Just d <- stripPrefix "--hooks-dir=" arg =
          if null d then Left "--hooks-dir= requires a directory" else go o { eoHooksDir = Just d } rest
      | Just s <- stripPrefix "--stage=" arg =
          if null s then Left "--stage= requires a stage name" else go o { eoStage = Just (T.pack s) } rest
      | Just t <- stripPrefix "--target=" arg =
          if null t then Left "--target= requires a target name" else go o { eoTarget = Just (T.pack t) } rest
      | otherwise = Right (o, arg : rest)
    go o [] = Right (o, [])

loadHooksOpt :: ExecOpts -> IO (Maybe ([LoadedHook], Text, Text))
loadHooksOpt opts = case (eoHooksDir opts, eoStage opts) of
  (Nothing, Nothing) -> pure Nothing
  (Just _, Nothing)  -> dieMsg "--hooks-dir requires --stage=<stage>"
  (Nothing, Just _)  -> dieMsg "--stage requires --hooks-dir=<dir>"
  (Just dir, Just stage) -> do
    hs <- loadHookDir dir >>= either dieDiag pure
    pure (Just (hs, stage, fromMaybe "*" (eoTarget opts)))

composeWithHooksOpt :: KlineTerm r => Maybe ([LoadedHook], Text, Text) -> CheckedClosed -> Closed r
composeWithHooksOpt Nothing checked = lowerScript checked
composeWithHooksOpt (Just (hs, stage, target)) checked =
  runStageWithHooks hs stage target (pure ()) (lowerScript checked)

checkModuleBounded :: CheckedModule -> Either Text ()
checkModuleBounded cm =
  let targets = case cmDefault cm of
        Just c  -> [("default", c)]
        Nothing -> [(nm, c) | nm <- cmEntryOrder cm, Just c <- [Map.lookup nm (cmEntries cm)]]
  in mapM_ checkOne targets
  where
    checkOne (nm, c) = case verifyReport (lowerScript c) of
      Left errs -> Left ("entry '" <> nm <> "' verification failed: " <> T.intercalate "; " errs)
      Right s
        | vsHasUnboundedRepeat s ->
            Left ("bounded check failed: entry '" <> nm <> "' contains an unbounded 'repeat' (specify 'max=N')")
        | otherwise -> Right ()

parseReplFlags :: [String] -> IO ReplConfig
parseReplFlags = go defaultReplConfig
  where
    go cfg [] = pure cfg
    go cfg ("--load" : fp : rest) = do
      cm <- compileModule fp
      go cfg { rcInitialModule = Just (fp, cm) } rest
    go cfg (arg : rest)
      | Just fp <- stripPrefix "--load=" arg = do
          cm <- compileModule fp
          go cfg { rcInitialModule = Just (fp, cm) } rest
      | Just spec <- stripPrefix "--scope-entry=" arg = do
          cfg' <- applyScopeEntry cfg spec
          go cfg' rest
      | arg == "--scope-entry", (spec : rest') <- rest = do
          cfg' <- applyScopeEntry cfg spec
          go cfg' rest'
      | otherwise = dieMsg ("unknown repl option: " <> T.pack arg)

    applyScopeEntry cfg spec = do
      let (fpTxt, mEnt) = case T.breakOnEnd ":" (T.pack spec) of
            ("", _)   -> (T.pack spec, Nothing)
            (pre, en) ->
              let fp0 = T.dropEnd 1 pre
              in if T.null fp0 then (T.pack spec, Nothing) else (fp0, if T.null en then Nothing else Just en)
          fp = T.unpack fpTxt
      cm <- compileModule fp
      case selectEntry mEnt cm of
        Left err -> dieMsg err
        Right (CheckedClosed ops _) -> do
          let (setupOps, _) = extractSetupPrefix ops
              nm = maybe "entry" id mEnt
          pure cfg
            { rcInitialModule = Just (fp, cm)
            , rcInitialScope  = Just (nm, setupOps)
            }

parseStepFlags :: [String] -> Either String (Bool, Maybe Text, [String])
parseStepFlags = go False Nothing
  where
    go _ mEnt ("--ops" : rest) = go True mEnt rest
    go isOps _ ("--entry" : name : rest) = go isOps (Just (T.pack name)) rest
    go _ _ ["--entry"] = Left "--entry requires a name"
    go isOps mEnt (arg : rest)
      | Just name <- stripPrefix "--entry=" arg =
          if null name
            then Left "--entry= requires a non-empty name"
            else go isOps (Just (T.pack name)) rest
      | "--" `isPrefix` arg = Left ("unknown step option: " <> arg)
      | otherwise = Right (isOps, mEnt, arg : rest)
    go isOps mEnt [] = Right (isOps, mEnt, [])

    isPrefix [] _ = True
    isPrefix _ [] = False
    isPrefix (x : xs) (y : ys) = x == y && isPrefix xs ys

stripLeadingDashDash :: [String] -> [String]
stripLeadingDashDash ("--" : rest) = rest
stripLeadingDashDash xs            = xs

exitInt :: Int -> IO a
exitInt 0 = exitWith ExitSuccess
exitInt c = exitWith (ExitFailure c)

main :: IO ()
main = do
  args <- getArgs
  case args of
    [] -> do
      isTty <- hIsTerminalDevice stdin
      if isTty
        then runRepl defaultReplConfig >>= exitInt
        else do
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)
    ["-h"]     -> putStr usage
    ["--help"] -> putStr usage

    ("repl" : rest) -> do
      cfg <- parseReplFlags rest
      runRepl cfg >>= exitInt

    ("step" : rest) ->
      case parseStepFlags rest of
        Left err -> dieMsg (T.pack err)
        Right (isOps, mEntry, path : entryArgs) -> do
          cm <- compileModule path
          let requested = maybe [] (: []) mEntry ++ map T.pack entryArgs
              cfg = (defaultStepConfig (path, cm))
                { scEntries = requested
                , scOpMode  = isOps
                }
          runStep cfg >>= exitInt
        Right (_, _, []) -> do
          hPutStrLn stderr "kline: step requires a script path"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    ("-c" : src : rest) -> do
      checked <- compileSource "<cmdline>" (T.pack src)
      code <- runPosix (map T.pack (stripLeadingDashDash rest)) (lowerScript checked)
      exitInt code

    ("check" : "--bounded" : path : _) -> do
      cm <- compileModule path
      either dieMsg pure (checkModuleBounded cm)
      putStrLn ((if path == "-" then "<stdin>" else path) <> ": ok (bounded)")
    ("check" : "--prefix" : "-" : _) -> do
      src <- TIO.getContents
      _ <- either dieDiag pure (parseScript "<stdin>" src >>= checkPrefixScript)
      putStrLn "<stdin>: ok (prefix)"
    ("check" : "--prefix" : path : _) -> do
      _ <- loadPrefixFile path >>= either dieDiag pure
      putStrLn (path <> ": ok (prefix)")
    ("check" : path : _) -> do
      _ <- compileModule path
      putStrLn ((if path == "-" then "<stdin>" else path) <> ": ok")

    ("meta" : "--kv" : path : _) -> do
      m <- extractStaticMeta path
      TIO.putStr (renderMetaKV m)
    ("meta" : path : "--kv" : _) -> do
      m <- extractStaticMeta path
      TIO.putStr (renderMetaKV m)
    ("meta" : path : _) -> do
      m <- extractStaticMeta path
      TIO.putStr (renderMetaJson m)

    ("entries" : path : _) -> do
      m <- compileModule path
      if null (cmEntryOrder m)
        then if Map.null (cmEntries m)
               then putStrLn "default"
               else mapM_ (TIO.putStrLn . fst) (Map.toAscList (cmEntries m))
        else mapM_ TIO.putStrLn (cmEntryOrder m)

    ("verify" : rest) ->
      case parseExecOpts rest of
        Left err -> dieMsg (T.pack err)
        Right (opts, path : _) -> do
          mHooks <- loadHooksOpt opts
          checked <- compileFileEntry (eoEntry opts) path
          case verifyReport (composeWithHooksOpt mHooks checked) of
            Left errs -> do
              mapM_ (\e -> TIO.hPutStrLn stderr ("kline: verify: " <> e)) errs
              exitWith (ExitFailure 100)
            Right summary ->
              TIO.putStr (if eoJson opts then renderVerifyJson summary else renderVerifySummary summary)
        Right (_, []) -> do
          hPutStrLn stderr "kline: verify requires a script path"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    ("diff" : rest) ->
      case parseExecOpts rest of
        Left err -> dieMsg (T.pack err)
        Right (opts, oldPath : newPath : _) -> do
          oldC <- compileFileEntry (eoEntry opts) oldPath
          newC <- compileFileEntry (eoEntry opts) newPath
          oldS <- either (\es -> dieMsg ("verify old: " <> T.intercalate "; " es)) pure (verifyReport (lowerScript oldC))
          newS <- either (\es -> dieMsg ("verify new: " <> T.intercalate "; " es)) pure (verifyReport (lowerScript newC))
          let deltas = diffVerifySummaries oldS newS
          if null deltas
            then TIO.putStrLn "no capability changes"
            else mapM_ (TIO.putStrLn . renderCapDelta) deltas
          if eoFailOnWidening opts && hasCapWidening deltas
            then do
              TIO.hPutStrLn stderr "kline: diff: capability widening detected (--fail-on-widening)"
              exitWith (ExitFailure 1)
            else pure ()
        Right (_, _) -> do
          hPutStrLn stderr "kline: diff requires two script paths: kline diff <old.kl> <new.kl>"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    ("plan" : rest) ->
      case parseExecOpts rest of
        Left err -> dieMsg (T.pack err)
        Right (opts, path : _) -> do
          mHooks <- loadHooksOpt opts
          checked <- compileFileEntry (eoEntry opts) path
          let prog = composeWithHooksOpt mHooks checked
          if eoHash opts
            then TIO.putStrLn (planSha256 prog)
            else TIO.putStr (renderPlan prog)
        Right (_, []) -> do
          hPutStrLn stderr "kline: plan requires a script path"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    ("run" : rest) ->
      case parseExecOpts rest of
        Left err -> dieMsg (T.pack err)
        Right (opts, _) | eoHash opts || eoJson opts || eoFailOnWidening opts ->
          dieMsg "unknown option for 'run'"
        Right (opts, path : scriptRest) -> do
          mHooks <- loadHooksOpt opts
          checked <- compileFileEntry (eoEntry opts) path
          code <- runPosix (map T.pack (stripLeadingDashDash scriptRest)) (composeWithHooksOpt mHooks checked)
          exitInt code
        Right (_, []) -> do
          hPutStrLn stderr "kline: run requires a script path"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    (path@(c : _) : rest)
      | c /= '-' -> do
          checked <- compileFileEntry Nothing path
          code <- runPosix (map T.pack rest) (lowerScript checked)
          exitInt code

    (bad : _) -> do
      hPutStrLn stderr ("kline: unknown option: " <> bad)
      hPutStrLn stderr usage
      exitWith (ExitFailure 100)
