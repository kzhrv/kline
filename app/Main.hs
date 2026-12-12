-- | CLI entrypoint for @kline@.
--
-- Usage:
--
-- @
--   kline <script.kl> [args...]                # direct execution (shebang-friendly)
--   kline run [--entry=<name>] <script.kl> ... # run via Posix fusing backend
--   kline -c '<script>' [args...]              # run inline script
--   kline check [--prefix] <script.kl>         # static check only
--   kline plan [--entry=<name>] <script.kl>    # print continuation plan
--   kline meta [--kv] <script.kl>              # inspect static meta { ... }
--   kline entries <script.kl>                  # list named entry blocks
-- @
module Main (main) where

import Data.List (stripPrefix)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.IO qualified as TIO
import System.Environment (getArgs)
import System.Exit (ExitCode (..), exitWith)
import System.IO (hPutStrLn, stderr)

import Kline.Backend.Plan (renderPlan)
import Kline.Backend.Posix (runPosix)
import Kline.Frontend.AST (Script (..), Stmt (..))
import Kline.Frontend.Check
  ( CheckedClosed
  , CheckedModule (..)
  , checkScript
  , selectEntry
  )
import Kline.Frontend.Lower (lowerScript)
import Kline.Frontend.Meta (Meta, renderMetaJson, renderMetaKV)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag, Located (..), formatDiag)
import Kline.Hooks (loadModuleFile, loadPrefixFile, loadScriptFile)

usage :: String
usage = unlines
  [ "Usage:"
  , "  kline <script.kl> [args...]                       Run a .kl script (shebang-compatible)"
  , "  kline run [--entry=<name>] <script.kl> [args...]  Run a .kl script or recipe entry"
  , "  kline -c <script> [args...]                       Run an inline .kl script"
  , "  kline check [--prefix] <script.kl>                Parse and statically verify a script/hook"
  , "  kline plan [--entry=<name>] <script.kl>           Show the continuation plan without running"
  , "  kline meta [--kv] <script.kl>                     Print static meta { ... } (JSON or --kv)"
  , "  kline entries <script.kl>                         List named entry blocks in a recipe"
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
  Script stmts <- loadScriptFile path >>= either dieDiag pure
  pure $ foldl step Map.empty stmts
  where
    step acc (Located _ (StmtMeta fields)) = Map.union (fmap locVal fields) acc
    step acc _                             = acc

parseEntryFlag :: [String] -> Either String (Maybe Text, [String])
parseEntryFlag = go Nothing
  where
    go _      ("--entry" : name : rest) = go (Just (T.pack name)) rest
    go _      ["--entry"]               = Left "--entry requires a name"
    go mEntry (arg : rest)
      | Just name <- stripPrefix "--entry=" arg =
          if null name
            then Left "--entry= requires a non-empty name"
            else go (Just (T.pack name)) rest
      | otherwise = Right (mEntry, arg : rest)
    go mEntry [] = Right (mEntry, [])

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
      hPutStrLn stderr usage
      exitWith (ExitFailure 100)
    ["-h"]     -> putStr usage
    ["--help"] -> putStr usage

    ("-c" : src : rest) -> do
      checked <- compileSource "<cmdline>" (T.pack src)
      code <- runPosix (map T.pack (stripLeadingDashDash rest)) (lowerScript checked)
      exitInt code

    ("check" : "--prefix" : path : _) -> do
      _ <- loadPrefixFile path >>= either dieDiag pure
      putStrLn (path <> ": ok (prefix)")
    ("check" : path : _) -> do
      _ <- compileModule path
      putStrLn (path <> ": ok")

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
      if Map.null (cmEntries m)
        then putStrLn "default"
        else mapM_ (TIO.putStrLn . fst) (Map.toAscList (cmEntries m))

    ("plan" : rest) ->
      case parseEntryFlag rest of
        Left err -> dieMsg (T.pack err)
        Right (mEntry, path : _) -> do
          checked <- compileFileEntry mEntry path
          TIO.putStr (renderPlan (lowerScript checked))
        Right (_, []) -> do
          hPutStrLn stderr "kline: plan requires a script path"
          hPutStrLn stderr usage
          exitWith (ExitFailure 100)

    ("run" : rest) ->
      case parseEntryFlag rest of
        Left err -> dieMsg (T.pack err)
        Right (mEntry, path : scriptRest) -> do
          checked <- compileFileEntry mEntry path
          code <- runPosix (map T.pack (stripLeadingDashDash scriptRest)) (lowerScript checked)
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
