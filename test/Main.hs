module Main (main) where

import Control.Monad (when)
import Data.ByteString.Char8 qualified as BS8
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, getCurrentDirectory, removeDirectoryRecursive, setCurrentDirectory)
import System.Environment (getExecutablePath)
import System.Exit (ExitCode (..), exitWith)
import System.FilePath (takeDirectory, (</>))
import System.IO (hFlush, hPutStrLn, stderr, stdout)
import System.Posix.Env (getEnv)
import System.Posix.Process (ProcessStatus (..), exitImmediately, forkProcess, getProcessID, getProcessStatus)
import System.Process (readProcessWithExitCode)

import System.Posix.Types (Fd (..))
import Props (PropOutcome (..), runPropertySuite)
import Kline
import Kline.Backend.Plan (planSha256, renderModulePlan, renderPlan, sha256Hex)
import Kline.Backend.Posix
  ( AuditEvent (..)
  , JobWaitStatus (..)
  , auditSessionClose
  , auditSessionReadEvents
  , pollJobPid
  , resumePosixJobBg
  , resumePosixJobFg
  , runPosix
  , runPosixAudited
  , runPosixForeground
  , spawnPosixJob
  , waitPosixJob
  )
import Kline.Backend.Sim (MockOS (..), SimMount (..), defaultMockOS, runSim)
import Kline.Backend.Verify
  ( CapDelta (..)
  , CapMount (..)
  , VerifySummary (..)
  , diffVerifySummaries
  , hasCapWidening
  , verify
  , verifyReport
  )
import Kline.Frontend.Check
  ( CheckEnv (..)
  , CheckedModule (..)
  , SecState (..)
  , VarKind (..)
  , checkModule
  , checkScript
  , initialEnv
  , registerDef
  , selectEntry
  )
import Kline.Frontend.Lower (lowerScript)
import Kline.Frontend.Meta (MetaVal (..), renderMetaJson, renderMetaKV)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (formatDiag)
import Kline.Hooks
  ( LoadedHook (..)
  , loadHookDir
  , loadHookFile
  , loadModuleFile
  , runStageWithHooks
  , selectHooks
  )
import Kline.Repl
  ( ExportMode (..)
  , ReplState (..)
  , ReplStepResult (..)
  , ScopeFrame (..)
  , cleanupReplState
  , defaultReplConfig
  , effectiveScopeCwd
  , formatPrompt
  , initReplState
  , renderExportScript
  , replEvalLine
  , resolveModuleSteps
  , stripTrailingBg
  , summarizeScopeTags
  )
import Kline.Repl.Complete
  ( CompletionResult (..)
  , LiveHint (..)
  , completePure
  , computeLiveHint
  , klineNamespaceCombinators
  , longestCommonPrefix
  )
import Kline.Repl.LineEdit
  ( charDisplayWidth
  , decodeHistoryLine
  , displayWidth
  , ebBackspace
  , ebCursor
  , ebDelete
  , ebEnd
  , ebHome
  , ebInsert
  , ebInsertText
  , ebKillToEnd
  , ebKillToStart
  , ebKillWordBack
  , ebLeft
  , ebRight
  , ebText
  , ebWordLeft
  , ebWordRight
  , emptyEditBuf
  , encodeHistoryLine
  , layoutCursorPos
  , sanitizePastedBytes
  , searchHistoryReverse
  )

-- ---------------------------------------------------------------------------
-- Tiny zero-dependency test runner

data TestResult = Pass !String | Skip !String !String | Fail !String !String

isNestedSandbox :: IO Bool
isNestedSandbox = do
  mStage <- getEnv "MAUR_STAGE"
  mFlag  <- getEnv "KLINE_IN_SANDBOX"
  pure (mStage == Just "check" || mFlag == Just "1" || mFlag == Just "true")

skipIfSandboxed :: Bool -> String -> IO TestResult -> IO TestResult
skipIfSandboxed True  name _   = pure (Skip name "nested sandbox")
skipIfSandboxed False _    act = act

skipSuiteIfSandboxed :: Bool -> String -> IO [TestResult] -> IO [TestResult]
skipSuiteIfSandboxed True  name _   = pure [Skip name "nested sandbox"]
skipSuiteIfSandboxed False _    act = act

-- | Locate the sibling @kline@ executable inside the active Cabal build dir
-- regardless of GHC version, host arch, or package version bump.
findKlineBin :: IO FilePath
findKlineBin = do
  exe <- getExecutablePath
  let pkgBuildDir = iterate takeDirectory exe !! 5
  pure (pkgBuildDir </> "x" </> "kline" </> "build" </> "kline" </> "kline")

assertEq :: (Eq a, Show a) => String -> a -> a -> IO TestResult
assertEq name expected actual
  | expected == actual = pure (Pass name)
  | otherwise =
      pure (Fail name ("expected:\n  " <> show expected <> "\ngot:\n  " <> show actual))

assertTrue :: String -> Bool -> String -> IO TestResult
assertTrue name True _    = pure (Pass name)
assertTrue name False msg = pure (Fail name msg)

compileSim :: Text -> [Text] -> MockOS -> Either Text (Int, MockOS)
compileSim src args os =
  case parseScript "<test>" src >>= checkScript of
    Left d  -> Left (formatDiag d)
    Right c -> Right (runSim os { simArgs = args } (lowerScript c))

expectCheckFail :: String -> Text -> Text -> IO TestResult
expectCheckFail name src needle =
  case parseScript "<test>" src >>= checkScript of
    Right _ -> pure (Fail name "expected compile-time error, but script passed check")
    Left d ->
      let msg = formatDiag d
      in if T.isInfixOf needle msg
           then pure (Pass name)
           else pure (Fail name ("expected error containing " <> show needle <> ", got:\n  " <> T.unpack msg))

-- ---------------------------------------------------------------------------
-- 1. Haskell eDSL Cont laws on Sim & Plan

testBranchVsSplice :: IO [TestResult]
testBranchVsSplice = do
  -- `branch` isolates child state: cd & envSet inside branch do NOT affect parent.
  let progBranch :: KlineTerm r => Kline 'Closed r Void
      progBranch = do
        _ <- branch
          (CondEq (lit "prod") (lit "prod"))
          (closed (cd (lit "/isolated") >> envSet "X" (lit "child") >> exit 0))
          (closed (exit 0))
        exec (lit "pwd") []
      (c1, os1) = runSim defaultMockOS (closed progBranch)

  -- `splice` applies open K->K prefix to parent continuation!
  let progSplice :: KlineTerm r => Kline 'Closed r Void
      progSplice = do
        splice
          (CondEq (lit "prod") (lit "prod"))
          (cd (lit "/spliced") >> envSet "X" (lit "parent"))
          (cd (lit "/other"))
        x <- envGet "X"
        exec (lit "echo") [arg x]
      (c2, os2) = runSim defaultMockOS (closed progSplice)

  sequence
    [ assertEq "branch exit code" 0 c1
    , assertEq "branch isolates child cwd" "/\n" (simStdout os1)
    , assertEq "branch isolates child env" Nothing (Map.lookup "X" (simEnv os1))
    , assertEq "splice exit code" 0 c2
    , assertEq "splice mutates continuation cwd" "/spliced" (simCwd os2)
    , assertEq "splice mutates continuation env" "parent\n" (simStdout os2)
    ]

testGuardAndDefer :: IO [TestResult]
testGuardAndDefer = do
  let progGuard :: KlineTerm r => Kline 'Closed r Void
      progGuard = do
        guard (closed (exec (lit "false") []))
        exec (lit "echo") [arg (lit "should-not-run")]
      (c1, os1) = runSim defaultMockOS (closed progGuard)

  let progDefer :: KlineTerm r => Kline 'Closed r Void
      progDefer = do
        defer (closed (exec (lit "echo") [arg (lit "cleaned-up")]))
        guard (closed (exec (lit "false") []))
        exec (lit "echo") [arg (lit "never")]
      (c2, os2) = runSim defaultMockOS (closed progDefer)

  sequence
    [ assertEq "guard aborts with child exit" 1 c1
    , assertEq "guard drops continuation" "" (simStdout os1)
    , assertEq "defer preserves failing exit code" 1 c2
    , assertEq "defer runs cleanup even after abort" "cleaned-up\n" (simStdout os2)
    ]

testEachMultiShotAndPipe :: IO [TestResult]
testEachMultiShotAndPipe = do
  let progEach :: KlineTerm r => Kline 'Closed r Void
      progEach = do
        item <- each (litList [lit "a", lit "b", lit "c"])
        cd item -- isolated per iteration!
        exec (lit "pwd") []
      (c1, os1) = runSim defaultMockOS (closed progEach)

  let progPipe :: KlineTerm r => Kline 'Closed r Void
      progPipe = pipeAll
        [ closed (exec (lit "printf") [arg (lit "foo\nbar\nbaz\n")])
        , closed (exec (lit "grep") [arg (lit "ba")])
        ]
      (c2, os2) = runSim defaultMockOS (closed progPipe)

  let progTryExec :: KlineTerm r => Kline 'Closed r Void
      progTryExec = do
        tryExec (closed (exec (lit "nonexistent-binary") []))
        exec (lit "echo") [arg (lit "fallback")]
      (c3, os3) = runSim defaultMockOS (closed progTryExec)

  let planTxt = renderPlan (closed progEach)

  sequence
    [ assertEq "each exit" 0 c1
    , assertEq "each invokes continuation N times" "a\nb\nc\n" (simStdout os1)
    , assertEq "each isolates per-iteration cwd" "/" (simCwd os1)
    , assertEq "pipeAll exit" 0 c2
    , assertEq "pipeAll wires stdout -> stdin" "bar\nbaz\n" (simStdout os2)
    , assertEq "tryExec falls back on ENOENT" (0, "fallback\n") (c3, simStdout os3)
    , assertTrue "plan renders each continuation" (T.isInfixOf "each item0 in [a, b, c]" planTxt) (T.unpack planTxt)
    ]

-- ---------------------------------------------------------------------------
-- 2. .kl Frontend: Lexical Hygiene, Static Checking & Lowering

testFrontendHygieneAndSemantics :: IO [TestResult]
testFrontendHygieneAndSemantics = do
  -- Inner `let` shadows outer `let` (fixing execline's reverse shadowing!),
  -- and untrusted `$A` containing literal "$B" is NEVER re-expanded into $B!
  let hygieneSrc = T.unlines
        [ "let {"
        , "  X = \"outer\""
        , "  X = \"inner\""
        , "  UNTRUSTED = env.get TAINT"
        , "  SECRET = \"top-secret\""
        , "  RAW = '$SECRET literally'"
        , "}"
        , "echo $X $UNTRUSTED $RAW"
        ]
      os0 = defaultMockOS { simEnv = Map.singleton "TAINT" "$SECRET" }

  -- Non-recursive `def` + `splice` + `or` + `env.take` + `@args`
  let fullSrc = T.unlines
        [ "def get_tag {"
        , "  or { false } { echo \"v1\" }"
        , "}"
        , "let {"
        , "  TAG = capture { get_tag }"
        , "  TOK = env.take SECRET"
        , "}"
        , "splice $TAG == \"v1\" {"
        , "  env.set MODE \"release\""
        , "} else {"
        , "  env.set MODE \"debug\""
        , "}"
        , "let { M = env.get MODE }"
        , "echo $TAG $TOK $M @args"
        ]
      os1 = defaultMockOS { simEnv = Map.singleton "SECRET" "s3cr3t" }

  let r1 = case compileSim hygieneSrc [] os0 of
        Left e         -> Fail "hygiene script compiled" (T.unpack e)
        Right (c, os)  ->
          if c == 0 && simStdout os == "inner $SECRET $SECRET literally\n"
            then Pass "hygiene: inner shadows outer & zero serial cross-injection"
            else Fail "hygiene" ("got code=" <> show c <> " out=" <> show (simStdout os))

  let r2 = case compileSim fullSrc ["arg1", "arg 2"] os1 of
        Left e         -> Fail "full .kl script compiled" (T.unpack e)
        Right (c, os)  ->
          if c == 0
             && simStdout os == "v1 s3cr3t release arg1 arg 2\n"
             && Map.lookup "SECRET" (simEnv os) == Nothing
            then Pass "full .kl: def + or + capture + env.take + splice + @args"
            else Fail "full .kl" ("got code=" <> show c <> " out=" <> show (simStdout os) <> " env=" <> show (simEnv os))

  pure [r1, r2]

testStaticErrors :: IO [TestResult]
testStaticErrors = sequence
  [ expectCheckFail "rejects unbound $var"
      "echo $NOPE"
      "unbound variable '$NOPE'"
  , expectCheckFail "rejects @list in scalar position"
      "fs.cd @args\necho hi"
      "cannot be used where a scalar value is required"
  , expectCheckFail "rejects $scalar in list position"
      "let { X = \"a\" }\nfor i in $X { echo $i }"
      "cannot be used where a list is required"
  , expectCheckFail "rejects non-final bare external command"
      "mkdir -p /tmp/x\necho done"
      "non-final external command"
  , expectCheckFail "rejects dead code after exec"
      "exec echo hi\necho dead"
      "unreachable statement after terminal 'exec'"
  , expectCheckFail "rejects exec inside splice (safe ifthenelse -s)"
      "splice \"a\" == \"a\" { exec echo boom }\necho ok"
      "'exec' is a terminal action and cannot appear inside an open prefix"
  , expectCheckFail "rejects recursive def cycle"
      "def a { b }\ndef b { a }\na"
      "recursive def cycle"
  , expectCheckFail "rejects jobs=0"
      "for x in [\"a\"] jobs=0 { echo $x }"
      "'jobs' must be >= 1"
  , expectCheckFail "typestate: rejects sec.landlock without sec.no_new_privs"
      "sec.landlock { ro /usr }\necho ok"
      "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first"
  , expectCheckFail "typestate: rejects sec.landlock when only one splice branch sets no_new_privs"
      "splice \"a\" == \"a\" { sec.no_new_privs } else { env.set X 1 }\nsec.landlock { ro /usr }\necho ok"
      "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first"
  , expectCheckFail "typestate: child no_new_privs does not leak to parent"
      "guard { sec.no_new_privs; exit 0 }\nsec.landlock { ro /usr }\necho ok"
      "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first"
  , expectCheckFail "typestate: rejects sec.seccomp without sec.no_new_privs"
      "sec.seccomp profile=hardened\necho ok"
      "typestate error: 'sec.seccomp' requires 'sec.no_new_privs' first"
  , expectCheckFail "typestate: rejects sec.cap_drop after sec.uidgid"
      "sec.uidgid user=1000 group=1000\nsec.cap_drop all\necho ok"
      "typestate error: 'sec.cap_drop' cannot appear after 'sec.uidgid'"
  , expectCheckFail "typestate: rejects privileged port <1024 after sec.uidgid"
      "sec.uidgid user=1000 group=1000\nfd.listen_tcp 3 \"0.0.0.0:80\"\necho ok"
      "typestate error: 'fd.listen_tcp' on privileged port <1024"
  , expectCheckFail "typestate: rejects non-user ns.unshare after sec.uidgid"
      "sec.uidgid user=1000 group=1000\nns.unshare net\necho ok"
      "typestate error: unprivileged 'ns.unshare' requires including 'user' namespace"
  , expectCheckFail "typestate: rejects ns.hostname after sec.uidgid without uts ns"
      "sec.uidgid user=1000 group=1000\nns.hostname \"box\"\necho ok"
      "typestate error: 'ns.hostname' after 'sec.uidgid' requires 'ns.unshare ... uts'"
  , expectCheckFail "typestate: rejects sec.cap_drop when one splice branch calls sec.uidgid"
      "splice \"a\" == \"a\" { sec.uidgid user=1000 group=1000 } else { env.set X 1 }\nsec.cap_drop all\necho ok"
      "typestate error: 'sec.cap_drop' cannot appear after 'sec.uidgid'"
  , expectCheckFail "splice match: rejects exec inside an arm"
      "splice match \"a\" { \"a\" { exec echo boom } _ { env.set X 1 } }\necho ok"
      "'exec' is a terminal action and cannot appear inside an open prefix"
  , expectCheckFail "match: rejects unreachable arm after wildcard '_'"
      "match \"a\" { _ { echo def } \"a\" { echo late } }"
      "unreachable match arm after wildcard '_'"
  , expectCheckFail "typestate: splice match without '_' does not guarantee no_new_privs"
      "splice match \"a\" { \"a\" { sec.no_new_privs } \"b\" { sec.no_new_privs } }\nsec.landlock { ro /etc }\necho ok"
      "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first"
  , expectCheckFail "typestate: splice match rejects cap_drop if any arm calls sec.uidgid"
      "splice match \"a\" { \"a\" { env.set X 1 } \"b\" { sec.uidgid user=1000 group=1000 } _ { env.set X 2 } }\nsec.cap_drop all\necho ok"
      "typestate error: 'sec.cap_drop' cannot appear after 'sec.uidgid'"
  ]

testMatchAndSpliceMatch :: IO [TestResult]
testMatchAndSpliceMatch = do
  -- 1. `splice match` mutates parent continuation, supports `|` multi-patterns,
  --    and guarantees `sec.no_new_privs` when ALL arms (including `_`) set it!
  let smSrc = T.unlines
        [ "let { MODE = env.get MODE default=\"dev\" }"
        , "splice match $MODE {"
        , "  \"prod\" | \"production\" {"
        , "    env.set LOG_LEVEL \"warn\""
        , "    fs.cd /srv/prod"
        , "    sec.no_new_privs"
        , "  }"
        , "  \"staging\" {"
        , "    env.set LOG_LEVEL \"info\""
        , "    fs.cd /srv/staging"
        , "    sec.no_new_privs"
        , "  }"
        , "  _ {"
        , "    env.set LOG_LEVEL \"debug\""
        , "    fs.cd /srv/dev"
        , "    sec.no_new_privs"
        , "  }"
        , "}"
        , "sec.landlock { ro /etc }"
        , "let { L = env.get LOG_LEVEL; D = fs.cwd }"
        , "match $MODE {"
        , "  \"prod\" | \"production\" { echo \"prod:$L:$D\" }"
        , "  \"staging\"             { echo \"stg:$L:$D\" }"
        , "  _                     { echo \"other:$L:$D\" }"
        , "}"
        ]
      runMode m = compileSim smSrc [] defaultMockOS { simEnv = Map.singleton "MODE" m }

  let rProd = case runMode "production" of
        Right (0, os) | simStdout os == "prod:warn:/srv/prod\n" && simNoNewPrivs os ->
          Pass "splice match + match: multi-pattern '|' arm & n-ary typestate join"
        other -> Fail "splice match production" (show (fmap (\(c, o) -> (c, simStdout o)) other))

      rStg = case runMode "staging" of
        Right (0, os) | simStdout os == "stg:info:/srv/staging\n" ->
          Pass "splice match + match: middle arm dispatch"
        other -> Fail "splice match staging" (show (fmap (\(c, o) -> (c, simStdout o)) other))

      rDef = case runMode "local" of
        Right (0, os) | simStdout os == "other:debug:/srv/dev\n" ->
          Pass "splice match + match: wildcard '_' arm dispatch"
        other -> Fail "splice match wildcard" (show (fmap (\(c, o) -> (c, simStdout o)) other))

  -- 2. Non-tail `match` isolates child state (cd/envSet don't leak to parent)
  let nonTailMatch = T.unlines
        [ "match \"hit\" {"
        , "  \"hit\" { fs.cd /isolated; env.set LEAK \"no\"; exit 0 }"
        , "  _     { exit 1 }"
        , "}"
        , "pwd"
        ]
      rIsolated = case compileSim nonTailMatch [] defaultMockOS of
        Right (0, os) | simStdout os == "/\n" && Map.lookup "LEAK" (simEnv os) == Nothing ->
          Pass "non-tail match isolates child cwd and env"
        other -> Fail "non-tail match isolation" (show (fmap (\(c, o) -> (c, simStdout o)) other))

  -- 3. `else splice` chaining on binary splice
  let chainSplice = T.unlines
        [ "let { K = env.get K default=\"b\" }"
        , "splice $K == \"a\" { env.set OUT \"A\" } else splice $K == \"b\" { env.set OUT \"B\" } else { env.set OUT \"C\" }"
        , "let { O = env.get OUT }"
        , "echo $O"
        ]
      rElseSplice = case compileSim chainSplice [] defaultMockOS of
        Right (0, os) | simStdout os == "B\n" ->
          Pass "else splice chains open K -> K prefixes"
        other -> Fail "else splice" (show (fmap (\(c, o) -> (c, simStdout o)) other))

  -- 4. Plan rendering for splice match & match
  let rPlan = case parseScript "<match-plan>" smSrc >>= checkScript of
        Left d -> Fail "match plan check" (T.unpack (formatDiag d))
        Right checked ->
          let txt = renderPlan (lowerScript checked)
          in if T.isInfixOf "splice match" txt
                && T.isInfixOf "prod | production {" txt
                && T.isInfixOf "match $v0 {" txt
               then Pass "plan renders splice match and match cleanly"
               else Fail "match plan" (T.unpack txt)

  -- 5. Live POSIX test of splice match + match + real Landlock!
  p <- getProcessID
  let tmpDir = "/tmp/kline-match-" <> show p
  createDirectoryIfMissing True tmpDir
  let outFile = tmpDir </> "match.txt"
      posixMatchSrc = T.unlines
        [ "let { TIER = env.get TIER default=\"staging\" }"
        , "splice match $TIER {"
        , "  \"prod\" | \"production\" { env.set LVL \"warn\";  sec.rlimit core=0; sec.no_new_privs }"
        , "  \"staging\"             { env.set LVL \"info\";  sec.rlimit core=0; sec.no_new_privs }"
        , "  _                     { env.set LVL \"debug\"; sec.rlimit core=0; sec.no_new_privs }"
        , "}"
        , "sec.landlock { ro /etc; rx /usr /lib /lib64 /bin; rw \"" <> T.pack tmpDir <> "\" /dev/null }"
        , "let { LVL = env.get LVL }"
        , "fd.redir 1 > \"" <> T.pack outFile <> "\""
        , "match $TIER {"
        , "  \"prod\" | \"production\" { printf \"P:%s\" $LVL }"
        , "  \"staging\"             { printf \"S:%s\" $LVL }"
        , "  _                     { printf \"D:%s\" $LVL }"
        , "}"
        ]
  rPosix <- case parseScript "<posix-match>" posixMatchSrc >>= checkScript of
    Left d -> pure (Fail "posix match check" (T.unpack (formatDiag d)))
    Right checked -> do
      hFlush stdout >> hFlush stderr
      cp <- forkProcess $ do
        c <- runPosix [] (lowerScript checked)
        exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
      mstat <- getProcessStatus True False cp
      got <- readFile outFile
      case mstat of
        Just (Exited ExitSuccess) | got == "S:info" ->
          pure (Pass "linux posix: splice match + Landlock typestate + tail match")
        _ -> pure (Fail "posix match" ("status=" <> show mstat <> " got=" <> show got))
  removeDirectoryRecursive tmpDir

  pure [rProd, rStg, rDef, rIsolated, rElseSplice, rPlan, rPosix]

testSliceASimAndTypestate :: IO [TestResult]
testSliceASimAndTypestate = do
  -- Both splice branches setting no_new_privs satisfies typestate join!
  let bothBranches = T.unlines
        [ "splice \"a\" == \"a\" { sec.no_new_privs; env.set B 1 } else { sec.no_new_privs; env.set B 2 }"
        , "sec.landlock { ro /etc }"
        , "sec.rlimit nofile=128 as=256MiB core=0 cpu=10s"
        , "proc.subreaper"
        , "proc.pdeathsig TERM"
        , "fd.lock 3 exclusive nonblock=true"
        , "echo ok"
        ]
  let rJoin = case compileSim bothBranches [] defaultMockOS of
        Left e -> Fail "typestate splice join" (T.unpack e)
        Right (c, os) ->
          if c == 0
             && simNoNewPrivs os
             && simSubreaper os
             && simPdeathsig os == Just SigTerm
             && Map.lookup RlimNofile (simRlimits os) == Just 128
             && Map.lookup RlimAs (simRlimits os) == Just (256 * 1024 * 1024)
             && Map.lookup (Fd 3) (simLockedFds os) == Just LockExclusive
            then Pass "sim + typestate: splice join, rlimit units, subreaper, pdeathsig, fd.lock"
            else Fail "sim + typestate" ("code=" <> show c <> " rlimits=" <> show (simRlimits os))

  -- Sim Landlock path enforcement: allowed ro read succeeds, blocked path denied, ro write denied!
  let llReadOk = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock { ro /allowed }"
        , "fd.redir 0 < /allowed/a.txt"
        , "cat"
        ]
      llReadDeny = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock { ro /allowed }"
        , "fd.redir 0 < /secret/b.txt"
        , "cat"
        ]
      llWriteDeny = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock { ro /allowed }"
        , "fd.redir 1 > /allowed/out.txt"
        , "echo hi"
        ]
      osFiles = defaultMockOS
        { simFiles = Map.fromList [("/allowed/a.txt", "safe\n"), ("/secret/b.txt", "secret\n")] }

  let rLl1 = case compileSim llReadOk [] osFiles of
        Right (0, os) | simStdout os == "safe\n" -> Pass "sim landlock: allows read under ro root"
        other -> Fail "sim landlock read ok" (show (fmap fst other))
      rLl2 = case compileSim llReadDeny [] osFiles of
        Right (111, _) -> Pass "sim landlock: denies read outside ro root"
        other -> Fail "sim landlock read deny" (show (fmap fst other))
      rLl3 = case compileSim llWriteDeny [] osFiles of
        Right (111, _) -> Pass "sim landlock: denies write under ro root"
        other -> Fail "sim landlock write deny" (show (fmap fst other))

  -- Parent no_new_privs inherited by child block!
  let childInherits = T.unlines
        [ "sec.no_new_privs"
        , "guard { sec.landlock { ro /allowed; scope signals }; exit 0 }"
        , "echo parent-ok"
        ]
      rInherit = case compileSim childInherits [] osFiles of
        Right (0, os) | simStdout os == "parent-ok\n" && null (simLandlock os) ->
          Pass "typestate + sim: child inherits no_new_privs without leaking landlock to parent"
        other -> Fail "child inherits no_new_privs" (show (fmap fst other))

  pure [rJoin, rLl1, rLl2, rLl3, rInherit]

testSliceBSimAndTypestate :: IO [TestResult]
testSliceBSimAndTypestate = do
  -- Full valid privileged-to-sandboxed flow:
  -- pre-bind port 80 & unix socket -> keep NET_BIND_SERVICE -> uidgid -> user+uts unshare -> hostname -> no_new_privs -> seccomp -> cgroup + defer cgroup_kill!
  let validFlow = T.unlines
        [ "fd.listen_tcp 3 \"0.0.0.0:80\""
        , "fd.listen_unix 4 \"/run/app.sock\""
        , "sec.cap_drop all keep=[NET_BIND_SERVICE]"
        , "sec.uidgid user=1000 group=1000"
        , "fd.listen_tcp 5 \"0.0.0.0:443\""
        , "ns.unshare user net uts"
        , "ns.hostname \"kline-sandbox\""
        , "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "proc.cgroup \"/sys/fs/cgroup/kline-job\""
        , "defer { proc.cgroup_kill \"/sys/fs/cgroup/kline-job\"; exit 0 }"
        , "echo ok"
        ]
  let rSim = case compileSim validFlow [] defaultMockOS of
        Left e -> Fail "slice B sim full flow" (T.unpack e)
        Right (c, os) ->
          if c == 0
             && simStdout os == "ok\n"
             && simUidGid os == Just ("1000", "1000")
             && simKeptCaps os == Just [CapNetBindService]
             && simSeccomp os == [SeccompByProfile SeccompHardened]
             && simNamespaces os == [NsUser, NsNet, NsUts]
             && simHostname os == "kline-sandbox"
             && simCgroup os == Just "/sys/fs/cgroup/kline-job"
             && simCgroupKills os == ["/sys/fs/cgroup/kline-job"]
             && Map.lookup (Fd 3) (simFds os) == Just "tcp://0.0.0.0:80"
             && Map.lookup (Fd 4) (simFds os) == Just "unix:///run/app.sock"
            then Pass "slice B sim + typestate: pre-bind, cap_drop, uidgid, unshare, hostname, seccomp, cgroup"
            else Fail "slice B sim" ("code=" <> show c <> " uid=" <> show (simUidGid os) <> " cgKills=" <> show (simCgroupKills os))

  let rPlan = case parseScript "<sliceb-plan>" validFlow >>= checkScript of
        Left d -> Fail "slice B plan check" (T.unpack (formatDiag d))
        Right checked ->
          let txt = renderPlan (lowerScript checked)
          in if T.isInfixOf "sec.seccomp profile=hardened" txt
                && T.isInfixOf "ns.unshare user net uts" txt
                && T.isInfixOf "proc.cgroup_kill" txt
               then Pass "slice B plan renders seccomp, unshare, and cgroup_kill"
               else Fail "slice B plan" (T.unpack txt)

  pure [rSim, rPlan]

-- ---------------------------------------------------------------------------
-- 3. Real POSIX integration tests (via runPosix on actual Linux syscalls!)

testPosixIntegration :: IO [TestResult]
testPosixIntegration = do
  p <- getProcessID
  let tmpDir = "/tmp/kline-test-" <> show p
  createDirectoryIfMissing True tmpDir
  let outFile = tmpDir </> "out.txt"
      envFile = tmpDir </> "app.env"
  writeFile envFile "LOADED_KEY=from-envfile\n# comment\nQUOTED=\"hello world\"\n"

  let posixSrc = T.unlines
        [ "env.load \"" <> T.pack envFile <> "\""
        , "let {"
        , "  V = env.get LOADED_KEY"
        , "  Q = env.get QUOTED"
        , "  CAP = capture {"
        , "    fd.heredoc 0 \"line1\\nline2\\n\""
        , "    pipe { cat } { grep \"line2\" }"
        , "  }"
        , "}"
        , "splice $V == \"from-envfile\" {"
        , "  env.set SPLICED \"yes\""
        , "} else {"
        , "  env.set SPLICED \"no\""
        , "}"
        , "let { S = env.get SPLICED }"
        , "fd.redir 1 > \"" <> T.pack outFile <> "\""
        , "try_exec { /nonexistent/kline/binary }"
        , "chain /usr/bin/env KLINE_CHAIN=ok"
        , "run printf \"%s|%s|%s|%s\\n\" $V $Q $CAP $S"
        , "for item in [\"x\", \"y\"] jobs=2 {"
        , "  echo \"item=$item\""
        , "}"
        ]

  let runPosixIsolated args prog = do
        hFlush stdout
        hFlush stderr
        childPid <- forkProcess $ do
          c <- runPosix args prog
          exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
        mstat <- getProcessStatus True False childPid
        pure $ case mstat of
          Just (Exited ExitSuccess)     -> 0
          Just (Exited (ExitFailure c)) -> c
          _                             -> 111

  r <- case parseScript "<posix-test>" posixSrc >>= checkScript of
    Left d -> pure (Fail "posix script parse/check" (T.unpack (formatDiag d)))
    Right checked -> do
      code <- runPosixIsolated [] (lowerScript checked)
      contents <- readFile outFile
      let ls = lines contents
          okFirst = "from-envfile|hello world|line2|yes" `elem` ls
          okX     = "item=x" `elem` ls
          okY     = "item=y" `elem` ls
      if code == 0 && okFirst && okX && okY
        then pure (Pass "posix integration: env.load + memfd heredoc + pipe + capture + splice + fd.redir + try_exec + for jobs=2")
        else pure (Fail "posix integration" ("code=" <> show code <> " contents=" <> show contents))

  -- Also test `chain` + terminal `exec` inside a forked process (real execve vanishes!)
  let chainSrc = T.unlines
        [ "fd.redir 1 > \"" <> T.pack (tmpDir </> "chain.txt") <> "\""
        , "chain /usr/bin/env CHAINED_VAR=42"
        , "/bin/sh -c 'printf %s \"$CHAINED_VAR\"'"
        ]
  rChain <- case parseScript "<chain-test>" chainSrc >>= checkScript of
    Left d -> pure (Fail "posix chain parse/check" (T.unpack (formatDiag d)))
    Right checked -> do
      code <- runPosixIsolated [] (lowerScript checked)
      cOut <- readFile (tmpDir </> "chain.txt")
      assertEq "posix chain + real execve handoff" (0, "42") (code, cOut)

  removeDirectoryRecursive tmpDir
  pure [r, rChain]

testPosixSliceA :: IO [TestResult]
testPosixSliceA = do
  p <- getProcessID
  let tmpDir     = "/tmp/kline-slicea-" <> show p
      allowedDir = tmpDir </> "allowed"
      secretDir  = tmpDir </> "secret"
      outDir     = tmpDir </> "out"
  createDirectoryIfMissing True allowedDir
  createDirectoryIfMissing True secretDir
  createDirectoryIfMissing True outDir
  writeFile (allowedDir </> "ok.txt") "allowed-content"
  writeFile (secretDir </> "nope.txt") "secret-content"
  writeFile (tmpDir </> "lockfile") ""

  let runIso prog = do
        hFlush stdout
        hFlush stderr
        childPid <- forkProcess $ do
          c <- runPosix [] prog
          exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
        mstat <- getProcessStatus True False childPid
        pure $ case mstat of
          Just (Exited ExitSuccess)     -> 0
          Just (Exited (ExitFailure c)) -> c
          _                             -> 111

      runKl src = case parseScript "<slicea>" src >>= checkScript of
        Left d  -> pure (Left (formatDiag d))
        Right c -> Right <$> runIso (lowerScript c)

  -- 1. Real Linux Landlock sandbox enforcement (allow ro read, block secret read & ro write)
  let llOut = outDir </> "ll.txt"
      llSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock {"
        , "  ro \"" <> T.pack allowedDir <> "\" /etc"
        , "  rx /usr /lib /lib64 /bin"
        , "  rw \"" <> T.pack outDir <> "\" /dev/null"
        , "  scope signals abstract_unix"
        , "}"
        , "let {"
        , "  OK = capture { cat \"" <> T.pack (allowedDir </> "ok.txt") <> "\" }"
        , "}"
        , "try SECRET_RC = { fd.redir 2 > /dev/null; cat \"" <> T.pack (secretDir </> "nope.txt") <> "\" }"
        , "try WRITE_RC  = { fd.redir 2 > /dev/null; /bin/sh -c 'echo x > \"" <> T.pack (allowedDir </> "new.txt") <> "\"' }"
        , "fd.redir 1 > \"" <> T.pack llOut <> "\""
        , "printf \"%s|%s|%s\" $OK $SECRET_RC $WRITE_RC"
        ]
  rLandlock <- do
    res <- runKl llSrc
    case res of
      Left e -> pure (Fail "linux landlock real enforcement" (T.unpack e))
      Right 0 -> do
        got <- readFile llOut
        let parts = T.splitOn "|" (T.pack got)
        case parts of
          ["allowed-content", "1", wRc] | wRc /= "0" && wRc /= "111" ->
            pure (Pass "linux landlock: allowed ro read, kernel blocked secret read & ro write")
          _ -> pure (Fail "linux landlock" ("unexpected output: " <> show got))
      Right c -> pure (Fail "linux landlock" ("exit code " <> show c))

  -- 1b. Real Linux Landlock network restriction (`net none` blocks TCP bind!)
  let llNetSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock { net none }"
        , "guard ! { fd.redir 2 > /dev/null; python3 -c 'import socket; s=socket.socket(); s.bind((\"127.0.0.1\", 0))' }"
        , "exit 0"
        ]
  rLandlockNet <- do
    res <- runKl llNetSrc
    case res of
      Right 0 -> pure (Pass "linux landlock net: 'net none' blocks TCP bind at kernel level")
      other   -> pure (Fail "linux landlock net" (show other))

  -- 2. Real sealed memfd immutability (F_SEAL_WRITE blocks writes to heredoc fd!)
  let sealSrc = T.unlines
        [ "fd.heredoc 3 \"immutable-data\""
        , "let { GOT = capture { fd.copy 0 <- 3; cat } }"
        , "guard { if $GOT == \"immutable-data\" { exit 0 } else { exit 1 } }"
        , "guard ! { fd.redir 2 > /dev/null; /bin/sh -c 'echo tamper >&3' }"
        , "exit 0"
        ]
  rSeal <- do
    res <- runKl sealSrc
    case res of
      Right 0 -> pure (Pass "linux sealed memfd: readable and kernel blocks write (F_SEAL_WRITE)")
      other   -> pure (Fail "linux sealed memfd" (show other))

  -- 3. Real flock contention (exclusive lock blocks nonblock exclusive child)
  let lockPath = tmpDir </> "lockfile"
      lockSrc = T.unlines
        [ "fd.open 3 rw \"" <> T.pack lockPath <> "\""
        , "fd.lock 3 exclusive"
        , "guard ! { fd.redir 2 > /dev/null; fd.open 4 rw \"" <> T.pack lockPath <> "\"; fd.lock 4 exclusive nonblock=true; exit 0 }"
        , "exit 0"
        ]
  rLock <- do
    res <- runKl lockSrc
    case res of
      Right 0 -> pure (Pass "linux fd.lock: exclusive flock blocks nonblock contending child")
      other   -> pure (Fail "linux fd.lock" (show other))

  -- 4. Real rlimit enforcement (nofile=64, core=0)
  let rlimOut = outDir </> "rlim.txt"
      rlimSrc = T.unlines
        [ "sec.rlimit nofile=64 core=0"
        , "fd.redir 1 > \"" <> T.pack rlimOut <> "\""
        , "/bin/sh -c 'printf \"%s|%s\" \"$(ulimit -n)\" \"$(ulimit -c)\"'"
        ]
  rRlim <- do
    res <- runKl rlimSrc
    case res of
      Right 0 -> do
        got <- readFile rlimOut
        assertEq "linux sec.rlimit applies nofile=64 and core=0" "64|0" got
      other -> pure (Fail "linux sec.rlimit" (show other))

  -- 5. Real pidfd + poll() timeout (kills slow child with exit 124; fast child returns 0)
  let toFailSrc = "timeout 120ms sig=KILL { sleep 10 }"
      toOkSrc   = "timeout 2s { true }"
  rToFail <- do
    res <- runKl toFailSrc
    assertEq "linux pidfd timeout terminates slow child with 124" (Right 124) res
  rToOk <- do
    res <- runKl toOkSrc
    assertEq "linux pidfd timeout returns 0 for fast child" (Right 0) res

  -- 6. Real proc.subreaper + proc.pdeathsig + NoNewPrivs in /proc/self/status
  let procOut = outDir </> "proc.txt"
      procSrc = T.unlines
        [ "proc.subreaper"
        , "proc.pdeathsig TERM"
        , "sec.no_new_privs"
        , "fd.redir 1 > \"" <> T.pack procOut <> "\""
        , "pipe { cat /proc/self/status } { grep \"NoNewPrivs\" }"
        ]
  rProc <- do
    res <- runKl procSrc
    case res of
      Right 0 -> do
        got <- T.strip . T.pack <$> readFile procOut
        assertTrue "linux proc.subreaper + pdeathsig + NoNewPrivs:1"
          (T.isSuffixOf "1" got) (T.unpack got)
      other -> pure (Fail "linux proc attrs" (show other))

  removeDirectoryRecursive tmpDir
  pure [rLandlock, rLandlockNet, rSeal, rLock, rRlim, rToFail, rToOk, rProc]

testPosixSliceB :: IO [TestResult]
testPosixSliceB = do
  p <- getProcessID
  let tmpDir = "/tmp/kline-sliceb-" <> show p
  createDirectoryIfMissing True tmpDir

  let runIso prog = do
        hFlush stdout
        hFlush stderr
        childPid <- forkProcess $ do
          c <- runPosix [] prog
          exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
        mstat <- getProcessStatus True False childPid
        pure $ case mstat of
          Just (Exited ExitSuccess)     -> 0
          Just (Exited (ExitFailure c)) -> c
          _                             -> 111

      runKl src = case parseScript "<sliceb>" src >>= checkScript of
        Left d  -> pure (Left (formatDiag d))
        Right c -> Right <$> runIso (lowerScript c)

  -- 1. Real rootless user + net + uts namespaces + hostname!
  let nsOut = tmpDir </> "ns.txt"
      nsSrc = T.unlines
        [ "ns.unshare user net uts"
        , "ns.hostname \"kline-box\""
        , "let {"
        , "  UID  = capture { id -u }"
        , "  HOST = capture { hostname }"
        , "}"
        , "fd.redir 1 > \"" <> T.pack nsOut <> "\""
        , "printf \"%s|%s\" $UID $HOST"
        ]
  rNs <- do
    res <- runKl nsSrc
    case res of
      Right 0 -> do
        got <- readFile nsOut
        assertEq "linux rootless ns.unshare user+net+uts + ns.hostname" "0|kline-box" got
      other -> pure (Fail "linux ns.unshare" (show other))

  -- 2. Real capability handoff: pre-bind TCP socket on fd 3 BEFORE Landlock `net none`!
  let tcpOut = tmpDir </> "tcp.txt"
      tcpSrc = T.unlines
        [ "fd.listen_tcp 3 \"127.0.0.1:0\""
        , "sec.no_new_privs"
        , "sec.landlock { net none }"
        , "fd.redir 1 > \"" <> T.pack tcpOut <> "\""
        , "python3 -c 'import socket, errno; s=socket.fromfd(3, socket.AF_INET, socket.SOCK_STREAM); ip, port = s.getsockname(); ok_listen = s.getsockopt(socket.SOL_SOCKET, socket.SO_ACCEPTCONN); s2=socket.socket(); blocked=False\ntry:\n s2.bind((\"127.0.0.1\", 0))\nexcept PermissionError:\n blocked=True\nprint(f\"{ip}:{port>0}:{ok_listen}:{blocked}\", end=\"\")'"
        ]
  rTcp <- do
    res <- runKl tcpSrc
    case res of
      Right 0 -> do
        got <- readFile tcpOut
        assertEq "linux fd.listen_tcp pre-bind survives Landlock net none while new bind is blocked" "127.0.0.1:True:1:True" got
      other -> pure (Fail "linux fd.listen_tcp + landlock" (show other))

  -- 3. Real UNIX socket activation: pre-bind on fd 4, connect + accept round-trip!
  let sockPath = tmpDir </> "app.sock"
      unixOut  = tmpDir </> "unix.txt"
      unixSrc  = T.unlines
        [ "fd.listen_unix 4 \"" <> T.pack sockPath <> "\""
        , "fd.redir 1 > \"" <> T.pack unixOut <> "\""
        , "python3 -c 'import socket; srv=socket.fromfd(4, socket.AF_UNIX, socket.SOCK_STREAM); cli=socket.socket(socket.AF_UNIX, socket.SOCK_STREAM); cli.connect(\"" <> T.pack sockPath <> "\"); conn,_=srv.accept(); cli.sendall(b\"ping\"); print(conn.recv(4).decode(), end=\"\")'"
        ]
  rUnix <- do
    res <- runKl unixSrc
    case res of
      Right 0 -> do
        got <- readFile unixOut
        assertEq "linux fd.listen_unix accepts client connection on pre-bound fd" "ping" got
      other -> pure (Fail "linux fd.listen_unix" (show other))

  -- 4. Real seccomp cBPF enforcement (`profile=hardened` blocks ptrace & io_uring_setup with EPERM!)
  let scOut = tmpDir </> "seccomp.txt"
      scSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "fd.redir 1 > \"" <> T.pack scOut <> "\""
        , "python3 -c 'import ctypes, errno; libc=ctypes.CDLL(\"libc.so.6\", use_errno=True); rc1=libc.syscall(101, 0, 0, 0, 0); e1=ctypes.get_errno(); rc2=libc.syscall(425, 1, 0); e2=ctypes.get_errno(); status=[l for l in open(\"/proc/self/status\") if l.startswith(\"Seccomp:\")][0].strip(); print(f\"{rc1}:{e1==errno.EPERM}|{rc2}:{e2==errno.EPERM}|{status}\", end=\"\")'"
        ]
  rSeccomp <- do
    res <- runKl scSrc
    case res of
      Right 0 -> do
        got <- readFile scOut
        assertEq "linux sec.seccomp hardened blocks ptrace & io_uring with EPERM (Seccomp: 2)" "-1:True|-1:True|Seccomp:\t2" got
      other -> pure (Fail "linux sec.seccomp" (show other))

  -- 5. Real `sec.cap_drop all` inside a rootless user namespace (drops full userns CapEff to 0!)
  let capOut = tmpDir </> "cap.txt"
      capSrc = T.unlines
        [ "ns.unshare user"
        , "sec.cap_drop all"
        , "fd.redir 1 > \"" <> T.pack capOut <> "\""
        , "pipe { cat /proc/self/status } { grep \"CapEff\" }"
        ]
  rCap <- do
    res <- runKl capSrc
    case res of
      Right 0 -> do
        got <- T.strip . T.pack <$> readFile capOut
        assertEq "linux sec.cap_drop all zeroes CapEff in rootless userns" "CapEff:\t0000000000000000" got
      other -> pure (Fail "linux sec.cap_drop" (show other))

  removeDirectoryRecursive tmpDir
  pure [rNs, rTcp, rUnix, rSeccomp, rCap]

-- ---------------------------------------------------------------------------
-- 4. Rootless mounts, static meta, multi-entry recipes, include & Kline.Hooks

testMountsAndTypestate :: Bool -> IO [TestResult]
testMountsAndTypestate inSandbox = do
  -- Static typestate rejections
  rTmpfsNeedNs <- expectCheckFail "typestate rejects ns.tmpfs without ns.unshare mount"
    "ns.tmpfs /work size=16MiB\nexit 0\n"
    "requires 'ns.unshare ... mount' first"

  rBindRoNeedNs <- expectCheckFail "typestate rejects ns.bind_ro without ns.unshare mount"
    "ns.unshare user net\nns.bind_ro /src /dst\nexit 0\n"
    "requires 'ns.unshare ... mount' first"

  rBindRwNeedNs <- expectCheckFail "typestate rejects ns.bind_rw without ns.unshare mount"
    "ns.bind_rw /src /dst\nexit 0\n"
    "requires 'ns.unshare ... mount' first"

  rSplicePartialMount <- expectCheckFail "typestate rejects ns.tmpfs when only one splice branch unshares mount"
    (T.unlines
      [ "let { M = \"1\" }"
      , "splice $M == \"1\" {"
      , "  ns.unshare user mount"
      , "} else {"
      , "  ns.unshare user"
      , "}"
      , "ns.tmpfs /work"
      , "exit 0"
      ])
    "requires 'ns.unshare ... mount' first"

  -- Sim semantics: tmpfs clears target, bind_ro maps files & blocks write, bind_rw allows write
  let simSrcClean = T.unlines
        [ "ns.unshare user mount"
        , "ns.tmpfs /work size=8MiB"
        , "ns.bind_ro /src /work/src"
        , "ns.bind_rw /rw /work/rw"
        , "let {"
        , "  RO_DATA = capture { fd.redir 0 < /work/src/a.txt; cat }"
        , "}"
        , "try RO_WRITE_RC = { fd.redir 1 > /work/src/new.txt; echo nope }"
        , "guard { fd.redir 1 > /work/rw/out.txt; printf ok }"
        , "let { RW_DATA = capture { fd.redir 0 < /work/rw/out.txt; cat } }"
        , "printf \"$RO_DATA|$RO_WRITE_RC|$RW_DATA\""
        ]
      os0 = defaultMockOS
        { simFiles = Map.fromList
            [ ("/work/stale.txt", "old")
            , ("/src/a.txt", "hello-ro")
            , ("/rw/init.txt", "init")
            ]
        }
  rSim <- case compileSim simSrcClean [] os0 of
    Left e -> pure (Fail "sim mount helpers" (T.unpack e))
    Right (rc, os1) ->
      let expectedMounts =
            [ SimTmpfs "/work" (Just (8 * 1024 * 1024))
            , SimBind "/src" "/work/src" True
            , SimBind "/rw" "/work/rw" False
            ]
          staleGone = not (Map.member "/work/stale.txt" (simFiles os1))
      in assertEq "sim ns.tmpfs + ns.bind_ro + ns.bind_rw semantics"
           (0, "hello-ro|111|ok", True, expectedMounts)
           (rc, simStdout os1, staleGone, simMounts os1)

  rPlan <- case parseScript "<mount-plan>" simSrcClean >>= checkScript of
    Left d -> pure (Fail "mount plan" (T.unpack (formatDiag d)))
    Right c ->
      let txt = renderPlan (lowerScript c)
      in assertTrue "plan renders ns.tmpfs, ns.bind_ro, ns.bind_rw"
           (T.isInfixOf "ns.tmpfs /work size=8388608" txt
              && T.isInfixOf "ns.bind_ro /src /work/src" txt
              && T.isInfixOf "ns.bind_rw /rw /work/rw" txt)
           (T.unpack txt)

  -- Real Linux rootless user+mount namespace with tmpfs + bind_ro (EROFS) + bind_rw!
  p <- getProcessID
  let tmpDir  = "/tmp/kline-mounts-" <> show p
      workDir = tmpDir </> "work"
      srcDir  = tmpDir </> "src"
      rwDir   = tmpDir </> "rw"
      outFile = tmpDir </> "result.txt"
  createDirectoryIfMissing True workDir
  createDirectoryIfMissing True srcDir
  createDirectoryIfMissing True rwDir
  writeFile (workDir </> "host-stale.txt") "should-be-hidden"
  writeFile (srcDir </> "ro.txt") "from-ro-bind"

  let linuxMountSrc = T.unlines
        [ "ns.unshare user mount"
        , "ns.tmpfs \"" <> T.pack workDir <> "\" size=16MiB"
        , "run mkdir -p \"" <> T.pack (workDir </> "src") <> "\" \"" <> T.pack (workDir </> "rw") <> "\""
        , "ns.bind_ro \"" <> T.pack srcDir <> "\" \"" <> T.pack (workDir </> "src") <> "\""
        , "ns.bind_rw \"" <> T.pack rwDir <> "\" \"" <> T.pack (workDir </> "rw") <> "\""
        , "guard ! { test -f \"" <> T.pack (workDir </> "host-stale.txt") <> "\" }"
        , "let { RO = capture { cat \"" <> T.pack (workDir </> "src" </> "ro.txt") <> "\" } }"
        , "try RO_WR = { fd.redir 2 > /dev/null; /bin/sh -c 'echo x > \"$1/tamper.txt\"' _ \"" <> T.pack (workDir </> "src") <> "\" }"
        , "run /bin/sh -c 'printf writable > \"$1/written.txt\"' _ \"" <> T.pack (workDir </> "rw") <> "\""
        , "fd.redir 1 > \"" <> T.pack outFile <> "\""
        , "printf \"%s|%s\" $RO $RO_WR"
        ]

  rLinux <- skipIfSandboxed inSandbox "linux rootless ns.tmpfs + ns.bind_ro (EROFS enforced) + ns.bind_rw" $
    case parseScript "<linux-mounts>" linuxMountSrc >>= checkScript of
    Left d -> pure (Fail "linux rootless mounts parse/check" (T.unpack (formatDiag d)))
    Right c -> do
      hFlush stdout
      hFlush stderr
      childPid <- forkProcess $ do
        rc <- runPosix [] (lowerScript c)
        exitImmediately (if rc == 0 then ExitSuccess else ExitFailure rc)
      mstat <- getProcessStatus True False childPid
      let code = case mstat of
            Just (Exited ExitSuccess)     -> 0
            Just (Exited (ExitFailure n)) -> n
            _                             -> 111
      if code /= 0
        then pure (Fail "linux rootless mounts" ("exit code " <> show code))
        else do
          gotOut <- readFile outFile
          rwGot  <- readFile (rwDir </> "written.txt")
          case T.splitOn "|" (T.pack gotOut) of
            ["from-ro-bind", roWr] | roWr /= "0" && rwGot == "writable" ->
              pure (Pass "linux rootless ns.tmpfs + ns.bind_ro (EROFS enforced) + ns.bind_rw")
            _ ->
              pure (Fail "linux rootless mounts" ("gotOut=" <> show gotOut <> " rwGot=" <> show rwGot))

  removeDirectoryRecursive tmpDir
  pure [rTmpfsNeedNs, rBindRoNeedNs, rBindRwNeedNs, rSplicePartialMount, rSim, rPlan, rLinux]

testMetaAndMultiEntry :: IO [TestResult]
testMetaAndMultiEntry = do
  let recipeSrc = T.unlines
        [ "meta {"
        , "  name = \"widget\""
        , "  version = \"2.0.1\""
        , "  release = 3"
        , "  stable = true"
        , "  tags = [\"alpha\", \"beta\"]"
        , "  sandbox = { network = false, mem = 512 }"
        , "}"
        , "def set_banner {"
        , "  env.set BANNER \"shared\""
        , "}"
        , "entry build {"
        , "  set_banner"
        , "  let {"
        , "    N = meta.get name"
        , "    V = meta.get version"
        , "    B = env.get BANNER"
        , "  }"
        , "  printf \"build:$N:$V:$B\""
        , "}"
        , "entry test {"
        , "  let { T = meta.list tags }"
        , "  echo @T"
        , "}"
        , "entry default {"
        , "  let { R = meta.get release }"
        , "  printf \"default:$R\""
        , "}"
        ]

  rMod <- case parseScript "<recipe>" recipeSrc >>= checkModule of
    Left d -> pure (Fail "multi-entry recipe check" (T.unpack (formatDiag d)))
    Right m -> do
      let jsonTxt = renderMetaJson (cmMeta m)
          kvTxt   = renderMetaKV (cmMeta m)
          okMeta  = Map.lookup "name" (cmMeta m) == Just (MetaStr "widget")
                 && Map.lookup "release" (cmMeta m) == Just (MetaInt 3)
                 && Map.lookup "stable" (cmMeta m) == Just (MetaBool True)
                 && T.isInfixOf "\"name\": \"widget\"" jsonTxt
                 && T.isInfixOf "\"network\": false" jsonTxt
                 && T.isInfixOf "tags = alpha" kvTxt
                 && T.isInfixOf "sandbox.mem = 512" kvTxt
          runE me = case selectEntry me m of
            Left err -> Left err
            Right c  -> let (rc, os) = runSim defaultMockOS (lowerScript c) in Right (rc, simStdout os)
      assertEq "meta JSON/KV + meta.get/meta.list + shared def across entries"
        (True, Right (0, "build:widget:2.0.1:shared"), Right (0, "alpha beta\n"), Right (0, "default:3"))
        (okMeta, runE (Just "build"), runE (Just "test"), runE Nothing)

  -- Static errors for meta & entries
  rNoVarInMeta <- expectCheckFail "meta rejects dynamic $var"
    "meta { name = $FOO }\nexit 0\n"
    "static literal"

  rMissingMetaKey <- expectCheckFail "meta.get rejects missing key"
    "meta { name = \"x\" }\nlet { V = meta.get missing }\necho $V\n"
    "metadata key 'missing'"

  rNonListMeta <- expectCheckFail "meta.list rejects scalar key"
    "meta { name = \"x\" }\nlet { L = meta.list name }\necho @L\n"
    "not a scalar list"

  rDupEntry <- case parseScript "<dup>" "entry a { exit 0 }\nentry a { exit 0 }\n" >>= checkModule of
    Left d | T.isInfixOf "duplicate entry 'a'" (formatDiag d) ->
      pure (Pass "checkModule rejects duplicate entry names")
    other -> pure (Fail "duplicate entry" (show other))

  rMixTopEntry <- case parseScript "<mix>" "echo hi\nentry a { exit 0 }\n" >>= checkModule of
    Left d | T.isInfixOf "cannot mix top-level" (formatDiag d) ->
      pure (Pass "checkModule rejects mixing top-level code with entry blocks")
    other -> pure (Fail "mix top+entry" (show other))

  rAmbigEntry <- case parseScript "<ambig>" "entry a { exit 0 }\nentry b { exit 0 }\n" >>= checkModule of
    Right m -> case selectEntry Nothing m of
      Left msg | T.isInfixOf "requires --entry=" msg ->
        pure (Pass "selectEntry requires --entry when multiple entries exist without default")
      other -> pure (Fail "ambiguous entry" (show other))
    Left d -> pure (Fail "ambiguous entry parse" (T.unpack (formatDiag d)))

  pure [rMod, rNoVarInMeta, rMissingMetaKey, rNonListMeta, rDupEntry, rMixTopEntry, rAmbigEntry]

testIncludeAndHooks :: IO [TestResult]
testIncludeAndHooks = do
  p <- getProcessID
  let tmpDir  = "/tmp/kline-hooks-" <> show p
      incDir  = tmpDir </> "inc"
      hookDir = tmpDir </> "hooks.d"
  createDirectoryIfMissing True incDir
  createDirectoryIfMissing True hookDir

  -- 1. `include` (top-level + inside splice + diamond include)
  writeFile (incDir </> "common.kl") "env.set SHARED \"yes\"\n"
  writeFile (incDir </> "splice-part.kl") "env.set FROM_SPLICE \"ok\"\n"
  writeFile (incDir </> "main.kl") $ unlines
    [ "entry a {"
    , "  include \"common.kl\""
    , "  let { FLAG = \"1\" }"
    , "  splice $FLAG == \"1\" {"
    , "    include \"splice-part.kl\""
    , "  }"
    , "  let { S = env.get SHARED; P = env.get FROM_SPLICE }"
    , "  printf \"$S|$P\""
    , "}"
    , "entry b {"
    , "  include \"common.kl\""
    , "  let { S = env.get SHARED }"
    , "  printf \"b:$S\""
    , "}"
    ]
  rIncOk <- loadModuleFile (incDir </> "main.kl") >>= \case
    Left d -> pure (Fail "include expansion + diamond" (T.unpack (formatDiag d)))
    Right m ->
      let outA = selectEntry (Just "a") m >>= \c -> Right (simStdout (snd (runSim defaultMockOS (lowerScript c))))
          outB = selectEntry (Just "b") m >>= \c -> Right (simStdout (snd (runSim defaultMockOS (lowerScript c))))
      in assertEq "include works in top-level, splice, and diamond entries"
           (Right "yes|ok", Right "b:yes")
           (outA, outB)

  -- 2. `include` cycle detection
  writeFile (incDir </> "cycA.kl") "include \"cycB.kl\"\nexit 0\n"
  writeFile (incDir </> "cycB.kl") "include \"cycA.kl\"\nexit 0\n"
  rIncCycle <- loadModuleFile (incDir </> "cycA.kl") >>= \case
    Left d | T.isInfixOf "include cycle detected" (formatDiag d) ->
      pure (Pass "include rejects cyclic file graphs")
    other -> pure (Fail "include cycle" (show other))

  -- 3. `include` phase enforcement (exec inside splice rejected!)
  writeFile (incDir </> "bad-splice-frag.kl") "exec /bin/true\n"
  writeFile (incDir </> "bad-splice-host.kl") "splice \"a\" == \"a\" { include \"bad-splice-frag.kl\" }\nexit 0\n"
  rIncPhase <- loadModuleFile (incDir </> "bad-splice-host.kl") >>= \case
    Left d | T.isInfixOf "terminal action" (formatDiag d) ->
      pure (Pass "include preserves Open phase enforcement inside splice")
    other -> pure (Fail "include phase check" (show other))

  -- 4. Hook phase rejection (`env:build` hook containing `exec` MUST fail statically!)
  let badEnvHook = tmpDir </> "bad-env-hook.kl"
  writeFile badEnvHook $ unlines
    [ "meta { stage = \"env:build\" }"
    , "env.set CC clang"
    , "exec /bin/true"
    ]
  rBadEnvHook <- loadHookFile badEnvHook >>= \case
    Left d | T.isInfixOf "terminal action" (formatDiag d) ->
      pure (Pass "loadHookFile statically rejects exec inside env:* prefix hook")
    other -> pure (Fail "bad env hook" (show other))

  let badModeHook = tmpDir </> "bad-mode-hook.kl"
  writeFile badModeHook "meta { stage = \"env:build\", mode = \"closed\" }\nexit 0\n"
  rBadMode <- loadHookFile badModeHook >>= \case
    Left d | T.isInfixOf "must be an open prefix" (formatDiag d) ->
      pure (Pass "loadHookFile rejects mode=\"closed\" on env:* stage")
    other -> pure (Fail "bad hook mode" (show other))

  -- 5. Full hooks.d directory: priority ordering, target globs, runStageWithHooks on Sim & Plan!
  writeFile (hookDir </> "30-pre-b.kl") $ unlines
    [ "meta { stage = \"pre:build\", priority = 30, targets = [\"foo-*\"] }"
    , "echo pre-30"
    ]
  writeFile (hookDir </> "10-pre-a.kl") $ unlines
    [ "meta { stage = \"pre:build\", priority = 10, packages = \"*\" }"
    , "echo pre-10"
    ]
  writeFile (hookDir </> "90-other-pkg.kl") $ unlines
    [ "meta { stage = \"pre:build\", priority = 5, targets = [\"bar-*\"] }"
    , "echo should-not-run"
    ]
  writeFile (hookDir </> "20-env-cc.kl") $ unlines
    [ "meta { stage = \"env:build\", priority = 20, targets = [\"foo-*\"] }"
    , "env.set CC clang"
    ]
  writeFile (hookDir </> "40-post.kl") $ unlines
    [ "meta { stage = \"post:build\", priority = 40 }"
    , "let { S = env.get SANDBOX default=\"clean\" }"
    , "echo \"post:$S\""
    ]
  writeFile (hookDir </> "10-finally-a.kl") $ unlines
    [ "meta { stage = \"finally:build\", priority = 10 }"
    , "echo finally-10"
    ]
  writeFile (hookDir </> "20-finally-b.kl") $ unlines
    [ "meta { stage = \"finally:build\", priority = 20 }"
    , "echo finally-20"
    ]

  -- Helper that records hook/stage calls via `echo` and verifies sandbox isolation
  rHooksDir <- loadHookDir hookDir >>= \case
    Left d -> pure (Fail "loadHookDir" (T.unpack (formatDiag d)))
    Right hooks -> do
      let selectedPre = map hookPriority (selectHooks "pre:build" "foo-app" hooks)
          sandboxPrefix :: KlineOpen r => Prefix r
          sandboxPrefix = envSet "SANDBOX" (lit "on")
          stageBody :: KlineTerm r => Closed r
          stageBody = closed $ do
            cc <- envGetOr "CC" (lit "gcc")
            sb <- envGetOr "SANDBOX" (lit "off")
            exec (lit "echo") [ArgVal (concatVals [lit "stage:", cc, lit ":", sb])]
          composed :: KlineTerm r => Closed r
          composed = runStageWithHooks hooks "build" "foo-app" sandboxPrefix stageBody

          -- Note: Sim forks children for guard/defer, and forkSim appends child stdout to parent!
          (rcOk, osOk) = runSim defaultMockOS composed
          expectedLines =
            [ "pre-10"
            , "pre-30"
            , "stage:clang:on"
            , "post:clean"
            , "finally-10"
            , "finally-20"
            ]

          -- Failing stage: post MUST NOT run, BOTH finally hooks MUST run in priority order!
          failingStage :: KlineTerm r => Closed r
          failingStage = closed $ do
            guard (closed (exec (lit "echo") [ArgVal (lit "stage-fail")]))
            exit 7
          (rcFail, osFail) = runSim defaultMockOS (runStageWithHooks hooks "build" "foo-app" sandboxPrefix failingStage)
          expectedFailLines =
            [ "pre-10"
            , "pre-30"
            , "stage-fail"
            , "finally-10"
            , "finally-20"
            ]

          -- Failing pre-hook: stage & post MUST NOT run, BOTH finally hooks MUST run!
          planTxt = renderPlan composed
          planOk  = T.isInfixOf "defer {" planTxt
                 && T.isInfixOf "env.set CC clang" planTxt
                 && T.isInfixOf "env.set SANDBOX on" planTxt

      assertEq "Kline.Hooks priority sorting, glob filtering, Sim execution, failure finally, and Plan"
        ([10, 30], 0, expectedLines, 7, expectedFailLines, True)
        (selectedPre, rcOk, T.lines (simStdout osOk), rcFail, T.lines (simStdout osFail), planOk)

  -- 5b. Failing pre-hook aborts stage & post while still running finally hooks
  let preFailDir = tmpDir </> "hooks-prefail.d"
  createDirectoryIfMissing True preFailDir
  writeFile (preFailDir </> "10-pre-abort.kl") "meta { stage = \"pre:build\", priority = 10 }\nrun echo pre-abort\nexit 42\n"
  writeFile (preFailDir </> "20-post.kl") "meta { stage = \"post:build\", priority = 20 }\necho post-should-not-run\n"
  writeFile (preFailDir </> "30-finally.kl") "meta { stage = \"finally:build\", priority = 30 }\necho finally-ran\n"
  rPreFail <- loadHookDir preFailDir >>= \case
    Left d -> pure (Fail "pre-hook abort load" (T.unpack (formatDiag d)))
    Right hooks ->
      let body = closed (exec (lit "echo") [ArgVal (lit "stage-should-not-run")])
          (rc, os) = runSim defaultMockOS (runStageWithHooks hooks "build" "any" (pure ()) body)
      in assertEq "failing pre-hook aborts stage & post but still executes finally"
           (42, ["pre-abort", "finally-ran"])
           (rc, T.lines (simStdout os))

  -- 6. Missing hook directory returns Right []
  rMissingDir <- loadHookDir (tmpDir </> "does-not-exist") >>= \case
    Right [] -> pure (Pass "loadHookDir returns empty list for nonexistent directory")
    other    -> pure (Fail "loadHookDir nonexistent" (show other))

  removeDirectoryRecursive tmpDir
  pure [rIncOk, rIncCycle, rIncPhase, rBadEnvHook, rBadMode, rHooksDir, rPreFail, rMissingDir]

testPivotRootAndMounts :: IO [TestResult]
testPivotRootAndMounts = do
  -- 1. Typestate errors: ns.symlink, ns.pivot_root, ns.remount_ro require ns.unshare ... mount
  let badSym = parseScript "<bad-sym>" "ns.symlink usr/bin /mnt/bin\nexit 0\n" >>= checkScript
      badPiv = parseScript "<bad-piv>" "ns.pivot_root /mnt\nexit 0\n" >>= checkScript
      badRo  = parseScript "<bad-ro>"  "ns.remount_ro /\nexit 0\n" >>= checkScript
      isTypestateErr (Left d) = T.isInfixOf "requires 'ns.unshare ... mount'" (formatDiag d)
      isTypestateErr (Right _) = False
  rTypestate <- assertEq "typestate rejects ns.symlink, ns.pivot_root, and ns.remount_ro without mount namespace"
    (True, True, True)
    (isTypestateErr badSym, isTypestateErr badPiv, isTypestateErr badRo)

  -- 2. Plan & Sim verification of pivot_root re-rooting simFiles + dropping host paths
  let simSrc = T.unlines
        [ "ns.unshare user mount map_root=false"
        , "ns.tmpfs /mnt size=64MiB"
        , "ns.bind_ro /allowed /mnt/allowed"
        , "ns.symlink usr/bin /mnt/bin"
        , "ns.pivot_root /mnt"
        , "ns.remount_ro /"
        , "exit 0"
        ]
  rPlanSim <- case parseScript "<piv-sim>" simSrc >>= checkScript of
    Left d -> pure (Fail "pivot_root Plan/Sim parse" (T.unpack (formatDiag d)))
    Right checked -> do
      let planTxt = renderPlan (lowerScript checked)
          os0 = defaultMockOS
            { simFiles = Map.fromList
                [ ("/allowed/ok.txt", "ok")
                , ("/home/secret.txt", "secret")
                ]
            }
          (rc, os1) = runSim os0 (lowerScript checked)
      assertEq "pivot_root Plan & Sim re-root simFiles and drop host files outside newRoot"
        ( 0
        , True
        , Just "ok"
        , Nothing
        , True
        )
        ( rc
        , T.isInfixOf "ns.symlink usr/bin /mnt/bin" planTxt
            && T.isInfixOf "ns.pivot_root /mnt" planTxt
            && T.isInfixOf "ns.remount_ro /" planTxt
        , Map.lookup "/allowed/ok.txt" (simFiles os1)
        , Map.lookup "/home/secret.txt" (simFiles os1)
        , SimSymlink "usr/bin" "/mnt/bin" `elem` simMounts os1
            && SimPivotRoot "/mnt" `elem` simMounts os1
            && SimRemountRo "/" `elem` simMounts os1
        )

  -- 3. Live Linux rootless pivot_root + auto-mkdir/file bind + symlink + remount_ro!
  p <- getProcessID
  let tmp        = "/tmp/kline-piv-" <> show p
      allowedDir = tmp </> "allowed"
      secretDir  = tmp </> "secret"
      outDir     = tmp </> "out"
  createDirectoryIfMissing True allowedDir
  createDirectoryIfMissing True secretDir
  createDirectoryIfMissing True outDir
  writeFile (allowedDir </> "ok.txt") "hello-pivot"
  writeFile (secretDir </> "nope.txt") "host-secret"

  let liveSrc = T.unlines
        [ "ns.unshare user mount uts map_root=false"
        , "ns.hostname kline-pivot"
        , "ns.tmpfs /mnt size=64MiB"
        , "ns.bind_ro /usr /mnt/usr"
        , "ns.symlink usr/bin /mnt/bin"
        , "ns.symlink usr/bin /mnt/sbin"
        , "ns.symlink usr/lib /mnt/lib"
        , "ns.symlink usr/lib /mnt/lib64"
        , "ns.tmpfs /mnt/dev size=4MiB"
        , "ns.bind_rw /dev/null /mnt/dev/null"
        , "ns.bind_ro \"" <> T.pack allowedDir <> "\" /mnt/allowed"
        , "ns.bind_rw \"" <> T.pack outDir <> "\" /mnt/out"
        , "ns.pivot_root /mnt"
        , "ns.remount_ro /"
        , "/bin/sh -c '"
            <> "OK=$(cat /allowed/ok.txt) ; "
            <> "if [ -e \"" <> T.pack (secretDir </> "nope.txt") <> "\" ] || [ -d /home ]; then HIDE=LEAK; else HIDE=ENOENT; fi ; "
            <> "if echo x > /allowed/t 2>/dev/null; then RO_DIR=LEAK; else RO_DIR=EROFS; fi ; "
            <> "if echo x > /stray 2>/dev/null; then RO_ROOT=LEAK; else RO_ROOT=EROFS; fi ; "
            <> "echo devnull > /dev/null ; "
            <> "printf \"%s|%s|%s|%s|%s\" \"$(hostname)\" \"$OK\" \"$HIDE\" \"$RO_DIR\" \"$RO_ROOT\" > /out/res.txt'"
        ]
  rLive <- case parseScript "<piv-live>" liveSrc >>= checkScript of
    Left d -> pure (Fail "pivot_root live parse" (T.unpack (formatDiag d)))
    Right checked -> do
      hFlush stdout
      hFlush stderr
      cpid <- forkProcess $ do
        c <- runPosix [] (lowerScript checked)
        exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
      mstat <- getProcessStatus True False cpid
      let rc :: Int
          rc = case mstat of
            Just (Exited ExitSuccess)     -> 0
            Just (Exited (ExitFailure c)) -> c
            _                             -> 111
      got <- if rc == 0 then readFile (outDir </> "res.txt") else pure ""
      assertEq "live Linux rootless pivot_root: host /home & secret are ENOENT, / and bind_ro are EROFS, /dev/null works"
        (0, "kline-pivot|hello-pivot|ENOENT|EROFS|EROFS")
        (rc, got)

  -- 4. Canonical Plan -> parseScript -> checkScript -> Sim round-trip law + renderModulePlan!
  let complexProg :: KlineTerm r => Closed r
      complexProg = closed $ do
        subreaper
        pdeathsig SigTerm
        unshare [NsUser, NsNet, NsMount, NsUts] False
        setHostname (lit "kline-rt")
        mountTmpfs (lit "/mnt") (Just (64 * 1024 * 1024))
        mountBindRo (lit "/usr") (lit "/mnt/usr")
        mountSymlink (lit "usr/bin") (lit "/mnt/bin")
        pivotRoot (lit "/mnt")
        mountRemountRo (lit "/")
        capDrop []
        rlimit [(RlimNofile, 4096), (RlimCore, 0)]
        noNewPrivs
        landlock [LLPath LLReadExec (lit "/usr"), LLNetNone, LLScope LLScopeSignals]
        seccomp (SeccompByProfile SeccompHardened)
        val <- envGetOr "GREET" (lit "hello $literal 'quoted'\nline2")
        fdHeredoc (Fd 3) (lit "heredoc $raw\nbody")
        _ <- branch (CondEq val (lit "nope"))
          (closed (exec (lit "echo") [arg (lit "wrong")]))
          (closed (exec (lit "echo") [arg (concatVals [lit "ok:", val])]))
        exec (lit "echo") [arg (lit "done")]

      emitted = renderPlan complexProg
      (rcOrig, osOrig) = runSim defaultMockOS complexProg
  rRoundTrip <- case parseScript "<roundtrip>" emitted >>= checkScript of
    Left d -> pure (Fail "Plan -> .kl round-trip parse/check" (T.unpack (formatDiag d) <> "\n---\n" <> T.unpack emitted))
    Right checked -> do
      let (rcRt, osRt) = runSim defaultMockOS (lowerScript checked)
      assertEq "canonical renderPlan round-trips through parseScript/checkScript with identical Sim execution"
        (rcOrig, simStdout osOrig, simMounts osOrig, simLandlock osOrig, simSeccomp osOrig)
        (rcRt,   simStdout osRt,   simMounts osRt,   simLandlock osRt,   simSeccomp osRt)

  let modMeta = Map.fromList
        [ ("schema", MetaStr "example.plan/v1")
        , ("steps", MetaList [MetaStr "step1", MetaStr "step2"])
        , ("caps", MetaObj (Map.singleton "step1" (MetaList [MetaStr "net:none"])))
        ]
      modText = renderModulePlan modMeta
        [ ("step1", closed (exec (lit "echo") [arg (lit "s1")]))
        , ("step2", closed (exec (lit "echo") [arg (lit "s2")]))
        ]
  rModulePlan <- case parseScript "<mod-plan>" modText >>= checkModule of
    Left d -> pure (Fail "renderModulePlan parse/check" (T.unpack (formatDiag d) <> "\n---\n" <> T.unpack modText))
    Right cm ->
      case (selectEntry (Just "step1") cm, selectEntry (Just "step2") cm) of
        (Right c1, Right c2) ->
          let (_, o1) = runSim defaultMockOS (lowerScript c1)
              (_, o2) = runSim defaultMockOS (lowerScript c2)
          in assertEq "renderModulePlan emits valid multi-entry .kl module with meta & executable entries"
               (Just (MetaStr "example.plan/v1"), "s1\n", "s2\n")
               (Map.lookup "schema" (cmMeta cm), simStdout o1, simStdout o2)
        other -> pure (Fail "renderModulePlan entries" (show other))

  removeDirectoryRecursive tmp
  pure [rTypestate, rPlanSim, rLive, rRoundTrip, rModulePlan]

testSeccompUnotifyAudit :: IO [TestResult]
testSeccompUnotifyAudit = do
  -- 1. Plain audited program WITHOUT seccomp exits cleanly with zero events (no deadlock)
  (rcPlain, evPlain) <- runPosixAudited [] (closed (exec (lit "true") []))
  rPlain <- assertEq "runPosixAudited without seccomp exits cleanly with empty audit log"
    (0, [])
    (rcPlain, evPlain)

  -- 2. Denied seccomp syscall (io_uring_setup / ptrace) is captured AND still returns EPERM!
  let secSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "python3 -c 'import ctypes, errno; libc=ctypes.CDLL(None, use_errno=True); r=libc.syscall(425, 1, 0); assert r == -1 and ctypes.get_errno() == errno.EPERM'"
        ]
  rSecAudit <- case parseScript "<sec-audit>" secSrc >>= checkScript of
    Left d -> pure (Fail "sec-audit parse" (T.unpack (formatDiag d)))
    Right checked -> do
      (rc, evs) <- runPosixAudited [] (lowerScript checked)
      let gotIoUring = any (\case AuditSeccomp s _ _ -> s == "io_uring_setup"; _ -> False) evs
      assertEq "runPosixAudited captures denied io_uring_setup syscall while still enforcing EPERM"
        (0, True)
        (rc, gotIoUring)

  -- 3. Offline NsNet + Landlock net:none + SeccompHardened captures connect() IP:port while still denying!
  let netSrc = T.unlines
        [ "ns.unshare user net mount uts map_root=false"
        , "sec.cap_drop all"
        , "sec.no_new_privs"
        , "sec.landlock {"
        , "  rx /usr"
        , "  ro /etc"
        , "  ro /proc"
        , "  ro /dev"
        , "  net none"
        , "}"
        , "sec.seccomp profile=hardened"
        , "/usr/bin/python3 -c 'import socket; s=socket.socket(socket.AF_INET, socket.SOCK_STREAM); s.connect((\"1.1.1.1\", 443))'"
        ]
  rNetAudit <- case parseScript "<net-audit>" netSrc >>= checkScript of
    Left d -> pure (Fail "net-audit parse" (T.unpack (formatDiag d)))
    Right checked -> do
      (rc, evs) <- runPosixAudited [] (lowerScript checked)
      let gotNet = any (\case AuditNetConnect comm mAddr -> "python" `T.isPrefixOf` comm && mAddr /= Nothing; _ -> False) evs
      assertTrue "runPosixAudited captures offline net:none connect() attempt with comm & target while still denying"
        (rc /= 0 && gotNet)
        ("rc=" <> show rc <> " evs=" <> show evs)

  pure [rPlain, rSecAudit, rNetAudit]

testHardening :: IO [TestResult]
testHardening = do
  p <- getProcessID
  let tmpDir = "/tmp/kline-harden-" <> show p
  createDirectoryIfMissing True tmpDir

  let runIso prog = do
        hFlush stdout
        hFlush stderr
        childPid <- forkProcess $ do
          c <- runPosix [] prog
          exitImmediately (if c == 0 then ExitSuccess else ExitFailure c)
        mstat <- getProcessStatus True False childPid
        pure $ case mstat of
          Just (Exited ExitSuccess)     -> 0
          Just (Exited (ExitFailure c)) -> c
          _                             -> 111

      runKl src = case parseScript "<harden>" src >>= checkScript of
        Left d  -> pure (Left (formatDiag d))
        Right c -> Right <$> runIso (lowerScript c)

  -- Point 1: Monotonic rlimit clamping (nofile=unlimited clamps to rlim_max instead of EINVAL)
  let rlimOut = tmpDir </> "rlim-clamp.txt"
      rlimSrc = T.unlines
        [ "sec.rlimit nofile=unlimited"
        , "sec.rlimit nofile=999999999"
        , "fd.redir 1 > \"" <> T.pack rlimOut <> "\""
        , "/bin/sh -c 'printf \"%s|%s\" \"$(ulimit -Sn)\" \"$(ulimit -Hn)\"'"
        ]
  rRlimClamp <- runKl rlimSrc >>= \case
    Right 0 -> do
      got <- T.pack <$> readFile rlimOut
      case T.splitOn "|" got of
        [soft, hard] | not (T.null soft) && soft == hard ->
          pure (Pass "hardening #1: sec.rlimit monotonically clamps unlimited/excess values without EINVAL")
        _ -> pure (Fail "hardening #1 rlimit clamp" ("unexpected: " <> show got))
    other -> pure (Fail "hardening #1 rlimit clamp" (show other))

  -- Point 2: sec.cap_drop keep=[NET_BIND_SERVICE] + sec.uidgid preserves ONLY kept cap in Eff/Prm/Inh/Amb
  let capKeepOut = tmpDir </> "cap-keep.txt"
      capKeepSrc = T.unlines
        [ "ns.unshare user"
        , "sec.cap_drop all keep=[NET_BIND_SERVICE]"
        , "sec.uidgid user=0 group=0"
        , "fd.redir 1 > \"" <> T.pack capKeepOut <> "\""
        , "/usr/bin/python3 -c 'st={k:v.strip() for l in open(\"/proc/self/status\") if \":\" in l for k,v in [l.split(\":\",1)]}; print(f\"{st[chr(67)+chr(97)+chr(112)+chr(69)+chr(102)+chr(102)]}|{st[chr(67)+chr(97)+chr(112)+chr(65)+chr(109)+chr(98)]}\", end=\"\")'"
        ]
  rCapKeep <- runKl capKeepSrc >>= \case
    Right 0 -> do
      got <- readFile capKeepOut
      assertEq "hardening #2: sec.cap_drop keep=[NET_BIND_SERVICE] + sec.uidgid preserves CapEff & CapAmb"
        "0000000000000400|0000000000000400"
        got
    other -> pure (Fail "hardening #2 cap keep across uidgid" (show other))

  -- Point 3: Strengthened security typestate checks & non-false-positives
  rTypestateChecks <- sequence
    [ expectCheckFail "hardening #3: rejects ns.tmpfs after sec.seccomp profile=hardened"
        "ns.unshare user mount\nsec.no_new_privs\nsec.seccomp profile=hardened\nns.tmpfs /work\nexit 0\n"
        "cannot appear after 'sec.seccomp profile=hardened'"
    , expectCheckFail "hardening #3: rejects ns.pivot_root when one splice branch applies hardened seccomp"
        "ns.unshare user mount\nsec.no_new_privs\nsplice \"a\" == \"a\" { sec.seccomp profile=hardened } else { env.set X 1 }\nns.pivot_root /mnt\nexit 0\n"
        "cannot appear after 'sec.seccomp profile=hardened'"
    , expectCheckFail "hardening #3: rejects fd.listen_tcp after sec.landlock { net none }"
        "sec.no_new_privs\nsec.landlock { net none }\nfd.listen_tcp 3 \"127.0.0.1:8080\"\nexit 0\n"
        "cannot appear after 'sec.landlock { net none }'"
    , expectCheckFail "hardening #3: rejects ns.tmpfs after sec.cap_drop all"
        "ns.unshare user mount\nsec.cap_drop all\nns.tmpfs /work\nexit 0\n"
        "cannot appear after 'sec.cap_drop' without SYS_ADMIN"
    , expectCheckFail "hardening #3: rejects ns.hostname after sec.cap_drop all"
        "ns.unshare user uts\nsec.cap_drop all\nns.hostname box\nexit 0\n"
        "cannot appear after 'sec.cap_drop' without SYS_ADMIN"
    , expectCheckFail "hardening #3: rejects fd.listen_tcp <1024 after sec.cap_drop all"
        "sec.cap_drop all\nfd.listen_tcp 3 \"0.0.0.0:80\"\nexit 0\n"
        "privileged port <1024"
    , assertTrue "hardening #3: allows sec.uidgid -> ns.unshare user -> sec.cap_drop all"
        (either (const False) (const True) (parseScript "<ok-userns>" "sec.uidgid 1000 1000\nns.unshare user\nsec.cap_drop all\nexit 0\n" >>= checkScript))
        "valid userns cap_drop after uidgid was rejected"
    , assertTrue "hardening #3: allows ns.symlink after sec.seccomp profile=hardened"
        (either (const False) (const True) (parseScript "<ok-sym>" "ns.unshare user mount\nsec.no_new_privs\nsec.seccomp profile=hardened\nns.symlink usr/bin /mnt/bin\nexit 0\n" >>= checkScript))
        "valid ns.symlink after seccomp hardened was rejected"
    , assertTrue "hardening #3: allows fd.listen_tcp when landlock has explicit tcp_bind exception"
        (either (const False) (const True) (parseScript "<ok-tcp>" "sec.no_new_privs\nsec.landlock { net none; tcp_bind 8080 }\nfd.listen_tcp 3 \"127.0.0.1:8080\"\nexit 0\n" >>= checkScript))
        "valid fd.listen_tcp with explicit tcp_bind rule was rejected"
    ]

  -- Point 4a: runPosixAudited survives fd.close 3.. BEFORE sec.seccomp!
  let audCloseSrc = T.unlines
        [ "fd.close 3.."
        , "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "/usr/bin/python3 -c 'import ctypes, errno; libc=ctypes.CDLL(None, use_errno=True); r=libc.syscall(425, 1, 0); assert r == -1 and ctypes.get_errno() == errno.EPERM'"
        ]
  rAudClose <- case parseScript "<aud-close>" audCloseSrc >>= checkScript of
    Left d -> pure (Fail "hardening #4a parse" (T.unpack (formatDiag d)))
    Right c -> do
      (rc, evs) <- runPosixAudited [] (lowerScript c)
      let hit = any (\case AuditSeccomp s _ _ -> s == "io_uring_setup"; _ -> False) evs
      assertEq "hardening #4a: runPosixAudited survives fd.close 3.. before sec.seccomp"
        (0, True)
        (rc, hit)

  -- Point 4b: runPosixAudited captures denials from BOTH a guard child AND the main continuation + defer!
  let audMultiSrc = T.unlines
        [ "defer { true }"
        , "guard {"
        , "  sec.no_new_privs"
        , "  sec.seccomp profile=no-ptrace"
        , "  /usr/bin/python3 -c 'import ctypes, errno; libc=ctypes.CDLL(None, use_errno=True); r=libc.syscall(101, 0, 0, 0, 0); assert r == -1 and ctypes.get_errno() == errno.EPERM'"
        , "}"
        , "sec.no_new_privs"
        , "sec.seccomp profile=no-io-uring"
        , "/usr/bin/python3 -c 'import ctypes, errno; libc=ctypes.CDLL(None, use_errno=True); r=libc.syscall(425, 1, 0); assert r == -1 and ctypes.get_errno() == errno.EPERM'"
        ]
  rAudMulti <- case parseScript "<aud-multi>" audMultiSrc >>= checkScript of
    Left d -> pure (Fail "hardening #4b parse" (T.unpack (formatDiag d)))
    Right c -> do
      (rc, evs) <- runPosixAudited [] (lowerScript c)
      let hitPtrace  = any (\case AuditSeccomp s _ _ -> s == "ptrace"; _ -> False) evs
          hitIoUring = any (\case AuditSeccomp s _ _ -> s == "io_uring_setup"; _ -> False) evs
      assertEq "hardening #4b: runPosixAudited captures denials across defer + guard child + main seccomp"
        (0, True, True)
        (rc, hitPtrace, hitIoUring)

  -- Point 5: Parallel `for ... jobs=2` does NOT reap an unrelated `spawn` background child!
  let parOut = tmpDir </> "par-spawn.txt"
      parSrc = T.unlines
        [ "spawn BG = { exit 7 }"
        , "for x in [\"a\", \"b\", \"c\", \"d\"] jobs=2 {"
        , "  sleep 0.05"
        , "}"
        , "wait RC = $BG"
        , "fd.redir 1 > \"" <> T.pack parOut <> "\""
        , "printf \"bg=%s\" $RC"
        ]
  rParSpawn <- runKl parSrc >>= \case
    Right 0 -> do
      got <- readFile parOut
      assertEq "hardening #5: parallel for jobs=2 waits only on its own PIDs without reaping unrelated spawn"
        "bg=7"
        got
    other -> pure (Fail "hardening #5 parallel for + spawn" (show other))

  -- Point 6a: Multiple adjacent '=' in unquoted CLI args + unbraced "$NAME-$VER" vs braced "${my-var}"
  let lexParseSrc = T.unlines
        [ "let {"
        , "  NAME = \"pkg\""
        , "  VER = \"1.0\""
        , "  my-var = \"hyph\""
        , "}"
        , "echo --opt=a=b -DFOO=$NAME=$VER K= \"$NAME-$VER\" \"${my-var}\""
        ]
  rLexParse <- case compileSim lexParseSrc [] defaultMockOS of
    Right (0, os) ->
      assertEq "hardening #6a: multi-'=' unquoted args + \"$NAME-$VER\" + \"${my-var}\""
        "--opt=a=b -DFOO=pkg=1.0 K= pkg-1.0 hyph\n"
        (simStdout os)
    other -> pure (Fail "hardening #6a lex/parse" (show (fmap (\(c, o) -> (c, simStdout o)) other)))

  -- Point 6b: Sim longest-prefix mount RO enforcement for ns.remount_ro / + writable submount /out
  let simRoSrc = T.unlines
        [ "ns.unshare user mount"
        , "ns.tmpfs /mnt"
        , "ns.bind_rw /out /mnt/out"
        , "ns.pivot_root /mnt"
        , "ns.remount_ro /"
        , "try ROOT_WR = { fd.redir 1 > /stray.txt; echo nope }"
        , "guard { fd.redir 1 > /out/ok.txt; printf fine }"
        , "let { GOT = capture { fd.redir 0 < /out/ok.txt; cat } }"
        , "printf \"$ROOT_WR|$GOT\""
        ]
  rSimRo <- case compileSim simRoSrc [] defaultMockOS of
    Right (0, os) ->
      assertEq "hardening #6b: Sim enforces ns.remount_ro / while allowing writable submount /out"
        "111|fine"
        (simStdout os)
    other -> pure (Fail "hardening #6b sim remount_ro" (show (fmap (\(c, o) -> (c, simStdout o)) other)))

  -- Point 6c: Plan round-trip for `pipe` PID binding & `concatLists` inside `each` + `.kl` syntax
  let rtPipeListProg :: KlineTerm r => Closed r
      rtPipeListProg = closed $ do
        l1 <- split (lit ",") (lit "a,b")
        l2 <- split (lit ",") (lit "c")
        let combined = concatLists [l1, litList [lit "mid"], l2]
        _ <- guard $ closed $ do
          x <- each combined
          exec (lit "printf") [arg x]
        pId <- pipe (closed (exec (lit "printf") [arg (lit "piped")]))
        _ <- waitPid pId
        exec (lit "cat") []
      rtEmitted = renderPlan rtPipeListProg
      (rcP0, osP0) = runSim defaultMockOS rtPipeListProg
  rPlanRt <- case parseScript "<rt-pipe-list>" rtEmitted >>= checkScript of
    Left d -> pure (Fail "hardening #6c Plan round-trip" (T.unpack (formatDiag d) <> "\n---\n" <> T.unpack rtEmitted))
    Right c -> do
      let (rcP1, osP1) = runSim defaultMockOS (lowerScript c)
      assertEq "hardening #6c: Plan round-trips pipe PID binding & concatLists in each"
        (rcP0, simStdout osP0, True)
        (rcP1, simStdout osP1, T.isInfixOf "pipe pid" rtEmitted && T.isInfixOf "[@l0, mid, @l1]" rtEmitted)

  -- Point 6d: Meta RFC 8259 JSON escaping for control chars < 0x20
  let ctrlMeta = Map.singleton "ctrl" (MetaStr "a\x00\b\f\x1f\&b")
      ctrlJson = renderMetaJson ctrlMeta
  rMetaEsc <- assertTrue "hardening #6d: Meta JSON escapes control characters (< 0x20)"
    (T.isInfixOf "\"a\\u0000\\b\\f\\u001fb\"" ctrlJson)
    (T.unpack ctrlJson)

  removeDirectoryRecursive tmpDir
  pure ([rRlimClamp, rCapKeep] ++ rTypestateChecks ++ [rAudClose, rAudMulti, rParSpawn, rLexParse, rSimRo, rPlanRt, rMetaEsc])

-- ---------------------------------------------------------------------------
-- 18. Statement-level `|` pipeline sugar & Phase 1 Interactive Sandbox REPL

testPipeSugarAndRepl :: Bool -> IO [TestResult]
testPipeSugarAndRepl inSandbox = do
  p <- getProcessID
  let tmp = "/tmp/kline-repl-test-" <> show p
  createDirectoryIfMissing True tmp
  writeFile (tmp </> "a.txt") "alpha\n"
  writeFile (tmp </> "b.txt") "beta\n"

  -- 1. Statement-level `|` pipeline sugar in `.kl` proper (Sim + capture + braced stage + strict rejection of bare `{}`)
  let pipeSimSrc = T.unlines
        [ "let { GOT = capture { printf \"hi\" | cat | cat } }"
        , "{ let { TAG = \"ok\" }; printf \"$TAG:$GOT\" } | cat"
        ]
  rPipeSim <- case compileSim pipeSimSrc [] defaultMockOS of
    Right (0, os) ->
      assertEq "statement-level '|' sugar works in capture, 3-stage pipes, and braced stages"
        "ok:hi"
        (simStdout os)
    other -> pure (Fail "pipe sugar Sim" (show (fmap (\(c, o) -> (c, simStdout o)) other)))

  rBareBraceFail <- expectCheckFail "bare '{ ... }' without '|' is still rejected" "{ echo nope }\n" "unexpected '{'"

  -- Live POSIX 3-stage `|` pipeline
  let livePipeSrc = "printf 'hello\\n' | tr a-z A-Z | cat\n"
  rPipePosix <- case parseScript "<pipe-live>" livePipeSrc >>= checkScript of
    Left d -> pure (Fail "live pipe check" (T.unpack (formatDiag d)))
    Right c -> do
      let outFile = tmp </> "pipe-out.txt"
          src2 = "fd.redir 1 > \"" <> T.pack outFile <> "\"\nprintf 'hello' | tr a-z A-Z | cat\n"
      c2 <- either (error . T.unpack . formatDiag) pure (parseScript "<pipe-live2>" src2 >>= checkScript)
      hFlush stdout
      hFlush stderr
      cpid <- forkProcess $ do
        rc <- runPosix [] (lowerScript c2)
        exitImmediately (if rc == 0 then ExitSuccess else ExitFailure rc)
      mstat <- getProcessStatus True False cpid
      got <- readFile outFile
      assertEq "live POSIX 3-stage '|' pipeline executes cleanly"
        (Just (Exited ExitSuccess), "HELLO", True)
        (mstat, got, c /= c2)

  -- 2. REPL: transactional scopes (post-env.clear env.set + revert on pop; post-pivot_root cd)
  let evalSeq st [] = pure st
      evalSeq st (ln : rest) = do
        res <- replEvalLine st ln
        case res of
          ReplContinue st' -> evalSeq st' rest
          ReplExit _ st'   -> pure st'

  let envOut = tmp </> "env-trans.txt"
      st0 = initReplState False defaultReplConfig
  st1 <- evalSeq st0
    [ "scope push clean { env.clear keep=[PATH] }"
    , "env.set KLINE_TRANS_DEBUG 42"
    , "sh -c 'printf \"%s\" \"$KLINE_TRANS_DEBUG\" > \"" <> T.pack envOut <> "\"'"
    ]
  gotEnvInScope <- readFile envOut
  hostEnvDuring <- getEnv "KLINE_TRANS_DEBUG"
  st2 <- evalSeq st1 ["scope pop"]
  let envPoppedOk = null (rsScopes st2) && rsLastRc st1 == 0
  rTransEnv <- assertEq "transactional scope: env.set survives env.clear, never leaks to host, reverts on pop"
    ("42", Nothing, True)
    (gotEnvInScope, hostEnvDuring, envPoppedOk)

  -- 3. REPL: transactional `cd` inside `pivot_root` scope (would fail ENOENT in host!)
  rTransPiv <- skipIfSandboxed inSandbox "transactional scope: cd /sandbox-only-dir works inside pivot_root and updates prompt CWD" $ do
    let pivWork = tmp </> "piv-work"
        pivOut  = pivWork </> "pwd.txt"
    createDirectoryIfMissing True pivWork
    stPiv <- evalSeq st2
      [ T.unlines
          [ "scope push piv {"
          , "  ns.unshare user mount map_root=false"
          , "  ns.tmpfs /mnt"
          , "  ns.bind_ro /usr /mnt/usr"
          , "  ns.bind_ro /etc /mnt/etc"
          , "  ns.bind_rw \"" <> T.pack pivWork <> "\" /mnt/sandbox-only-dir"
          , "  ns.symlink usr/bin /mnt/bin"
          , "  ns.symlink usr/lib /mnt/lib"
          , "  ns.symlink usr/lib /mnt/lib64"
          , "  ns.pivot_root /mnt"
          , "  ns.remount_ro /"
          , "}"
          ]
      , "cd /sandbox-only-dir"
      , "sh -c 'pwd > /sandbox-only-dir/pwd.txt'"
      ]
    gotPivPwd <- T.strip . T.pack <$> readFile pivOut
    let pivTags   = summarizeScopeTags (rsScopes stPiv)
        pivPrompt = formatPrompt stPiv "/home/alice" "/home/alice/host-dir"
        pivEffCwd = effectiveScopeCwd stPiv "/home/alice/host-dir"
    stAfterPiv <- evalSeq stPiv ["scope pop"]
    assertEq "transactional scope: cd /sandbox-only-dir works inside pivot_root and updates prompt CWD"
      (0, "/sandbox-only-dir", True, True, "/sandbox-only-dir", True)
      (rsLastRc stPiv, gotPivPwd, "pivot" `elem` pivTags, null (rsScopes stAfterPiv), pivEffCwd, "]:/sandbox-only-dir> " `T.isSuffixOf` pivPrompt)

  -- 4. REPL: static SecState typestate enforcement across stacked scopes + prompt tags
  stSecBad <- evalSeq st2
    [ "scope push bad { sec.landlock { ro /usr } }"
    ]
  let rejectedBadLL = null (rsScopes stSecBad) && rsLastRc stSecBad == 100
  stSecGood <- evalSeq st2
    [ "scope push nnp { sec.no_new_privs }"
    , "scope push box { sec.landlock { ro /etc; rx /usr /lib /lib64; net none }; sec.seccomp profile=hardened }"
    ]
  let promptTxt = formatPrompt stSecGood "/home/alice" "/home/alice/proj"
      promptOk  = T.isInfixOf "kline[nnp/box|nnp+ll+net:none+sc]:~/proj> " promptTxt
  -- Post-lockdown `scope scratch` MUST be rejected statically!
  stBadScr <- evalSeq stSecGood ["scope scratch /tmp"]
  let badScrRejected = length (rsScopes stBadScr) == 2 && rsLastRc stBadScr == 100
  stSecPop <- evalSeq stSecGood ["scope pop", "scope pop"]
  rSecPrompt <- assertEq "REPL tracks SecState across stacked scopes, formats live prompt, rejects bad landlock & post-lockdown scratch"
    (True, True, True, True)
    (rejectedBadLL, promptOk, badScrRejected, null (rsScopes stSecPop))

  -- 5. REPL: `scope scratch` persists files across 2 separate commands & deletes host dir on pop!
  rScratch <- skipIfSandboxed inSandbox "scope scratch persists files across commands and cleans up host dir on pop" $ do
    let scrTarget = tmp </> "scr-mount"
    createDirectoryIfMissing True scrTarget
    stScr <- evalSeq stSecPop
      [ "scope scratch \"" <> T.pack scrTarget <> "\" myscr"
      , "touch \"" <> T.pack (scrTarget </> "persisted.txt") <> "\""
      , "test -f \"" <> T.pack (scrTarget </> "persisted.txt") <> "\""
      ]
    let scrRc = rsLastRc stScr
        scrHostDirs = concatMap sfScratchDirs (rsScopes stScr)
    scrExistedBeforePop <- case scrHostDirs of
      (d : _) -> doesDirectoryExist d
      []      -> pure False
    stScrPop <- evalSeq stScr ["scope pop"]
    scrGoneAfterPop <- case scrHostDirs of
      (d : _) -> not <$> doesDirectoryExist d
      []      -> pure False
    assertEq "scope scratch persists files across commands and cleans up host dir on pop"
      (0, True, True, True)
      (scrRc, scrExistedBeforePop, scrGoneAfterPop, null (rsScopes stScrPop))

  -- 6. REPL: `scope from-entry` extracts setup prefix only (omitting imperative run) + :export --snapshot vs --replay round-trip!
  let recFile = tmp </> "recipe.kl"
  writeFile recFile $ unlines
    [ "meta { name = \"demo\" }"
    , "entry build {"
    , "  env.set FROM_ENTRY yes"
    , "  sec.no_new_privs"
    , "  run false"
    , "  echo should-not-run"
    , "}"
    ]
  let feOut = tmp </> "fe-out.txt"
  origCwd <- getCurrentDirectory
  setCurrentDirectory tmp
  stFe <- evalSeq stSecPop
    [ "let { FILES = fs.glob \"*.txt\" }"
    , "scope from-entry \"" <> T.pack recFile <> "\" build"
    , "sh -c 'printf \"%s:%s\" \"$FROM_ENTRY\" \"$1\" > \"" <> T.pack feOut <> "\"' _ @FILES"
    ]
  setCurrentDirectory origCwd
  feGot <- readFile feOut
  let expSnap   = renderExportScript ExportSnapshot stFe
      expReplay = renderExportScript ExportReplay stFe
      snapChecks   = either (const False) (const True) (parseScript "<snap>" expSnap >>= checkScript)
      replayChecks = either (const False) (const True) (parseScript "<replay>" expReplay >>= checkScript)
  cleanupReplState stFe
  rFromEntryExport <- assertEq "scope from-entry extracts setup prefix only & :export --snapshot/--replay produce valid .kl"
    (0, True, True, True, True, True)
    ( rsLastRc stFe
    , "yes:" `T.isPrefixOf` T.pack feGot
    , snapChecks && not (T.isInfixOf "fs.glob" expSnap) && T.isInfixOf "env.set FROM_ENTRY yes" expSnap
    , replayChecks && T.isInfixOf "fs.glob" expReplay && T.isInfixOf "env.set FROM_ENTRY yes" expReplay
    , T.isInfixOf "sec.no_new_privs" expSnap
    , not (T.isInfixOf "false" expSnap)
    )

  -- 7. Live `kline` CLI: `kline check -` (stdin pipe!) and `kline repl` with `:audit` (seccomp_unotify!)
  klineBin <- findKlineBin
  rCliRepl <- skipIfSandboxed inSandbox "kline check - reads stdin pipe & kline repl :audit captures io_uring_setup while shell stays alive" $ do
    (ecChk, outChk, _) <- readProcessWithExitCode klineBin ["check", "-"] "printf hi | cat\n"
    let replScript = unlines
          [ "scope push aud { sec.no_new_privs; sec.seccomp profile=hardened }"
          , ":audit python3 -c 'import ctypes; ctypes.CDLL(None).syscall(425, 1, 0)'"
          , "echo \"still-alive:$LAST_RC\""
          , ":quit"
          ]
    (ecRepl, outRepl, _) <- readProcessWithExitCode klineBin ["repl"] replScript
    assertTrue "kline check - reads stdin pipe & kline repl :audit captures io_uring_setup while shell stays alive"
      ( ecChk == ExitSuccess
          && "<stdin>: ok" `T.isInfixOf` T.pack outChk
          && ecRepl == ExitSuccess
          && "io_uring_setup" `T.isInfixOf` T.pack outRepl
          && "still-alive:0" `T.isInfixOf` T.pack outRepl
      )
      ("ecChk=" <> show ecChk <> " outChk=" <> outChk <> " ecRepl=" <> show ecRepl <> " outRepl=" <> outRepl)

  -- 8. REPL polish: trailing comment after scope push }, scope load with meta, :export --replay seccomp file=$BPF, multiline """ heredoc
  let metaPfxFile = tmp </> "meta-pfx.kl"
  writeFile metaPfxFile $ unlines
    [ "meta { target = \"/srv/data\" }"
    , "let { D = meta.get target }"
    , "env.set PFX_TARGET $D"
    ]
  stPolish <- evalSeq stSecPop
    [ "let { BPF = env.get KLINE_TEST_BPF default=\"/tmp/custom.bpf\" }"
    , "scope push cmt { sec.no_new_privs; sec.seccomp file=$BPF } # trailing comment"
    , "scope load mp \"" <> T.pack metaPfxFile <> "\""
    ]
  let bpfReplay = renderExportScript ExportReplay stPolish
      polishOk  = length (rsScopes stPolish) == 2
               && rsLastRc stPolish == 0
               && T.isInfixOf "env.get KLINE_TEST_BPF default=/tmp/custom.bpf" bpfReplay
               && T.isInfixOf "sec.seccomp file=$" bpfReplay
               && T.isInfixOf "env.set PFX_TARGET /srv/data" bpfReplay
  cleanupReplState stPolish

  let heredocRepl = unlines
        [ "scope push hd {"
        , "  fd.heredoc 0 '''"
        , "'single' and brace { inside"
        , "'''"
        , "}"
        , "cat"
        , ":quit"
        ]
  (ecHd, outHd, _) <- readProcessWithExitCode klineBin ["repl"] heredocRepl
  rReplPolish <- assertTrue "REPL handles trailing # comment on scope push, meta in scope load, seccomp file=$VAR replay export, and multiline '''"
    (polishOk && ecHd == ExitSuccess && "'single' and brace { inside" `T.isInfixOf` T.pack outHd)
    ("polishOk=" <> show polishOk <> " bpfReplay=" <> T.unpack bpfReplay <> " ecHd=" <> show ecHd <> " outHd=" <> outHd)

  removeDirectoryRecursive tmp
  pure [rPipeSim, rBareBraceFail, rPipePosix, rTransEnv, rTransPiv, rSecPrompt, rScratch, rFromEntryExport, rCliRepl, rReplPolish]

-- ---------------------------------------------------------------------------
-- 19. Phase 2: LineEdit, Kind-Aware Completion, Live Typestate & Job Control

testPhase2Repl :: Bool -> IO [TestResult]
testPhase2Repl inSandbox = do
  p <- getProcessID
  let tmp = "/tmp/kline-phase2-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Pure EditBuf zipper ops & history encoding/reverse-search
  let b0 = ebInsertText "alpha beta gamma" emptyEditBuf
      b1 = ebKillWordBack (ebWordLeft b0)               -- "alpha gamma" with cursor before "gamma"
      b2 = ebInsert '!' (ebEnd (ebRight (ebHome b1)))   -- "alpha gamma!"
      b3 = ebKillToEnd (ebWordRight (ebHome b2))        -- "alpha"
      b4 = ebInsertText "ok " (ebKillToStart (ebDelete (ebBackspace (ebInsert 'X' (ebLeft b3)))))
      encRound = decodeHistoryLine (encodeHistoryLine "scope push s {\n  env.set A \"a\\b\"\n}")
      hist = ["echo one", "git status", "echo two", "git diff --stat"]
      hit1 = searchHistoryReverse "git" hist 3
      hit2 = searchHistoryReverse "git" hist 2
  rLineEdit <- assertEq "Phase 2 LineEdit: EditBuf zipper ops, multiline history codec, and Ctrl-R reverse search"
    ( "alpha gamma"
    , "alpha gamma!"
    , "alpha"
    , "ok "
    , 3
    , "scope push s {\n  env.set A \"a\\b\"\n}"
    , Just (3, "git diff --stat")
    , Just (1, "git status")
    )
    ( ebText b1
    , ebText b2
    , ebText b3
    , ebText b4
    , ebCursor b4
    , encRound
    , hit1
    , hit2
    )

  -- 2. Kind-aware Tab completion ($ -> scalar ONLY, @ -> list ONLY, namespaces, scope, entries, jobs, defs)
  let cEnv = initialEnv
        { ceVars = Map.fromList
            [ ("MODE", KindScalar)
            , ("MY_SCALAR", KindScalar)
            , ("MY_LIST", KindList)
            , ("FILES", KindList)
            , ("args", KindList)
            ]
        , ceDefs = either (error . show) ceDefs (registerDef "harden-box" [] [] initialEnv)
        }
  sampleMod <- either (error . T.unpack . formatDiag) pure
    (parseScript "<mod>" "entry build { exit 0 }\nentry check { exit 0 }\n" >>= checkModule)
  let cScalar = completePure cEnv (Just sampleMod) [1, 2] [] [] "echo \"hi $MY_" 13
      cBraced = completePure cEnv (Just sampleMod) [1, 2] [] [] "echo \"${M" 9
      cList   = completePure cEnv (Just sampleMod) [1, 2] [] [] "echo @MY_" 9
      cSecNs  = completePure cEnv (Just sampleMod) [1, 2] [] [] "sec.l" 5
      cScope  = completePure cEnv (Just sampleMod) [1, 2] [] [] "scope f" 7
      cEntry  = completePure cEnv (Just sampleMod) [1, 2] [] [] ":run b" 6
      cJob    = completePure cEnv (Just sampleMod) [1, 2] [] [] "fg %" 4
      cDef    = completePure cEnv (Just sampleMod) [1, 2] ["git"] [] "hard" 4
      lcpOk   = longestCommonPrefix ["sec.landlock", "sec.no_new_privs"] == "sec."
  rComplete <- assertEq "Phase 2 Complete: $ scalar-only, @ list-only, namespaces, scope, entries, jobs, and defs"
    ( ["$MY_SCALAR"]
    , ["${MODE}", "${MY_SCALAR}"]
    , ["@MY_LIST"]
    , ["sec.landlock"]
    , ["from-entry"]
    , ["build"]
    , ["%1", "%2"]
    , ["harden-box"]
    , True
    )
    ( crMatches cScalar
    , crMatches cBraced
    , crMatches cList
    , crMatches cSecNs
    , crMatches cScope
    , crMatches cEntry
    , crMatches cJob
    , crMatches cDef
    , lcpOk
    )

  -- 3. Live typestate & kind diagnostic preview (high-signal only, zero parse-flicker noise!)
  let hIncomplete = computeLiveHint cEnv "" "scope push box { sec.land"
      hTypestate  = computeLiveHint cEnv "" "scope push box { sec.landlock { ro /etc }"
      hOkPrefix   = computeLiveHint cEnv "" "scope push box { sec.no_new_privs; sec.seccomp profile=hardened"
      hKindBad    = computeLiveHint cEnv "" "echo $FILES"
      hPhaseBad   = computeLiveHint cEnv "" "scope push bad { exec /bin/true }"
      bgStripOk   = stripTrailingBg "sleep 5 & # note" == ("sleep 5", True)
                 && stripTrailingBg "echo 'a &'" == ("echo 'a &'", False)
  rLiveHint <- assertTrue "Phase 2 live typestate preview suppresses incomplete syntax while flagging typestate/kind/phase errors & ok delta"
    ( hIncomplete == HintNone
        && (case hTypestate of HintError m -> "sec.no_new_privs" `T.isInfixOf` m; _ -> False)
        && (case hOkPrefix  of HintOk m    -> "+nnp" `T.isInfixOf` m && "+sc" `T.isInfixOf` m; _ -> False)
        && (case hKindBad   of HintError m -> "is a list" `T.isInfixOf` m; _ -> False)
        && (case hPhaseBad  of HintError m -> "terminal action" `T.isInfixOf` m; _ -> False)
        && bgStripOk
    )
    ("inc=" <> show hIncomplete <> " ts=" <> show hTypestate <> " ok=" <> show hOkPrefix <> " kd=" <> show hKindBad <> " ph=" <> show hPhaseBad)

  -- 4. Live Linux POSIX SIGTSTP -> JobStopped -> fg resume (normal process, zero zombies)
  let normOut = tmp </> "resumed.txt"
  normChecked <- either (error . T.unpack . formatDiag) pure
    (parseScript "<stop-norm>"
      ("/bin/sh -c 'kill -TSTP $$; printf resumed > \"" <> T.pack normOut <> "\"'\n")
      >>= checkScript)
  (normPid, _) <- spawnPosixJob False False False [] [] (lowerScript normChecked)
  (normSt1, _) <- waitPosixJob False normPid Nothing []
  (normSt2, _) <- resumePosixJobFg False normPid Nothing Nothing []
  normGot <- readFile normOut
  rStopNorm <- assertEq "Phase 2 live Linux SIGTSTP -> JobStopped -> fg resume completes cleanly"
    (JobStopped 20, JobExited 0, "resumed")
    (normSt1, normSt2, normGot)

  -- 5. Live Linux :audit job SIGTSTP -> bg resume -> seccomp_unotify serviced in background without kernel stall!
  rStopAudit <- skipIfSandboxed inSandbox "Phase 2 live Linux :audit SIGTSTP -> bg resume services seccomp_unotify without stalling & leaves zero zombies" $ do
    let audDoneFile = tmp </> "aud-bg-done.txt"
    audChecked <- either (error . T.unpack . formatDiag) pure
      (parseScript "<stop-audit>" (T.unlines
        [ "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "/usr/bin/python3 -c 'import os, signal, ctypes, errno; os.kill(os.getpid(), signal.SIGTSTP); libc=ctypes.CDLL(None, use_errno=True); r=libc.syscall(425, 1, 0); assert r == -1 and ctypes.get_errno() == errno.EPERM; open(\"" <> T.pack audDoneFile <> "\", \"w\").write(\"ok\")'"
        ]) >>= checkScript)
    (audPid, mAud) <- spawnPosixJob False False True [] [] (lowerScript audChecked)
    case mAud of
      Nothing -> pure (Fail "Phase 2 :audit SIGTSTP/bg" "AuditSession creation returned Nothing")
      Just aud -> do
        (audSt1, _) <- waitPosixJob False audPid (Just aud) []
        -- Resume the audited job in the BACKGROUND while a separate foreground job runs
        -- (passing `[aud]` as bgAuds proves foreground wait services background seccomp_unotify!)
        resumePosixJobBg audPid
        let fgSleeperSrc = "/usr/bin/python3 -c 'import time, os\nfor _ in range(50):\n if os.path.exists(\"" <> T.pack audDoneFile <> "\"): break\n time.sleep(0.02)'\n"
        fgSleeper <- either (error . T.unpack . formatDiag) pure (parseScript "<fg-wait>" fgSleeperSrc >>= checkScript)
        (fgPid, _) <- spawnPosixJob False False False [aud] [] (lowerScript fgSleeper)
        (fgSt, _)  <- waitPosixJob False fgPid Nothing [aud]
        -- Wait/reap the now-finished background audited child and verify its io_uring_setup event!
        (audSt2, _) <- waitPosixJob False audPid (Just aud) []
        evs <- auditSessionReadEvents aud
        auditSessionClose aud
        let hitIoUring = any (\case AuditSeccomp s _ _ -> s == "io_uring_setup"; _ -> False) evs
        mLeftover <- pollJobPid audPid
        assertEq "Phase 2 live Linux :audit SIGTSTP -> bg resume services seccomp_unotify without stalling & leaves zero zombies"
          (JobStopped 20, JobExited 0, JobExited 0, True, Nothing)
          (audSt1, fgSt, audSt2, hitIoUring, mLeftover)

  -- 6. Live `kline repl` CLI: background `:audit <cmd> &`, `jobs`, `fg %1`, and capture of io_uring_setup!
  klineBin <- findKlineBin
  rReplJobs <- skipIfSandboxed inSandbox "Phase 2 kline repl supports :audit <cmd> &, jobs, and fg %1 with live denial capture" $ do
    let bgReplScript = unlines
          [ "scope push aud { sec.no_new_privs; sec.seccomp profile=hardened }"
          , ":audit /usr/bin/python3 -c 'import ctypes, time; time.sleep(0.15); ctypes.CDLL(None).syscall(425, 1, 0)' &"
          , "jobs"
          , "fg %1"
          , "echo \"after-fg:$LAST_RC\""
          , ":quit"
          ]
    (ecBg, outBg, errBg) <- readProcessWithExitCode klineBin ["repl"] bgReplScript
    assertTrue "Phase 2 kline repl supports :audit <cmd> &, jobs, and fg %1 with live denial capture"
      ( ecBg == ExitSuccess
          && "[1]" `T.isInfixOf` T.pack outBg
          && "[audit]" `T.isInfixOf` T.pack outBg
          && "io_uring_setup" `T.isInfixOf` T.pack outBg
          && "after-fg:0" `T.isInfixOf` T.pack outBg
      )
      ("ecBg=" <> show ecBg <> " outBg=" <> outBg <> " errBg=" <> errBg)

  -- 7. Real Linux PTY end-to-end test of raw-termios LineEdit + kind-aware Tab completion!
  rPty <- skipIfSandboxed inSandbox "Phase 2 real Linux PTY exercises raw-termios LineEdit, $MY_<Tab> scalar completion, and persists history" $ do
    let ptyDriver = unlines
          [ "import os, pty, select, subprocess, time"
          , "master, slave = pty.openpty()"
          , "env = dict(os.environ, XDG_STATE_HOME=" <> show tmp <> ")"
          , "p = subprocess.Popen([" <> show klineBin <> ", 'repl'], stdin=slave, stdout=slave, stderr=slave, env=env, close_fds=True, start_new_session=True)"
          , "os.close(slave)"
          , "def drain(wait=0.25):"
          , "  out = b''"
          , "  end = time.time() + wait"
          , "  while time.time() < end:"
          , "    r, _, _ = select.select([master], [], [], 0.05)"
          , "    if r:"
          , "      try:"
          , "        chunk = os.read(master, 4096)"
          , "        if not chunk: break"
          , "        out += chunk"
          , "      except OSError: break"
          , "  return out"
          , "buf = drain(0.4)"
          , "os.write(master, b'let { MY_SCALAR = \"tab-ok\"; MY_LIST = [\"a\"] }\\r')"
          , "buf += drain(0.3)"
          , "os.write(master, b'echo $MY_\\t\\r')"
          , "buf += drain(0.3)"
          , "os.write(master, b':quit\\r')"
          , "buf += drain(0.4)"
          , "rc = p.wait(timeout=5)"
          , "os.close(master)"
          , "txt = buf.decode('utf-8', 'replace')"
          , "assert rc == 0 and 'tab-ok' in txt, f'rc={rc} txt={txt!r}'"
          , "print('PTY_OK')"
          ]
    (ecPty, outPty, errPty) <- readProcessWithExitCode "/usr/bin/python3" ["-c", ptyDriver] ""
    histPersisted <- doesFileExist (tmp </> "kline" </> "history")
    assertTrue "Phase 2 real Linux PTY exercises raw-termios LineEdit, $MY_<Tab> scalar completion, and persists history"
      (ecPty == ExitSuccess && "PTY_OK" `T.isInfixOf` T.pack outPty && histPersisted)
      ("ecPty=" <> show ecPty <> " outPty=" <> outPty <> " errPty=" <> errPty <> " hist=" <> show histPersisted)

  removeDirectoryRecursive tmp
  pure [rLineEdit, rComplete, rLiveHint, rStopNorm, rStopAudit, rReplJobs, rPty]

-- ---------------------------------------------------------------------------
-- 20. Interactive Audited Entry & Op-Level Continuation Stepper (:step)

testStepDebugger :: Bool -> IO [TestResult]
testStepDebugger inSandbox = do
  p <- getProcessID
  klineBin <- findKlineBin
  let tmp      = "/tmp/kline-step-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Declaration-order cmEntryOrder, meta.steps resolution, and CLI `kline entries`
  let orderFile = tmp </> "order.kl"
      orderSrc  = T.unlines
        [ "entry zeta { exit 0 }"
        , "entry alpha { exit 0 }"
        , "entry middle { exit 0 }"
        ]
  writeFile orderFile (T.unpack orderSrc)
  orderMod <- either (error . T.unpack . formatDiag) pure (parseScript "<ord>" orderSrc >>= checkModule)
  metaStepMod <- either (error . T.unpack . formatDiag) pure
    (parseScript "<msteps>" (T.unlines
      [ "meta { steps = [\"prepare\", \"build\"] }"
      , "entry clean { exit 0 }"
      , "entry build { exit 0 }"
      , "entry prepare { exit 0 }"
      ]) >>= checkModule)
  (ecEnt, outEnt, _) <- readProcessWithExitCode klineBin ["entries", orderFile] ""
  let resolvedOrder = fmap (map fst) (resolveModuleSteps orderMod [])
      resolvedMeta  = fmap (map fst) (resolveModuleSteps metaStepMod [])
      resolvedExpl  = fmap (map fst) (resolveModuleSteps metaStepMod ["clean"])
      resolvedBad   = case resolveModuleSteps metaStepMod ["missing"] of
        Left err -> "unknown entry 'missing'" `T.isInfixOf` err
        Right _  -> False
  rOrder <- assertEq "cmEntryOrder, resolveModuleSteps (meta.steps / declaration order / explicit), and CLI entries preserve source order"
    ( ["zeta", "alpha", "middle"]
    , Right ["zeta", "alpha", "middle"]
    , Right ["prepare", "build"]
    , Right ["clean"]
    , True
    , ExitSuccess
    , ["zeta", "alpha", "middle"]
    )
    ( cmEntryOrder orderMod
    , resolvedOrder
    , resolvedMeta
    , resolvedExpl
    , resolvedBad
    , ecEnt
    , T.lines (T.pack outEnt)
    )

  -- 2. Kind-aware Tab completion & live hint for :step / :step --ops
  let cStepDir  = completePure initialEnv (Just metaStepMod) [] [] [] ":s" 2
      cStepEnt  = completePure initialEnv (Just metaStepMod) [] [] [] ":step " 6
      cStepOps  = completePure initialEnv (Just metaStepMod) [] [] [] ":step --ops p" 13
      cStep2    = completePure initialEnv (Just metaStepMod) [] [] [] ":step prepare b" 15
      hStepHint = computeLiveHint initialEnv "" ":step build"
  rStepComp <- assertEq ":step and :step --ops Tab completion + live hint suppression"
    ( [":step"]
    , ["--ops", "build", "clean", "prepare"]
    , ["prepare"]
    , ["build"]
    , HintNone
    )
    ( crMatches cStepDir
    , crMatches cStepEnt
    , crMatches cStepOps
    , crMatches cStep2
    , hStepHint
    )

  -- 3. CLI `kline step`: [v]iew, [d]ebug nested REPL, [R]un, audited seccomp_unotify denial + [s]kip
  rEntryStep <- skipIfSandboxed inSandbox "kline step supports [v]iew, nested [d]ebug, [R]un, audited seccomp_unotify denial capture, and [s]kip" $ do
    let recipeFile = tmp </> "recipe.kl"
    writeFile recipeFile $ unlines
      [ "entry prep {"
      , "  env.set STEP_MSG \"hello-step\""
      , "  /bin/sh -c 'echo \"prep:$STEP_MSG\"'"
      , "}"
      , "entry deny {"
      , "  sec.no_new_privs"
      , "  sec.seccomp profile=hardened"
      , "  /usr/bin/python3 -c 'import ctypes, sys; r=ctypes.CDLL(None).syscall(425, 1, 0); sys.exit(42 if r < 0 else 0)'"
      , "}"
      , "entry finish {"
      , "  /bin/echo \"finish-ok\""
      , "}"
      ]
    let entryAnswers = unlines
          [ "v"                         -- view prep Plan
          , "d"                         -- enter nested [d]ebug shell under prep's setup prefix
          , "/bin/sh -c 'echo \"dbg:$STEP_MSG\"'"
          , ":quit"                     -- return cleanly to prep prompt
          , "r"                         -- run prep -> ok (exit 0)
          , "r"                         -- run deny -> fails exit 42 + captures io_uring_setup
          , "s"                         -- skip failed deny
          , ""                          -- Enter -> default [R]un finish -> ok (exit 0)
          ]
    (ecStep, outStep, errStep) <- readProcessWithExitCode klineBin ["step", recipeFile] entryAnswers
    let outStepT = T.pack outStep
    assertTrue "kline step supports [v]iew, nested [d]ebug, [R]un, audited seccomp_unotify denial capture, and [s]kip"
      ( ecStep == ExitSuccess
          && "==> [1/3] prep" `T.isInfixOf` outStepT
          && "env.set STEP_MSG hello-step" `T.isInfixOf` outStepT
          && "kline debug shell [entry: prep]" `T.isInfixOf` outStepT
          && "dbg:hello-step" `T.isInfixOf` outStepT
          && "prep:hello-step" `T.isInfixOf` outStepT
          && "==> [2/3] deny" `T.isInfixOf` outStepT
          && "[nnp+sc]" `T.isInfixOf` outStepT
          && "FAILED (exit 42)" `T.isInfixOf` outStepT
          && "io_uring_setup" `T.isInfixOf` outStepT
          && "finish-ok" `T.isInfixOf` outStepT
      )
      ("ec=" <> show ecStep <> " out=" <> outStep <> " err=" <> errStep)

  -- 4. CLI `kline step --ops`: frozen host `let capture`, `defer` LIFO cleanup,
  --    rootless `ns.pivot_root`, mid-script `[d]ebug` BEFORE `sec.seccomp`, and `[c]ontinue`!
  rOpStep <- skipIfSandboxed inSandbox "kline step --ops freezes let capture, runs mid-pivot_root [d]ebug before seccomp, [c]ontinues audited, and runs defer on exit" $ do
    let opsFile   = tmp </> "ops.kl"
        deferFlag = tmp </> "defer-ran.txt"
        opsRoot   = tmp </> "ops-root"
    writeFile opsFile $ unlines
      [ "let { ROOT = capture { /bin/sh -c 'mkdir -p " <> opsRoot <> " && printf %s " <> opsRoot <> "' } }"
      , "defer { /bin/sh -c 'rm -rf \"$1\" && printf cleaned > " <> deferFlag <> "' -- $ROOT }"
      , "ns.unshare user mount map_root=false"
      , "ns.tmpfs $ROOT size=32MiB"
      , "ns.bind_ro /usr \"$ROOT/usr\""
      , "ns.symlink usr/bin \"$ROOT/bin\""
      , "ns.symlink usr/lib \"$ROOT/lib\""
      , "ns.symlink usr/lib \"$ROOT/lib64\""
      , "ns.pivot_root $ROOT"
      , "sec.no_new_privs"
      , "sec.seccomp profile=hardened"
      , "/usr/bin/python3 -c 'import ctypes; r=ctypes.CDLL(None).syscall(425, 1, 0); print(\"ops-done:\" + str(r))'"
      ]
    let opsAnswers = unlines
          [ ""   -- 1/12: let ROOT = capture ... (frozen once!)
          , ""   -- 2/12: defer { ... } (registered for exit!)
          , ""   -- 3/12: ns.unshare user mount
          , ""   -- 4/12: ns.tmpfs $ROOT
          , ""   -- 5/12: ns.bind_ro /usr
          , ""   -- 6/12: ns.symlink bin
          , ""   -- 7/12: ns.symlink lib
          , ""   -- 8/12: ns.symlink lib64
          , ""   -- 9/12: ns.pivot_root $ROOT
          , "d"  -- before 10/12 (sec.no_new_privs): drop into live [d]ebug shell INSIDE pivot_root!
          , "/bin/sh -c 'if [ -d /home ]; then echo PIVOT_LEAK; else echo PIVOT_DEBUG_OK; fi'"
          , ":quit"
          , ""   -- 10/12: sec.no_new_privs
          , "c"  -- 11/12: [c]ontinue -> runs sec.seccomp + python3 terminal audited!
          ]
    (ecOps, outOps, errOps) <- readProcessWithExitCode klineBin ["step", "--ops", opsFile] opsAnswers
    let outOpsT = T.pack outOps
    deferRan <- doesFileExist deferFlag
    rootStillExists <- doesDirectoryExist opsRoot
    assertTrue "kline step --ops freezes let capture, runs mid-pivot_root [d]ebug before seccomp, [c]ontinues audited, and runs defer on exit"
      ( ecOps == ExitSuccess
          && ("bound $ROOT = " <> T.pack (show opsRoot)) `T.isInfixOf` outOpsT
          && "registered defer cleanup" `T.isInfixOf` outOpsT
          && "sec: [pivot+ns:mnt]" `T.isInfixOf` outOpsT
          && "PIVOT_DEBUG_OK" `T.isInfixOf` outOpsT
          && "sec: [nnp+pivot+ns:mnt]" `T.isInfixOf` outOpsT
          && "ops-done:-1" `T.isInfixOf` outOpsT
          && "io_uring_setup" `T.isInfixOf` outOpsT
          && deferRan
          && not rootStillExists
      )
      ("ec=" <> show ecOps <> " deferRan=" <> show deferRan <> " rootExists=" <> show rootStillExists <> " out=" <> outOps <> " err=" <> errOps)

  -- 5. Real Linux PTY test: outer REPL + `scope scratch` + `:load` + `:step` + nested `[d]ebug`
  --    preserves outer TTY/sigchld session AND does not delete outer `scope scratch` dir!
  rPtyStep <- skipIfSandboxed inSandbox "Real Linux PTY :step + nested [d]ebug preserves outer TTY session & scope scratch until outer :quit" $ do
    let ptyMod = tmp </> "pty-mod.kl"
    writeFile ptyMod $ unlines
      [ "entry first {"
      , "  env.set PTY_TAG \"from-first\""
      , "  /bin/sh -c 'echo \"run1:$PTY_TAG\"'"
      , "}"
      , "entry second {"
      , "  /bin/echo \"run2:ok\""
      , "}"
      ]
    let ptyDriver = unlines
          [ "import os, pty, re, select, subprocess, time"
          , "master, slave = pty.openpty()"
          , "env = dict(os.environ, XDG_STATE_HOME=" <> show tmp <> ")"
          , "p = subprocess.Popen([" <> show klineBin <> ", 'repl'], stdin=slave, stdout=slave, stderr=slave, env=env, close_fds=True, start_new_session=True)"
          , "os.close(slave)"
          , "def drain(wait=0.25):"
          , "  out = b''"
          , "  end = time.time() + wait"
          , "  while time.time() < end:"
          , "    r, _, _ = select.select([master], [], [], 0.05)"
          , "    if r:"
          , "      try:"
          , "        chunk = os.read(master, 4096)"
          , "        if not chunk: break"
          , "        out += chunk"
          , "      except OSError: break"
          , "  return out"
          , "def send(s, wait=0.3):"
          , "  os.write(master, s.encode())"
          , "  return drain(wait)"
          , "buf = drain(0.4)"
          , "buf += send('scope scratch /tmp/kline-pty-work\\r', 0.35)"
          , "m = re.search(r'(/tmp/kline-scratch-[0-9-]+)', buf.decode('utf-8', 'replace'))"
          , "assert m, f'no scratch dir in {buf!r}'"
          , "scratch_dir = m.group(1)"
          , "assert os.path.isdir(scratch_dir), f'missing {scratch_dir}'"
          , "buf += send(':load " <> ptyMod <> "\\r', 0.3)"
          , "buf += send(':step\\r', 0.3)"
          , "buf += send('d\\r', 0.35)"
          , "buf += send('/bin/sh -c \\'echo dbg:$PTY_TAG\\'\\r', 0.35)"
          , "buf += send(':quit\\r', 0.35)"
          , "assert os.path.isdir(scratch_dir), f'nested debug deleted outer scratch dir {scratch_dir}!'"
          , "buf += send('r\\r', 0.35)"
          , "buf += send('r\\r', 0.35)"
          , "buf += send('echo AFTER_STEP_ALIVE\\r', 0.35)"
          , "buf += send(':quit\\r', 0.4)"
          , "rc = p.wait(timeout=5)"
          , "os.close(master)"
          , "txt = buf.decode('utf-8', 'replace')"
          , "assert rc == 0, f'rc={rc} txt={txt!r}'"
          , "for needle in ['dbg:from-first', 'run1:from-first', 'run2:ok', 'AFTER_STEP_ALIVE']:"
          , "  assert needle in txt, f'missing {needle} in {txt!r}'"
          , "assert not os.path.exists(scratch_dir), f'outer scratch dir leaked after outer quit: {scratch_dir}'"
          , "print('PTY_STEP_OK')"
          ]
    (ecPtyStep, outPtyStep, errPtyStep) <- readProcessWithExitCode "/usr/bin/python3" ["-c", ptyDriver] ""
    assertTrue "Real Linux PTY :step + nested [d]ebug preserves outer TTY session & scope scratch until outer :quit"
      (ecPtyStep == ExitSuccess && "PTY_STEP_OK" `T.isInfixOf` T.pack outPtyStep)
      ("ec=" <> show ecPtyStep <> " out=" <> outPtyStep <> " err=" <> errPtyStep)

  removeDirectoryRecursive tmp
  pure [rOrder, rStepComp, rEntryStep, rOpStep, rPtyStep]

-- ---------------------------------------------------------------------------
-- Constraint hardening: FD typestate, Verify backend & semantic diff,
-- bounded capture, Sim fuel & repeat max=N, kDefer SIGTERM, LineEdit paste

testConstraintHardening :: Bool -> IO [TestResult]
testConstraintHardening inSandbox = do
  p <- getProcessID
  klineBin <- findKlineBin
  let tmp      = "/tmp/kline-constraints-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Static FD-liveness & protected-FD typestate in Check.hs
  let checkFail label src needle =
        case parseScript "<fd-bad>" src >>= checkScript of
          Left d | needle `T.isInfixOf` formatDiag d -> Pass label
          Left d  -> Fail label ("wrong diag: " <> T.unpack (formatDiag d))
          Right _ -> Fail label "expected typestate rejection, got Right"
      checkOk label src =
        case parseScript "<fd-ok>" src >>= checkScript of
          Right _ -> Pass label
          Left d  -> Fail label ("unexpected error: " <> T.unpack (formatDiag d))

      rFdTests =
        [ checkFail "FD typestate: rejects fd.close on locked fd 9"
            "fd.open 9 rw /tmp/a.lock\nfd.lock 9 exclusive\nfd.close 9\nexit 0\n"
            "would release locked fd 9"
        , checkFail "FD typestate: rejects fd.close 3.. over locked fd 9 (maur lock protection)"
            "fd.open 9 rw /tmp/a.lock\nfd.lock 9 exclusive\nfd.close 3..\nexit 0\n"
            "would close protected locked fd 9"
        , checkFail "FD typestate: rejects fd.close 3.. over sealed memfd 8 (Tangled JWT protection)"
            "fd.heredoc 8 \"secret\"\nfd.close 3..\nexit 0\n"
            "would close protected sealed memfd fd 8"
        , checkFail "FD typestate: rejects fd.close 3.. over pre-bound listening socket 3"
            "fd.listen_tcp 3 \"127.0.0.1:0\"\nfd.close 3..\nexit 0\n"
            "would close protected listening socket fd 3"
        , checkFail "FD typestate: rejects overwriting protected sealed memfd fd 8"
            "fd.heredoc 8 \"secret\"\nfd.open 8 read /dev/null\nexit 0\n"
            "would overwrite protected sealed memfd fd 8"
        , checkFail "FD typestate: rejects fd.lock on closed fd"
            "fd.close 4\nfd.lock 4 exclusive\nexit 0\n"
            "references closed fd 4"
        , checkFail "FD typestate: rejects fd.copy from closed fd"
            "fd.close 4..\nfd.copy 0 <- 4\nexit 0\n"
            "references closed fd 4"
        , checkFail "FD typestate: conservative splice join preserves locked fd protection"
            "splice \"a\" == \"a\" { fd.open 9 rw /tmp/x; fd.lock 9 exclusive }\nfd.close 9\nexit 0\n"
            "would release locked fd 9"
        , checkOk "FD typestate: allows fd.close 10.. after fd.lock 9 and fd.heredoc 8"
            "fd.open 9 rw /tmp/a.lock\nfd.lock 9 exclusive\nfd.heredoc 8 \"tok\"\nfd.close 10..\nexit 0\n"
        , checkOk "FD typestate: allows reusing stdio fd 0 with fd.heredoc and closing fd 9 in forked child"
            "fd.open 9 rw /tmp/a.lock\nfd.lock 9 exclusive\nfd.heredoc 0 \"a\"\nfd.heredoc 0 \"b\"\nguard { fd.close 9; exit 0 }\nexit 0\n"
        ]

  -- 2. Tagless-final Kline.Backend.Verify on direct Haskell eDSL programs + semantic diffing
  let badEdslLandlock :: KlineTerm r => Closed r
      badEdslLandlock = closed $ do
        landlock [LLPath LLRead (lit "/etc")]
        exit 0
      badEdslMountAfterSeccomp :: KlineTerm r => Closed r
      badEdslMountAfterSeccomp = closed $ do
        unshare [NsUser, NsMount] False
        noNewPrivs
        seccomp (SeccompByProfile SeccompHardened)
        mountBindRo (lit "/usr") (lit "/mnt/usr")
        exit 0
      badEdslLockedFd :: KlineTerm r => Closed r
      badEdslLockedFd = closed $ do
        fdOpen (Fd 9) OpenRW defaultOpenOpts (lit "/tmp/pkg.lock")
        fdLock (Fd 9) LockExclusive False
        fdCloseFrom (Fd 3)
        exit 0
      tightBox :: KlineTerm r => Closed r
      tightBox = closed $ do
        fdOpen (Fd 9) OpenRW defaultOpenOpts (lit "/tmp/pkg.lock")
        fdLock (Fd 9) LockExclusive False
        fdHeredoc (Fd 8) (lit "jwt")
        fdCloseFrom (Fd 10)
        unshare [NsUser, NsNet, NsMount, NsUts] False
        mountTmpfs (lit "/mnt") (Just (64 * 1024 * 1024))
        mountBindRo (lit "/usr") (lit "/mnt/usr")
        pivotRoot (lit "/mnt")
        mountRemountRo (lit "/")
        capDrop []
        noNewPrivs
        landlock [LLPath LLReadExec (lit "/usr"), LLNetNone, LLScope LLScopeSignals]
        seccomp (SeccompByProfile SeccompHardened)
        exec (lit "make") [arg (lit "-j4")]
      relaxedBox :: KlineTerm r => Closed r
      relaxedBox = closed $ do
        fdOpen (Fd 9) OpenRW defaultOpenOpts (lit "/tmp/pkg.lock")
        fdLock (Fd 9) LockExclusive False
        unshare [NsUser, NsMount, NsUts] True
        mountTmpfs (lit "/mnt") (Just (64 * 1024 * 1024))
        mountBindRw (lit "/usr") (lit "/mnt/usr")
        mountBindRo (lit "/opt/sdk") (lit "/mnt/opt/sdk")
        pivotRoot (lit "/mnt")
        capDrop [CapNetBindService]
        noNewPrivs
        landlock [LLPath LLReadWriteExec (lit "/usr"), LLScope LLScopeSignals]
        seccomp (SeccompByProfile SeccompHardened)
        repeatWhile [1] (closed (exec (lit "curl") [arg (lit "https://example.com")]))

  rVerifyBad <- assertEq "Verify backend catches SecState + FdState violations directly on Haskell eDSL"
    (True, True, True)
    ( either (any ("no_new_privs" `T.isInfixOf`)) (const False) (verify badEdslLandlock)
    , either (any ("profile=hardened" `T.isInfixOf`)) (const False) (verify badEdslMountAfterSeccomp)
    , either (any ("protected locked fd 9" `T.isInfixOf`)) (const False) (verify badEdslLockedFd)
    )

  rVerifySummaryAndDiff <- case (verifyReport tightBox, verifyReport relaxedBox) of
    (Right sTight, Right sRelax) ->
      let deltas  = diffVerifySummaries sTight sRelax
          revDelt = diffVerifySummaries sRelax sTight
          descs   = map cdDesc deltas
      in assertEq "VerifySummary extraction & semantic diffVerifySummaries detect widenings vs narrowings"
           ( True, False, True, Set.singleton (Fd 9), Set.singleton (Fd 8), Set.singleton "make", False
           , True, False
           , True, True, True, True, True, True
           )
           ( vsPivotRoot sTight
           , vsMapRoot sTight
           , secNetDenied (vsPeakSec sTight)
           , vsLockedFds sTight
           , vsSealedFds sTight
           , vsExecProgs sTight
           , vsHasUnboundedRepeat sTight
           , hasCapWidening deltas
           , hasCapWidening revDelt
           , any ("net:none" `T.isInfixOf`) descs
           , any ("map_root=true" `T.isInfixOf`) descs
           , any ("bind:/usr (ro -> rw)" `T.isInfixOf`) descs
           , any ("bind_ro:/opt/sdk" `T.isInfixOf`) descs
           , any ("unbounded repeat" `T.isInfixOf`) descs
           , any ("cap:NET_BIND_SERVICE" `T.isInfixOf`) descs
           )
    other -> pure (Fail "VerifySummary & diff" (show other))

  -- 3. Sim SecState parity + Sim step fuel + repeat max=N (Sim + Plan + Posix)
  let (rcBadSimMount, _) = runSim defaultMockOS badEdslMountAfterSeccomp
      (rcBadSimLl, _)    = runSim defaultMockOS badEdslLandlock
      infLoop :: KlineTerm r => Closed r
      infLoop = closed (repeatWhile [0] (closed (exit 0)))
      (rcFuel, osFuel) = runSim defaultMockOS { simMaxSteps = Just 5 } infLoop
      boundedLoopSrc = "repeat ok=[0] max=3 { echo tick }\n"
  rSimBounds <- case parseScript "<rep>" boundedLoopSrc >>= checkScript of
    Left d -> pure (Fail "repeat max=3 parse" (T.unpack (formatDiag d)))
    Right checked ->
      let planTxt    = renderPlan (lowerScript checked)
          rtOk       = either (const False) (const True) (parseScript "<rt>" planTxt >>= checkScript)
          (rc3, os3) = runSim defaultMockOS (lowerScript checked)
          vBound     = either (const False) (not . vsHasUnboundedRepeat) (verifyReport (lowerScript checked))
      in assertEq "Sim enforces SecState parity, step fuel (124), and bounded repeat max=3 round-trip"
           (111, 111, 124, True, 0, "tick\ntick\ntick\n", True, True, True)
           (rcBadSimMount, rcBadSimLl, rcFuel, simBudgetHit osFuel, rc3, simStdout os3, rtOk, "max=3" `T.isInfixOf` planTxt, vBound)

  -- 4. Bounded capture max_bytes= (Sim + Plan + live Linux Posix killing infinite producer)
  let capSimSrc = "let { A = capture max_bytes=4 { printf \"12345\" } }\necho $A\n"
      capSimOk  = "let { A = capture max_bytes=5 { printf \"12345\" } }\necho $A\n"
  rCapSim <- case (parseScript "<c1>" capSimSrc >>= checkScript, parseScript "<c2>" capSimOk >>= checkScript) of
    (Right cOver, Right cOk) ->
      let (rcOver, _) = runSim defaultMockOS (lowerScript cOver)
          (rcOk, osOk) = runSim defaultMockOS (lowerScript cOk)
          planOver = renderPlan (lowerScript cOver)
          rtOk = either (const False) (const True) (parseScript "<crt>" planOver >>= checkScript)
      in assertEq "Sim + Plan enforce capture max_bytes= overflow (100) and round-trip"
           (100, 0, "12345\n", True, True)
           (rcOver, rcOk, simStdout osOk, "max_bytes=4" `T.isInfixOf` planOver, rtOk)
    other -> pure (Fail "capture max_bytes sim" (show other))

  let capPosixSrc = "let { X = capture max_bytes=256 { /bin/sh -c 'while true; do printf AAAAAAAAAAAAAAAA; done' } }\necho $X\n"
  rCapPosix <- case parseScript "<cpx>" capPosixSrc >>= checkScript of
    Left d -> pure (Fail "capture max_bytes posix parse" (T.unpack (formatDiag d)))
    Right c -> do
      rc <- runPosix [] (lowerScript c)
      assertEq "live Linux Posix bounded capture aborts infinite producer with exit 100 without OOM" 100 rc

  -- 5. Live Linux kDefer SIGTERM bracketing: cleanup runs even when parent receives SIGTERM!
  let deferFlag = tmp </> "sigterm-cleaned.txt"
      deferScript = "defer { /bin/sh -c 'printf cleaned > \"" <> deferFlag <> "\"' }\nsleep 30\n"
      sigDriver = unlines
        [ "import os, signal, subprocess, time"
        , "p = subprocess.Popen([" <> show klineBin <> ", '-c', " <> show deferScript <> "])"
        , "time.sleep(0.2)"
        , "p.send_signal(signal.SIGTERM)"
        , "rc = p.wait(timeout=5)"
        , "print(f'RC={rc}')"
        ]
  (ecSig, outSig, errSig) <- readProcessWithExitCode "/usr/bin/python3" ["-c", sigDriver] ""
  flagExists <- doesFileExist deferFlag
  flagTxt <- if flagExists then T.pack <$> readFile deferFlag else pure ""
  rDeferSig <- assertTrue "live Linux kDefer runs cleanup and exits 143 when parent receives SIGTERM"
    (ecSig == ExitSuccess && "RC=143" `T.isInfixOf` T.pack outSig && flagExists && flagTxt == "cleaned")
    ("ec=" <> show ecSig <> " out=" <> outSig <> " err=" <> errSig <> " flag=" <> show flagTxt)

  -- 6. CLI `kline check --bounded` & `kline plan --hash`
  let unboundedFile = tmp </> "unbounded.kl"
      boundedFile   = tmp </> "bounded.kl"
  writeFile unboundedFile "repeat ok=[0] { exit 0 }\n"
  writeFile boundedFile   "env.set FOO bar\nrepeat ok=[0] max=2 { exit 0 }\n"
  (ecB1, _, errB1) <- readProcessWithExitCode klineBin ["check", "--bounded", unboundedFile] ""
  (ecB2, outB2, _) <- readProcessWithExitCode klineBin ["check", "--bounded", boundedFile] ""
  (ecPl, outPl, _) <- readProcessWithExitCode klineBin ["plan", boundedFile] ""
  (ecHs, outHs, _) <- readProcessWithExitCode klineBin ["plan", "--hash", boundedFile] ""
  let hashTxt = T.strip (T.pack outHs)
      wantSha = sha256Hex (TE.encodeUtf8 (T.pack outPl))
      wantPl  = case parseScript boundedFile (T.pack "env.set FOO bar\nrepeat ok=[0] max=2 { exit 0 }\n") >>= checkScript of
        Right c -> planSha256 (lowerScript c)
        Left _  -> ""
  rCliBoundsHash <- assertEq "CLI `kline check --bounded` and `kline plan --hash` match FIPS 180-4 SHA-256"
    (True, ExitSuccess, True, ExitSuccess, ExitSuccess, 64, wantSha, wantPl)
    ( ecB1 /= ExitSuccess && "unbounded 'repeat'" `T.isInfixOf` T.pack errB1
    , ecB2
    , "ok (bounded)" `T.isInfixOf` T.pack outB2
    , ecPl
    , ecHs
    , T.length hashTxt
    , hashTxt
    , hashTxt
    )

  -- 7. LineEdit Unicode displayWidth, multiline layoutCursorPos, sanitizePastedBytes & real PTY bracketed paste
  rLineEditPure <- assertEq "LineEdit displayWidth, layoutCursorPos, and sanitizePastedBytes handle wide chars, CSI, CRLF & escapes"
    ( 1, 2, 0, 7, (1, 2), "env.set A 1\necho  ok" )
    ( charDisplayWidth 'a'
    , charDisplayWidth '\x4e2d'
    , charDisplayWidth '\x0301'
    , displayWidth "\x1b[32mab\x1b[0m\x4e2d\x0301\&cde"
    , layoutCursorPos 10 "ab\ncd"
    , sanitizePastedBytes (BS8.pack "env.set A 1\r\necho\t\x1b[31mok")
    )

  rPtyPaste <- skipIfSandboxed inSandbox "Real Linux PTY bracketed paste buffers multiline snippet without auto-executing until Enter" $ do
    let pasteDriver = unlines
          [ "import os, pty, select, subprocess, time"
          , "master, slave = pty.openpty()"
          , "env = dict(os.environ, XDG_STATE_HOME=" <> show tmp <> ")"
          , "p = subprocess.Popen([" <> show klineBin <> ", 'repl'], stdin=slave, stdout=slave, stderr=slave, env=env, close_fds=True, start_new_session=True)"
          , "os.close(slave)"
          , "def drain(wait=0.25):"
          , "  out = b''"
          , "  end = time.time() + wait"
          , "  while time.time() < end:"
          , "    r, _, _ = select.select([master], [], [], 0.05)"
          , "    if r:"
          , "      try:"
          , "        chunk = os.read(master, 4096)"
          , "        if not chunk: break"
          , "        out += chunk"
          , "      except OSError: break"
          , "  return out"
          , "buf = drain(0.35)"
          , "# Paste two commands inside CSI 200~ .. 201~ without pressing Enter: must NOT execute yet!"
          , "os.write(master, b'\\x1b[200~run echo PASTE_ONE\\nrun echo PASTE_TWO\\x1b[201~')"
          , "mid = drain(0.35)"
          , "assert b'PASTE_ONE\\r\\n' not in mid or mid.count(b'PASTE_ONE') == 1, f'pasted command executed prematurely: {mid!r}'"
          , "# Now press Enter explicitly -> executes both statements!"
          , "os.write(master, b'\\r')"
          , "after = drain(0.45)"
          , "os.write(master, b':quit\\r')"
          , "after += drain(0.35)"
          , "rc = p.wait(timeout=5)"
          , "os.close(master)"
          , "txt = (mid + after).decode('utf-8', 'replace')"
          , "assert rc == 0, f'rc={rc} txt={txt!r}'"
          , "assert after.count(b'PASTE_ONE') >= 2 and after.count(b'PASTE_TWO') >= 2, f'expected both pasted commands to execute after Enter: {after!r}'"
          , "print('PTY_PASTE_OK')"
          ]
    (ecPaste, outPaste, errPaste) <- readProcessWithExitCode "/usr/bin/python3" ["-c", pasteDriver] ""
    assertTrue "Real Linux PTY bracketed paste buffers multiline snippet without auto-executing until Enter"
      (ecPaste == ExitSuccess && "PTY_PASTE_OK" `T.isInfixOf` T.pack outPaste)
      ("ec=" <> show ecPaste <> " out=" <> outPaste <> " err=" <> errPaste)

  removeDirectoryRecursive tmp
  pure (rFdTests ++ [rVerifyBad, rVerifySummaryAndDiff, rSimBounds, rCapSim, rCapPosix, rDeferSig, rCliBoundsHash, rLineEditPure, rPtyPaste])

-- ---------------------------------------------------------------------------
-- Batch A: Hardened SeccompHardened + seccomp_unotify dedup & bind/sendto +
-- true PID-1 ns.unshare + private ns.proc

testBatchAKernelHardening :: Bool -> IO [TestResult]
testBatchAKernelHardening inSandbox = do
  p <- getProcessID
  klineBin <- findKlineBin
  let tmp      = "/tmp/kline-batch-a-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Static typestate for ns.proc + post-seccomp ns.unshare + Plan/Sim/Verify parity
  let checkFail label src needle =
        case parseScript "<ba-bad>" src >>= checkScript of
          Left d | needle `T.isInfixOf` formatDiag d -> Pass label
          Left d  -> Fail label ("wrong diag: " <> T.unpack (formatDiag d))
          Right _ -> Fail label "expected typestate rejection, got Right"

      rStaticTests =
        [ checkFail "Batch A typestate: rejects ns.unshare after sec.seccomp profile=hardened"
            "sec.no_new_privs\nsec.seccomp profile=hardened\nns.unshare user mount\nexit 0\n"
            "cannot appear after 'sec.seccomp profile=hardened'"
        , checkFail "Batch A typestate: rejects ns.proc without pid namespace"
            "ns.unshare user mount\nns.proc /mnt/proc\nexit 0\n"
            "requires 'ns.unshare ... pid mount'"
        , checkFail "Batch A typestate: rejects ns.proc without mount namespace"
            "ns.unshare user pid\nns.proc /mnt/proc\nexit 0\n"
            "requires 'ns.unshare ... pid mount'"
        , checkFail "Batch A typestate: rejects ns.proc after sec.cap_drop all"
            "ns.unshare user pid mount\nsec.cap_drop all\nns.proc /mnt/proc\nexit 0\n"
            "cannot appear after 'sec.cap_drop'"
        , checkFail "Batch A typestate: rejects ns.proc after sec.seccomp profile=hardened"
            "ns.unshare user pid mount\nsec.no_new_privs\nsec.seccomp profile=hardened\nns.proc /mnt/proc\nexit 0\n"
            "cannot appear after 'sec.seccomp profile=hardened'"
        ]

  let validPidProcSrc = T.unlines
        [ "ns.unshare user pid mount map_root=false"
        , "ns.tmpfs /mnt"
        , "ns.proc /mnt/proc"
        , "ns.pivot_root /mnt"
        , "sec.cap_drop all"
        , "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "let { MYPID = proc.pid }"
        , "echo $MYPID"
        ]
      noPidSrc = T.unlines
        [ "ns.unshare user mount map_root=false"
        , "ns.tmpfs /mnt"
        , "ns.bind_rw /proc /mnt/proc"
        , "ns.pivot_root /mnt"
        , "sec.cap_drop all"
        , "sec.no_new_privs"
        , "sec.seccomp profile=hardened"
        , "echo ok"
        ]
  rPlanSimVerify <- case (parseScript "<vp>" validPidProcSrc >>= checkScript, parseScript "<np>" noPidSrc >>= checkScript) of
    (Right cPid, Right cNoPid) ->
      let planTxt = renderPlan (lowerScript cPid)
          rtOk    = either (const False) (const True) (parseScript "<rt>" planTxt >>= checkScript)
          (rcSim, osSim) = runSim defaultMockOS (lowerScript cPid)
          eSumPid   = verifyReport (lowerScript cPid)
          eSumNoPid = verifyReport (lowerScript cNoPid)
          (vOk, diffWide) = case (eSumPid, eSumNoPid) of
            (Right sPid, Right sNo) ->
              let ds = diffVerifySummaries sPid sNo
              in ( Set.member NsPid (vsNamespaces sPid)
                   && CapMountProc "/mnt/proc" `elem` vsMounts sPid
                   && secHasPidNs (vsPeakSec sPid)
                   && secUnshareBlocked (vsPeakSec sPid)
                 , hasCapWidening ds
                   && any (\d -> "- ns:pid" `T.isInfixOf` cdDesc d) ds
                   && any (\d -> "+ bind_rw:/proc" `T.isInfixOf` cdDesc d) ds
                 )
            _ -> (False, False)
      in assertEq "Batch A Plan/Sim/Verify: ns.proc round-trips, Sim sets PID 1, Verify flags removing NsPid as widening"
           (True, True, 0, "1\n", True, True, True)
           ( "ns.proc /mnt/proc" `T.isInfixOf` planTxt
           , rtOk
           , rcSim
           , simStdout osSim
           , SimProc "/mnt/proc" `elem` simMounts osSim
           , vOk
           , diffWide
           )
    other -> pure (Fail "Batch A Plan/Sim/Verify" (show other))

  -- 2. Live Linux SeccompHardened expanded syscalls (direct BPF + audited seccomp_unotify)
  rHardenedLive <- skipIfSandboxed inSandbox "live Linux SeccompHardened blocks & audits unshare, open_tree, pidfd_getfd, and keyctl with EPERM" $ do
    let hardenedProbePy = T.pack $ unlines
          [ "import ctypes, errno, os, sys"
          , "libc = ctypes.CDLL(None, use_errno=True)"
          , "def call_nr(nr, *args):"
          , "  ctypes.set_errno(0)"
          , "  rc = libc.syscall(ctypes.c_long(nr), *[ctypes.c_long(a) for a in args])"
          , "  return rc, ctypes.get_errno()"
          , "# x86_64 Linux syscall numbers: keyctl=250, unshare=272, open_tree=428, pidfd_getfd=438"
          , "checks = ["
          , "  ('unshare',     call_nr(272, 0x10000000)),"
          , "  ('open_tree',   call_nr(428, -100, 0, 0)),"
          , "  ('pidfd_getfd', call_nr(438, -1, 0, 0)),"
          , "  ('keyctl',      call_nr(250, 0, 0, 0, 0, 0)),"
          , "]"
          , "bad = [(n, rc, e) for (n, (rc, e)) in checks if not (rc == -1 and e == errno.EPERM)]"
          , "if bad:"
          , "  sys.stderr.write(f'unexpected: {bad}\\n')"
          , "  sys.exit(42)"
          , "sys.exit(0)"
          ]
        hardenedProg :: KlineTerm r => Closed r
        hardenedProg = closed $ do
          noNewPrivs
          seccomp (SeccompByProfile SeccompHardened)
          exec (lit "/usr/bin/python3") [arg (lit "-c"), arg (lit hardenedProbePy)]
    rcDirect <- runPosixForeground False [] hardenedProg
    (rcAud, audEvs) <- runPosixAudited [] hardenedProg
    let hasSc name = any (\case AuditSeccomp s _ _ -> s == name; _ -> False) audEvs
    assertEq "live Linux SeccompHardened blocks & audits unshare, open_tree, pidfd_getfd, and keyctl with EPERM"
      (0, 0, True, True, True, True)
      (rcDirect, rcAud, hasSc "unshare", hasSc "open_tree", hasSc "pidfd_getfd", hasSc "keyctl")

  -- 3. Live Linux seccomp_unotify dedup (200x connect flood cannot starve later io_uring_setup) + bind/sendto tracing
  rAuditDedupNet <- skipIfSandboxed inSandbox "live Linux seccomp_unotify deduplicates 200x connect flood (preserving io_uring_setup) and traces bind + sendto" $ do
    let floodProbePy = T.pack $ unlines
          [ "import ctypes, errno, socket, sys"
          , "libc = ctypes.CDLL(None, use_errno=True)"
          , "# Flood 200x connect(1.1.1.1:443) — without C-side dedup this would exhaust the 128-event log cap"
          , "for _ in range(200):"
          , "  s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)"
          , "  try: s.connect(('1.1.1.1', 443))"
          , "  except OSError: pass"
          , "  finally: s.close()"
          , "# Offline bind() + unconnected UDP sendto()"
          , "sb = socket.socket(socket.AF_INET, socket.SOCK_STREAM)"
          , "try: sb.bind(('127.0.0.1', 0))"
          , "except OSError: pass"
          , "finally: sb.close()"
          , "su = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)"
          , "try: su.sendto(b'x', ('1.1.1.1', 53))"
          , "except OSError: pass"
          , "finally: su.close()"
          , "# After 200 connects + bind + sendto, invoke io_uring_setup (x86_64 nr=425)"
          , "ctypes.set_errno(0)"
          , "rc = libc.syscall(ctypes.c_long(425), ctypes.c_long(1), ctypes.c_long(0))"
          , "sys.exit(0 if (rc == -1 and ctypes.get_errno() == errno.EPERM) else 43)"
          ]
        floodProg :: KlineTerm r => Closed r
        floodProg = closed $ do
          unshare [NsUser, NsNet] False
          noNewPrivs
          seccomp (SeccompByProfile SeccompHardened)
          exec (lit "/usr/bin/python3") [arg (lit "-c"), arg (lit floodProbePy)]
    (rcFlood, floodEvs) <- runPosixAudited [] floodProg
    let hasNet needle = any (\case AuditNetConnect _ (Just a) -> needle `T.isInfixOf` a; _ -> False) floodEvs
        hasIoUring    = any (\case AuditSeccomp "io_uring_setup" _ _ -> True; _ -> False) floodEvs
    assertEq "live Linux seccomp_unotify deduplicates 200x connect flood (preserving io_uring_setup) and traces bind + sendto"
      (0, True, True, True, True)
      (rcFlood, hasNet "1.1.1.1:443", hasNet "bind:127.0.0.1:0", hasNet "sendto:1.1.1.1:53", hasIoUring)

  -- 4. Live Linux true PID-1 namespace + private ns.proc + pivot_root + audited seccomp across PID boundary
  rPid1Proc <- skipIfSandboxed inSandbox "live Linux ns.unshare pid + ns.proc + pivot_root runs as PID 1 with isolated /proc and audited seccomp" $ do
    let pidProbeOut = tmp </> "pid-probe.txt"
        pidProbePy  = T.pack $ unlines
          [ "import ctypes, errno, os, sys"
          , "pid = os.getpid()"
          , "procs = sorted(d for d in os.listdir('/proc') if d.isdigit())"
          , "libc = ctypes.CDLL(None, use_errno=True)"
          , "ctypes.set_errno(0)"
          , "rc = libc.syscall(ctypes.c_long(250), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0))"
          , "kerr = ctypes.get_errno()"
          , "with open(" <> show pidProbeOut <> ", 'w') as f:"
          , "  f.write(f'pid={pid};procs={\",\".join(procs)};keyctl={rc}:{kerr}')"
          , "sys.exit(0 if (pid == 1 and procs == ['1'] and rc == -1 and kerr == errno.EPERM) else 44)"
          ]
        pidRootfsProg :: KlineTerm r => Closed r
        pidRootfsProg = closed $ do
          unshare [NsUser, NsPid, NsMount, NsUts] False
          mountTmpfs (lit "/mnt") (Just (32 * 1024 * 1024))
          mountBindRo (lit "/usr") (lit "/mnt/usr")
          mountSymlink (lit "usr/bin") (lit "/mnt/bin")
          mountSymlink (lit "usr/lib") (lit "/mnt/lib")
          mountSymlink (lit "usr/lib") (lit "/mnt/lib64")
          mountProc (lit "/mnt/proc")
          mountTmpfs (lit "/mnt/tmp") Nothing
          mountBindRw (lit (T.pack tmp)) (lit (T.pack ("/mnt" <> tmp)))
          pivotRoot (lit "/mnt")
          mountRemountRo (lit "/")
          capDrop []
          noNewPrivs
          seccomp (SeccompByProfile SeccompHardened)
          exec (lit "/usr/bin/python3") [arg (lit "-c"), arg (lit pidProbePy)]
    (rcPid1, evsPid1) <- runPosixAudited [] pidRootfsProg
    probeTxt <- if rcPid1 == 0 then T.pack <$> readFile pidProbeOut else pure ""
    let pid1KeyctlAud = any (\case AuditSeccomp "keyctl" _ _ -> True; _ -> False) evsPid1
    assertEq "live Linux ns.unshare pid + ns.proc + pivot_root runs as PID 1 with isolated /proc and audited seccomp"
      (0, "pid=1;procs=1;keyctl=-1:1", True)
      (rcPid1, probeTxt, pid1KeyctlAud)

  -- 5. Live Linux atomic PID-namespace orphan destruction: detached `sleep 60 &` holding a pipe FD is killed immediately when PID 1 exits!
  rPidOrphan <- skipIfSandboxed inSandbox "live Linux PID-1 namespace exit atomically SIGKILLs detached background sleep 60 orphan" $ do
    let orphanDriver = unlines
          [ "import os, select, subprocess, time"
          , "r_fd, w_fd = os.pipe()"
          , "os.set_inheritable(w_fd, True)"
          , "script = 'ns.unshare user pid mount\\nexec /bin/sh -c \"/bin/sleep 60 </dev/null >/dev/null 2>&1 & exit 0\"\\n'"
          , "t0 = time.monotonic()"
          , "p = subprocess.Popen([" <> show klineBin <> ", '-c', script], pass_fds=(w_fd,))"
          , "os.close(w_fd)"
          , "rc = p.wait(timeout=5)"
          , "ready, _, _ = select.select([r_fd], [], [], 2.0)"
          , "data = os.read(r_fd, 16) if ready else b'TIMEOUT'"
          , "elapsed = time.monotonic() - t0"
          , "os.close(r_fd)"
          , "assert rc == 0, f'rc={rc}'"
          , "assert data == b'', f'orphan still held pipe open: {data!r}'"
          , "assert elapsed < 3.0, f'took too long: {elapsed:.2f}s'"
          , "print('ORPHAN_KILLED_OK')"
          ]
    (ecOrph, outOrph, errOrph) <- readProcessWithExitCode "/usr/bin/python3" ["-c", orphanDriver] ""
    assertTrue "live Linux PID-1 namespace exit atomically SIGKILLs detached background sleep 60 orphan"
      (ecOrph == ExitSuccess && "ORPHAN_KILLED_OK" `T.isInfixOf` T.pack outOrph)
      ("ec=" <> show ecOrph <> " out=" <> outOrph <> " err=" <> errOrph)

  -- 6. REPL completion, prompt badge, and live typestate hint for ns.proc + pid namespace
  let stPid0 = initReplState False defaultReplConfig
  ReplContinue stPid1 <- replEvalLine stPid0 "scope push iso { ns.unshare user pid mount; ns.proc /mnt/proc }"
  let pidTags = summarizeScopeTags (rsScopes stPid1)
      pidHint = computeLiveHint initialEnv "" "scope push { ns.unshare user pid mount }"
  cleanupReplState stPid1
  rReplPid <- assertEq "REPL includes ns.proc completion, ns:mnt,pid prompt badge, and +ns:pid live hint"
    (True, True, True)
    ( "ns.proc" `elem` klineNamespaceCombinators
    , "ns:mnt,pid" `elem` pidTags
    , case pidHint of HintOk txt -> "+ns:pid" `T.isInfixOf` txt; _ -> False
    )

  removeDirectoryRecursive tmp
  pure (rStaticTests ++ [rPlanSimVerify, rHardenedLive, rAuditDedupNet, rPid1Proc, rPidOrphan, rReplPid])

-- ---------------------------------------------------------------------------
-- Batch B: In-process fs predicates/mkdir/write, lexically-scoped
-- parameterized def, CLI verify/diff/hooks, and REPL :verify/diff/badges

testBatchBLanguageAndTooling :: IO [TestResult]
testBatchBLanguageAndTooling = do
  p <- getProcessID
  klineBin <- findKlineBin
  let tmp      = "/tmp/kline-batch-b-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Proposal 3: fs.exists/fs.is_file/fs.is_dir, fs.mkdir, fs.write (Sim + Plan + Landlock/RO)
  let fsSimSrc = T.unlines
        [ "fs.mkdir /work/sub mode=0700"
        , "fs.write /work/sub/cfg \"k=v\\n\" mode=0600 atomic=true"
        , "splice fs.is_dir /work/sub {"
        , "  env.set DIR_OK yes"
        , "} else {"
        , "  env.set DIR_OK no"
        , "}"
        , "splice fs.is_file /work/sub/cfg {"
        , "  env.set FILE_OK yes"
        , "} else {"
        , "  env.set FILE_OK no"
        , "}"
        , "splice ! fs.exists /work/missing {"
        , "  env.set MISS_OK yes"
        , "} else {"
        , "  env.set MISS_OK no"
        , "}"
        , "let { D = env.get DIR_OK; F = env.get FILE_OK; M = env.get MISS_OK }"
        , "echo \"$D:$F:$M\""
        ]
      fsRoSrc = T.unlines
        [ "ns.unshare user mount map_root=false"
        , "ns.remount_ro /"
        , "fs.write /blocked \"x\""
        , "exit 0"
        ]
  rFsSimPlan <- case (parseScript "<fs>" fsSimSrc >>= checkScript, parseScript "<ro>" fsRoSrc >>= checkScript) of
    (Right cFs, Right cRo) ->
      let planTxt = renderPlan (lowerScript cFs)
          rtOk    = either (const False) (const True) (parseScript "<rt>" planTxt >>= checkScript)
          (rcOk, osOk) = runSim defaultMockOS (lowerScript cFs)
          (rcRo, _)    = runSim defaultMockOS (lowerScript cRo)
      in assertEq "Batch B Sim+Plan: fs.mkdir, fs.write (atomic/mode), fs.is_dir/is_file/exists, and RO block"
           (0, "yes:yes:yes\n", Just "k=v\n", True, True, True, 111)
           ( rcOk
           , simStdout osOk
           , Map.lookup "/work/sub/cfg" (simFiles osOk)
           , rtOk
           , "fs.mkdir /work/sub mode=0700" `T.isInfixOf` planTxt
           , "atomic=true" `T.isInfixOf` planTxt && "fs.is_dir /work/sub" `T.isInfixOf` planTxt
           , rcRo
           )
    other -> pure (Fail "Batch B fs Sim+Plan" (show other))

  -- Live Linux Posix fs.mkdir + fs.write (plain under single-file Landlock + atomic=true) + fs predicates
  let liveDir   = tmp </> "fs-live"
      liveSub   = liveDir </> "a" </> "b"
      plainFile = liveDir </> "plain.txt"
      atomFile  = liveSub </> "atom.conf"
      liveFsSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.landlock {"
        , "  rw " <> T.pack (show liveDir)
        , "}"
        , "fs.mkdir " <> T.pack (show liveSub) <> " mode=0700"
        , "fs.write " <> T.pack (show plainFile) <> " \"hello-plain\" mode=0640"
        , "fs.write " <> T.pack (show atomFile) <> " \"hello-atomic\" mode=0600 atomic=true"
        , "if ! fs.is_dir " <> T.pack (show liveSub) <> " { exit 11 }"
        , "if ! fs.is_file " <> T.pack (show plainFile) <> " { exit 12 }"
        , "if ! fs.exists " <> T.pack (show atomFile) <> " { exit 13 }"
        , "if fs.exists " <> T.pack (show (liveDir </> "nope")) <> " { exit 14 }"
        , "exit 0"
        ]
  createDirectoryIfMissing True liveDir
  rFsPosix <- case parseScript "<fslive>" liveFsSrc >>= checkScript of
    Left d -> pure (Fail "Batch B live Posix fs parse" (T.unpack (formatDiag d)))
    Right c -> do
      rc <- runPosixForeground False [] (lowerScript c)
      pTxt <- if rc == 0 then readFile plainFile else pure ""
      aTxt <- if rc == 0 then readFile atomFile else pure ""
      assertEq "Batch B live Linux Posix: fs.mkdir, fs.write (plain + atomic), and fs.is_dir/is_file/exists under Landlock"
        (0, "hello-plain", "hello-atomic")
        (rc, pTxt, aTxt)

  -- 2. Proposal 4: Lexically-scoped acyclic parameterized def (A1 + B1)
  let defHygieneSrc = T.unlines
        [ "let { OUT = \"outer\" }"
        , "def show_out $msg {"
        , "  let { T = \"$OUT:$msg\" }"
        , "  echo $T"
        , "}"
        , "def swap_echo $b $a {"
        , "  let { T = \"$b-$a\" }"
        , "  echo $T"
        , "}"
        , "def join_all $pfx @xs {"
        , "  echo $pfx @xs"
        , "}"
        , "let { OUT = \"hijacked\"; b = \"caller_b\"; ITEMS = [x1, x2] }"
        , "guard { show_out \"hi\" }"
        , "guard { swap_echo \"first\" $b }"
        , "guard { swap_echo $b \"last\" }"
        , "guard { join_all \"L:\" @ITEMS }"
        , "guard { join_all \"R:\" [y1, y2] }"
        , "echo \"caller=$OUT\""
        ]
  rDefExec <- case parseScript "<defok>" defHygieneSrc >>= checkScript of
    Left d -> pure (Fail "Batch B parameterized def check" (T.unpack (formatDiag d)))
    Right c ->
      let planTxt = renderPlan (lowerScript c)
          rtOk    = either (const False) (const True) (parseScript "<defrt>" planTxt >>= checkScript)
          (rc1, os1) = runSim defaultMockOS (lowerScript c)
          (rc2, os2) = case parseScript "<defrt>" planTxt >>= checkScript of
            Right c2 -> runSim defaultMockOS (lowerScript c2)
            Left _   -> (99, defaultMockOS)
          wantOut = T.unlines
            [ "outer:hi"
            , "first-caller_b"
            , "caller_b-last"
            , "L: x1 x2"
            , "R: y1 y2"
            , "caller=hijacked"
            ]
      in assertEq "Batch B parameterized def: lexical capture, anti-shadowing hygiene, @list params & Plan round-trip"
           (0, wantOut, True, 0, wantOut)
           (rc1, simStdout os1, rtOk, rc2, simStdout os2)

  -- Parameterized def static rejections (unbound caller var, duplicate param, arity, kind, cycle, phase)
  let checkFail label src needle =
        case parseScript "<def-bad>" src >>= checkScript of
          Left d | needle `T.isInfixOf` formatDiag d -> Pass label
          Left d  -> Fail label ("wrong diag: " <> T.unpack (formatDiag d))
          Right _ -> Fail label "expected static error, got Right"

      rDefRejects =
        [ checkFail "Batch B def: rejects dynamic capture of caller-only variable (lexical scope)"
            "def greet $who { echo \"$PREFIX:$who\" }\nlet { PREFIX = \"hi\" }\ngreet world\n"
            "unbound variable '$PREFIX'"
        , checkFail "Batch B def: rejects duplicate parameter name"
            "def dup $x $x { echo $x }\ndup a b\n"
            "duplicate parameter '$x'"
        , checkFail "Batch B def: rejects wrong argument count"
            "def pair $a $b { echo $a $b }\npair only_one\n"
            "expects 2 argument(s), got 1"
        , checkFail "Batch B def: rejects scalar passed to @list parameter"
            "def takes_list @xs { echo @xs }\ntakes_list scalar_word\n"
            "must be a list"
        , checkFail "Batch B def: rejects list passed to $scalar parameter"
            "def takes_val $x { echo $x }\ntakes_val [a, b]\n"
            "must be a scalar"
        , checkFail "Batch B def: rejects recursive parameterized def cycle"
            "def a $x { b $x }\ndef b $y { a $y }\na 1\n"
            "recursive def cycle"
        , checkFail "Batch B def: rejects terminal parameterized def inside splice"
            "def run_prog $p { exec $p }\nsplice \"a\" == \"a\" { run_prog true }\nexit 0\n"
            "cannot appear inside an open prefix"
        ]

  -- 3. Proposal 5: CLI `verify` (--json), `diff` (--fail-on-widening), `plan`/`run --hooks-dir`, and REPL `:verify`/`:plan --diff`/badges
  let tightFile = tmp </> "tight.kl"
      wideFile  = tmp </> "wide.kl"
  writeFile tightFile $ unlines
    [ "fd.open 9 rw /tmp/a.lock"
    , "fd.lock 9 exclusive"
    , "fd.heredoc 8 \"secret\""
    , "ns.unshare user net mount uts pid map_root=false"
    , "ns.tmpfs /mnt"
    , "ns.bind_ro /usr /mnt/usr"
    , "ns.proc /mnt/proc"
    , "ns.pivot_root /mnt"
    , "sec.cap_drop all"
    , "sec.no_new_privs"
    , "sec.landlock { rx /usr; net none; scope signals }"
    , "sec.seccomp profile=hardened"
    , "exec make"
    ]
  writeFile wideFile $ unlines
    [ "fd.open 9 rw /tmp/a.lock"
    , "fd.lock 9 exclusive"
    , "ns.unshare user mount uts map_root=true"
    , "ns.tmpfs /mnt"
    , "ns.bind_rw /usr /mnt/usr"
    , "ns.pivot_root /mnt"
    , "sec.cap_drop all keep=[NET_BIND_SERVICE]"
    , "sec.no_new_privs"
    , "exec make"
    ]
  (ecVerTxt, outVerTxt, _) <- readProcessWithExitCode klineBin ["verify", tightFile] ""
  (ecVerJson, outVerJson, _) <- readProcessWithExitCode klineBin ["verify", "--json", tightFile] ""
  (ecJsonParse, outJsonParse, _) <- readProcessWithExitCode "/usr/bin/python3"
    ["-c", "import json,sys; d=json.loads(sys.stdin.read()); assert d['pivot_root'] and not d['map_root'] and d['locked_fds']==[9] and d['sealed_fds']==[8] and 'pid' in d['namespaces'] and d['bounded']; print('JSON_OK')"]
    outVerJson
  (ecDiffWide, outDiffWide, errDiffWide) <- readProcessWithExitCode klineBin ["diff", "--fail-on-widening", tightFile, wideFile] ""
  (ecDiffNarr, outDiffNarr, _) <- readProcessWithExitCode klineBin ["diff", "--fail-on-widening", wideFile, tightFile] ""
  (ecDiffSame, outDiffSame, _) <- readProcessWithExitCode klineBin ["diff", "--fail-on-widening", tightFile, tightFile] ""
  rCliVerifyDiff <- assertEq "Batch B CLI: `kline verify [--json]` and `kline diff --fail-on-widening` gate widenings"
    (ExitSuccess, True, ExitSuccess, ExitSuccess, True, ExitFailure 1, True, True, ExitSuccess, True, ExitSuccess, True)
    ( ecVerTxt
    , "pivot_root: true" `T.isInfixOf` T.pack outVerTxt && "locked=[9] sealed=[8]" `T.isInfixOf` T.pack outVerTxt
    , ecVerJson
    , ecJsonParse
    , "JSON_OK" `T.isInfixOf` T.pack outJsonParse
    , ecDiffWide
    , "[WIDENED]" `T.isInfixOf` T.pack outDiffWide
    , "capability widening detected" `T.isInfixOf` T.pack errDiffWide
    , ecDiffNarr
    , "[NARROWED]" `T.isInfixOf` T.pack outDiffNarr
    , ecDiffSame
    , "no capability changes" `T.isInfixOf` T.pack outDiffSame
    )

  -- CLI `--hooks-dir` + `--stage` + `--target` for both `plan` and `run`
  let hooksDir   = tmp </> "hooks.d"
      hookScript = tmp </> "stage-body.kl"
  createDirectoryIfMissing True hooksDir
  writeFile (hooksDir </> "10-env.kl") "meta { stage = \"env:build\"; targets = [\"demo\"] }\nenv.set HOOK_VAL \"from-hook\"\n"
  writeFile (hooksDir </> "20-pre.kl") "meta { stage = \"pre:build\"; targets = [\"demo\"] }\necho PRE_OK\n"
  writeFile hookScript "let { V = env.get HOOK_VAL }\necho \"BODY:$V\"\n"
  (ecHPlan, outHPlan, _) <- readProcessWithExitCode klineBin ["plan", "--hooks-dir=" <> hooksDir, "--stage=build", "--target=demo", hookScript] ""
  (ecHRun, outHRun, _) <- readProcessWithExitCode klineBin ["run", "--hooks-dir=" <> hooksDir, "--stage=build", "--target=demo", hookScript] ""
  rCliHooks <- assertEq "Batch B CLI: `kline plan/run --hooks-dir --stage --target` composes env/pre hooks"
    (ExitSuccess, True, ExitSuccess, "PRE_OK\nBODY:from-hook\n")
    (ecHPlan, "env.set HOOK_VAL from-hook" `T.isInfixOf` T.pack outHPlan, ecHRun, outHRun)

  -- REPL `:verify`, `:plan --hash`, `:plan --diff`, and `map_root`/`lock:fd9`/`sealed:fd8` prompt badges
  let modDiffFile = tmp </> "mod-diff.kl"
  writeFile modDiffFile $ unlines
    [ "entry tight {"
    , "  ns.unshare user net mount map_root=false"
    , "  sec.no_new_privs"
    , "  sec.seccomp profile=hardened"
    , "  exec true"
    , "}"
    , "entry loose {"
    , "  ns.unshare user mount map_root=true"
    , "  exec true"
    , "}"
    ]
  let replPipeIn = T.unlines
        [ ":load " <> T.pack modDiffFile
        , "scope push box { fd.open 9 rw /tmp/a.lock; fd.lock 9 exclusive; fd.heredoc 8 \"tok\"; ns.unshare user mount map_root=true }"
        , ":verify"
        , ":plan --hash"
        , ":plan --diff tight loose"
        , ":quit"
        ]
  (ecReplB, outReplB, errReplB) <- readProcessWithExitCode klineBin ["repl"] (T.unpack replPipeIn)
  let stBadge0 = initReplState False defaultReplConfig
  ReplContinue stBadge1 <- replEvalLine stBadge0
    "scope push pkg { fd.open 9 rw /tmp/a.lock; fd.lock 9 exclusive; fd.heredoc 8 \"tok\"; ns.unshare user mount map_root=true }"
  let badgeTags = summarizeScopeTags (rsScopes stBadge1)
      cVerDir   = completePure initialEnv Nothing [] [] [] ":ver" 4
  cleanupReplState stBadge1
  rReplB <- assertEq "Batch B REPL: `:verify`, `:plan --hash/--diff`, and map_root/lock:fd9/sealed:fd8 prompt badges"
    (ExitSuccess, True, True, True, True, True, True, [":verify"])
    ( ecReplB
    , "locked=[9] sealed=[8]" `T.isInfixOf` T.pack outReplB
    , "[WIDENED]" `T.isInfixOf` T.pack outReplB && "- ns:net" `T.isInfixOf` T.pack outReplB
    , any (\ln -> T.length (T.strip ln) == 64 && T.all (\ch -> ch `elem` ("0123456789abcdef" :: String)) (T.strip ln)) (T.lines (T.pack outReplB))
    , "map_root" `elem` badgeTags
    , "lock:fd9" `elem` badgeTags
    , "sealed:fd8" `elem` badgeTags
    , crMatches cVerDir
    )
  when (ecReplB /= ExitSuccess) (hPutStrLn stderr ("debug replB err: " <> errReplB))

  removeDirectoryRecursive tmp
  pure ([rFsSimPlan, rFsPosix, rDefExec] ++ rDefRejects ++ [rCliVerifyDiff, rCliHooks, rReplB])

-- ---------------------------------------------------------------------------
-- Batch C: Declarative seccomp deny=[...] composition + 600-program property/fuzz suite

testBatchCVerification :: Bool -> IO [TestResult]
testBatchCVerification inSandbox = do
  p <- getProcessID
  klineBin <- findKlineBin
  let tmp      = "/tmp/kline-batch-c-" <> show p
  createDirectoryIfMissing True tmp

  -- 1. Declarative seccomp composition: live Linux EPERM + seccomp_unotify audit on opt-in syscall (pkey_alloc=330)
  let pkeyProbePy = T.pack $ unlines
        [ "import ctypes, errno, sys"
        , "libc = ctypes.CDLL(None, use_errno=True)"
        , "# x86_64 __NR_pkey_alloc = 330, __NR_keyctl = 250"
        , "ctypes.set_errno(0)"
        , "rc1 = libc.syscall(ctypes.c_long(330), ctypes.c_long(0), ctypes.c_long(0))"
        , "e1 = ctypes.get_errno()"
        , "ctypes.set_errno(0)"
        , "rc2 = libc.syscall(ctypes.c_long(250), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0), ctypes.c_long(0))"
        , "e2 = ctypes.get_errno()"
        , "sys.exit(0 if (rc1 == -1 and e1 == errno.EPERM and rc2 == -1 and e2 == errno.EPERM) else 45)"
        ]
      composedSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.seccomp profile=hardened deny=[clone3, pkey_alloc]"
        , "exec /usr/bin/python3 -c " <> T.pack (show (T.unpack pkeyProbePy))
        ]
      standaloneProbePy = T.pack $ unlines
        [ "import ctypes, errno, sys"
        , "libc = ctypes.CDLL(None, use_errno=True)"
        , "ctypes.set_errno(0)"
        , "rc = libc.syscall(ctypes.c_long(330), ctypes.c_long(0), ctypes.c_long(0))"
        , "sys.exit(0 if (rc == -1 and ctypes.get_errno() == errno.EPERM) else 46)"
        ]
      standaloneSrc = T.unlines
        [ "sec.no_new_privs"
        , "sec.seccomp deny=[pkey_alloc, bpf]"
        , "exec /usr/bin/python3 -c " <> T.pack (show (T.unpack standaloneProbePy))
        ]
  rSeccompLive <- skipIfSandboxed inSandbox "Batch C live Linux: composed & standalone `sec.seccomp deny=[...]` enforce EPERM, audit by name, and round-trip" $
    case (parseScript "<comp>" composedSrc >>= checkScript, parseScript "<stand>" standaloneSrc >>= checkScript) of
    (Right cComp, Right cStand) -> do
      let planComp  = renderPlan (lowerScript cComp)
          planStand = renderPlan (lowerScript cStand)
          rtComp    = either (const False) (const True) (parseScript "<rc>" planComp >>= checkScript)
          rtStand   = either (const False) (const True) (parseScript "<rs>" planStand >>= checkScript)
      rcCompDirect <- runPosixForeground False [] (lowerScript cComp)
      (rcCompAud, evsComp) <- runPosixAudited [] (lowerScript cComp)
      rcStandDirect <- runPosixForeground False [] (lowerScript cStand)
      (rcStandAud, evsStand) <- runPosixAudited [] (lowerScript cStand)
      let hasEv name evs = any (\case AuditSeccomp s _ _ -> s == name; _ -> False) evs
      assertEq "Batch C live Linux: composed & standalone `sec.seccomp deny=[...]` enforce EPERM, audit by name, and round-trip"
        (True, True, True, True, 0, 0, True, True, 0, 0, True)
        ( "profile=hardened deny=[clone3, pkey_alloc]" `T.isInfixOf` planComp
        , "deny=[pkey_alloc, bpf]" `T.isInfixOf` planStand
        , rtComp
        , rtStand
        , rcCompDirect
        , rcCompAud
        , hasEv "pkey_alloc" evsComp
        , hasEv "keyctl" evsComp
        , rcStandDirect
        , rcStandAud
        , hasEv "pkey_alloc" evsStand
        )
    other -> pure (Fail "Batch C declarative seccomp parse" (show other))

  -- 2. Static rejection of unknown syscall + per-syscall CLI `kline diff --fail-on-widening`
  let rUnknownSyscall = case parseScript "<unk>" "sec.no_new_privs\nsec.seccomp deny=[ptraec]\nexit 0\n" >>= checkScript of
        Left d | "unknown seccomp syscall 'ptraec'" `T.isInfixOf` formatDiag d ->
          Pass "Batch C: rejects unknown syscall name in `sec.seccomp deny=[...]` statically"
        other -> Fail "Batch C unknown syscall" (show other)

      baseF  = tmp </> "sc-base.kl"
      extraF = tmp </> "sc-extra.kl"
  writeFile baseF  "sec.no_new_privs\nsec.seccomp profile=hardened\nexec make\n"
  writeFile extraF "sec.no_new_privs\nsec.seccomp profile=hardened deny=[clone3, pkey_alloc]\nexec make\n"
  (ecAdd, outAdd, _) <- readProcessWithExitCode klineBin ["diff", "--fail-on-widening", baseF, extraF] ""
  (ecRem, outRem, _) <- readProcessWithExitCode klineBin ["diff", "--fail-on-widening", extraF, baseF] ""
  rPerSyscallDiff <- assertEq "Batch C: per-syscall `kline diff` marks added deny as [NARROWED] and removed deny as [WIDENED]"
    (ExitSuccess, True, ExitFailure 1, True)
    ( ecAdd
    , "[NARROWED] + seccomp deny:pkey_alloc" `T.isInfixOf` T.pack outAdd
    , ecRem
    , "[WIDENED]  - seccomp deny:pkey_alloc" `T.isInfixOf` T.pack outRem
    )

  -- 3. Deterministic 600-program randomized property/fuzz suite (Plan, Check==Verify, total Sim, diff monotonicity, REPL :export)
  let propResults = map (\case PropPass nm -> Pass nm; PropFail nm m -> Fail nm m) runPropertySuite

  removeDirectoryRecursive tmp
  pure ([rSeccompLive, rUnknownSyscall, rPerSyscallDiff] ++ propResults)

-- ---------------------------------------------------------------------------
-- Main

main :: IO ()
main = do
  inSandbox <- isNestedSandbox
  results <- concat <$> sequence
    [ testBranchVsSplice
    , testGuardAndDefer
    , testEachMultiShotAndPipe
    , testFrontendHygieneAndSemantics
    , testStaticErrors
    , testMatchAndSpliceMatch
    , testSliceASimAndTypestate
    , testSliceBSimAndTypestate
    , testPosixIntegration
    , testPosixSliceA
    , skipSuiteIfSandboxed inSandbox "Posix Slice B (nested unshare/listen_tcp/seccomp/cap_drop)" testPosixSliceB
    , testMountsAndTypestate inSandbox
    , testMetaAndMultiEntry
    , testIncludeAndHooks
    , skipSuiteIfSandboxed inSandbox "PivotRoot & Mounts (nested unshare/pivot_root)" testPivotRootAndMounts
    , skipSuiteIfSandboxed inSandbox "Seccomp Unotify Audit (nested seccomp_unotify)" testSeccompUnotifyAudit
    , skipSuiteIfSandboxed inSandbox "Hardening (nested unshare/listen_tcp/seccomp_unotify)" testHardening
    , testPipeSugarAndRepl inSandbox
    , testPhase2Repl inSandbox
    , testStepDebugger inSandbox
    , testConstraintHardening inSandbox
    , testBatchAKernelHardening inSandbox
    , testBatchBLanguageAndTooling
    , testBatchCVerification inSandbox
    ]
  let failures = [ (n, m) | Fail n m <- results ]
      passed   = length [ () | Pass _ <- results ]
      skipped  = length [ () | Skip _ _ <- results ]
  mapM_ report results
  if skipped == 0
    then putStrLn ("\n" <> show passed <> " passed, " <> show (length failures) <> " failed.")
    else putStrLn ("\n" <> show passed <> " passed, " <> show skipped <> " skipped (nested sandbox), " <> show (length failures) <> " failed.")
  when (not (null failures)) $ exitWith (ExitFailure 1)
  where
    report (Pass n)     = putStrLn ("  [PASS] " <> n)
    report (Skip n why) = putStrLn ("  [SKIP] " <> n <> " (" <> why <> ")")
    report (Fail n m)   = hPutStrLn stderr ("  [FAIL] " <> n <> "\n    " <> m)
