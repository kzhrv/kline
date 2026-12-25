-- | Zero-dependency deterministic randomized property & fuzz suite over
-- @kline@'s parser, static checker, @Plan@ serializer, @Verify@ capability
-- analyzer, total @Sim@ interpreter, and REPL @:export@.
module Props
  ( PropOutcome (..)
  , runPropertySuite
  ) where

import Control.Monad (replicateM)
import Control.Monad.State.Strict (State, evalState, get, modify', put, runState, state)
import Data.Bits (shiftR, xor)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import System.Posix.Types (Fd (..))

import Kline
import Kline.Backend.Plan (renderPlan)
import Kline.Backend.Sim (MockOS (..), defaultMockOS, runSim)
import Kline.Backend.Verify
  ( Verify
  , diffVerifySummaries
  , hasCapWidening
  , verify
  , verifyReport
  )
import Kline.Frontend.AST (Script (..))
import Kline.Frontend.Check
  ( CheckEnv (..)
  , CheckedScalarRhs (..)
  , CheckedVal (..)
  , checkOpenSeq
  , checkScript
  , initialEnv
  )
import Kline.Frontend.Lower (lowerScript)
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (formatDiag)
import Kline.Repl
  ( ExportMode (..)
  , ReplBinding (..)
  , ReplState (..)
  , ScopeFrame (..)
  , defaultReplConfig
  , initReplState
  , renderExportScript
  )
import Kline.Typestate

data PropOutcome
  = PropPass !String
  | PropFail !String !String
  deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- Pure SplitMix64 PRNG

newtype Gen a = Gen (State Word64 a)
  deriving (Functor, Applicative, Monad)

runGen :: Word64 -> Gen a -> a
runGen seed (Gen m) = evalState m seed

nextW64 :: Gen Word64
nextW64 = Gen $ state $ \s0 ->
  let s1 = s0 + 0x9e3779b97f4a7c15
      z1 = (s1 `xor` shiftR s1 30) * 0xbf58476d1ce4e5b9
      z2 = (z1 `xor` shiftR z1 27) * 0x94d049bb133111eb
      z3 = z2 `xor` shiftR z2 31
  in (z3, s1)

chooseInt :: Int -> Int -> Gen Int
chooseInt lo hi
  | hi <= lo  = pure lo
  | otherwise = do
      w <- nextW64
      let spanLen = fromIntegral (hi - lo + 1) :: Word64
      pure (lo + fromIntegral (w `mod` spanLen))

chooseBool :: Gen Bool
chooseBool = (== 0) <$> chooseInt 0 1

oneOf :: [a] -> Gen a
oneOf [] = error "Props.oneOf: empty list"
oneOf xs = (xs !!) <$> chooseInt 0 (length xs - 1)

-- ---------------------------------------------------------------------------
-- Typestate-aware .kl program generator

data GenCtx = GenCtx
  { gcScalars :: ![Text]
  , gcLists   :: ![Text]
  , gcSec     :: !SecState
  , gcFd      :: !FdState
  , gcVarNum  :: !Int
  , gcDefNum  :: !Int
  , gcDefs    :: ![(Text, [Bool])] -- ^ (name, paramIsList flags)
  }

initGenCtx :: GenCtx
initGenCtx = GenCtx
  { gcScalars = []
  , gcLists   = ["args"]
  , gcSec     = initialSecState
  , gcFd      = initialFdState
  , gcVarNum  = 0
  , gcDefNum  = 0
  , gcDefs    = []
  }

newtype ProgGen a = ProgGen (State (Word64, GenCtx) a)
  deriving (Functor, Applicative, Monad)

runProgGen :: Word64 -> GenCtx -> ProgGen a -> (a, GenCtx)
runProgGen seed ctx (ProgGen m) =
  let (a, (_, ctx')) = runState m (seed, ctx)
  in (a, ctx')

gLift :: Gen a -> ProgGen a
gLift (Gen gm) = ProgGen $ do
  (s0, c) <- get
  let (a, s1) = runState gm s0
  put (s1, c)
  pure a

gCtx :: ProgGen GenCtx
gCtx = ProgGen (snd <$> get)

gModCtx :: (GenCtx -> GenCtx) -> ProgGen ()
gModCtx f = ProgGen (modify' (\(s, c) -> (s, f c)))

genWordLit :: ProgGen Text
genWordLit = gLift $ oneOf
  [ "alpha", "beta", "gamma", "delta", "v1", "v2", "ok"
  , "\"hello world\"", "'raw $literal'", "\"with-dash_1\""
  , "\"line1\\nline2\"", "'a=b=c'"
  ]

genSafePath :: ProgGen Text
genSafePath = gLift $ oneOf
  [ "/work/a", "/work/b", "/work/sub/c", "/tmp/p1", "/tmp/p2" ]

genVal :: ProgGen Text
genVal = do
  ctx <- gCtx
  useVar <- gLift (chooseInt 0 2)
  if useVar == 0 && not (null (gcScalars ctx))
    then do
      v <- gLift (oneOf (gcScalars ctx))
      interp <- gLift chooseBool
      if interp
        then pure ("\"val-${" <> v <> "}\"")
        else pure ("$" <> v)
    else genWordLit

genList :: ProgGen Text
genList = do
  ctx <- gCtx
  choice <- gLift (chooseInt 0 2)
  if choice == 0 && not (null (gcLists ctx))
    then ("@" <>) <$> gLift (oneOf (gcLists ctx))
    else do
      n <- gLift (chooseInt 0 3)
      xs <- replicateM n genVal
      pure ("[" <> T.intercalate ", " xs <> "]")

genCond :: Int -> ProgGen Text
genCond depth = do
  neg <- gLift (chooseInt 0 3)
  base <- do
    k <- gLift (chooseInt 0 (if depth > 0 then 5 else 4))
    case k of
      0 -> do a <- genVal; b <- genVal; pure (a <> " == " <> b)
      1 -> do a <- genVal; b <- genVal; pure (a <> " != " <> b)
      2 -> ("fs.exists " <>) <$> genSafePath
      3 -> ("fs.is_file " <>) <$> genSafePath
      4 -> ("fs.is_dir " <>) <$> genSafePath
      _ -> do
        sub <- genChildBlock (depth - 1)
        pure ("{ " <> sub <> " }")
  pure (if neg == 0 then "! " <> base else base)

-- | Generate a valid closed child block without mutating parent's GenCtx.
genChildBlock :: Int -> ProgGen Text
genChildBlock depth = do
  saved <- gCtx
  gModCtx (\c -> c { gcFd = fdForChild (gcFd c) })
  nOps <- gLift (chooseInt 0 2)
  ops <- replicateM nOps (genOpenLine (max 0 (depth - 1)))
  term <- genTerm (max 0 (depth - 1))
  gModCtx (const saved)
  pure (T.intercalate "; " (ops ++ [term]))

genFreshScalar :: ProgGen Text
genFreshScalar = do
  ctx <- gCtx
  let n = gcVarNum ctx + 1
      nm = "S" <> T.pack (show n)
  gModCtx (\c -> c { gcVarNum = n, gcScalars = nm : gcScalars c })
  pure nm

genFreshList :: ProgGen Text
genFreshList = do
  ctx <- gCtx
  let n = gcVarNum ctx + 1
      nm = "L" <> T.pack (show n)
  gModCtx (\c -> c { gcVarNum = n, gcLists = nm : gcLists c })
  pure nm

genOpenLine :: Int -> ProgGen Text
genOpenLine depth = do
  ctx <- gCtx
  let sec = gcSec ctx
      fd  = gcFd ctx
      canMount = secHasMountNs sec && not (secMountBlocked sec) && not (secCapsDropped sec)
      canProc  = canMount && secHasPidNs sec
      canUnsh  = not (secUnshareBlocked sec)
      canCap   = not (secPriv sec == PrivUnpriv && not (secUserNsCaps sec))
  k <- gLift (chooseInt 0 18)
  case k of
    0 -> do
      v <- genVal
      key <- gLift (oneOf ["K_A", "K_B", "K_C"])
      pure ("env.set " <> key <> " " <> v)
    1 -> do
      key <- gLift (oneOf ["K_A", "K_B"])
      pure ("env.unset " <> key)
    2 -> do
      p <- genSafePath
      pure ("fs.mkdir " <> p)
    3 -> do
      p <- genSafePath
      v <- genVal
      at <- gLift chooseBool
      pure ("fs.write " <> p <> " " <> v <> if at then " atomic=true" else "")
    4 -> do
      v <- genVal
      nm <- genFreshScalar
      pure ("let { " <> nm <> " = " <> v <> " }")
    5 -> do
      l <- genList
      nm <- genFreshList
      pure ("let { " <> nm <> " = " <> l <> " }")
    6 -> do
      sub <- genChildBlock (max 0 (depth - 1))
      nm <- genFreshScalar
      pure ("let { " <> nm <> " = capture max_bytes=128 { " <> sub <> " } }")
    7 -> do
      sub <- genChildBlock (max 0 (depth - 1))
      neg <- gLift chooseBool
      pure ((if neg then "guard ! { " else "guard { ") <> sub <> " }")
    8 -> do
      sub <- genChildBlock (max 0 (depth - 1))
      nm <- genFreshScalar
      pure ("try " <> nm <> " = { " <> sub <> " }")
    9 -> do
      -- Safe FD ops respecting FdState
      choice <- gLift (chooseInt 0 3)
      case choice of
        0 | Right fd' <- checkStepFdHeredoc (Fd 8) fd -> do
            gModCtx (\c -> c { gcFd = fd' })
            v <- genVal
            pure ("fd.heredoc 8 " <> v)
        1 | Right fd1 <- checkStepFdOpen (Fd 9) fd
          , Right fd2 <- checkStepFdLock (Fd 9) fd1 -> do
            gModCtx (\c -> c { gcFd = fd2 })
            pure "fd.open 9 rw /work/lock; fd.lock 9 exclusive"
        2 | Right fd' <- checkStepFdCloseFrom (Fd 10) fd -> do
            gModCtx (\c -> c { gcFd = fd' })
            pure "fd.close 10.."
        _ -> pure "fs.umask 0027"
    10 | canUnsh -> do
      nss <- gLift $ oneOf
        [ [NsUser, NsMount]
        , [NsUser, NsNet, NsMount, NsUts]
        , [NsUser, NsPid, NsMount, NsUts]
        ]
      mr <- gLift chooseBool
      case checkStepUnshare nss sec of
        Right sec' -> do
          gModCtx (\c -> c { gcSec = sec' })
          pure ("ns.unshare " <> T.unwords (map nsName nss) <> if mr then "" else " map_root=false")
        Left _ -> pure "fs.cd /"
    11 | canProc ->
      pure "ns.proc /mnt/proc"
    12 | canMount -> do
      op <- gLift $ oneOf
        [ "ns.tmpfs /mnt"
        , "ns.bind_ro /usr /mnt/usr"
        , "ns.bind_rw /work /mnt/work"
        ]
      pure op
    13 | not (secNoNewPrivs sec) -> do
      gModCtx (\c -> c { gcSec = stepNoNewPrivs sec })
      pure "sec.no_new_privs"
    14 | secNoNewPrivs sec -> do
      choice <- gLift (chooseInt 0 2)
      case choice of
        0 -> do
          let rules = [LLPath LLReadWrite ("/work" :: Text), LLPath LLRead "/tmp", LLNetNone, LLScope LLScopeSignals]
          case checkStepLandlock rules sec of
            Right sec' -> do
              gModCtx (\c -> c { gcSec = sec' })
              pure "sec.landlock { rw /work; ro /tmp; net none; scope signals }"
            Left _ -> pure "sec.rlimit core=0"
        1 -> do
          let spec :: SeccompSpec Text
              spec = SeccompComposed (Just SeccompHardened) ["clone3", "pkey_alloc"]
          case checkStepSeccomp spec sec of
            Right sec' -> do
              gModCtx (\c -> c { gcSec = sec' })
              pure "sec.seccomp profile=hardened deny=[clone3, pkey_alloc]"
            Left _ -> pure "sec.rlimit core=0"
        _ -> do
          let spec :: SeccompSpec Text
              spec = SeccompComposed Nothing ["ptrace", "bpf"]
          case checkStepSeccomp spec sec of
            Right sec' -> do
              gModCtx (\c -> c { gcSec = sec' })
              pure "sec.seccomp deny=[ptrace, bpf]"
            Left _ -> pure "sec.rlimit core=0"
    15 | canCap -> do
      keep <- gLift (oneOf [[], [CapNetBindService]])
      case checkStepCapDrop keep sec of
        Right sec' -> do
          gModCtx (\c -> c { gcSec = sec' })
          let kt = if null keep then "" else " keep=[NET_BIND_SERVICE]"
          pure ("sec.cap_drop all" <> kt)
        Left _ -> pure "sec.rlimit nofile=256"
    16 | depth > 0 -> do
      -- Splice with conservative SecState + FdState join!
      cond <- genCond (depth - 1)
      saved <- gCtx
      tLine <- genOpenLine (depth - 1)
      tCtx <- gCtx
      gModCtx (const saved)
      eLine <- genOpenLine (depth - 1)
      eCtx <- gCtx
      gModCtx (\_ -> saved
        { gcSec    = joinSec (gcSec tCtx) (gcSec eCtx)
        , gcFd     = joinFd (gcFd tCtx) (gcFd eCtx)
        , gcVarNum = max (gcVarNum tCtx) (gcVarNum eCtx)
        })
      pure ("splice " <> cond <> " { " <> tLine <> " } else { " <> eLine <> " }")
    17 | depth > 0 -> do
      -- Lexically-scoped parameterized def + immediate call!
      let dn = gcDefNum ctx + 1
          dname = "fn_" <> T.pack (show dn)
      a1 <- genVal
      l1 <- genList
      gModCtx (\c -> c { gcDefNum = dn, gcDefs = (dname, [False, True]) : gcDefs c })
      pure ("def " <> dname <> " $p1 @ps { guard { echo $p1 @ps } }; " <> dname <> " " <> a1 <> " " <> l1)
    _ -> do
      sub <- genChildBlock (max 0 (depth - 1))
      pure ("defer { " <> sub <> " }")

genTerm :: Int -> ProgGen Text
genTerm depth = do
  k <- gLift (chooseInt 0 (if depth > 0 then 5 else 2))
  case k of
    0 -> do
      v <- genVal
      pure ("echo " <> v)
    1 -> gLift (oneOf ["exit 0", "exit 1", "true", "false"])
    2 -> do
      l <- genList
      pure ("echo " <> l)
    3 -> do
      a <- genChildBlock (depth - 1)
      b <- genChildBlock (depth - 1)
      pure ("or { " <> a <> " } { " <> b <> " }")
    4 -> do
      c <- genCond (depth - 1)
      a <- genChildBlock (depth - 1)
      b <- genChildBlock (depth - 1)
      pure ("if " <> c <> " { " <> a <> " } else { " <> b <> " }")
    _ -> do
      a <- genChildBlock (depth - 1)
      m <- gLift (chooseInt 1 3)
      pure ("repeat ok=[0] max=" <> T.pack (show m) <> " { " <> a <> " }")

genValidScript :: Int -> ProgGen Text
genValidScript depth = do
  nOps <- gLift (chooseInt 1 6)
  ops <- replicateM nOps (genOpenLine depth)
  term <- genTerm depth
  pure (T.unlines (ops ++ [term]))

genValidOpenPrefix :: Int -> ProgGen Text
genValidOpenPrefix depth = do
  nOps <- gLift (chooseInt 1 4)
  ops <- replicateM nOps (genOpenLine depth)
  pure (T.unlines ops)

-- ---------------------------------------------------------------------------
-- Mutated invalid programs (SecState & FdState violation fuzzing)

genMutatedInvalidScript :: Gen (Text, Text)
genMutatedInvalidScript = do
  preOps <- oneOf
    [ ""
    , "env.set A 1\n"
    , "fs.mkdir /work/x\n"
    ]
  (badBody, expectedHint) <- oneOf
    [ ("sec.landlock { ro /tmp }\nexit 0\n", "requires 'sec.no_new_privs'")
    , ("sec.seccomp profile=hardened\nexit 0\n", "requires 'sec.no_new_privs'")
    , ("sec.seccomp deny=[ptrace]\nexit 0\n", "requires 'sec.no_new_privs'")
    , ("ns.unshare user mount\nns.proc /mnt/proc\nexit 0\n", "requires 'ns.unshare ... pid mount'")
    , ("ns.unshare user pid\nns.proc /mnt/proc\nexit 0\n", "requires 'ns.unshare ... pid mount'")
    , ("sec.no_new_privs\nsec.seccomp profile=hardened\nns.unshare user mount\nexit 0\n", "cannot appear after 'sec.seccomp")
    , ("sec.no_new_privs\nsec.seccomp deny=[unshare]\nns.unshare user mount\nexit 0\n", "cannot appear after 'sec.seccomp")
    , ("ns.unshare user mount\nsec.no_new_privs\nsec.seccomp deny=[mount]\nns.tmpfs /mnt\nexit 0\n", "cannot appear after 'sec.seccomp")
    , ("ns.unshare user pid mount\nsec.cap_drop all\nns.proc /mnt/proc\nexit 0\n", "cannot appear after 'sec.cap_drop'")
    , ("fd.open 9 rw /work/l\nfd.lock 9 exclusive\nfd.close 3..\nexit 0\n", "protected locked fd 9")
    , ("fd.heredoc 8 \"sec\"\nfd.close 3..\nexit 0\n", "protected sealed memfd fd 8")
    , ("fd.heredoc 8 \"sec\"\nfd.open 8 read /work/x\nexit 0\n", "overwrite protected sealed memfd fd 8")
    , ("fd.close 5\nfd.copy 4 <- 5\nexit 0\n", "closed fd 5")
    , ("fd.open 9 rw /work/l\nfd.lock 9 exclusive\nfd.close 9\nexit 0\n", "release locked fd 9")
    ]
  pure (preOps <> badBody, expectedHint)

-- ---------------------------------------------------------------------------
-- Property runner

seedBaseOS :: MockOS
seedBaseOS = defaultMockOS
  { simFiles    = Map.fromList [("/work/a", "hello\n"), ("/tmp/p1", "1\n")]
  , simDirs     = Set.fromList ["/", "/work", "/work/sub", "/tmp"]
  , simEnv      = Map.fromList [("K_A", "va"), ("K_B", "vb")]
  , simMaxSteps = Just 500
  }

runPropertySuite :: [PropOutcome]
runPropertySuite =
  [ propPlanIdempotenceAndSimEquiv 250
  , propMutatedInvalidRejected 150
  , propDiffMonotonicity 100
  , propReplExportRoundTrip 100
  ]

-- | Properties 1, 2 (valid side), and 3 across @n@ random programs:
--   - parse -> check succeeds
--   - Plan render -> re-parse -> re-check succeeds
--   - Plan canonical fixed-point: renderPlan c2 == renderPlan c1
--   - Check == Verify: both c1 and c2 pass verifyReport with identical summaries
--   - Total Sim: c1 and c2 terminate within step fuel with identical state & output
propPlanIdempotenceAndSimEquiv :: Int -> PropOutcome
propPlanIdempotenceAndSimEquiv n = go 1
  where
    go i
      | i > n =
          PropPass $
            "Properties 1-3 (" <> show n <> " random programs): Plan idempotence, Check==Verify, and total Sim preservation"
      | otherwise =
          let seed = 0x51a70000 + fromIntegral i
              (src, _) = runProgGen seed initGenCtx (genValidScript 2)
          in case parseScript "<prop>" src >>= checkScript of
               Left d ->
                 PropFail ("Prop1-3 seed=" <> show seed <> " check failed") (T.unpack (formatDiag d) <> "\nSRC:\n" <> T.unpack src)
               Right c1 ->
                 let p1 = renderPlan (lowerScript c1)
                 in case parseScript "<prop-rt>" p1 >>= checkScript of
                      Left d ->
                        PropFail ("Prop1-3 seed=" <> show seed <> " Plan round-trip check failed")
                          (T.unpack (formatDiag d) <> "\nPLAN:\n" <> T.unpack p1)
                      Right c2 ->
                        let p2 = renderPlan (lowerScript c2)
                            v1 = verifyReport (lowerScript c1)
                            v2 = verifyReport (lowerScript c2)
                            (rc1, os1) = runSim seedBaseOS (lowerScript c1)
                            (rc2, os2) = runSim seedBaseOS (lowerScript c2)
                            snap os = (simStdout os, simFiles os, simDirs os, simSecState os)
                        in if p1 /= p2
                             then PropFail ("Prop1 seed=" <> show seed <> " Plan not idempotent")
                                    ("P1:\n" <> T.unpack p1 <> "\nP2:\n" <> T.unpack p2)
                           else case (v1, v2) of
                             (Right s1, Right s2)
                               | s1 /= s2 ->
                                   PropFail ("Prop2 seed=" <> show seed <> " VerifySummary drifted across Plan round-trip")
                                     ("S1=" <> show s1 <> "\nS2=" <> show s2)
                               | (rc1, snap os1) /= (rc2, snap os2) ->
                                   PropFail ("Prop3 seed=" <> show seed <> " Sim diverged across Plan round-trip")
                                     ("R1=" <> show (rc1, snap os1) <> "\nR2=" <> show (rc2, snap os2) <> "\nP1:\n" <> T.unpack p1)
                               | otherwise -> go (i + 1)
                             other ->
                               PropFail ("Prop2 seed=" <> show seed <> " Verify rejected checkScript-accepted program")
                                 (show other <> "\nSRC:\n" <> T.unpack src)

-- | Property 2 (invalid side): mutated SecState/FdState programs are rejected
-- by Check, and direct eDSL violations are rejected by Verify and Sim.
propMutatedInvalidRejected :: Int -> PropOutcome
propMutatedInvalidRejected n =
  let edslBad :: [Closed Verify]
      edslBad =
        [ closed (landlock [LLPath LLRead (lit "/tmp")] >> exit 0)
        , closed (unshare [NsUser, NsMount] False >> mountProc (lit "/mnt/proc") >> exit 0)
        , closed (noNewPrivs >> seccomp (SeccompComposed Nothing ["unshare"]) >> unshare [NsUser, NsMount] False >> exit 0)
        , closed (unshare [NsUser, NsMount] False >> noNewPrivs >> seccomp (SeccompComposed Nothing ["mount"]) >> mountTmpfs (lit "/mnt") Nothing >> exit 0)
        , closed (fdOpen (Fd 9) OpenRW defaultOpenOpts (lit "/work/l") >> fdLock (Fd 9) LockExclusive False >> fdCloseFrom (Fd 3) >> exit 0)
        , closed (fdHeredoc (Fd 8) (lit "s") >> fdCloseFrom (Fd 3) >> exit 0)
        , closed (fdClose (Fd 5) >> fdCopy (Fd 4) (Fd 5) >> exit 0)
        , closed (noNewPrivs >> seccomp (SeccompComposed Nothing ["not_a_real_syscall"]) >> exit 0)
        ]
      edslAllRejected = all (either (const True) (const False) . verify) edslBad
  in if not edslAllRejected
       then PropFail "Prop2-invalid eDSL Verify" "an illegal eDSL program passed Verify"
       else go 1
  where
    go i
      | i > n =
          PropPass ("Property 2-invalid (" <> show n <> " mutated scripts + 8 eDSL violations): Check & Verify reject all")
      | otherwise =
          let seed = 0xbaad0000 + fromIntegral i
              (src, hint) = runGen seed genMutatedInvalidScript
          in case parseScript "<bad>" src >>= checkScript of
               Left d | hint `T.isInfixOf` formatDiag d -> go (i + 1)
               Left d ->
                 PropFail ("Prop2-invalid seed=" <> show seed <> " wrong diag")
                   ("expected " <> show hint <> ", got: " <> T.unpack (formatDiag d))
               Right _ ->
                 PropFail ("Prop2-invalid seed=" <> show seed <> " unexpectedly accepted") (T.unpack src)

-- | Property 4: diffVerifySummaries reflexivity + monotonic tightening/widening.
propDiffMonotonicity :: Int -> PropOutcome
propDiffMonotonicity n = go 1
  where
    go i
      | i > n =
          PropPass ("Property 4 (" <> show n <> " random policies): diffVerifySummaries reflexivity & tightening monotonicity")
      | otherwise =
          let seed = 0xd1ff0000 + fromIntegral i
              (baseProg, tightProg) = runGen seed genPolicyPair
          in case (verifyReport baseProg, verifyReport tightProg) of
               (Right sBase, Right sTight) ->
                 let refl  = diffVerifySummaries sBase sBase
                     fwd   = diffVerifySummaries sBase sTight
                     rev   = diffVerifySummaries sTight sBase
                 in if not (null refl)
                      then PropFail ("Prop4 seed=" <> show seed <> " reflexivity broken") (show refl)
                    else if hasCapWidening fwd
                      then PropFail ("Prop4 seed=" <> show seed <> " tightening flagged as widening") (show fwd)
                    else if not (hasCapWidening rev)
                      then PropFail ("Prop4 seed=" <> show seed <> " loosening not flagged as widening") (show rev)
                    else go (i + 1)
               other ->
                 PropFail ("Prop4 seed=" <> show seed <> " verify failed") (show other)

    genPolicyPair :: Gen (Closed Verify, Closed Verify)
    genPolicyPair = do
      variant <- chooseInt 0 3
      case variant of
        0 -> do
          -- Adding extra seccomp deny syscall on top of hardened
          extra <- oneOf ["clone3", "pkey_alloc", "chroot", "sethostname", "memfd_create"]
          let base  = closed (noNewPrivs >> seccomp (SeccompByProfile SeccompHardened) >> exec (lit "make") [])
              tight = closed (noNewPrivs >> seccomp (SeccompComposed (Just SeccompHardened) [extra]) >> exec (lit "make") [])
          pure (base, tight)
        1 -> do
          -- Adding NsPid + ns.proc instead of ns.bind_rw /proc
          let base = closed $ do
                unshare [NsUser, NsNet, NsMount, NsUts] False
                mountTmpfs (lit "/mnt") Nothing
                mountBindRw (lit "/proc") (lit "/mnt/proc")
                pivotRoot (lit "/mnt")
                exec (lit "make") []
              tight = closed $ do
                unshare [NsUser, NsNet, NsMount, NsUts, NsPid] False
                mountTmpfs (lit "/mnt") Nothing
                mountProc (lit "/mnt/proc")
                pivotRoot (lit "/mnt")
                exec (lit "make") []
          pure (base, tight)
        2 -> do
          -- Enabling Landlock + seccomp from unrestricted
          let base  = closed (unshare [NsUser, NsMount] True >> exec (lit "make") [])
              tight = closed $ do
                unshare [NsUser, NsNet, NsMount] False
                capDrop []
                noNewPrivs
                landlock [LLPath LLReadExec (lit "/usr"), LLNetNone, LLScope LLScopeSignals]
                seccomp (SeccompByProfile SeccompHardened)
                exec (lit "make") []
          pure (base, tight)
        _ -> do
          -- Upgrading seccomp no-ptrace -> hardened + extra deny
          extra <- oneOf ["clone3", "pkey_alloc", "vhangup"]
          let base  = closed (noNewPrivs >> seccomp (SeccompByProfile SeccompNoPtrace) >> exec (lit "make") [])
              tight = closed (noNewPrivs >> seccomp (SeccompComposed (Just SeccompHardened) [extra]) >> exec (lit "make") [])
          pure (base, tight)

-- | Property 5: 100 random valid open prefixes pushed onto REPL state export
-- cleanly under both ExportSnapshot and ExportReplay and pass Check + Verify.
propReplExportRoundTrip :: Int -> PropOutcome
propReplExportRoundTrip n = go 1
  where
    go i
      | i > n =
          PropPass ("Property 5 (" <> show n <> " random REPL scopes): :export --snapshot and --replay round-trip cleanly")
      | otherwise =
          let seed = 0xe4900000 + fromIntegral i
              (pfxSrc, _) = runProgGen seed initGenCtx (genValidOpenPrefix 1)
          in case parseScript "<pfx>" pfxSrc of
               Left d ->
                 PropFail ("Prop5 seed=" <> show seed <> " parse failed") (T.unpack (formatDiag d) <> "\nPFX:\n" <> T.unpack pfxSrc)
               Right (Script stmts) ->
                 case checkOpenSeq initialEnv stmts of
                   Left d ->
                     PropFail ("Prop5 seed=" <> show seed <> " checkOpenSeq failed") (T.unpack (formatDiag d) <> "\nPFX:\n" <> T.unpack pfxSrc)
                   Right (opens, env') ->
                     let st0 = initReplState False defaultReplConfig
                         fr  = ScopeFrame "fuzz" opens (ceSec env') env' []
                         st1 = st0
                           { rsHostEnv       = Map.insert "HOST_V" (ReplScalar (CRhsVal (CValLit "hv")) "hv") (rsHostEnv st0)
                           , rsHostBindOrder = ["HOST_V"]
                           , rsScopes        = [fr]
                           }
                         snapKl = renderExportScript ExportSnapshot st1
                         replKl = renderExportScript ExportReplay st1
                     in case (parseScript "<snap>" snapKl >>= checkScript, parseScript "<repl>" replKl >>= checkScript) of
                          (Right cS, Right cR) ->
                            case (verify (lowerScript cS), verify (lowerScript cR)) of
                              (Right (), Right ()) -> go (i + 1)
                              other -> PropFail ("Prop5 seed=" <> show seed <> " Verify failed on exported script") (show other)
                          other ->
                            PropFail ("Prop5 seed=" <> show seed <> " exported script failed re-check")
                              (show other <> "\nSNAP:\n" <> T.unpack snapKl <> "\nREPLAY:\n" <> T.unpack replKl)
