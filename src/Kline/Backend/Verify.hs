-- | Tagless-final static verification, capability extraction, and semantic
-- plan-diff backend for @kline@.
--
-- Interprets any polymorphic @KlineTerm@ continuation (whether lowered from
-- @.kl@ or written directly in the Haskell eDSL) without executing any OS
-- syscalls:
--
-- * Enforces the full 'SecState' + 'FdState' typestate lattice from
--   'Kline.Typestate' (including conservative joins across 'splice' /
--   'spliceMatch' and child-process isolation across 'guard' / 'capture' /
--   'defer').
-- * Extracts a structured 'VerifySummary' of capabilities (namespaces,
--   @map_root@, @pivot_root@, mounts, Landlock rules, seccomp profiles, kept
--   capabilities, locked/sealed/socket FDs, rlimits, invoked programs, and
--   whether any unbounded @repeat@ exists).
-- * Computes semantic capability diffs ('diffVerifySummaries',
--   'hasCapWidening') directly from two continuations.
module Kline.Backend.Verify
  ( Verify (..)
  , CapMount (..)
  , VerifySummary (..)
  , CapDiffKind (..)
  , CapDelta (..)
  , emptyVerifySummary
  , verify
  , verifyReport
  , verifyWith
  , diffVerifySummaries
  , hasCapWidening
  , renderVerifySummary
  , renderVerifyJson
  , renderCapDelta
  ) where

import Data.Char (ord)
import Data.List (nub)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import Numeric (showHex)
import System.Posix.Types (Fd (..))

import Kline.Algebra
import Kline.Cont (Closed)
import Kline.Types
import Kline.Typestate

-- | Static mount transition extracted from a continuation.
data CapMount
  = CapTmpfs !Text !(Maybe Word64)
  | CapBindRo !Text !Text
  | CapBindRw !Text !Text
  | CapPivotRoot !Text
  | CapRemountRo !Text
  | CapMountProc !Text
  deriving (Eq, Ord, Show)

-- | Structured static capability & totality summary extracted from a closed
-- @kline@ continuation.
data VerifySummary = VerifySummary
  { vsPeakSec            :: !SecState
  , vsNamespaces         :: !(Set NsKind)
  , vsMapRoot            :: !Bool
  , vsPivotRoot          :: !Bool
  , vsMounts             :: ![CapMount]
  , vsLandlockRules      :: ![LandlockRule Text]
  , vsSeccompSpecs       :: ![SeccompSpec Text]
  , vsKeptCaps           :: !(Maybe [Cap])
  , vsLockedFds          :: !(Set Fd)
  , vsSealedFds          :: !(Set Fd)
  , vsSocketFds          :: !(Set Fd)
  , vsRlimits            :: !(Map RlimitKind Word64)
  , vsExecProgs          :: !(Set Text)
  , vsHasUnboundedRepeat :: !Bool
  , vsUsesFork           :: !Bool
  }
  deriving (Eq, Show)

emptyVerifySummary :: VerifySummary
emptyVerifySummary = VerifySummary
  { vsPeakSec            = initialSecState
  , vsNamespaces         = Set.empty
  , vsMapRoot            = False
  , vsPivotRoot          = False
  , vsMounts             = []
  , vsLandlockRules      = []
  , vsSeccompSpecs       = []
  , vsKeptCaps           = Nothing
  , vsLockedFds          = Set.empty
  , vsSealedFds          = Set.empty
  , vsSocketFds          = Set.empty
  , vsRlimits            = Map.empty
  , vsExecProgs          = Set.empty
  , vsHasUnboundedRepeat = False
  , vsUsesFork           = False
  }

data VerifyOut = VerifyOut
  { voErrors  :: ![Text]
  , voEndTs   :: !Typestate
  , voSummary :: !VerifySummary
  }

-- | Answer type for static typestate verification & capability extraction.
newtype Verify = Verify { unVerify :: Typestate -> VerifyOut }

-- | Verify a closed @kline@ continuation starting from 'initialTypestate',
-- returning 'Right ()' when all security and FD typestate invariants hold.
verify :: Closed Verify -> Either [Text] ()
verify prog = () <$ verifyReport prog

-- | Verify a closed @kline@ continuation starting from 'initialTypestate' and
-- return its extracted 'VerifySummary'.
verifyReport :: Closed Verify -> Either [Text] VerifySummary
verifyReport = verifyWith initialTypestate

-- | Verify a closed @kline@ continuation under a custom starting 'Typestate'.
verifyWith :: Typestate -> Closed Verify -> Either [Text] VerifySummary
verifyWith ts0 (Verify f) =
  let out = f ts0
  in case voErrors out of
       []   -> Right (voSummary out)
       errs -> Left errs

-- ---------------------------------------------------------------------------
-- Internal state-threading & summary combination helpers

sentinel :: Verify
sentinel = Verify (\ts -> VerifyOut [] ts emptyVerifySummary { vsPeakSec = tsSec ts })

-- | Prefix a static summary delta onto the continuation's result.
prependSummary :: (VerifySummary -> VerifySummary) -> VerifyOut -> VerifyOut
prependSummary f out = out { voSummary = f (voSummary out) }

-- | Merge two sibling summaries (e.g., across @splice@ / @branchTail@ arms).
mergeBranchSummaries :: VerifySummary -> VerifySummary -> VerifySummary
mergeBranchSummaries a b = VerifySummary
  { vsPeakSec            = joinSec (vsPeakSec a) (vsPeakSec b)
  , vsNamespaces         = Set.intersection (vsNamespaces a) (vsNamespaces b)
  , vsMapRoot            = vsMapRoot a || vsMapRoot b
  , vsPivotRoot          = vsPivotRoot a && vsPivotRoot b
  , vsMounts             = nub (vsMounts a ++ vsMounts b)
  , vsLandlockRules      = nub (vsLandlockRules a ++ vsLandlockRules b)
  , vsSeccompSpecs       = nub (vsSeccompSpecs a ++ vsSeccompSpecs b)
  , vsKeptCaps           = case (vsKeptCaps a, vsKeptCaps b) of
      (Just xs, Just ys) -> Just (nub (xs ++ ys))
      _                  -> Nothing
  , vsLockedFds          = Set.union (vsLockedFds a) (vsLockedFds b)
  , vsSealedFds          = Set.union (vsSealedFds a) (vsSealedFds b)
  , vsSocketFds          = Set.union (vsSocketFds a) (vsSocketFds b)
  , vsRlimits            = Map.unionWith max (vsRlimits a) (vsRlimits b)
  , vsExecProgs          = Set.union (vsExecProgs a) (vsExecProgs b)
  , vsHasUnboundedRepeat = vsHasUnboundedRepeat a || vsHasUnboundedRepeat b
  , vsUsesFork           = vsUsesFork a || vsUsesFork b
  }

-- | Fold a prefix summary (from a @splice@ arm) onto a following continuation
-- summary (the continuation owns 'vsPeakSec').
appendPrefixSummary :: VerifySummary -> VerifySummary -> VerifySummary
appendPrefixSummary pre post = VerifySummary
  { vsPeakSec            = vsPeakSec post
  , vsNamespaces         = Set.union (vsNamespaces pre) (vsNamespaces post)
  , vsMapRoot            = vsMapRoot pre || vsMapRoot post
  , vsPivotRoot          = vsPivotRoot pre || vsPivotRoot post
  , vsMounts             = nub (vsMounts pre ++ vsMounts post)
  , vsLandlockRules      = nub (vsLandlockRules pre ++ vsLandlockRules post)
  , vsSeccompSpecs       = nub (vsSeccompSpecs pre ++ vsSeccompSpecs post)
  , vsKeptCaps           = case vsKeptCaps post of
      Just xs -> Just xs
      Nothing -> vsKeptCaps pre
  , vsLockedFds          = Set.union (vsLockedFds pre) (vsLockedFds post)
  , vsSealedFds          = Set.union (vsSealedFds pre) (vsSealedFds post)
  , vsSocketFds          = Set.union (vsSocketFds pre) (vsSocketFds post)
  , vsRlimits            = Map.union (vsRlimits post) (vsRlimits pre)
  , vsExecProgs          = Set.union (vsExecProgs pre) (vsExecProgs post)
  , vsHasUnboundedRepeat = vsHasUnboundedRepeat pre || vsHasUnboundedRepeat post
  , vsUsesFork           = vsUsesFork pre || vsUsesFork post
  }

-- | Incorporate a forked child block's diagnostics, invoked programs, and
-- boundedness into the enclosing continuation without overwriting the parent's
-- own 'vsPeakSec' or sandbox state.
incorporateChild :: VerifyOut -> VerifyOut -> VerifyOut
incorporateChild childOut mainOut =
  let cs = voSummary childOut
      ms = voSummary mainOut
  in mainOut
       { voErrors  = voErrors childOut ++ voErrors mainOut
       , voSummary = ms
           { vsExecProgs          = Set.union (vsExecProgs cs) (vsExecProgs ms)
           , vsHasUnboundedRepeat = vsHasUnboundedRepeat cs || vsHasUnboundedRepeat ms
           , vsUsesFork           = True
           }
       }

checkCondVerify :: Cond Verify (Val Verify) -> Typestate -> Maybe VerifyOut
checkCondVerify (CondBlock sub) ts = Just (unVerify sub (typestateForChild ts))
checkCondVerify (CondNot c) ts     = checkCondVerify c ts
checkCondVerify (CondEq _ _) _     = Nothing
checkCondVerify (CondNeq _ _) _    = Nothing
checkCondVerify (CondExists _) _   = Nothing
checkCondVerify (CondIsFile _) _   = Nothing
checkCondVerify (CondIsDir _) _    = Nothing

runFdStep
  :: (FdState -> Either Text FdState)
  -> (VerifySummary -> VerifySummary)
  -> Verify
  -> Verify
runFdStep stepFn sumFn (Verify k) = Verify $ \ts ->
  case stepFn (tsFd ts) of
    Left err ->
      let out = k ts
      in prependSummary sumFn out { voErrors = err : voErrors out }
    Right fd' ->
      prependSummary sumFn (k ts { tsFd = fd' })

runSecStep
  :: (SecState -> Either Text SecState)
  -> (VerifySummary -> VerifySummary)
  -> Verify
  -> Verify
runSecStep stepFn sumFn (Verify k) = Verify $ \ts ->
  case stepFn (tsSec ts) of
    Left err ->
      let out = k ts
      in prependSummary sumFn out { voErrors = err : voErrors out }
    Right sec' ->
      prependSummary sumFn (k ts { tsSec = sec' })

dynVal :: Val Verify
dynVal = VerifyVal "<dynamic>"

dynList :: ListVal Verify
dynList = VerifyList

-- ---------------------------------------------------------------------------
-- KlineOpen / KlineTerm instances

instance KlineOpen Verify where
  newtype Val Verify     = VerifyVal { unVerifyVal :: Text }
  data    ListVal Verify = VerifyList

  kLit           = VerifyVal
  kConcat vs     = VerifyVal (T.concat (map unVerifyVal vs))
  kLitList _     = VerifyList
  kConcatList _  = VerifyList

  kCd _ k         = k
  kUmask _ k      = k
  kFsMkdir _ _ k  = k
  kFsWrite _ _ _ _ k = k
  kEnvSet _ _ k   = k
  kEnvUnset _ k   = k
  kEnvClear _ k   = k
  kEnvLoad _ _ k  = k

  kFdOpen fd _ _ _ = runFdStep (checkStepFdOpen fd) id
  kFdCopy dst src  = runFdStep (checkStepFdCopy dst src) id
  kFdMove dst src  = runFdStep (checkStepFdMove dst src) id
  kFdSwap a b      = runFdStep (checkStepFdSwap a b) id
  kFdClose fd      = runFdStep (checkStepFdClose fd) id
  kFdCloseFrom fd  = runFdStep (checkStepFdCloseFrom fd) id

  kFdHeredoc fd _ =
    runFdStep (checkStepFdHeredoc fd) (\s -> s { vsSealedFds = Set.insert fd (vsSealedFds s) })

  kFdLock fd _ _ =
    runFdStep (checkStepFdLock fd) (\s -> s { vsLockedFds = Set.insert fd (vsLockedFds s) })

  kFdListenTcp fd _ port _ (Verify k) = Verify $ \ts ->
    let addSock s = s { vsSocketFds = Set.insert fd (vsSocketFds s) }
    in case checkStepFdListenTcp fd port ts of
         Left err ->
           let out = k ts
           in prependSummary addSock out { voErrors = err : voErrors out }
         Right ts' ->
           prependSummary addSock (k ts')

  kFdListenUnix fd _ _ =
    runFdStep (checkStepFdListenUnix fd) (\s -> s { vsSocketFds = Set.insert fd (vsSocketFds s) })

  kNoNewPrivs (Verify k) = Verify $ \ts ->
    k ts { tsSec = stepNoNewPrivs (tsSec ts) }

  kLandlock rules =
    let resolved = map (fmap unVerifyVal) rules
    in runSecStep (checkStepLandlock resolved) (\s -> s { vsLandlockRules = nub (resolved ++ vsLandlockRules s) })

  kRlimit lims (Verify k) = Verify $ \ts ->
    prependSummary (\s -> s { vsRlimits = Map.union (vsRlimits s) (Map.fromList lims) }) (k ts)

  kUidGid _ _ (Verify k) = Verify $ \ts ->
    k ts { tsSec = stepUidGid (tsSec ts) }

  kCapDrop keep =
    runSecStep (checkStepCapDrop keep) (\s -> s { vsKeptCaps = Just (maybe keep id (vsKeptCaps s)) })

  kSeccomp spec =
    let resolved = fmap unVerifyVal spec
    in runSecStep (checkStepSeccomp resolved) (\s -> s { vsSeccompSpecs = nub (resolved : vsSeccompSpecs s) })

  kUnshare nss mapRoot =
    let addNs s = s
          { vsNamespaces = Set.union (Set.fromList nss) (vsNamespaces s)
          , vsMapRoot    = vsMapRoot s || (NsUser `elem` nss && mapRoot)
          }
    in runSecStep (checkStepUnshare nss) addNs

  kHostname _ = runSecStep checkStepHostname id

  kMountTmpfs (VerifyVal tgt) msz =
    runSecStep (checkStepMountOp "ns.tmpfs") (\s -> s { vsMounts = CapTmpfs tgt msz : vsMounts s })

  kMountBind (VerifyVal src) (VerifyVal dst) ro =
    let opName = if ro then "ns.bind_ro" else "ns.bind_rw"
        entry  = if ro then CapBindRo src dst else CapBindRw src dst
    in runSecStep (checkStepMountOp opName) (\s -> s { vsMounts = entry : vsMounts s })

  kMountSymlink _ _ = runSecStep checkStepMountSymlink id

  kPivotRoot (VerifyVal nr) =
    runSecStep (checkStepMountOp "ns.pivot_root") (\s -> s { vsPivotRoot = True, vsMounts = CapPivotRoot nr : vsMounts s })

  kMountRemountRo (VerifyVal tgt) =
    runSecStep (checkStepMountOp "ns.remount_ro") (\s -> s { vsMounts = CapRemountRo tgt : vsMounts s })

  kMountProc (VerifyVal tgt) =
    runSecStep checkStepMountProc (\s -> s { vsMounts = CapMountProc tgt : vsMounts s })

  kPdeathsig _ k   = k
  kSubreaper k     = k
  kCgroupEnter _ k = k
  kCgroupKill _ k  = k

  kEnvGet _ _ _ k = k dynVal

  kCapture sub _ k = Verify $ \ts ->
    let cOut = unVerify sub (typestateForChild ts)
        mOut = unVerify (k dynVal) ts
    in incorporateChild cOut mOut

  kReadStdin _ k = k dynVal
  kGlob _ _ k    = k dynList
  kSplit _ _ k   = k dynList
  kCwd k         = k dynVal
  kPid k         = k dynVal
  kArgs k        = k dynList

  kGuard _ sub (Verify k) = Verify $ \ts ->
    incorporateChild (unVerify sub (typestateForChild ts)) (k ts)

  kTry sub k = Verify $ \ts ->
    incorporateChild (unVerify sub (typestateForChild ts)) (unVerify (k dynVal) ts)

  kBranch cond thn els k = Verify $ \ts ->
    let childTs = typestateForChild ts
        tOut    = unVerify thn childTs
        eOut    = unVerify els childTs
        mOut    = unVerify (k dynVal) ts
        withC   = maybe id incorporateChild (checkCondVerify cond ts)
    in withC (incorporateChild tOut (incorporateChild eOut mOut))

  kSplice cond thn els (Verify k) = Verify $ \ts ->
    let tOut    = unVerify (thn sentinel) ts
        eOut    = unVerify (els sentinel) ts
        tsAfter = joinTypestate (voEndTs tOut) (voEndTs eOut)
        kOut    = k tsAfter
        preSum  = mergeBranchSummaries (voSummary tOut) (voSummary eOut)
        withC   = maybe id incorporateChild (checkCondVerify cond ts)
    in withC $ kOut
         { voErrors  = voErrors tOut ++ voErrors eOut ++ voErrors kOut
         , voSummary = appendPrefixSummary preSum (voSummary kOut)
         }

  kMatch _ arms def k = Verify $ \ts ->
    let childTs = typestateForChild ts
        dOut    = unVerify def childTs
        aOuts   = [unVerify b childTs | (_, b) <- arms]
        mOut    = unVerify (k dynVal) ts
    in foldr incorporateChild (incorporateChild dOut mOut) aOuts

  kSpliceMatch _ arms def (Verify k) = Verify $ \ts ->
    let dOut    = unVerify (def sentinel) ts
        aOuts   = [unVerify (pfx sentinel) ts | (_, pfx) <- arms]
        tsAfter = foldl (\acc o -> joinTypestate acc (voEndTs o)) (voEndTs dOut) aOuts
        preSum  = foldl (\acc o -> mergeBranchSummaries acc (voSummary o)) (voSummary dOut) aOuts
        kOut    = k tsAfter
        armErrs = concatMap voErrors aOuts ++ voErrors dOut
    in kOut
         { voErrors  = armErrs ++ voErrors kOut
         , voSummary = appendPrefixSummary preSum (voSummary kOut)
         }

  kPipe prod k = Verify $ \ts ->
    incorporateChild (unVerify prod (typestateForChild ts)) (unVerify (k dynVal) ts)

  kSpawn sub k = Verify $ \ts ->
    incorporateChild (unVerify sub (typestateForChild ts)) (unVerify (k dynVal) ts)

  kWait _ k = k dynVal

  kEach _ _ k = Verify $ \ts ->
    let out = unVerify (k dynVal) (typestateForChild ts)
    in out { voSummary = (voSummary out) { vsUsesFork = True } }

  kEachLine _ k = Verify $ \ts ->
    let out = unVerify (k dynVal) (typestateForChild ts)
    in out { voSummary = (voSummary out) { vsUsesFork = True } }

  kDefer cleanup (Verify k) = Verify $ \ts ->
    let cOut = unVerify cleanup (typestateForChild ts)
        kOut = k (typestateForChild ts)
    in incorporateChild cOut kOut

  kTimeout _ _ sub (Verify k) = Verify $ \ts ->
    incorporateChild (unVerify sub (typestateForChild ts)) (k ts)

  kTryExec sub (Verify k) = Verify $ \ts ->
    let sOut = unVerify sub ts
        kOut = k ts
    in VerifyOut
         { voErrors  = voErrors sOut ++ voErrors kOut
         , voEndTs   = joinTypestate (voEndTs sOut) (voEndTs kOut)
         , voSummary = mergeBranchSummaries (voSummary sOut) (voSummary kOut)
         }

  kChain (VerifyVal prog) _ (Verify k) = Verify $ \ts ->
    prependSummary (\s -> s { vsExecProgs = Set.insert prog (vsExecProgs s) }) (k ts)

instance KlineTerm Verify where
  kExec (VerifyVal prog) _ = Verify $ \ts ->
    VerifyOut
      { voErrors  = []
      , voEndTs   = ts
      , voSummary = emptyVerifySummary
          { vsPeakSec   = tsSec ts
          , vsExecProgs = Set.singleton prog
          }
      }

  kExit _ = Verify $ \ts ->
    VerifyOut
      { voErrors  = []
      , voEndTs   = ts
      , voSummary = emptyVerifySummary { vsPeakSec = tsSec ts }
      }

  kOrElse a b = Verify $ \ts ->
    let aOut = unVerify a (typestateForChild ts)
        bOut = unVerify b ts
    in VerifyOut
         { voErrors  = voErrors aOut ++ voErrors bOut
         , voEndTs   = voEndTs bOut
         , voSummary = (mergeBranchSummaries (voSummary aOut) (voSummary bOut))
             { vsUsesFork = True }
         }

  kBranchTail cond thn els = Verify $ \ts ->
    let tOut  = unVerify thn ts
        eOut  = unVerify els ts
        base  = VerifyOut
          { voErrors  = voErrors tOut ++ voErrors eOut
          , voEndTs   = joinTypestate (voEndTs tOut) (voEndTs eOut)
          , voSummary = mergeBranchSummaries (voSummary tOut) (voSummary eOut)
          }
    in maybe base (`incorporateChild` base) (checkCondVerify cond ts)

  kMatchTail _ arms def = Verify $ \ts ->
    let dOut  = unVerify def ts
        aOuts = [unVerify b ts | (_, b) <- arms]
    in VerifyOut
         { voErrors  = concatMap voErrors aOuts ++ voErrors dOut
         , voEndTs   = foldl (\acc o -> joinTypestate acc (voEndTs o)) (voEndTs dOut) aOuts
         , voSummary = foldl (\acc o -> mergeBranchSummaries acc (voSummary o)) (voSummary dOut) aOuts
         }

  kRepeatWhile mMax _ sub = Verify $ \ts ->
    let out = unVerify sub (typestateForChild ts)
        unbounded = case mMax of
          Nothing -> True
          Just _  -> False
    in out
         { voSummary = (voSummary out)
             { vsHasUnboundedRepeat = vsHasUnboundedRepeat (voSummary out) || unbounded
             , vsUsesFork           = True
             }
         }

  kTimeoutTail _ _ sub = Verify $ \ts ->
    let out = unVerify sub (typestateForChild ts)
    in out { voSummary = (voSummary out) { vsUsesFork = True } }

-- ---------------------------------------------------------------------------
-- Semantic capability diffing

data CapDiffKind
  = CapWidened
  | CapNarrowed
  | CapChanged
  deriving (Eq, Ord, Show)

data CapDelta = CapDelta
  { cdKind :: !CapDiffKind
  , cdDesc :: !Text
  }
  deriving (Eq, Show)

-- | Semantically compare two 'VerifySummary' snapshots and classify every
-- security-relevant change as 'CapWidened', 'CapNarrowed', or 'CapChanged'.
diffVerifySummaries :: VerifySummary -> VerifySummary -> [CapDelta]
diffVerifySummaries old new =
  let oSec = vsPeakSec old
      nSec = vsPeakSec new
      boolTighten label o n
        | o && not n = [CapDelta CapWidened  ("- " <> label <> " (removed)")]
        | not o && n = [CapDelta CapNarrowed ("+ " <> label <> " (added)")]
        | otherwise  = []
      boolRelax label o n
        | not o && n = [CapDelta CapWidened  ("+ " <> label)]
        | o && not n = [CapDelta CapNarrowed ("- " <> label)]
        | otherwise  = []

      secDeltas =
        boolTighten "no_new_privs" (secNoNewPrivs oSec) (secNoNewPrivs nSec)
          ++ boolTighten "landlock" (secLandlocked oSec) (secLandlocked nSec)
          ++ boolTighten "net:none" (secNetDenied oSec) (secNetDenied nSec)
          ++ boolTighten "seccomp" (secSeccomped oSec) (secSeccomped nSec)
          ++ boolTighten "pivot_root" (vsPivotRoot old) (vsPivotRoot new)
          ++ boolRelax   "map_root=true" (vsMapRoot old) (vsMapRoot new)
          ++ boolRelax   "unbounded repeat" (vsHasUnboundedRepeat old) (vsHasUnboundedRepeat new)

      -- Namespaces removed (widening) vs added (narrowing)
      nsRemoved = Set.toAscList (Set.difference (vsNamespaces old) (vsNamespaces new))
      nsAdded   = Set.toAscList (Set.difference (vsNamespaces new) (vsNamespaces old))
      nsDeltas  =
        [ CapDelta CapWidened  ("- ns:" <> nsName ns <> " (isolation removed)") | ns <- nsRemoved ]
          ++ [ CapDelta CapNarrowed ("+ ns:" <> nsName ns) | ns <- nsAdded ]

      -- Bind mounts (host paths exposed into guest)
      oldBinds = Map.fromList [(src, isRo) | m <- vsMounts old, Just (src, isRo) <- [mountBindInfo m]]
      newBinds = Map.fromList [(src, isRo) | m <- vsMounts new, Just (src, isRo) <- [mountBindInfo m]]
      bindDeltas =
        [ CapDelta CapWidened ("+ bind_" <> (if isRo then "ro" else "rw") <> ":" <> src)
        | (src, isRo) <- Map.toAscList newBinds
        , not (Map.member src oldBinds)
        ]
        ++ [ CapDelta CapWidened ("~ bind:" <> src <> " (ro -> rw)")
           | (src, False) <- Map.toAscList newBinds
           , Map.lookup src oldBinds == Just True
           ]
        ++ [ CapDelta CapNarrowed ("~ bind:" <> src <> " (rw -> ro)")
           | (src, True) <- Map.toAscList newBinds
           , Map.lookup src oldBinds == Just False
           ]
        ++ [ CapDelta CapNarrowed ("- bind_" <> (if isRo then "ro" else "rw") <> ":" <> src)
           | (src, isRo) <- Map.toAscList oldBinds
           , not (Map.member src newBinds)
           ]

      -- Landlock path rules & net rules (only compare path/port allowlists when
      -- Landlock is active on both sides; turning Landlock on from unrestricted
      -- is strictly a narrowing, and removing Landlock is already flagged above)
      oldLlPaths = Map.fromListWith max [(p, llAccessRank acc) | LLPath acc p <- vsLandlockRules old]
      newLlPaths = Map.fromListWith max [(p, llAccessRank acc) | LLPath acc p <- vsLandlockRules new]
      llPathDeltas
        | secLandlocked oSec && secLandlocked nSec =
            [ CapDelta CapWidened ("+ landlock " <> llRankName r <> ":" <> p)
            | (p, r) <- Map.toAscList newLlPaths
            , not (Map.member p oldLlPaths)
            ]
            ++ [ CapDelta CapWidened ("~ landlock " <> p <> " (" <> llRankName oldR <> " -> " <> llRankName newR <> ")")
               | (p, newR) <- Map.toAscList newLlPaths
               , Just oldR <- [Map.lookup p oldLlPaths]
               , newR > oldR
               ]
            ++ [ CapDelta CapNarrowed ("~ landlock " <> p <> " (" <> llRankName oldR <> " -> " <> llRankName newR <> ")")
               | (p, newR) <- Map.toAscList newLlPaths
               , Just oldR <- [Map.lookup p oldLlPaths]
               , newR < oldR
               ]
            ++ [ CapDelta CapNarrowed ("- landlock " <> llRankName r <> ":" <> p)
               | (p, r) <- Map.toAscList oldLlPaths
               , not (Map.member p newLlPaths)
               ]
        | otherwise = []

      oldLlNet = Set.fromList [(nk, pt) | LLNet nk pt <- vsLandlockRules old]
      newLlNet = Set.fromList [(nk, pt) | LLNet nk pt <- vsLandlockRules new]
      oldNetRestr = secNetDenied oSec || not (Set.null oldLlNet)
      newNetRestr = secNetDenied nSec || not (Set.null newLlNet)
      llNetDeltas
        | oldNetRestr && newNetRestr =
            [ CapDelta CapWidened  ("+ landlock net " <> llNetLabel nk <> ":" <> T.pack (show pt))
            | (nk, pt) <- Set.toAscList (Set.difference newLlNet oldLlNet)
            ]
            ++ [ CapDelta CapNarrowed ("- landlock net " <> llNetLabel nk <> ":" <> T.pack (show pt))
               | (nk, pt) <- Set.toAscList (Set.difference oldLlNet newLlNet)
               ]
        | otherwise = []

      oldScopes = Set.fromList [sc | LLScope sc <- vsLandlockRules old]
      newScopes = Set.fromList [sc | LLScope sc <- vsLandlockRules new]
      scopeDeltas =
        [ CapDelta CapWidened  ("- landlock scope:" <> scopeLabel sc) | sc <- Set.toAscList (Set.difference oldScopes newScopes) ]
          ++ [ CapDelta CapNarrowed ("+ landlock scope:" <> scopeLabel sc) | sc <- Set.toAscList (Set.difference newScopes oldScopes) ]

      -- Kept capabilities (Nothing = cap_drop never applied = full caps)
      capDeltas = case (vsKeptCaps old, vsKeptCaps new) of
        (Nothing, Nothing) -> []
        (Nothing, Just []) -> [CapDelta CapNarrowed "+ cap_drop all"]
        (Nothing, Just cs) -> [CapDelta CapNarrowed ("+ cap_drop (keep: " <> T.intercalate "," (map capName cs) <> ")")]
        (Just _, Nothing)  -> [CapDelta CapWidened  "- cap_drop (removed)"]
        (Just ocs, Just ncs) ->
          let oldCaps = Set.fromList ocs
              newCaps = Set.fromList ncs
          in [ CapDelta CapWidened  ("+ cap:" <> capName c) | c <- Set.toAscList (Set.difference newCaps oldCaps) ]
               ++ [ CapDelta CapNarrowed ("- cap:" <> capName c) | c <- Set.toAscList (Set.difference oldCaps newCaps) ]

      -- Per-syscall seccomp policy diff when both sides use declarative seccomp
      resolveSeccompSet specs =
        case traverse seccompDeniedSyscalls specs of
          Just sets | not (null sets) -> Just (Set.unions sets)
          _                           -> Nothing
      scDeltas = case (resolveSeccompSet (vsSeccompSpecs old), resolveSeccompSet (vsSeccompSpecs new)) of
        (Just oSc, Just nSc) | secSeccomped oSec && secSeccomped nSec ->
          [ CapDelta CapWidened  ("- seccomp deny:" <> s) | s <- Set.toAscList (Set.difference oSc nSc) ]
            ++ [ CapDelta CapNarrowed ("+ seccomp deny:" <> s) | s <- Set.toAscList (Set.difference nSc oSc) ]
        _ -> []

      -- Static exec programs
      progAdded   = Set.toAscList (Set.difference (vsExecProgs new) (vsExecProgs old))
      progRemoved = Set.toAscList (Set.difference (vsExecProgs old) (vsExecProgs new))
      progDeltas  =
        [ CapDelta CapChanged ("+ exec:" <> p) | p <- progAdded ]
          ++ [ CapDelta CapChanged ("- exec:" <> p) | p <- progRemoved ]

  in secDeltas ++ nsDeltas ++ bindDeltas ++ llPathDeltas ++ llNetDeltas ++ scopeDeltas ++ capDeltas ++ scDeltas ++ progDeltas
  where
    mountBindInfo = \case
      CapBindRo s _ -> Just (s, True)
      CapBindRw s _ -> Just (s, False)
      _             -> Nothing

    llAccessRank :: LandlockAccess -> Int
    llAccessRank LLRead          = 1
    llAccessRank LLReadExec      = 2
    llAccessRank LLReadWrite     = 3
    llAccessRank LLReadWriteExec = 4

    llRankName :: Int -> Text
    llRankName 1 = "ro"
    llRankName 2 = "rx"
    llRankName 3 = "rw"
    llRankName _ = "rwx"

    llNetLabel = \case
      LLBindTcp    -> "tcp_bind"
      LLConnectTcp -> "tcp_connect"
      LLBindUdp    -> "udp_bind"
      LLConnectUdp -> "udp_connect"

    scopeLabel = \case
      LLScopeSignals      -> "signals"
      LLScopeAbstractUnix -> "abstract_unix"

-- | True if any semantic delta widens privileges, weakens isolation, or
-- introduces an unbounded loop.
hasCapWidening :: [CapDelta] -> Bool
hasCapWidening = any (\d -> cdKind d == CapWidened)

-- | Format a single semantic capability delta for CLI / REPL display.
renderCapDelta :: CapDelta -> Text
renderCapDelta (CapDelta kind desc) = case kind of
  CapWidened  -> "[WIDENED]  " <> desc
  CapNarrowed -> "[NARROWED] " <> desc
  CapChanged  -> "[CHANGED]  " <> desc

-- | Render a human-readable capability manifest from a 'VerifySummary'.
renderVerifySummary :: VerifySummary -> Text
renderVerifySummary s =
  let sec = vsPeakSec s
      boolT b = if b then "true" else "false"
      nss = map nsName (Set.toAscList (vsNamespaces s))
      nsLine =
        if null nss
          then "none"
          else T.intercalate ", " nss <> " (map_root=" <> boolT (vsMapRoot s) <> ")"
      mountsTxt =
        if null (vsMounts s)
          then "none"
          else T.intercalate ", " (map renderCapMount (reverse (vsMounts s)))
      llTxt =
        if null (vsLandlockRules s)
          then "none"
          else T.intercalate ", " (map renderLL (vsLandlockRules s))
      scTxt =
        if null (vsSeccompSpecs s)
          then "none"
          else T.intercalate ", " (map renderSc (vsSeccompSpecs s))
      capsTxt = case vsKeptCaps s of
        Nothing -> "unmodified"
        Just [] -> "none (all dropped)"
        Just cs -> T.intercalate ", " (map capName cs)
      fdListTxt fds = "[" <> T.intercalate ", " [T.pack (show n) | Fd n <- Set.toAscList fds] <> "]"
      rlimTxt =
        if Map.null (vsRlimits s)
          then "none"
          else T.intercalate ", "
            [ rlimitName k <> "=" <> if v == maxBound then "unlimited" else T.pack (show v)
            | (k, v) <- Map.toAscList (vsRlimits s)
            ]
      progsTxt =
        if Set.null (vsExecProgs s)
          then "none"
          else T.intercalate ", " (Set.toAscList (vsExecProgs s))
  in T.unlines
       [ "sec:        no_new_privs=" <> boolT (secNoNewPrivs sec)
           <> " landlock=" <> boolT (secLandlocked sec)
           <> " net_denied=" <> boolT (secNetDenied sec)
           <> " seccomp=" <> boolT (secSeccomped sec)
           <> " caps_dropped=" <> boolT (secCapsDropped sec)
       , "namespaces: " <> nsLine
       , "pivot_root: " <> boolT (vsPivotRoot s)
       , "mounts:     " <> mountsTxt
       , "landlock:   " <> llTxt
       , "seccomp:    " <> scTxt
       , "kept_caps:  " <> capsTxt
       , "fds:        locked=" <> fdListTxt (vsLockedFds s)
           <> " sealed=" <> fdListTxt (vsSealedFds s)
           <> " sockets=" <> fdListTxt (vsSocketFds s)
       , "rlimits:    " <> rlimTxt
       , "exec_progs: " <> progsTxt
       , "bounded:    " <> boolT (not (vsHasUnboundedRepeat s))
           <> " (uses_fork=" <> boolT (vsUsesFork s) <> ")"
       ]

-- | Render a deterministic zero-dependency JSON representation of a 'VerifySummary'.
renderVerifyJson :: VerifySummary -> Text
renderVerifyJson s =
  let sec = vsPeakSec s
      jBool b = if b then "true" else "false"
      jStr t = "\"" <> T.concatMap escJsonChar t <> "\""
      jArr xs = "[" <> T.intercalate ", " xs <> "]"
      jFds fds = jArr [T.pack (show n) | Fd n <- Set.toAscList fds]
      jCaps = case vsKeptCaps s of
        Nothing -> "null"
        Just cs -> jArr (map (jStr . capName) cs)
      jRlims =
        "{" <> T.intercalate ", "
          [ jStr (rlimitName k) <> ": " <> if v == maxBound then "\"unlimited\"" else T.pack (show v)
          | (k, v) <- Map.toAscList (vsRlimits s)
          ] <> "}"
      jSec =
        "{" <> T.intercalate ", "
          [ "\"no_new_privs\": "    <> jBool (secNoNewPrivs sec)
          , "\"landlock\": "        <> jBool (secLandlocked sec)
          , "\"net_denied\": "      <> jBool (secNetDenied sec)
          , "\"seccomp\": "         <> jBool (secSeccomped sec)
          , "\"caps_dropped\": "    <> jBool (secCapsDropped sec)
          , "\"mount_blocked\": "   <> jBool (secMountBlocked sec)
          , "\"unshare_blocked\": " <> jBool (secUnshareBlocked sec)
          , "\"has_mount_ns\": "    <> jBool (secHasMountNs sec)
          , "\"has_net_ns\": "      <> jBool (secHasNetNs sec)
          , "\"has_uts_ns\": "      <> jBool (secHasUtsNs sec)
          , "\"has_pid_ns\": "      <> jBool (secHasPidNs sec)
          ] <> "}"
  in T.unlines
       [ "{"
       , "  \"sec\": "        <> jSec <> ","
       , "  \"namespaces\": " <> jArr (map (jStr . nsName) (Set.toAscList (vsNamespaces s))) <> ","
       , "  \"map_root\": "   <> jBool (vsMapRoot s) <> ","
       , "  \"pivot_root\": " <> jBool (vsPivotRoot s) <> ","
       , "  \"mounts\": "     <> jArr (map (jStr . renderCapMount) (reverse (vsMounts s))) <> ","
       , "  \"landlock\": "   <> jArr (map (jStr . renderLL) (vsLandlockRules s)) <> ","
       , "  \"seccomp\": "    <> jArr (map (jStr . renderSc) (vsSeccompSpecs s)) <> ","
       , "  \"kept_caps\": "  <> jCaps <> ","
       , "  \"locked_fds\": " <> jFds (vsLockedFds s) <> ","
       , "  \"sealed_fds\": " <> jFds (vsSealedFds s) <> ","
       , "  \"socket_fds\": " <> jFds (vsSocketFds s) <> ","
       , "  \"rlimits\": "    <> jRlims <> ","
       , "  \"exec_progs\": " <> jArr (map jStr (Set.toAscList (vsExecProgs s))) <> ","
       , "  \"bounded\": "    <> jBool (not (vsHasUnboundedRepeat s)) <> ","
       , "  \"uses_fork\": "  <> jBool (vsUsesFork s)
       , "}"
       ]
  where
    escJsonChar = \case
      '\\' -> "\\\\"
      '"'  -> "\\\""
      '\n' -> "\\n"
      '\r' -> "\\r"
      '\t' -> "\\t"
      c | ord c < 0x20 ->
            let h = showHex (ord c) ""
            in "\\u" <> T.pack (replicate (4 - length h) '0' <> h)
        | otherwise -> T.singleton c

renderCapMount :: CapMount -> Text
renderCapMount = \case
  CapTmpfs tgt Nothing    -> "tmpfs:" <> tgt
  CapTmpfs tgt (Just sz)  -> "tmpfs:" <> tgt <> " (size=" <> T.pack (show sz) <> ")"
  CapBindRo src dst       -> "bind_ro:" <> src <> " -> " <> dst
  CapBindRw src dst       -> "bind_rw:" <> src <> " -> " <> dst
  CapPivotRoot nr         -> "pivot_root:" <> nr
  CapRemountRo tgt        -> "remount_ro:" <> tgt
  CapMountProc tgt        -> "proc:" <> tgt

renderLL :: LandlockRule Text -> Text
renderLL = \case
  LLPath LLRead p          -> "ro:" <> p
  LLPath LLReadExec p      -> "rx:" <> p
  LLPath LLReadWrite p     -> "rw:" <> p
  LLPath LLReadWriteExec p -> "rwx:" <> p
  LLNet LLBindTcp pt       -> "tcp_bind:" <> T.pack (show pt)
  LLNet LLConnectTcp pt    -> "tcp_connect:" <> T.pack (show pt)
  LLNet LLBindUdp pt       -> "udp_bind:" <> T.pack (show pt)
  LLNet LLConnectUdp pt    -> "udp_connect:" <> T.pack (show pt)
  LLNetNone                -> "net:none"
  LLScope LLScopeSignals      -> "scope:signals"
  LLScope LLScopeAbstractUnix -> "scope:abstract_unix"

renderSc :: SeccompSpec Text -> Text
renderSc = \case
  SeccompByProfile p         -> "profile=" <> seccompProfileName p
  SeccompByFile fp           -> "file=" <> fp
  SeccompComposed (Just p) [] -> "profile=" <> seccompProfileName p
  SeccompComposed (Just p) ds -> "profile=" <> seccompProfileName p <> " deny=[" <> T.intercalate ", " ds <> "]"
  SeccompComposed Nothing ds  -> "deny=[" <> T.intercalate ", " ds <> "]"
