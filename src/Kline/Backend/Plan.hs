-- | Static dry-run continuation visualizer backend for @kline@.
--
-- Symbolically evaluates every 'Cont' binder with fresh names (@$v0@, @$v1@,
-- ...) and renders the complete fused continuation structure without executing
-- any OS syscalls.
module Kline.Backend.Plan
  ( Plan (..)
  , renderPlan
  ) where

import Control.Monad.State.Strict (State, evalState, state)
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import Numeric (showOct)
import System.Posix.Types (Fd (..))

import Kline.Algebra
import Kline.Cont (Closed)
import Kline.Types

newtype Plan = Plan { unPlan :: State Int [Text] }

-- | Render a closed @kline@ program as a human-readable continuation plan.
renderPlan :: Closed Plan -> Text
renderPlan (Plan m) = T.unlines (evalState m 0)

freshSym :: Text -> State Int Text
freshSym pfx = state (\n -> ("$" <> pfx <> T.pack (show n), n + 1))

freshListSym :: Text -> State Int Text
freshListSym pfx = state (\n -> ("@" <> pfx <> T.pack (show n), n + 1))

indent :: [Text] -> [Text]
indent = map ("  " <>)

quote :: Text -> Text
quote t
  | T.null t || T.any (\c -> c == ' ' || c == '\t' || c == '\n' || c == '"') t =
      T.pack (show (T.unpack t))
  | otherwise = t

renderArgs :: [Arg (Val Plan) (ListVal Plan)] -> Text
renderArgs = T.unwords . map \case
  ArgVal (PlanVal v)     -> quote v
  ArgSplice (PlanList l) -> l

renderCond :: Cond Plan (Val Plan) -> State Int Text
renderCond (CondEq (PlanVal a) (PlanVal b))  = pure (quote a <> " == " <> quote b)
renderCond (CondNeq (PlanVal a) (PlanVal b)) = pure (quote a <> " != " <> quote b)
renderCond (CondNot c)   = ("! " <>) <$> renderCond c
renderCond (CondBlock (Plan b)) = do
  ls <- b
  case ls of
    [single] -> pure ("{ " <> single <> " }")
    _        -> pure ("{ " <> T.intercalate "; " ls <> " }")

renderMode :: OpenMode -> Text
renderMode OpenRead   = "read"
renderMode OpenWrite  = "write"
renderMode OpenAppend = "append"
renderMode OpenRW     = "rw"
renderMode OpenExcl   = "excl"

renderFd :: Fd -> Text
renderFd (Fd n) = T.pack (show n)

renderRule :: LandlockRule (Val Plan) -> Text
renderRule = \case
  LLPath LLRead (PlanVal p)          -> "ro " <> quote p
  LLPath LLReadExec (PlanVal p)      -> "rx " <> quote p
  LLPath LLReadWrite (PlanVal p)     -> "rw " <> quote p
  LLPath LLReadWriteExec (PlanVal p) -> "rwx " <> quote p
  LLNet LLBindTcp port               -> "tcp_bind " <> T.pack (show port)
  LLNet LLConnectTcp port            -> "tcp_connect " <> T.pack (show port)
  LLNet LLBindUdp port               -> "udp_bind " <> T.pack (show port)
  LLNet LLConnectUdp port            -> "udp_connect " <> T.pack (show port)
  LLNetNone                          -> "net none"
  LLScope LLScopeSignals             -> "scope signals"
  LLScope LLScopeAbstractUnix        -> "scope abstract_unix"

renderLim :: (RlimitKind, Word64) -> Text
renderLim (k, v) =
  rlimitName k <> "=" <> if v == maxBound then "unlimited" else T.pack (show v)

renderMatchArm :: [Val Plan] -> [Text] -> [Text]
renderMatchArm pats bodyLs =
  let patTxt = T.intercalate " | " (map (quote . unPlanVal) pats)
  in (patTxt <> " {") : indent bodyLs ++ ["}"]

renderWildcardArm :: [Text] -> [Text]
renderWildcardArm bodyLs = ("_ {") : indent bodyLs ++ ["}"]

instance KlineOpen Plan where
  newtype Val Plan     = PlanVal { unPlanVal :: Text }
  newtype ListVal Plan = PlanList { unPlanList :: Text }

  kLit           = PlanVal
  kConcat vs     = PlanVal (T.concat (map unPlanVal vs))
  kLitList xs    = PlanList ("[" <> T.intercalate ", " (map (quote . unPlanVal) xs) <> "]")
  kConcatList ls = PlanList (T.intercalate " ++ " (map unPlanList ls))

  kCd (PlanVal dir) (Plan k)       = Plan ((("fs.cd " <> quote dir) :) <$> k)
  kUmask mode (Plan k)             = Plan ((("fs.umask 0" <> T.pack (showOct mode "")) :) <$> k)
  kEnvSet n (PlanVal v) (Plan k)   = Plan ((("env.set " <> n <> " " <> quote v) :) <$> k)
  kEnvUnset n (Plan k)             = Plan ((("env.unset " <> n) :) <$> k)
  kEnvClear ks (Plan k)            = Plan ((("env.clear keep=[" <> T.intercalate ", " ks <> "]") :) <$> k)
  kEnvLoad (PlanVal p) opt (Plan k) =
    Plan ((("env.load " <> quote p <> if opt then " optional=true" else "") :) <$> k)

  kFdOpen fd m opts (PlanVal p) (Plan k) =
    let flags =
          (if openNonBlock opts then " nonblock=true" else "")
            <> (if openThenBlock opts then " then_block=true" else "")
    in Plan ((("fd.open " <> renderFd fd <> " " <> renderMode m <> " " <> quote p <> flags) :) <$> k)

  kFdCopy dst src (Plan k)            = Plan ((("fd.copy " <> renderFd dst <> " <- " <> renderFd src) :) <$> k)
  kFdMove dst src (Plan k)            = Plan ((("fd.move " <> renderFd dst <> " <- " <> renderFd src) :) <$> k)
  kFdSwap a b (Plan k)                = Plan ((("fd.swap " <> renderFd a <> " " <> renderFd b) :) <$> k)
  kFdClose fd (Plan k)                = Plan ((("fd.close " <> renderFd fd) :) <$> k)
  kFdCloseFrom fd (Plan k)            = Plan ((("fd.close " <> renderFd fd <> "..") :) <$> k)
  kFdHeredoc fd (PlanVal txt) (Plan k) = Plan ((("fd.heredoc " <> renderFd fd <> " " <> quote txt) :) <$> k)

  kFdLock fd mode nb (Plan k) =
    let mTxt = case mode of LockExclusive -> "exclusive"; LockShared -> "shared"
        nbTxt = if nb then " nonblock=true" else ""
    in Plan ((("fd.lock " <> renderFd fd <> " " <> mTxt <> nbTxt) :) <$> k)

  kFdListenTcp fd (PlanVal host) port backlog (Plan k) =
    Plan ((("fd.listen_tcp " <> renderFd fd <> " " <> quote (host <> ":" <> T.pack (show port)) <> " backlog=" <> T.pack (show backlog)) :) <$> k)

  kFdListenUnix fd (PlanVal path) backlog (Plan k) =
    Plan ((("fd.listen_unix " <> renderFd fd <> " " <> quote path <> " backlog=" <> T.pack (show backlog)) :) <$> k)

  kNoNewPrivs (Plan k) = Plan (("sec.no_new_privs" :) <$> k)

  kLandlock rules (Plan k) = Plan $ do
    rest <- k
    pure ("sec.landlock {" : indent (map renderRule rules) ++ ["}"] ++ rest)

  kRlimit lims (Plan k) =
    Plan ((("sec.rlimit " <> T.unwords (map renderLim lims)) :) <$> k)

  kUidGid (PlanVal u) (PlanVal g) (Plan k) =
    Plan ((("sec.uidgid user=" <> quote u <> " group=" <> quote g) :) <$> k)

  kCapDrop keep (Plan k) =
    let kTxt = if null keep then "" else " keep=[" <> T.intercalate ", " (map capName keep) <> "]"
    in Plan ((("sec.cap_drop all" <> kTxt) :) <$> k)

  kSeccomp spec (Plan k) =
    let sTxt = case spec of
          SeccompByProfile p          -> "profile=" <> seccompProfileName p
          SeccompByFile (PlanVal fp)  -> "file=" <> quote fp
    in Plan ((("sec.seccomp " <> sTxt) :) <$> k)

  kUnshare nss mapRoot (Plan k) =
    let mrTxt = if mapRoot then "" else " map_root=false"
    in Plan ((("ns.unshare " <> T.unwords (map nsName nss) <> mrTxt) :) <$> k)

  kHostname (PlanVal h) (Plan k) =
    Plan ((("ns.hostname " <> quote h) :) <$> k)

  kMountTmpfs (PlanVal target) msz (Plan k) =
    let szTxt = maybe "" (\n -> " size=" <> T.pack (show n)) msz
    in Plan ((("ns.tmpfs " <> quote target <> szTxt) :) <$> k)

  kMountBind (PlanVal src) (PlanVal dst) ro (Plan k) =
    let op = if ro then "ns.bind_ro " else "ns.bind_rw "
    in Plan (((op <> quote src <> " " <> quote dst) :) <$> k)

  kMountSymlink (PlanVal target) (PlanVal linkpath) (Plan k) =
    Plan ((("ns.symlink " <> quote target <> " " <> quote linkpath) :) <$> k)

  kPivotRoot (PlanVal newRoot) (Plan k) =
    Plan ((("ns.pivot_root " <> quote newRoot) :) <$> k)

  kMountRemountRo (PlanVal target) (Plan k) =
    Plan ((("ns.remount_ro " <> quote target) :) <$> k)

  kPdeathsig sig (Plan k) =
    Plan ((("proc.pdeathsig " <> sigName sig) :) <$> k)

  kSubreaper (Plan k) = Plan (("proc.subreaper" :) <$> k)

  kCgroupEnter (PlanVal dir) (Plan k) =
    Plan ((("proc.cgroup " <> quote dir) :) <$> k)

  kCgroupKill (PlanVal dir) (Plan k) =
    Plan ((("proc.cgroup_kill " <> quote dir) :) <$> k)

  kEnvGet name mdef doTake k = Plan $ do
    v <- freshSym "v"
    rest <- unPlan (k (PlanVal v))
    let op = if doTake then "env.take " else "env.get "
        defTxt = maybe "" (\(PlanVal d) -> " default=" <> quote d) mdef
    pure (("let " <> v <> " = " <> op <> name <> defTxt) : rest)

  kCapture (Plan sub) opts k = Plan $ do
    v <- freshSym "v"
    subLs <- sub
    rest <- unPlan (k (PlanVal v))
    let optTxt =
          (if not (capChomp opts) then " no_chomp=true" else "")
            <> (if capAllowFail opts then " allow_fail=true" else "")
    pure $
      ("let " <> v <> " = capture" <> optTxt <> " {")
        : indent subLs
        ++ ["}"]
        ++ rest

  kReadStdin chomp k = Plan $ do
    v <- freshSym "v"
    rest <- unPlan (k (PlanVal v))
    let optTxt = if chomp then "" else " no_chomp=true"
    pure (("let " <> v <> " = stdin.read" <> optTxt) : rest)

  kGlob (PlanVal pat) allowEmpty k = Plan $ do
    lv <- freshListSym "l"
    rest <- unPlan (k (PlanList lv))
    let optTxt = if allowEmpty then " allow_empty=true" else ""
    pure (("let " <> lv <> " = fs.glob " <> quote pat <> optTxt) : rest)

  kSplit (PlanVal delim) (PlanVal val) k = Plan $ do
    lv <- freshListSym "l"
    rest <- unPlan (k (PlanList lv))
    pure (("let " <> lv <> " = str.split " <> quote delim <> " " <> quote val) : rest)

  kCwd k = Plan $ do
    v <- freshSym "v"
    rest <- unPlan (k (PlanVal v))
    pure (("let " <> v <> " = fs.cwd") : rest)

  kPid k = Plan $ do
    v <- freshSym "v"
    rest <- unPlan (k (PlanVal v))
    pure (("let " <> v <> " = proc.pid") : rest)

  kArgs k = Plan (unPlan (k (PlanList "@args")))

  kGuard neg (Plan sub) (Plan k) = Plan $ do
    subLs <- sub
    rest <- k
    let hdr = if neg then "guard ! {" else "guard {"
    pure (hdr : indent subLs ++ ["}"] ++ rest)

  kTry (Plan sub) k = Plan $ do
    v <- freshSym "rc"
    subLs <- sub
    rest <- unPlan (k (PlanVal v))
    pure (("try " <> v <> " = {") : indent subLs ++ ["}"] ++ rest)

  kBranch cond (Plan thn) (Plan els) k = Plan $ do
    v <- freshSym "rc"
    cTxt <- renderCond cond
    thnLs <- thn
    elsLs <- els
    rest <- unPlan (k (PlanVal v))
    pure $
      ("if " <> cTxt <> " {")
        : indent thnLs
        ++ ["} else {"]
        ++ indent elsLs
        ++ ["}"]
        ++ rest

  kSplice cond thn els k = Plan $ do
    cTxt <- renderCond cond
    thnLs <- unPlan (thn (Plan (pure [])))
    elsLs <- unPlan (els (Plan (pure [])))
    rest <- unPlan k
    pure $
      ("splice " <> cTxt <> " {")
        : indent thnLs
        ++ ["} else {"]
        ++ indent elsLs
        ++ ["}"]
        ++ rest

  kMatch (PlanVal scrut) arms (Plan def) k = Plan $ do
    v <- freshSym "rc"
    armLs <- fmap concat $ mapM (\(ps, Plan b) -> renderMatchArm ps <$> b) arms
    defLs <- def
    rest <- unPlan (k (PlanVal v))
    pure $
      ("match " <> quote scrut <> " {")
        : indent (armLs ++ renderWildcardArm defLs)
        ++ ["}"]
        ++ rest

  kSpliceMatch (PlanVal scrut) arms def k = Plan $ do
    armLs <- fmap concat $ mapM (\(ps, f) -> renderMatchArm ps <$> unPlan (f (Plan (pure [])))) arms
    defLs <- unPlan (def (Plan (pure [])))
    rest <- unPlan k
    let tailArm = if null defLs then [] else renderWildcardArm defLs
    pure $
      ("splice match " <> quote scrut <> " {")
        : indent (armLs ++ tailArm)
        ++ ["}"]
        ++ rest

  kPipe (Plan prod) k = Plan $ do
    v <- freshSym "pid"
    prodLs <- prod
    rest <- unPlan (k (PlanVal v))
    pure (("pipe (" <> v <> ") {") : indent prodLs ++ ["}"] ++ rest)

  kSpawn (Plan sub) k = Plan $ do
    v <- freshSym "pid"
    subLs <- sub
    rest <- unPlan (k (PlanVal v))
    pure (("spawn " <> v <> " = {") : indent subLs ++ ["}"] ++ rest)

  kWait (PlanVal pidTxt) k = Plan $ do
    v <- freshSym "rc"
    rest <- unPlan (k (PlanVal v))
    pure (("wait " <> quote pidTxt <> " -> " <> v) : rest)

  kEach mJobs (PlanList xs) k = Plan $ do
    v <- freshSym "item"
    body <- unPlan (k (PlanVal v))
    let jTxt = maybe "" (\n -> " jobs=" <> T.pack (show n)) mJobs
    pure (("each " <> v <> " in " <> xs <> jTxt <> " ->") : indent body)

  kEachLine (PlanVal delim) k = Plan $ do
    v <- freshSym "line"
    body <- unPlan (k (PlanVal v))
    pure (("eachLine " <> v <> " delim=" <> quote delim <> " ->") : indent body)

  kDefer (Plan cleanup) (Plan k) = Plan $ do
    clLs <- cleanup
    rest <- k
    pure (("defer {") : indent clLs ++ ["}"] ++ rest)

  kTimeout ms sig (Plan sub) (Plan k) = Plan $ do
    subLs <- sub
    rest <- k
    pure (("timeout " <> T.pack (show ms) <> "ms sig=" <> sigName sig <> " {") : indent subLs ++ ["}"] ++ rest)

  kTryExec (Plan sub) (Plan k) = Plan $ do
    subLs <- sub
    rest <- k
    pure (("try_exec {") : indent subLs ++ ["}"] ++ rest)

  kChain (PlanVal prog) args (Plan k) = Plan $ do
    rest <- k
    let argTxt = renderArgs args
        line = "chain " <> quote prog <> if T.null argTxt then "" else " " <> argTxt
    pure (line : rest)

instance KlineTerm Plan where
  kExec (PlanVal prog) args = Plan $
    let argTxt = renderArgs args
    in pure ["exec " <> quote prog <> if T.null argTxt then "" else " " <> argTxt]

  kExit code = Plan (pure ["exit " <> T.pack (show code)])

  kOrElse (Plan a) (Plan b) = Plan $ do
    aLs <- a
    bLs <- b
    pure ("or {" : indent aLs ++ ["} {"] ++ indent bLs ++ ["}"])

  kBranchTail cond (Plan thn) (Plan els) = Plan $ do
    cTxt <- renderCond cond
    thnLs <- thn
    elsLs <- els
    pure $
      ("if " <> cTxt <> " {")
        : indent thnLs
        ++ ["} else {"]
        ++ indent elsLs
        ++ ["}"]

  kMatchTail (PlanVal scrut) arms (Plan def) = Plan $ do
    armLs <- fmap concat $ mapM (\(ps, Plan b) -> renderMatchArm ps <$> b) arms
    defLs <- def
    pure $
      ("match " <> quote scrut <> " {")
        : indent (armLs ++ renderWildcardArm defLs)
        ++ ["}"]

  kRepeatWhile okCodes (Plan sub) = Plan $ do
    subLs <- sub
    let okTxt = "[" <> T.intercalate ", " (map (T.pack . show) okCodes) <> "]"
    pure (("repeat ok=" <> okTxt <> " {") : indent subLs ++ ["}"])

  kTimeoutTail ms sig (Plan sub) = Plan $ do
    subLs <- sub
    pure (("timeout " <> T.pack (show ms) <> "ms sig=" <> sigName sig <> " {") : indent subLs ++ ["}"])
