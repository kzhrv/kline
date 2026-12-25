-- | Tagless-final backend algebra and user-facing monadic combinators.
--
-- Splitting the algebra into 'KlineOpen' (open @K -> K@ combinators) and
-- 'KlineTerm' (0-shot terminal handoffs) works together with 'Phase' to make
-- open prefix splicing ('splice') statically sound across every backend.
module Kline.Algebra
  ( KlineOpen (..)
  , KlineTerm (..)
    -- * Values
  , lit
  , concatVals
  , litList
  , concatLists
  , arg
  , spliceArg
    -- * Linear state combinators (1-shot K -> K)
  , cd
  , umask
  , fsMkdir
  , fsMkdirMode
  , fsWrite
  , fsWriteWith
  , envSet
  , envUnset
  , envClear
  , envLoad
  , fdOpen
  , fdRead
  , fdWrite
  , fdAppend
  , fdRW
  , fdCopy
  , fdMove
  , fdSwap
  , fdClose
  , fdCloseFrom
  , fdHeredoc
  , fdLock
  , fdListenTcp
  , fdListenUnix
    -- * Modern Linux sandboxing, namespaces & supervision (1-shot K -> K)
  , noNewPrivs
  , landlock
  , rlimit
  , uidgid
  , capDrop
  , seccomp
  , unshare
  , setHostname
  , mountTmpfs
  , mountBindRo
  , mountBindRw
  , mountSymlink
  , pivotRoot
  , mountRemountRo
  , mountProc
  , pdeathsig
  , subreaper
  , cgroupEnter
  , cgroupKill
    -- * Value binders (1-shot β-reduction)
  , envGet
  , envGetOr
  , envTake
  , capture
  , captureWith
  , readStdin
  , glob
  , split
  , cwd
  , pid
  , scriptArgs
    -- * Control & delimited continuation combinators
  , guard
  , guardNot
  , tryBlock
  , branch
  , splice
  , match
  , spliceMatch
  , pipe
  , spawn
  , waitPid
  , each
  , eachPar
  , eachLine
  , defer
  , timeout
  , timeoutTail
  , tryExec
  , chain
    -- * Terminal combinators (0-shot, Closed phase only)
  , exec
  , exit
  , orElse
  , branchTail
  , matchTail
  , repeatWhile
  , repeatWhileMax
  , pipeAll
  , runCmd
  ) where

import Data.Text (Text)
import Data.Void (Void)
import Data.Word (Word64)
import System.Posix.Types (Fd, FileMode)

import Kline.Cont
import Kline.Types

-- | Open @K -> K@ combinators valid in any 'Phase' (including inside 'splice').
class KlineOpen r where
  data Val r
  data ListVal r

  kLit         :: Text -> Val r
  kConcat      :: [Val r] -> Val r
  kLitList     :: [Val r] -> ListVal r
  kConcatList  :: [ListVal r] -> ListVal r

  -- Linear state transitions
  kCd          :: Val r -> r -> r
  kUmask       :: FileMode -> r -> r
  kFsMkdir     :: Val r -> FileMode -> r -> r
  kFsWrite     :: Val r -> Val r -> FileMode -> Bool -> r -> r
  kEnvSet      :: Text -> Val r -> r -> r
  kEnvUnset    :: Text -> r -> r
  kEnvClear    :: [Text] -> r -> r
  kEnvLoad     :: Val r -> Bool -> r -> r
  kFdOpen      :: Fd -> OpenMode -> OpenOpts -> Val r -> r -> r
  kFdCopy      :: Fd -> Fd -> r -> r
  kFdMove      :: Fd -> Fd -> r -> r
  kFdSwap      :: Fd -> Fd -> r -> r
  kFdClose     :: Fd -> r -> r
  kFdCloseFrom :: Fd -> r -> r
  kFdHeredoc   :: Fd -> Val r -> r -> r
  kFdLock      :: Fd -> LockMode -> Bool -> r -> r
  kFdListenTcp :: Fd -> Val r -> Int -> Int -> r -> r  -- ^ fd, host, port, backlog
  kFdListenUnix :: Fd -> Val r -> Int -> r -> r        -- ^ fd, path, backlog

  -- Modern Linux sandboxing, namespaces & supervision
  kNoNewPrivs  :: r -> r
  kLandlock    :: [LandlockRule (Val r)] -> r -> r
  kRlimit      :: [(RlimitKind, Word64)] -> r -> r
  kUidGid      :: Val r -> Val r -> r -> r             -- ^ user, group
  kCapDrop     :: [Cap] -> r -> r                      -- ^ keep caps
  kSeccomp     :: SeccompSpec (Val r) -> r -> r
  kUnshare     :: [NsKind] -> Bool -> r -> r           -- ^ namespaces, mapRoot?
  kHostname    :: Val r -> r -> r
  kMountTmpfs     :: Val r -> Maybe Word64 -> r -> r      -- ^ target, optional size bytes
  kMountBind      :: Val r -> Val r -> Bool -> r -> r     -- ^ src, dst, readonly?
  kMountSymlink   :: Val r -> Val r -> r -> r             -- ^ target, linkpath
  kPivotRoot      :: Val r -> r -> r                      -- ^ newRoot
  kMountRemountRo :: Val r -> r -> r                      -- ^ target
  kMountProc      :: Val r -> r -> r                      -- ^ target
  kPdeathsig      :: Sig -> r -> r
  kSubreaper   :: r -> r
  kCgroupEnter :: Val r -> r -> r
  kCgroupKill  :: Val r -> r -> r

  -- Value binders
  kEnvGet      :: Text -> Maybe (Val r) -> Bool -> (Val r -> r) -> r
  kCapture     :: Closed r -> CaptureOpts -> (Val r -> r) -> r
  kReadStdin   :: Bool -> (Val r -> r) -> r
  kGlob        :: Val r -> Bool -> (ListVal r -> r) -> r
  kSplit       :: Val r -> Val r -> (ListVal r -> r) -> r
  kCwd         :: (Val r -> r) -> r
  kPid         :: (Val r -> r) -> r
  kArgs        :: (ListVal r -> r) -> r

  -- Open control continuations
  kGuard       :: Bool -> Closed r -> r -> r
  kTry         :: Closed r -> (Val r -> r) -> r
  kBranch      :: Cond r (Val r) -> Closed r -> Closed r -> (Val r -> r) -> r
  kSplice      :: Cond r (Val r) -> (r -> r) -> (r -> r) -> r -> r
  kMatch       :: Val r -> [([Val r], Closed r)] -> Closed r -> (Val r -> r) -> r
  kSpliceMatch :: Val r -> [([Val r], r -> r)] -> (r -> r) -> r -> r
  kPipe        :: Closed r -> (Val r -> r) -> r
  kSpawn       :: Closed r -> (Val r -> r) -> r
  kWait        :: Val r -> (Val r -> r) -> r
  kEach        :: Maybe Int -> ListVal r -> (Val r -> r) -> r
  kEachLine    :: Val r -> (Val r -> r) -> r
  kDefer       :: Closed r -> r -> r
  kTimeout     :: Int -> Sig -> Closed r -> r -> r
  kTryExec     :: Closed r -> r -> r
  kChain       :: Val r -> [Arg (Val r) (ListVal r)] -> r -> r

-- | Terminal 0-shot combinators restricted to the ''Closed' phase.
class KlineOpen r => KlineTerm r where
  kExec        :: Val r -> [Arg (Val r) (ListVal r)] -> r
  kExit        :: Int -> r
  kOrElse      :: Closed r -> Closed r -> r
  kBranchTail  :: Cond r (Val r) -> Closed r -> Closed r -> r
  kMatchTail   :: Val r -> [([Val r], Closed r)] -> Closed r -> r
  kRepeatWhile :: Maybe Int -> [Int] -> Closed r -> r
  kTimeoutTail :: Int -> Sig -> Closed r -> r

-- ---------------------------------------------------------------------------
-- Value helpers

lit :: KlineOpen r => Text -> Val r
lit = kLit

concatVals :: KlineOpen r => [Val r] -> Val r
concatVals = kConcat

litList :: KlineOpen r => [Val r] -> ListVal r
litList = kLitList

concatLists :: KlineOpen r => [ListVal r] -> ListVal r
concatLists = kConcatList

arg :: Val r -> Arg (Val r) (ListVal r)
arg = ArgVal

spliceArg :: ListVal r -> Arg (Val r) (ListVal r)
spliceArg = ArgSplice

-- ---------------------------------------------------------------------------
-- Linear state combinators

cd :: KlineOpen r => Val r -> Kline p r ()
cd path = liftOpen (kCd path)

umask :: KlineOpen r => FileMode -> Kline p r ()
umask mode = liftOpen (kUmask mode)

fsMkdir :: KlineOpen r => Val r -> Kline p r ()
fsMkdir path = liftOpen (kFsMkdir path 0o755)

fsMkdirMode :: KlineOpen r => Val r -> FileMode -> Kline p r ()
fsMkdirMode path mode = liftOpen (kFsMkdir path mode)

fsWrite :: KlineOpen r => Val r -> Val r -> Kline p r ()
fsWrite path content = liftOpen (kFsWrite path content 0o644 False)

fsWriteWith :: KlineOpen r => Val r -> Val r -> FileMode -> Bool -> Kline p r ()
fsWriteWith path content mode atomic = liftOpen (kFsWrite path content mode atomic)

envSet :: KlineOpen r => Text -> Val r -> Kline p r ()
envSet k v = liftOpen (kEnvSet k v)

envUnset :: KlineOpen r => Text -> Kline p r ()
envUnset k = liftOpen (kEnvUnset k)

envClear :: KlineOpen r => [Text] -> Kline p r ()
envClear keep = liftOpen (kEnvClear keep)

envLoad :: KlineOpen r => Val r -> Bool -> Kline p r ()
envLoad path optional = liftOpen (kEnvLoad path optional)

fdOpen :: KlineOpen r => Fd -> OpenMode -> OpenOpts -> Val r -> Kline p r ()
fdOpen fd mode opts path = liftOpen (kFdOpen fd mode opts path)

fdRead :: KlineOpen r => Fd -> Val r -> Kline p r ()
fdRead fd = fdOpen fd OpenRead defaultOpenOpts

fdWrite :: KlineOpen r => Fd -> Val r -> Kline p r ()
fdWrite fd = fdOpen fd OpenWrite defaultOpenOpts

fdAppend :: KlineOpen r => Fd -> Val r -> Kline p r ()
fdAppend fd = fdOpen fd OpenAppend defaultOpenOpts

fdRW :: KlineOpen r => Fd -> Val r -> Kline p r ()
fdRW fd = fdOpen fd OpenRW defaultOpenOpts

fdCopy :: KlineOpen r => Fd -> Fd -> Kline p r ()
fdCopy dst src = liftOpen (kFdCopy dst src)

fdMove :: KlineOpen r => Fd -> Fd -> Kline p r ()
fdMove dst src = liftOpen (kFdMove dst src)

fdSwap :: KlineOpen r => Fd -> Fd -> Kline p r ()
fdSwap a b = liftOpen (kFdSwap a b)

fdClose :: KlineOpen r => Fd -> Kline p r ()
fdClose fd = liftOpen (kFdClose fd)

fdCloseFrom :: KlineOpen r => Fd -> Kline p r ()
fdCloseFrom fd = liftOpen (kFdCloseFrom fd)

fdHeredoc :: KlineOpen r => Fd -> Val r -> Kline p r ()
fdHeredoc fd txt = liftOpen (kFdHeredoc fd txt)

fdLock :: KlineOpen r => Fd -> LockMode -> Bool -> Kline p r ()
fdLock fd mode nb = liftOpen (kFdLock fd mode nb)

fdListenTcp :: KlineOpen r => Fd -> Val r -> Int -> Int -> Kline p r ()
fdListenTcp fd host port backlog = liftOpen (kFdListenTcp fd host port backlog)

fdListenUnix :: KlineOpen r => Fd -> Val r -> Int -> Kline p r ()
fdListenUnix fd path backlog = liftOpen (kFdListenUnix fd path backlog)

noNewPrivs :: KlineOpen r => Kline p r ()
noNewPrivs = liftOpen kNoNewPrivs

landlock :: KlineOpen r => [LandlockRule (Val r)] -> Kline p r ()
landlock rules = liftOpen (kLandlock rules)

rlimit :: KlineOpen r => [(RlimitKind, Word64)] -> Kline p r ()
rlimit lims = liftOpen (kRlimit lims)

uidgid :: KlineOpen r => Val r -> Val r -> Kline p r ()
uidgid u g = liftOpen (kUidGid u g)

capDrop :: KlineOpen r => [Cap] -> Kline p r ()
capDrop keep = liftOpen (kCapDrop keep)

seccomp :: KlineOpen r => SeccompSpec (Val r) -> Kline p r ()
seccomp spec = liftOpen (kSeccomp spec)

unshare :: KlineOpen r => [NsKind] -> Bool -> Kline p r ()
unshare nss mapRoot = liftOpen (kUnshare nss mapRoot)

setHostname :: KlineOpen r => Val r -> Kline p r ()
setHostname h = liftOpen (kHostname h)

mountTmpfs :: KlineOpen r => Val r -> Maybe Word64 -> Kline p r ()
mountTmpfs target msz = liftOpen (kMountTmpfs target msz)

mountBindRo :: KlineOpen r => Val r -> Val r -> Kline p r ()
mountBindRo src dst = liftOpen (kMountBind src dst True)

mountBindRw :: KlineOpen r => Val r -> Val r -> Kline p r ()
mountBindRw src dst = liftOpen (kMountBind src dst False)

mountSymlink :: KlineOpen r => Val r -> Val r -> Kline p r ()
mountSymlink target linkpath = liftOpen (kMountSymlink target linkpath)

pivotRoot :: KlineOpen r => Val r -> Kline p r ()
pivotRoot newRoot = liftOpen (kPivotRoot newRoot)

mountRemountRo :: KlineOpen r => Val r -> Kline p r ()
mountRemountRo target = liftOpen (kMountRemountRo target)

mountProc :: KlineOpen r => Val r -> Kline p r ()
mountProc target = liftOpen (kMountProc target)

pdeathsig :: KlineOpen r => Sig -> Kline p r ()
pdeathsig sig = liftOpen (kPdeathsig sig)

subreaper :: KlineOpen r => Kline p r ()
subreaper = liftOpen kSubreaper

cgroupEnter :: KlineOpen r => Val r -> Kline p r ()
cgroupEnter dir = liftOpen (kCgroupEnter dir)

cgroupKill :: KlineOpen r => Val r -> Kline p r ()
cgroupKill dir = liftOpen (kCgroupKill dir)

-- ---------------------------------------------------------------------------
-- Value binders

envGet :: KlineOpen r => Text -> Kline p r (Val r)
envGet name = liftBind (kEnvGet name Nothing False)

envGetOr :: KlineOpen r => Text -> Val r -> Kline p r (Val r)
envGetOr name def = liftBind (kEnvGet name (Just def) False)

envTake :: KlineOpen r => Text -> Maybe (Val r) -> Kline p r (Val r)
envTake name mdef = liftBind (kEnvGet name mdef True)

capture :: KlineOpen r => Closed r -> Kline p r (Val r)
capture sub = liftBind (kCapture sub defaultCaptureOpts)

captureWith :: KlineOpen r => CaptureOpts -> Closed r -> Kline p r (Val r)
captureWith opts sub = liftBind (kCapture sub opts)

readStdin :: KlineOpen r => Bool -> Kline p r (Val r)
readStdin chomp = liftBind (kReadStdin chomp)

glob :: KlineOpen r => Val r -> Bool -> Kline p r (ListVal r)
glob pat allowEmpty = liftBind (kGlob pat allowEmpty)

split :: KlineOpen r => Val r -> Val r -> Kline p r (ListVal r)
split delim val = liftBind (kSplit delim val)

cwd :: KlineOpen r => Kline p r (Val r)
cwd = liftBind kCwd

pid :: KlineOpen r => Kline p r (Val r)
pid = liftBind kPid

scriptArgs :: KlineOpen r => Kline p r (ListVal r)
scriptArgs = liftBind kArgs

-- ---------------------------------------------------------------------------
-- Control & delimited continuation combinators

guard :: KlineOpen r => Closed r -> Kline p r ()
guard sub = liftOpen (kGuard False sub)

guardNot :: KlineOpen r => Closed r -> Kline p r ()
guardNot sub = liftOpen (kGuard True sub)

tryBlock :: KlineOpen r => Closed r -> Kline p r (Val r)
tryBlock sub = liftBind (kTry sub)

branch :: KlineOpen r => Cond r (Val r) -> Closed r -> Closed r -> Kline p r (Val r)
branch cond thn els = liftBind (kBranch cond thn els)

-- | Safe, statically checked open prefix conditional (the typed successor
-- to @execline@'s undocumented @ifthenelse -s@).
splice :: KlineOpen r => Cond r (Val r) -> Prefix r -> Prefix r -> Kline p r ()
splice cond thn els = liftOpen (kSplice cond (prefix thn) (prefix els))

match :: KlineOpen r => Val r -> [([Val r], Closed r)] -> Closed r -> Kline p r (Val r)
match scrut arms def = liftBind (kMatch scrut arms def)

-- | Multi-way open @K -> K@ prefix dispatch (safe, typed multi-splice).
spliceMatch :: KlineOpen r => Val r -> [([Val r], Prefix r)] -> Prefix r -> Kline p r ()
spliceMatch scrut arms def =
  liftOpen (kSpliceMatch scrut [(ps, prefix pfx) | (ps, pfx) <- arms] (prefix def))

pipe :: KlineOpen r => Closed r -> Kline p r (Val r)
pipe producer = liftBind (kPipe producer)

spawn :: KlineOpen r => Closed r -> Kline p r (Val r)
spawn sub = liftBind (kSpawn sub)

waitPid :: KlineOpen r => Val r -> Kline p r (Val r)
waitPid p = liftBind (kWait p)

each :: KlineOpen r => ListVal r -> Kline p r (Val r)
each xs = liftBind (kEach Nothing xs)

eachPar :: KlineOpen r => Int -> ListVal r -> Kline p r (Val r)
eachPar jobs xs = liftBind (kEach (Just jobs) xs)

eachLine :: KlineOpen r => Val r -> Kline p r (Val r)
eachLine delim = liftBind (kEachLine delim)

defer :: KlineOpen r => Closed r -> Kline p r ()
defer cleanup = liftOpen (kDefer cleanup)

timeout :: KlineOpen r => Int -> Sig -> Closed r -> Kline p r ()
timeout ms sig sub = liftOpen (kTimeout ms sig sub)

tryExec :: KlineOpen r => Closed r -> Kline p r ()
tryExec sub = liftOpen (kTryExec sub)

chain :: KlineOpen r => Val r -> [Arg (Val r) (ListVal r)] -> Kline p r ()
chain prog args = liftOpen (kChain prog args)

-- ---------------------------------------------------------------------------
-- Terminal combinators (Closed phase only)

exec :: KlineTerm r => Val r -> [Arg (Val r) (ListVal r)] -> Kline 'Closed r Void
exec prog args = liftAbort (kExec prog args)

exit :: KlineTerm r => Int -> Kline 'Closed r Void
exit code = liftAbort (kExit code)

orElse :: KlineTerm r => Closed r -> Closed r -> Kline 'Closed r Void
orElse a b = liftAbort (kOrElse a b)

branchTail :: KlineTerm r => Cond r (Val r) -> Closed r -> Closed r -> Kline 'Closed r Void
branchTail cond thn els = liftAbort (kBranchTail cond thn els)

matchTail :: KlineTerm r => Val r -> [([Val r], Closed r)] -> Closed r -> Kline 'Closed r Void
matchTail scrut arms def = liftAbort (kMatchTail scrut arms def)

repeatWhile :: KlineTerm r => [Int] -> Closed r -> Kline 'Closed r Void
repeatWhile okCodes sub = liftAbort (kRepeatWhile Nothing okCodes sub)

-- | Bounded retry/supervision loop running @sub@ at most @maxIters@ times
-- while its exit code is in @okCodes@.
repeatWhileMax :: KlineTerm r => Int -> [Int] -> Closed r -> Kline 'Closed r Void
repeatWhileMax maxIters okCodes sub = liftAbort (kRepeatWhile (Just maxIters) okCodes sub)

timeoutTail :: KlineTerm r => Int -> Sig -> Closed r -> Kline 'Closed r Void
timeoutTail ms sig sub = liftAbort (kTimeoutTail ms sig sub)

-- | Variadic pipeline: wires each stage's stdout to the next stage's stdin,
-- running the final stage directly in the current process.
pipeAll :: KlineTerm r => [Closed r] -> Kline 'Closed r Void
pipeAll []       = exit 0
pipeAll [final]  = liftAbort final
pipeAll (p : ps) = pipe p >> pipeAll ps

-- | Spawn an external command in a child process and fail-fast on non-zero exit.
runCmd :: KlineTerm r => Val r -> [Arg (Val r) (ListVal r)] -> Kline p r ()
runCmd prog args = guard (closed (exec prog args))
