-- | Shared domain data types for @kline@ combinators and backends.
module Kline.Types
  ( OpenMode (..)
  , OpenOpts (..)
  , defaultOpenOpts
  , CaptureOpts (..)
  , defaultCaptureOpts
  , defaultCaptureMaxBytes
  , defaultStreamMaxBytes
  , LockMode (..)
  , RlimitKind (..)
  , rlimitToCInt
  , rlimitName
  , Sig (..)
  , sigToCInt
  , sigName
  , LandlockAccess (..)
  , landlockAccessToCInt
  , LandlockNetKind (..)
  , landlockNetToCInt
  , LandlockScope (..)
  , LandlockRule (..)
  , Cap (..)
  , capToCInt
  , capName
  , NsKind (..)
  , nsBit
  , nsName
  , SeccompProfile (..)
  , seccompProfileToCInt
  , seccompProfileName
  , seccompProfileSyscalls
  , knownSeccompSyscalls
  , seccompDeniedSyscalls
  , SeccompSpec (..)
  , Arg (..)
  , Cond (..)
  , exitCodeFromSignal
  , normalizeChildExit
  ) where

import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Word (Word32, Word64)
import Foreign.C.Types (CInt)

-- | File descriptor open modes (replacing @redirfd@ flag soup).
data OpenMode
  = OpenRead
  | OpenWrite   -- ^ O_WRONLY | O_CREAT | O_TRUNC
  | OpenAppend  -- ^ O_WRONLY | O_CREAT | O_APPEND
  | OpenRW      -- ^ O_RDWR
  | OpenExcl    -- ^ O_WRONLY | O_CREAT | O_EXCL
  deriving (Eq, Show)

-- | Optional non-blocking / FIFO open semantics.
data OpenOpts = OpenOpts
  { openNonBlock  :: !Bool -- ^ Open with O_NONBLOCK
  , openThenBlock :: !Bool -- ^ Flip back to blocking mode immediately after open
  }
  deriving (Eq, Show)

defaultOpenOpts :: OpenOpts
defaultOpenOpts = OpenOpts { openNonBlock = False, openThenBlock = False }

-- | Options controlling stdout capture ('capture').
data CaptureOpts = CaptureOpts
  { capChomp     :: !Bool          -- ^ Strip a single trailing newline (default True)
  , capAllowFail :: !Bool          -- ^ Proceed with captured output even if child exits non-zero
  , capMaxBytes  :: !(Maybe Word64) -- ^ Optional max bytes captured (@Nothing@ uses 'defaultCaptureMaxBytes'; @Just maxBound@ = unlimited)
  }
  deriving (Eq, Show)

-- | Default safety byte cap for @capture@ when @max_bytes@ is omitted (16 MiB).
defaultCaptureMaxBytes :: Word64
defaultCaptureMaxBytes = 16 * 1024 * 1024

-- | Default safety byte cap for @stdin.read@ and @each_line@ (64 MiB).
defaultStreamMaxBytes :: Word64
defaultStreamMaxBytes = 64 * 1024 * 1024

defaultCaptureOpts :: CaptureOpts
defaultCaptureOpts = CaptureOpts
  { capChomp     = True
  , capAllowFail = False
  , capMaxBytes  = Nothing
  }

-- | File descriptor advisory lock mode (@flock(2)@).
data LockMode
  = LockShared
  | LockExclusive
  deriving (Eq, Show)

-- | Process resource limit kinds (@setrlimit(2)@).
data RlimitKind
  = RlimNofile
  | RlimAs
  | RlimNproc
  | RlimCore
  | RlimCpu
  | RlimFsize
  | RlimMemlock
  | RlimStack
  deriving (Eq, Ord, Show)

rlimitToCInt :: RlimitKind -> CInt
rlimitToCInt = \case
  RlimNofile  -> 0
  RlimAs      -> 1
  RlimNproc   -> 2
  RlimCore    -> 3
  RlimCpu     -> 4
  RlimFsize   -> 5
  RlimMemlock -> 6
  RlimStack   -> 7

rlimitName :: RlimitKind -> Text
rlimitName = \case
  RlimNofile  -> "nofile"
  RlimAs      -> "as"
  RlimNproc   -> "nproc"
  RlimCore    -> "core"
  RlimCpu     -> "cpu"
  RlimFsize   -> "fsize"
  RlimMemlock -> "memlock"
  RlimStack   -> "stack"

-- | Common POSIX signals for @pdeathsig@ and @timeout@.
data Sig
  = SigHup
  | SigInt
  | SigKill
  | SigTerm
  | SigUsr1
  | SigUsr2
  deriving (Eq, Ord, Show)

sigToCInt :: Sig -> CInt
sigToCInt = \case
  SigHup  -> 1
  SigInt  -> 2
  SigKill -> 9
  SigTerm -> 15
  SigUsr1 -> 10
  SigUsr2 -> 12

sigName :: Sig -> Text
sigName = \case
  SigHup  -> "HUP"
  SigInt  -> "INT"
  SigKill -> "KILL"
  SigTerm -> "TERM"
  SigUsr1 -> "USR1"
  SigUsr2 -> "USR2"

-- | Landlock filesystem access tiers.
data LandlockAccess
  = LLRead
  | LLReadExec
  | LLReadWrite
  | LLReadWriteExec
  deriving (Eq, Ord, Show)

landlockAccessToCInt :: LandlockAccess -> CInt
landlockAccessToCInt = \case
  LLRead          -> 1
  LLReadExec      -> 2
  LLReadWrite     -> 3
  LLReadWriteExec -> 4

-- | Landlock network port rule kinds (ABI v4 TCP, ABI v10 UDP).
data LandlockNetKind
  = LLBindTcp
  | LLConnectTcp
  | LLBindUdp
  | LLConnectUdp
  deriving (Eq, Ord, Show)

landlockNetToCInt :: LandlockNetKind -> CInt
landlockNetToCInt = \case
  LLBindTcp    -> 1
  LLConnectTcp -> 2
  LLBindUdp    -> 3
  LLConnectUdp -> 4

-- | Landlock IPC isolation scopes (ABI v6+).
data LandlockScope
  = LLScopeSignals
  | LLScopeAbstractUnix
  deriving (Eq, Ord, Show)

-- | Individual Landlock rules composing a monotonic sandbox ruleset.
data LandlockRule val
  = LLPath !LandlockAccess !val
  | LLNet !LandlockNetKind !Int
  | LLNetNone
  | LLScope !LandlockScope
  deriving (Eq, Ord, Show, Functor)

-- | Common Linux capabilities for @sec.cap_drop@.
data Cap
  = CapChown
  | CapDacOverride
  | CapFowner
  | CapKill
  | CapSetgid
  | CapSetuid
  | CapNetBindService
  | CapNetAdmin
  | CapNetRaw
  | CapSysChroot
  | CapSysPtrace
  | CapSysAdmin
  | CapSysNice
  | CapSysResource
  deriving (Eq, Ord, Show)

capToCInt :: Cap -> CInt
capToCInt = \case
  CapChown          -> 0
  CapDacOverride    -> 1
  CapFowner         -> 3
  CapKill           -> 5
  CapSetgid         -> 6
  CapSetuid         -> 7
  CapNetBindService -> 10
  CapNetAdmin       -> 12
  CapNetRaw         -> 13
  CapSysChroot      -> 18
  CapSysPtrace      -> 19
  CapSysAdmin       -> 21
  CapSysNice        -> 23
  CapSysResource    -> 24

capName :: Cap -> Text
capName = \case
  CapChown          -> "CHOWN"
  CapDacOverride    -> "DAC_OVERRIDE"
  CapFowner         -> "FOWNER"
  CapKill           -> "KILL"
  CapSetgid         -> "SETGID"
  CapSetuid         -> "SETUID"
  CapNetBindService -> "NET_BIND_SERVICE"
  CapNetAdmin       -> "NET_ADMIN"
  CapNetRaw         -> "NET_RAW"
  CapSysChroot      -> "SYS_CHROOT"
  CapSysPtrace      -> "SYS_PTRACE"
  CapSysAdmin       -> "SYS_ADMIN"
  CapSysNice        -> "SYS_NICE"
  CapSysResource    -> "SYS_RESOURCE"

-- | Linux namespaces for @ns.unshare@.
data NsKind
  = NsUser
  | NsNet
  | NsMount
  | NsIpc
  | NsUts
  | NsPid
  | NsCgroup
  deriving (Eq, Ord, Show)

nsBit :: NsKind -> Word32
nsBit = \case
  NsUser   -> 1
  NsNet    -> 2
  NsMount  -> 4
  NsIpc    -> 8
  NsUts    -> 16
  NsPid    -> 32
  NsCgroup -> 64

nsName :: NsKind -> Text
nsName = \case
  NsUser   -> "user"
  NsNet    -> "net"
  NsMount  -> "mount"
  NsIpc    -> "ipc"
  NsUts    -> "uts"
  NsPid    -> "pid"
  NsCgroup -> "cgroup"

-- | Built-in curated seccomp cBPF denylist profiles.
data SeccompProfile
  = SeccompNoPtrace
  | SeccompNoIoUring
  | SeccompHardened
  deriving (Eq, Ord, Show)

seccompProfileToCInt :: SeccompProfile -> CInt
seccompProfileToCInt = \case
  SeccompNoPtrace  -> 1
  SeccompNoIoUring -> 2
  SeccompHardened  -> 3

seccompProfileName :: SeccompProfile -> Text
seccompProfileName = \case
  SeccompNoPtrace  -> "no-ptrace"
  SeccompNoIoUring -> "no-io-uring"
  SeccompHardened  -> "hardened"

-- | Syscalls blocked by each built-in curated seccomp profile (mirrors
-- @kline_seccomp_rules[]@ in @cbits/kline_linux.c@).
seccompProfileSyscalls :: SeccompProfile -> [Text]
seccompProfileSyscalls = \case
  SeccompNoPtrace ->
    [ "ptrace", "process_vm_readv", "process_vm_writev" ]
  SeccompNoIoUring ->
    [ "io_uring_setup", "io_uring_enter", "io_uring_register" ]
  SeccompHardened ->
    seccompProfileSyscalls SeccompNoPtrace
      ++ seccompProfileSyscalls SeccompNoIoUring
      ++ [ "bpf", "userfaultfd", "kexec_load", "kexec_file_load"
         , "perf_event_open", "init_module", "finit_module", "delete_module"
         , "reboot", "swapon", "swapoff"
         , "mount", "umount2", "pivot_root"
         , "open_tree", "move_mount", "fsopen", "fsconfig", "fsmount", "fspick", "mount_setattr"
         , "unshare", "setns", "pidfd_getfd", "open_by_handle_at"
         , "keyctl", "add_key", "request_key"
         , "kcmp", "syslog", "acct", "quotactl"
         ]

-- | All Linux syscall names accepted in declarative @sec.seccomp deny=[...]@.
knownSeccompSyscalls :: Set Text
knownSeccompSyscalls = Set.fromList $
  seccompProfileSyscalls SeccompHardened
    ++ [ "clone3", "chroot", "name_to_handle_at"
       , "pkey_alloc", "pkey_free", "pkey_mprotect"
       , "settimeofday", "clock_settime", "adjtimex", "clock_adjtime"
       , "sethostname", "setdomainname", "ioperm", "iopl"
       , "mbind", "set_mempolicy", "move_pages", "migrate_pages"
       , "vhangup", "socket", "execveat", "memfd_create", "fork", "vfork"
       ]

-- | Seccomp filter specification: curated profile, raw cBPF bytecode file, or
-- declarative composition of an optional base profile plus extra denied syscalls.
data SeccompSpec val
  = SeccompByProfile !SeccompProfile
  | SeccompByFile !val
  | SeccompComposed !(Maybe SeccompProfile) ![Text]
  deriving (Eq, Ord, Show, Functor)

-- | Effective set of denied syscall names for declarative seccomp specs
-- ('Nothing' for opaque external cBPF files).
seccompDeniedSyscalls :: SeccompSpec a -> Maybe (Set Text)
seccompDeniedSyscalls = \case
  SeccompByProfile p      -> Just (Set.fromList (seccompProfileSyscalls p))
  SeccompByFile _         -> Nothing
  SeccompComposed mP extra ->
    let base = maybe Set.empty (Set.fromList . seccompProfileSyscalls) mP
    in Just (Set.union base (Set.fromList extra))

-- | Command argument: either a single scalar word or a spliced 0..N list.
data Arg val listVal
  = ArgVal val
  | ArgSplice listVal
  deriving (Eq, Show)

-- | Boolean condition usable in @if@ and @splice@.
data Cond r val
  = CondBlock r
  | CondEq val val
  | CondNeq val val
  | CondExists val
  | CondIsFile val
  | CondIsDir val
  | CondNot (Cond r val)
  deriving (Eq, Show)

-- | Signal termination convention inherited from execline:
-- child killed by signal @s@ is reported as @128 + s@.
exitCodeFromSignal :: Int -> Int
exitCodeFromSignal sig = 128 + sig

-- | Normal exit code clamping inherited from execline:
-- normal child exits @>= 128@ clamp to @128@ so @129+@ unambiguously means
-- killed by a signal.
normalizeChildExit :: Int -> Int
normalizeChildExit code
  | code < 0    = 128
  | code >= 128 = 128
  | otherwise   = code
