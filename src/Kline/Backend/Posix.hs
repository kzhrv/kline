{-# LANGUAGE ForeignFunctionInterface #-}

-- | Real POSIX execution backend for @kline@.
--
-- All open @K -> K@ state combinators ('cd', 'envSet', 'fdOpen', 'splice',
-- etc.) fuse in-process via @unix@ syscalls. On terminal 'exec', @executeFile@
-- (@execve(2)@) replaces the process image so the Haskell runtime vanishes
-- completely with zero resident overhead.
module Kline.Backend.Posix
  ( Posix (..)
  , PosixCtx (..)
  , AuditEvent (..)
  , AuditSession (..)
  , SavedTermios (..)
  , JobWaitStatus (..)
  , TermPollEvent (..)
  , runPosix
  , runPosixForeground
  , runPosixAudited
  , runPosixAuditedForeground
  , spawnPosixJob
  , waitPosixJob
  , resumePosixJobFg
  , resumePosixJobBg
  , pollJobPid
  , auditSessionReadEvents
  , auditSessionClose
  , termPollRead
  , evalPosixVal
  , evalPosixList
  , ttyInitShell
  , ttyRestoreShell
  , ttySetRaw
  , ttySetCooked
  , ttyGetCols
  , termiosCapture
  , termiosRestore
  , termiosFree
  , matchGlob
  ) where

import Control.Exception (Exception, IOException, SomeException, catch, finally, onException, throwIO, try)
import Control.Monad (forM_, void, when)
import Data.Bits ((.|.))
import Data.ByteString qualified as BS
import Data.ByteString.Unsafe (unsafeUseAsCStringLen)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.List (nub, sort)
import Data.Maybe (catMaybes, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word16, Word32, Word64, Word8)
import Foreign.C.Error (eINVAL, eNOSYS, errnoToIOError, getErrno)
import Foreign.C.String (CString, withCString)
import Foreign.C.Types (CInt (..), CSize (..), CUInt (..))
import Foreign.Marshal.Alloc (alloca, allocaBytes)
import Foreign.Marshal.Array (withArray)
import Foreign.Marshal.Utils (withMany)
import Foreign.Ptr (Ptr, castPtr, nullPtr)
import Foreign.Storable (peek)
import System.Directory (doesDirectoryExist, doesFileExist, doesPathExist, listDirectory)
import System.Exit (ExitCode (..))
import System.FilePath (splitDirectories, takeDirectory, (</>))
import System.IO (SeekMode (AbsoluteSeek), hClose, hFlush, hPutStrLn, stderr, stdout)
import System.IO.Error (isAlreadyExistsError, isDoesNotExistError)
import System.Posix.Directory (changeWorkingDirectory, createDirectory, getWorkingDirectory)
import System.Posix.Env (clearEnv, getEnv, setEnv, unsetEnv)
import System.Posix.Files (removeLink, rename, setFileCreationMask)
import System.Posix.IO
  ( OpenFileFlags (..)
  , OpenMode (..)
  , closeFd
  , createPipe
  , defaultFileFlags
  , dup
  , dupTo
  , fdSeek
  , fdToHandle
  , openFd
  , setFdOption
  , stdInput
  , stdOutput
  , FdOption (NonBlockingRead)
  )
import System.Posix.Process
  ( ProcessStatus (..)
  , executeFile
  , exitImmediately
  , forkProcess
  , getAnyProcessStatus
  , getProcessID
  , getProcessStatus
  )
import System.Posix.Signals (sigTERM, signalProcess)
import System.Posix.Types (CPid (..), Fd (..), FileMode, ProcessID)
import System.Posix.User (getGroupEntryForName, getUserEntryForName, groupID, userID)

import Kline.Algebra
import Kline.Cont (Closed, Kline (..), Phase (..))
import Kline.Types qualified as KT

-- ---------------------------------------------------------------------------
-- Linux FFI helpers with portable fallbacks

foreign import ccall unsafe "close_range"
  c_close_range :: CUInt -> CUInt -> CUInt -> IO CInt

foreign import ccall unsafe "kline_no_new_privs"
  c_no_new_privs :: IO CInt

foreign import ccall unsafe "kline_set_subreaper"
  c_set_subreaper :: IO CInt

foreign import ccall unsafe "kline_set_pdeathsig"
  c_set_pdeathsig :: CInt -> CPid -> IO CInt

foreign import ccall unsafe "kline_sealed_memfd"
  c_sealed_memfd :: CString -> CSize -> IO CInt

foreign import ccall unsafe "kline_flock"
  c_flock :: CInt -> CInt -> CInt -> IO CInt

foreign import ccall unsafe "kline_setrlimit"
  c_setrlimit :: CInt -> Word64 -> IO CInt

foreign import ccall unsafe "kline_landlock_apply"
  c_landlock_apply
    :: CInt
    -> Ptr CString -> Ptr CInt -> CInt
    -> CInt
    -> Ptr Word16 -> Ptr CInt -> CInt
    -> Word32
    -> IO CInt

foreign import ccall safe "kline_wait_pid_timeout"
  c_wait_pid_timeout :: CPid -> CInt -> CInt -> Ptr CInt -> IO CInt

foreign import ccall safe "kline_wait_pid_defer"
  c_wait_pid_defer :: CPid -> Ptr CInt -> Ptr CInt -> IO CInt

foreign import ccall safe "kline_wait_any_of"
  c_wait_any_of :: Ptr CPid -> CInt -> Ptr CPid -> Ptr CInt -> IO CInt

foreign import ccall unsafe "kline_uidgid"
  c_uidgid :: Word32 -> Word32 -> Ptr CInt -> CInt -> IO CInt

foreign import ccall unsafe "kline_cap_drop"
  c_cap_drop :: Ptr CInt -> CInt -> IO CInt

foreign import ccall unsafe "kline_listen_tcp"
  c_listen_tcp :: CString -> Word16 -> CInt -> IO CInt

foreign import ccall unsafe "kline_listen_unix"
  c_listen_unix :: CString -> CInt -> IO CInt

foreign import ccall unsafe "kline_unshare"
  c_unshare :: Word32 -> CInt -> IO CInt

foreign import ccall unsafe "kline_sethostname"
  c_sethostname :: CString -> IO CInt

foreign import ccall unsafe "kline_mount_tmpfs"
  c_mount_tmpfs :: CString -> Word64 -> IO CInt

foreign import ccall unsafe "kline_mount_bind"
  c_mount_bind :: CString -> CString -> CInt -> IO CInt

foreign import ccall unsafe "kline_mount_symlink"
  c_mount_symlink :: CString -> CString -> IO CInt

foreign import ccall unsafe "kline_pivot_root"
  c_pivot_root :: CString -> IO CInt

foreign import ccall unsafe "kline_mount_remount_ro"
  c_mount_remount_ro :: CString -> IO CInt

foreign import ccall unsafe "kline_mount_proc"
  c_mount_proc :: CString -> IO CInt

foreign import ccall unsafe "kline_seccomp_apply"
  c_seccomp_apply :: CInt -> Ptr CString -> CInt -> IO CInt

foreign import ccall unsafe "kline_seccomp_apply_unotify"
  c_seccomp_apply_unotify :: CInt -> Ptr CString -> CInt -> CInt -> IO CInt

foreign import ccall unsafe "kline_relocate_high_cloexec"
  c_relocate_high_cloexec :: CInt -> IO CInt

foreign import ccall unsafe "kline_dup_cloexec_preserve"
  c_dup_cloexec_preserve :: CInt -> IO CInt

foreign import ccall unsafe "kline_socketpair_cloexec"
  c_socketpair_cloexec :: Ptr CInt -> Ptr CInt -> IO CInt

foreign import ccall unsafe "kline_audit_memfd"
  c_audit_memfd :: IO CInt

foreign import ccall unsafe "kline_send_fd"
  c_send_fd :: CInt -> CInt -> IO CInt

foreign import ccall safe "kline_wait_pid_audited"
  c_wait_pid_audited :: CPid -> CInt -> CInt -> Ptr CInt -> IO CInt

foreign import ccall unsafe "kline_seccomp_file"
  c_seccomp_file :: CString -> IO CInt

foreign import ccall unsafe "kline_cgroup_enter"
  c_cgroup_enter :: CString -> IO CInt

foreign import ccall unsafe "kline_cgroup_kill"
  c_cgroup_kill :: CString -> IO CInt

foreign import ccall unsafe "kline_child_reset_sigmask"
  c_child_reset_sigmask :: IO ()

foreign import ccall unsafe "kline_tty_init_shell"
  c_tty_init_shell :: IO CInt

foreign import ccall unsafe "kline_tty_restore_shell"
  c_tty_restore_shell :: IO CInt

foreign import ccall unsafe "kline_tty_set_raw"
  c_tty_set_raw :: IO CInt

foreign import ccall unsafe "kline_tty_set_cooked"
  c_tty_set_cooked :: IO CInt

foreign import ccall unsafe "kline_tty_get_cols"
  c_tty_get_cols :: IO CInt

foreign import ccall unsafe "kline_termios_alloc_capture"
  c_termios_alloc_capture :: IO (Ptr ())

foreign import ccall unsafe "kline_termios_restore"
  c_termios_restore :: Ptr () -> IO ()

foreign import ccall unsafe "kline_termios_free"
  c_termios_free :: Ptr () -> IO ()

foreign import ccall unsafe "kline_tty_setup_child"
  c_tty_setup_child :: CInt -> CInt -> IO CInt

foreign import ccall unsafe "kline_tty_give_fg"
  c_tty_give_fg :: CPid -> IO CInt

foreign import ccall unsafe "kline_tty_set_bg_pgid"
  c_tty_set_bg_pgid :: CPid -> IO CInt

foreign import ccall unsafe "kline_tty_reclaim_fg"
  c_tty_reclaim_fg :: IO CInt

foreign import ccall unsafe "kline_cont_pgrp"
  c_cont_pgrp :: CPid -> IO CInt

foreign import ccall unsafe "kline_poll_job_pid"
  c_poll_job_pid :: CPid -> Ptr CInt -> IO CInt

foreign import ccall unsafe "kline_audit_session_create"
  c_audit_session_create :: Ptr CInt -> IO (Ptr ())

foreign import ccall unsafe "kline_audit_session_fd"
  c_audit_session_fd :: Ptr () -> IO CInt

foreign import ccall unsafe "kline_audit_session_drain"
  c_audit_session_drain :: Ptr () -> IO ()

foreign import ccall unsafe "kline_audit_session_close"
  c_audit_session_close :: Ptr () -> IO ()

foreign import ccall safe "kline_wait_job"
  c_wait_job :: CPid -> Ptr () -> Ptr (Ptr ()) -> CInt -> Ptr CInt -> IO CInt

foreign import ccall safe "kline_term_poll_read"
  c_term_poll_read :: CInt -> Ptr (Ptr ()) -> CInt -> Ptr Word8 -> CInt -> Ptr CInt -> IO CInt

-- | Opaque handle to a resumable @seccomp_unotify@ audit session (survives
-- @Ctrl-Z@ / @fg@ / @bg@ in interactive job control).
newtype AuditSession = AuditSession { unAuditSession :: Ptr () }
  deriving (Eq, Show)

-- | Opaque snapshot of a stopped foreground job's terminal attributes.
newtype SavedTermios = SavedTermios { unSavedTermios :: Ptr () }
  deriving (Eq, Show)

-- | Outcome of waiting on or polling a POSIX job.
data JobWaitStatus
  = JobExited !Int  -- ^ Normalized exit code (or @128 + sig@)
  | JobStopped !Int -- ^ Stopped by signal (e.g. @SIGTSTP@ = 20)
  deriving (Eq, Show)

-- | Single-threaded poll event returned by 'termPollRead'.
data TermPollEvent
  = PollBytes !BS.ByteString
  | PollEOF
  | PollSigChld
  | PollTimeout
  deriving (Eq, Show)

-- | Initialize interactive shell TTY ownership, cooked termios snapshot, and
-- @signalfd(SIGCHLD)@. Returns 'True' when stdin is an interactive terminal.
ttyInitShell :: IO Bool
ttyInitShell = (/= 0) <$> c_tty_init_shell

-- | Restore original termios, TTY foreground pgrp, signal dispositions, and
-- @SIGCHLD@ mask.
ttyRestoreShell :: IO ()
ttyRestoreShell = void c_tty_restore_shell

-- | Switch TTY stdin to raw mode for interactive line editing.
ttySetRaw :: IO ()
ttySetRaw = void c_tty_set_raw

-- | Restore TTY stdin to cooked mode before handing off to a child process.
ttySetCooked :: IO ()
ttySetCooked = void c_tty_set_cooked

-- | Query terminal column width (defaults to 80 when unavailable).
ttyGetCols :: IO Int
ttyGetCols = fromIntegral <$> c_tty_get_cols

-- | Capture the current terminal attributes (for a stopped interactive job).
termiosCapture :: IO (Maybe SavedTermios)
termiosCapture = do
  p <- c_termios_alloc_capture
  pure (if p == nullPtr then Nothing else Just (SavedTermios p))

-- | Restore a previously captured job's terminal attributes.
termiosRestore :: SavedTermios -> IO ()
termiosRestore (SavedTermios p) = c_termios_restore p

-- | Free a captured 'SavedTermios' snapshot.
termiosFree :: SavedTermios -> IO ()
termiosFree (SavedTermios p) = c_termios_free p

-- | Drain and read all deduplicated 'AuditEvent's recorded by an 'AuditSession'.
auditSessionReadEvents :: AuditSession -> IO [AuditEvent]
auditSessionReadEvents (AuditSession ptr) = do
  c_audit_session_drain ptr
  afd <- c_audit_session_fd ptr
  if afd < 0
    then pure []
    else do
      dupFd <- dup (Fd afd)
      ignoreIO (void (fdSeek dupFd AbsoluteSeek 0))
      bs <- readAllFd dupFd
      pure (nub (parseAuditEvents bs))

-- | Close all parent-side FDs owned by an 'AuditSession' and free it.
auditSessionClose :: AuditSession -> IO ()
auditSessionClose (AuditSession ptr) = c_audit_session_close ptr

-- | Single-threaded poll over @STDIN_FILENO@, @signalfd(SIGCHLD)@, and all
-- active background 'AuditSession's (servicing @seccomp_unotify@ transparently).
termPollRead :: Int -> [AuditSession] -> IO TermPollEvent
termPollRead timeoutMs audits =
  withArray (map unAuditSession audits) $ \audPtr ->
    allocaBytes 64 $ \bufPtr ->
      alloca $ \nPtr -> do
        rc <- c_term_poll_read (fromIntegral timeoutMs) audPtr (fromIntegral (length audits)) bufPtr 64 nPtr
        case rc of
          1 -> do
            n <- fromIntegral <$> peek nPtr
            bs <- BS.packCStringLen (castPtr bufPtr, n)
            pure (PollBytes bs)
          0 -> pure PollEOF
          2 -> pure PollSigChld
          3 -> pure PollTimeout
          _ -> pure PollEOF

-- ---------------------------------------------------------------------------
-- Context & Error handling

-- | Structured runtime kernel capability denial event captured via
-- @SECCOMP_FILTER_FLAG_NEW_LISTENER@ during 'runPosixAudited'.
data AuditEvent
  = AuditSeccomp !Text !Int !Text       -- ^ Syscall name, raw nr, process @comm@
  | AuditNetConnect !Text !(Maybe Text) -- ^ Process @comm@, target @ip:port@ (or @"ipv4"@/@"ipv6"@)
  deriving (Eq, Show)

data PosixCtx = PosixCtx
  { posixArgs         :: ![Text]
  , posixChainPrefix  :: ![String]
  , posixExpectedPpid :: !(Maybe ProcessID)
  , posixAuditSockFd  :: !(Maybe Fd)
  , posixOfflineNet   :: !Bool
  , posixKeptCaps     :: ![KT.Cap]
  }
  deriving (Eq, Show)

data ExecFailure = ExecFailure !FilePath !IOException
  deriving (Show)

instance Exception ExecFailure

-- | Answer type for live POSIX execution.
newtype Posix = Posix { unPosix :: PosixCtx -> IO Int }

-- | Execute a closed @kline@ program with the given script positional args.
runPosix :: [Text] -> Closed Posix -> IO Int
runPosix args (Posix action) =
  (action (PosixCtx { posixArgs = args, posixChainPrefix = [], posixExpectedPpid = Nothing, posixAuditSockFd = Nothing, posixOfflineNet = False, posixKeptCaps = [] })
    `catch` \(ExecFailure prog err) -> do
      hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
      pure (if isDoesNotExistError err then 127 else 126))
    `catch` \(ioErr :: IOException) -> do
      hPutStrLn stderr ("kline: " <> show ioErr)
      pure 111

-- | Evaluate a single open scalar value computation (e.g., host REPL @let@ RHS)
-- using the exact @Posix@ backend semantics.
evalPosixVal :: Kline 'Open Posix (Val Posix) -> IO (Either Int Text)
evalPosixVal m = do
  ref <- newIORef Nothing
  rc <- runPosix [] (runKline m (\(PosixVal t) -> Posix (\_ -> writeIORef ref (Just t) >> pure 0)))
  if rc /= 0
    then pure (Left rc)
    else maybe (Left 111) Right <$> readIORef ref

-- | Evaluate a single open list value computation (e.g., host REPL @fs.glob@ /
-- @split@) using the exact @Posix@ backend semantics.
evalPosixList :: Kline 'Open Posix (ListVal Posix) -> IO (Either Int [Text])
evalPosixList m = do
  ref <- newIORef Nothing
  rc <- runPosix [] (runKline m (\(PosixList xs) -> Posix (\_ -> writeIORef ref (Just xs) >> pure 0)))
  if rc /= 0
    then pure (Left rc)
    else maybe (Left 111) Right <$> readIORef ref

-- | Execute a closed @kline@ program in an isolated foreground child with
-- proper process-group & controlling-TTY handoff (@setpgid@ + @tcsetpgrp@
-- before any @ns.unshare@ / @execve@), reclaiming TTY ownership on exit.
runPosixForeground :: Bool -> [Text] -> Closed Posix -> IO Int
runPosixForeground isTty args prog = do
  (jobPid, _) <- spawnPosixJob isTty True False [] args prog
  (st, mTerm) <- waitPosixJob isTty jobPid Nothing []
  maybe (pure ()) termiosFree mTerm
  pure $ case st of
    JobExited c   -> c
    JobStopped s  -> KT.exitCodeFromSignal s

-- | Spawn a POSIX job (foreground or background, optionally supervised via a
-- resumable 'AuditSession') with clean signal mask reset and process-group
-- isolation. Closes any parent-side 'AuditSession' handles in the child.
spawnPosixJob
  :: Bool             -- ^ Is interactive TTY?
  -> Bool             -- ^ Foreground job (grab controlling TTY)?
  -> Bool             -- ^ Enable resumable @seccomp_unotify@ auditing?
  -> [AuditSession]   -- ^ Existing parent background audit sessions to close in child
  -> [Text]           -- ^ Positional script args
  -> Closed Posix
  -> IO (ProcessID, Maybe AuditSession)
spawnPosixJob isTty isFg isAudited existingAuds args (Posix action) = do
  when (isTty && isFg) ttySetCooked
  (mAud, childSv1) <- if isAudited
    then alloca $ \sv1Ptr -> do
      sPtr <- c_audit_session_create sv1Ptr
      if sPtr == nullPtr
        then pure (Nothing, -1)
        else do
          sv1 <- peek sv1Ptr
          pure (Just (AuditSession sPtr), sv1)
    else pure (Nothing, -1)
  let closeIfOpen f = when (f >= 0) (ignoreIO (closeFd (Fd f)))
      grabTtyC = if isTty && isFg then 1 else 0
  flushStd
  parentPid <- getProcessID
  childPid <- forkProcess $ do
    void (c_tty_setup_child grabTtyC 1)
    maybe (pure ()) auditSessionClose mAud
    forM_ existingAuds auditSessionClose
    mSockFd <- if childSv1 >= 0
      then Just . Fd <$> c_relocate_high_cloexec childSv1
      else pure Nothing
    let ctx0 = PosixCtx
          { posixArgs         = args
          , posixChainPrefix  = []
          , posixExpectedPpid = Just parentPid
          , posixAuditSockFd  = mSockFd
          , posixOfflineNet   = False
          , posixKeptCaps     = []
          }
    code <-
      (action ctx0
        `catch` \(ExecFailure prog err) -> do
          hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
          pure (if isDoesNotExistError err then 127 else 126))
        `catch` \(someErr :: SomeException) -> do
          hPutStrLn stderr ("kline: " <> show someErr)
          pure 111
    flushStd
    exitIntImmediately code
  closeIfOpen childSv1
  if isTty && isFg
    then void (c_tty_give_fg childPid)
    else void (c_tty_set_bg_pgid childPid)
  pure (childPid, mAud)

-- | Wait on a foreground job until it exits or stops (@SIGTSTP@/@SIGSTOP@),
-- servicing both its own 'AuditSession' and any active background sessions,
-- capturing stopped job @termios@ and reclaiming TTY ownership cleanly.
waitPosixJob
  :: Bool
  -> ProcessID
  -> Maybe AuditSession
  -> [AuditSession]
  -> IO (JobWaitStatus, Maybe SavedTermios)
waitPosixJob isTty jobPid mFgAud bgAuds =
  (do
      let fgPtr = maybe nullPtr unAuditSession mFgAud
      st <- withArray (map unAuditSession bgAuds) $ \bgPtr ->
        alloca $ \codePtr -> do
          rc <- c_wait_job jobPid fgPtr bgPtr (fromIntegral (length bgAuds)) codePtr
          case rc of
            0 -> JobExited . fromIntegral <$> peek codePtr
            1 -> JobStopped . fromIntegral <$> peek codePtr
            _ -> JobExited <$> waitForPid jobPid
      mSaved <- case st of
        JobStopped _ | isTty -> termiosCapture
        _                    -> pure Nothing
      pure (st, mSaved))
    `finally` when isTty (void c_tty_reclaim_fg >> ttySetCooked)

-- | Resume a stopped or background job in the foreground, restoring its saved
-- @termios@ (if any), handing over @tcsetpgrp@, sending @SIGCONT@ to @-jobPid@,
-- and resuming wait + @seccomp_unotify@ supervision.
resumePosixJobFg
  :: Bool
  -> ProcessID
  -> Maybe SavedTermios
  -> Maybe AuditSession
  -> [AuditSession]
  -> IO (JobWaitStatus, Maybe SavedTermios)
resumePosixJobFg isTty jobPid mTerm mFgAud bgAuds = do
  when isTty $ do
    case mTerm of
      Just t  -> termiosRestore t
      Nothing -> ttySetCooked
    void (c_tty_give_fg jobPid)
  void (c_cont_pgrp jobPid)
  waitPosixJob isTty jobPid mFgAud bgAuds

-- | Resume a stopped job in the background (@SIGCONT@ to @-jobPid@).
resumePosixJobBg :: ProcessID -> IO ()
resumePosixJobBg jobPid = void (c_cont_pgrp jobPid)

-- | Targeted non-blocking check (@WNOHANG | WUNTRACED@) of a single job PID
-- (never steals status from unrelated children).
pollJobPid :: ProcessID -> IO (Maybe JobWaitStatus)
pollJobPid jobPid =
  alloca $ \codePtr -> do
    rc <- c_poll_job_pid jobPid codePtr
    case rc of
      1 -> Just . JobExited . fromIntegral <$> peek codePtr
      2 -> Just . JobStopped . fromIntegral <$> peek codePtr
      _ -> pure Nothing

-- | Execute a closed @kline@ program inside an isolated child while capturing
-- runtime kernel denials via @seccomp_unotify@ (@SECCOMP_FILTER_FLAG_NEW_LISTENER@):
-- denied @sec.seccomp@ syscalls and offline @net:none@ IPv4/IPv6 @connect()@
-- attempts are recorded with zero hot-path overhead and zero enforcement bypass.
runPosixAudited :: [Text] -> Closed Posix -> IO (Int, [AuditEvent])
runPosixAudited = runPosixAuditedForeground False

-- | Foreground-TTY variant of 'runPosixAudited' for interactive @:audit@
-- supervision (@SIGTSTP@ disabled in child so @pidfd@ never blocks on stop).
runPosixAuditedForeground :: Bool -> [Text] -> Closed Posix -> IO (Int, [AuditEvent])
runPosixAuditedForeground isTty args (Posix action) = do
  alloca $ \sv0Ptr ->
    alloca $ \sv1Ptr -> do
      spRc <- c_socketpair_cloexec sv0Ptr sv1Ptr
      if spRc < 0
        then do
          c <- runPosixForeground isTty args (Posix action)
          pure (c, [])
        else do
          sv0 <- peek sv0Ptr
          sv1 <- peek sv1Ptr
          audFd <- c_audit_memfd
          let closeIfOpen f = when (f >= 0) (ignoreIO (closeFd (Fd f)))
          flushStd
          parentPid <- getProcessID
          childPid <- forkProcess $ do
            c_child_reset_sigmask
            when isTty (void (c_tty_setup_child 1 0))
            closeIfOpen sv0
            closeIfOpen audFd
            sv1High <- c_relocate_high_cloexec sv1
            let ctx0 = PosixCtx
                  { posixArgs         = args
                  , posixChainPrefix  = []
                  , posixExpectedPpid = Just parentPid
                  , posixAuditSockFd  = Just (Fd sv1High)
                  , posixOfflineNet   = False
                  , posixKeptCaps     = []
                  }
            code <-
              ((action ctx0)
                `catch` \(ExecFailure prog err) -> do
                  hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
                  pure (if isDoesNotExistError err then 127 else 126))
                `catch` \(someErr :: SomeException) -> do
                  hPutStrLn stderr ("kline: " <> show someErr)
                  pure 111
            flushStd
            exitIntImmediately code
          closeIfOpen sv1
          when isTty (void (c_tty_give_fg childPid))
          (do
              exitCode <- alloca $ \codePtr -> do
                wrc <- c_wait_pid_audited childPid sv0 audFd codePtr
                if wrc < 0
                  then waitForPid childPid
                  else fromIntegral <$> peek codePtr
              events <- if audFd < 0
                then pure []
                else do
                  ignoreIO (void (fdSeek (Fd audFd) AbsoluteSeek 0))
                  bs <- readAllFd (Fd audFd)
                  pure (nub (parseAuditEvents bs))
              pure (exitCode, events))
            `finally` do
              when isTty (void c_tty_reclaim_fg)
              closeIfOpen sv0
              when (audFd >= 0) (ignoreIO (closeFd (Fd audFd)))

parseAuditEvents :: BS.ByteString -> [AuditEvent]
parseAuditEvents bs =
  mapMaybe parseOne (T.lines (TE.decodeUtf8Lenient bs))
  where
    parseOne ln = case T.splitOn "\t" ln of
      ["seccomp", sname, nrTxt, comm] ->
        case reads (T.unpack nrTxt) of
          [(nr, "")] -> Just (AuditSeccomp sname nr comm)
          _          -> Just (AuditSeccomp sname (-1) comm)
      ["net", comm, addrTxt] ->
        Just (AuditNetConnect comm (if T.null addrTxt then Nothing else Just addrTxt))
      _ -> Nothing

-- ---------------------------------------------------------------------------
-- Process / FD helpers

flushStd :: IO ()
flushStd = do
  ignoreIO (hFlush stdout)
  ignoreIO (hFlush stderr)

ignoreIO :: IO a -> IO ()
ignoreIO m = void (try @IOException m)

exitStatusToInt :: ProcessStatus -> Int
exitStatusToInt (Exited ExitSuccess)      = 0
exitStatusToInt (Exited (ExitFailure c))  = KT.normalizeChildExit c
exitStatusToInt (Terminated sig _)        = KT.exitCodeFromSignal (fromIntegral sig)
exitStatusToInt (Stopped sig)             = KT.exitCodeFromSignal (fromIntegral sig)

exitIntImmediately :: Int -> IO a
exitIntImmediately 0 = exitImmediately ExitSuccess
exitIntImmediately c = exitImmediately (ExitFailure c)

spawnChild :: Posix -> PosixCtx -> IO ProcessID
spawnChild (Posix sub) ctx = do
  flushStd
  parentPid <- getProcessID
  forkProcess $ do
    c_child_reset_sigmask
    code <-
      ((sub ctx { posixChainPrefix = [], posixExpectedPpid = Just parentPid })
        `catch` \(ExecFailure prog err) -> do
          hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
          pure (if isDoesNotExistError err then 127 else 126))
        `catch` \(someErr :: SomeException) -> do
          hPutStrLn stderr ("kline: " <> show someErr)
          pure 111
    flushStd
    exitIntImmediately code

-- | Fork the PID-1 child after @unshare(CLONE_NEWPID)@ so the continuation
-- executes as PID 1 inside the new PID namespace, with @PR_SET_PDEATHSIG(SIGKILL)@
-- ensuring parent death wipes the namespace and @SIGINT@/@SIGTERM@ forwarding
-- with @SIGKILL@ escalation from the outer shim process.
enterPidNsChild :: (PosixCtx -> IO Int) -> PosixCtx -> IO Int
enterPidNsChild k ctx = do
  flushStd
  childPid <- forkProcess $ do
    c_child_reset_sigmask
    void (c_set_pdeathsig 9 0)
    code <-
      ((k ctx { posixExpectedPpid = Nothing })
        `catch` \(ExecFailure prog err) -> do
          hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
          pure (if isDoesNotExistError err then 127 else 126))
        `catch` \(someErr :: SomeException) -> do
          hPutStrLn stderr ("kline: " <> show someErr)
          pure 111
    flushStd
    exitIntImmediately code
  forM_ (posixAuditSockFd ctx) (ignoreIO . closeFd)
  alloca $ \codePtr ->
    alloca $ \sigPtr -> do
      wrc <- c_wait_pid_defer childPid codePtr sigPtr
      if wrc < 0
        then waitForPid childPid
        else do
          c <- fromIntegral <$> peek codePtr
          s <- fromIntegral <$> peek sigPtr
          pure (if s /= 0 then KT.exitCodeFromSignal s else c)

waitForPid :: ProcessID -> IO Int
waitForPid p = do
  mstat <- getProcessStatus True False p
  pure $ case mstat of
    Just st -> exitStatusToInt st
    Nothing -> 111

evalCond :: KT.Cond Posix (Val Posix) -> PosixCtx -> IO Bool
evalCond (KT.CondBlock sub) ctx = do
  p <- spawnChild sub ctx
  code <- waitForPid p
  pure (code == 0)
evalCond (KT.CondEq (PosixVal a) (PosixVal b)) _  = pure (a == b)
evalCond (KT.CondNeq (PosixVal a) (PosixVal b)) _ = pure (a /= b)
evalCond (KT.CondExists (PosixVal p)) _           = doesPathExist (T.unpack p)
evalCond (KT.CondIsFile (PosixVal p)) _           = doesFileExist (T.unpack p)
evalCond (KT.CondIsDir (PosixVal p)) _            = doesDirectoryExist (T.unpack p)
evalCond (KT.CondNot c) ctx = not <$> evalCond c ctx

expandArgs :: [KT.Arg (Val Posix) (ListVal Posix)] -> [String]
expandArgs = concatMap \case
  KT.ArgVal (PosixVal v)      -> [T.unpack v]
  KT.ArgSplice (PosixList vs) -> map T.unpack vs

chompOne :: Text -> Text
chompOne t = maybe t id (T.stripSuffix "\n" t)

pickArm :: Eq k => k -> [([k], a)] -> a -> a
pickArm _      []                 def = def
pickArm target ((ks, body) : rest) def
  | target `elem` ks = body
  | otherwise        = pickArm target rest def

moveFd :: Fd -> Fd -> IO ()
moveFd dst src = when (dst /= src) $ do
  void (dupTo src dst)
  closeFd src

readAllFd :: Fd -> IO BS.ByteString
readAllFd fd = do
  h <- fdToHandle fd
  bs <- BS.hGetContents h
  hClose h
  pure bs

-- | Read all bytes from @fd@ up to an optional maximum byte cap.
-- Closes @fd@ immediately on overflow without buffering unbounded memory.
readFdBounded :: Maybe Word64 -> Fd -> IO (Either Word64 BS.ByteString)
readFdBounded Nothing fd = Right <$> readAllFd fd
readFdBounded (Just limit) fd
  | limit == maxBound = Right <$> readAllFd fd
  | otherwise = do
      h <- fdToHandle fd
      go h 0 [] `finally` ignoreIO (hClose h)
  where
    chunkSize :: Int
    chunkSize = 65536

    go h acc chunks = do
      let remaining = limit - acc
          toRead    = fromIntegral (min (fromIntegral chunkSize :: Word64) (remaining + 1))
      bs <- BS.hGet h toRead
      if BS.null bs
        then pure (Right (BS.concat (reverse chunks)))
        else
          let nextAcc = acc + fromIntegral (BS.length bs)
          in if nextAcc > limit
               then pure (Left limit)
               else go h nextAcc (bs : chunks)

openFdWith :: KT.OpenMode -> KT.OpenOpts -> FilePath -> IO Fd
openFdWith mode opts path = do
  let (unixMode, flags) = case mode of
        KT.OpenRead   -> (ReadOnly,  defaultFileFlags { nonBlock = KT.openNonBlock opts })
        KT.OpenWrite  -> (WriteOnly, defaultFileFlags { creat = Just 0o666, trunc = True, nonBlock = KT.openNonBlock opts })
        KT.OpenAppend -> (WriteOnly, defaultFileFlags { creat = Just 0o666, append = True, nonBlock = KT.openNonBlock opts })
        KT.OpenRW     -> (ReadWrite, defaultFileFlags { creat = Just 0o666, nonBlock = KT.openNonBlock opts })
        KT.OpenExcl   -> (WriteOnly, defaultFileFlags { creat = Just 0o666, exclusive = True, nonBlock = KT.openNonBlock opts })
  fd <- openFd path unixMode flags
  when (KT.openThenBlock opts) $
    setFdOption fd NonBlockingRead False
  pure fd

parseEnvLines :: Text -> [(String, String)]
parseEnvLines = catMaybes . map parseLine . T.lines
  where
    parseLine raw =
      let line = T.strip raw
      in if T.null line || T.isPrefixOf "#" line
           then Nothing
           else case T.breakOn "=" line of
             (k, rest)
               | T.null rest -> Nothing
               | otherwise ->
                   let key = T.strip k
                       val = unquote (T.strip (T.drop 1 rest))
                   in if T.null key then Nothing else Just (T.unpack key, T.unpack val)
    unquote s
      | T.length s >= 2 && T.head s == '"' && T.last s == '"'   = T.init (T.tail s)
      | T.length s >= 2 && T.head s == '\'' && T.last s == '\'' = T.init (T.tail s)
      | otherwise = s

heredocFd :: Fd -> Text -> IO ()
heredocFd targetFd txt = do
  let bytes = TE.encodeUtf8 txt
  mfd <- unsafeUseAsCStringLen bytes $ \(ptr, len) ->
    c_sealed_memfd ptr (fromIntegral len)
  if mfd >= 0
    then moveFd targetFd (Fd mfd)
    else do
      (r, w) <- createPipe
      flushStd
      _ <- forkProcess $ do
        closeFd r
        h <- fdToHandle w
        BS.hPut h bytes
        hClose h
        exitImmediately ExitSuccess
      closeFd w
      moveFd targetFd r

mkdirP :: FilePath -> FileMode -> IO ()
mkdirP rawPath mode =
  forM_ (pathPrefixes rawPath) $ \d -> do
    exists <- doesDirectoryExist d
    when (not exists) $ do
      eRes <- try @IOException (createDirectory d mode)
      case eRes of
        Right () -> pure ()
        Left err -> do
          nowDir <- doesDirectoryExist d
          when (not nowDir) (throwIO err)
  where
    pathPrefixes p = case splitDirectories p of
      []       -> []
      ("/" : segs) -> go "/" segs
      ("." : segs) -> go "." segs
      (s : segs)   -> s : go s segs

    go _ [] = []
    go acc (s : ss) =
      let next = if acc == "/" then "/" <> s else acc </> s
      in next : go next ss

writeFilePosix :: FilePath -> Text -> FileMode -> Bool -> IO ()
writeFilePosix path content mode atomic = do
  let bytes = TE.encodeUtf8 content
  if not atomic
    then do
      fd <- openFd path WriteOnly defaultFileFlags { creat = Just mode, trunc = True }
      h <- fdToHandle fd
      BS.hPut h bytes `finally` ignoreIO (hClose h)
    else do
      let dir = takeDirectory path
      myPid <- getProcessID
      (tmpPath, fd) <- openUniqueTemp dir myPid (0 :: Int)
      (do
          h <- fdToHandle fd
          BS.hPut h bytes `finally` ignoreIO (hClose h)
          rename tmpPath path)
        `onException` ignoreIO (removeLink tmpPath)
  where
    openUniqueTemp dir myPid n
      | n > 1024 = ioError (userError ("fs.write: failed to allocate temp file in " <> dir))
      | otherwise = do
          let cand = dir </> (".kline-write-" <> show myPid <> "-" <> show n)
          eFd <- try @IOException $
            openFd cand WriteOnly defaultFileFlags { creat = Just mode, exclusive = True }
          case eFd of
            Right fd -> pure (cand, fd)
            Left err
              | isAlreadyExistsError err -> openUniqueTemp dir myPid (n + 1)
              | otherwise                -> throwIO err

checkC :: String -> IO CInt -> IO ()
checkC label act = do
  rc <- act
  when (rc < 0) $ do
    e <- getErrno
    throwIO (errnoToIOError label e Nothing Nothing)

applyLandlock :: [KT.LandlockRule (Val Posix)] -> IO ()
applyLandlock rules = do
  let paths = [(T.unpack p, KT.landlockAccessToCInt acc) | KT.LLPath acc (PosixVal p) <- rules]
      nets  = [(fromIntegral port :: Word16, KT.landlockNetToCInt nk) | KT.LLNet nk port <- rules]
      hasNetNone = any (\case KT.LLNetNone -> True; _ -> False) rules
      scopeMask :: Word32
      scopeMask = foldl (.|.) 0
        [ case s of
            KT.LLScopeSignals      -> 1
            KT.LLScopeAbstractUnix -> 2
        | KT.LLScope s <- rules
        ]
      restrictFs  = if null paths then 0 else 1
      restrictNet = if hasNetNone || not (null nets) then 1 else 0
  withMany withCString (map fst paths) $ \cPaths ->
    withArray cPaths $ \pathPtr ->
      withArray (map snd paths) $ \modePtr ->
        withArray (map fst nets) $ \portPtr ->
          withArray (map snd nets) $ \netKindPtr ->
            checkC "sec.landlock" $
              c_landlock_apply
                restrictFs pathPtr modePtr (fromIntegral (length paths))
                restrictNet portPtr netKindPtr (fromIntegral (length nets))
                scopeMask

waitChildTimeout :: ProcessID -> Int -> KT.Sig -> IO Int
waitChildTimeout childPid ms sig =
  alloca $ \outPtr -> do
    checkC "timeout" (c_wait_pid_timeout childPid (fromIntegral ms) (KT.sigToCInt sig) outPtr)
    fromIntegral <$> peek outPtr

resolveUid :: Text -> IO Word32
resolveUid t = case reads (T.unpack t) of
  [(n :: Word32, "")] -> pure n
  _                   -> fromIntegral . userID <$> getUserEntryForName (T.unpack t)

resolveGid :: Text -> IO Word32
resolveGid t = case reads (T.unpack t) of
  [(n :: Word32, "")] -> pure n
  _                   -> fromIntegral . groupID <$> getGroupEntryForName (T.unpack t)

preserveAuditFd :: Fd -> PosixCtx -> IO PosixCtx
preserveAuditFd target ctx = case posixAuditSockFd ctx of
  Just aud@(Fd afd) | aud == target -> do
    nfd <- c_dup_cloexec_preserve afd
    if nfd >= 0
      then pure ctx { posixAuditSockFd = Just (Fd nfd) }
      else pure ctx
  _ -> pure ctx

closeRangeFrom :: Maybe Fd -> Fd -> IO ()
closeRangeFrom mKeep (Fd start) = case mKeep of
  Just (Fd keep) | keep >= start -> do
    rc1 <- if keep > start
             then c_close_range (fromIntegral start) (fromIntegral (keep - 1)) 0
             else pure 0
    rc2 <- c_close_range (fromIntegral (keep + 1)) maxBound 0
    when (rc1 < 0 || rc2 < 0) $
      forM_ [start .. 1024] $ \n ->
        when (n /= keep) (ignoreIO (closeFd (Fd n)))
  _ -> do
    rc <- c_close_range (fromIntegral start) maxBound 0
    when (rc < 0) $
      forM_ [start .. 1024] $ \n ->
        ignoreIO (closeFd (Fd n))

waitAnyTracked :: Set.Set ProcessID -> IO (Maybe (ProcessID, Int))
waitAnyTracked active
  | Set.null active = pure Nothing
  | otherwise = do
      let pids = Set.toList active
      withArray pids $ \pidsPtr ->
        alloca $ \outPidPtr ->
          alloca $ \outCodePtr -> do
            rc <- c_wait_any_of pidsPtr (fromIntegral (length pids)) outPidPtr outCodePtr
            if rc == 0
              then do
                p <- peek outPidPtr
                c <- fromIntegral <$> peek outCodePtr
                pure (Just (p, c))
              else do
                e <- getErrno
                if e == eNOSYS
                  then do
                    mres <- getAnyProcessStatus True False
                    pure (fmap (\(p, st) -> (p, exitStatusToInt st)) mres)
                  else throwIO (errnoToIOError "each" e Nothing Nothing)

-- ---------------------------------------------------------------------------
-- Pure glob matcher + directory expansion

-- | Match a single path segment against a POSIX glob pattern (@*@, @?@, @[...]@).
matchGlob :: String -> String -> Bool
matchGlob [] [] = True
matchGlob ('*' : ps) []       = matchGlob ps []
matchGlob ('*' : ps) s@(_:ss) = matchGlob ps s || matchGlob ('*' : ps) ss
matchGlob ('?' : ps) (_ : ss) = matchGlob ps ss
matchGlob ('[' : ps) (c : ss) =
  case parseCharClass ps of
    Just (neg, chars, rest) ->
      let hit = c `elem` chars
      in (if neg then not hit else hit) && matchGlob rest ss
    Nothing -> c == '[' && matchGlob ps ss
matchGlob (p : ps) (s : ss) = p == s && matchGlob ps ss
matchGlob _ _ = False

parseCharClass :: String -> Maybe (Bool, String, String)
parseCharClass s =
  let (neg, s1) = case s of
        ('!' : r) -> (True, r)
        ('^' : r) -> (True, r)
        r         -> (False, r)
  in go neg [] s1
  where
    go _   _   []                   = Nothing
    go neg acc (']' : r)            = Just (neg, acc, r)
    go neg acc (a : '-' : b : r) | b /= ']' = go neg (acc ++ [a .. b]) r
    go neg acc (c : r)              = go neg (acc ++ [c]) r

expandGlob :: FilePath -> IO [FilePath]
expandGlob pat = do
  let segs = splitDirectories pat
  results <- case segs of
    []       -> pure []
    ("/" : r) -> go "/" r
    r         -> go "." r
  pure (sort (map stripDotPrefix results))
  where
    stripDotPrefix ('.' : '/' : rest) = rest
    stripDotPrefix p                  = p

    hasMeta s = any (`elem` ("*?[" :: String)) s

    go dir [] = do
      exists <- doesDirectoryExist dir
      pure [dir | exists]
    go dir [seg]
      | not (hasMeta seg) = do
          entries <- safeList dir
          pure [dir </> seg | seg `elem` entries]
      | otherwise = do
          entries <- safeList dir
          let matched = filter (\e -> not (hiddenMismatch seg e) && matchGlob seg e) entries
          pure (map (dir </>) matched)
    go dir (seg : rest)
      | not (hasMeta seg) = do
          let next = dir </> seg
          isDir <- doesDirectoryExist next
          if isDir then go next rest else pure []
      | otherwise = do
          entries <- safeList dir
          let matched = filter (\e -> not (hiddenMismatch seg e) && matchGlob seg e) entries
          fmap concat $ mapM (\e -> do
            let next = dir </> e
            isDir <- doesDirectoryExist next
            if isDir then go next rest else pure []) matched

    hiddenMismatch ('.' : _) _       = False
    hiddenMismatch _         ('.' : _) = True
    hiddenMismatch _         _       = False

    safeList d = listDirectory d `catch` \(_ :: IOException) -> pure []

-- ---------------------------------------------------------------------------
-- KlineOpen / KlineTerm instances

instance KlineOpen Posix where
  newtype Val Posix     = PosixVal { unPosixVal :: Text }
  newtype ListVal Posix = PosixList { unPosixList :: [Text] }

  kLit        = PosixVal
  kConcat vs  = PosixVal (T.concat (map unPosixVal vs))
  kLitList vs = PosixList (map unPosixVal vs)
  kConcatList ls = PosixList (concatMap unPosixList ls)

  kCd (PosixVal dir) (Posix k) = Posix $ \ctx -> do
    changeWorkingDirectory (T.unpack dir)
    k ctx

  kUmask mode (Posix k) = Posix $ \ctx -> do
    void (setFileCreationMask mode)
    k ctx

  kFsMkdir (PosixVal path) mode (Posix k) = Posix $ \ctx -> do
    mkdirP (T.unpack path) mode
    k ctx

  kFsWrite (PosixVal path) (PosixVal content) mode atomic (Posix k) = Posix $ \ctx -> do
    writeFilePosix (T.unpack path) content mode atomic
    k ctx

  kEnvSet name (PosixVal val) (Posix k) = Posix $ \ctx -> do
    setEnv (T.unpack name) (T.unpack val) True
    k ctx

  kEnvUnset name (Posix k) = Posix $ \ctx -> do
    unsetEnv (T.unpack name)
    k ctx

  kEnvClear keep (Posix k) = Posix $ \ctx -> do
    saved <- mapM (\n -> (n,) <$> getEnv (T.unpack n)) keep
    clearEnv
    forM_ saved $ \(n, mv) ->
      forM_ mv $ \v -> setEnv (T.unpack n) v True
    k ctx

  kEnvLoad (PosixVal path) optional (Posix k) = Posix $ \ctx -> do
    res <- try @IOException (BS.readFile (T.unpack path))
    case res of
      Left err
        | optional && isDoesNotExistError err -> k ctx
        | otherwise -> do
            hPutStrLn stderr ("kline: env.load " <> T.unpack path <> ": " <> show err)
            pure 111
      Right bs -> do
        forM_ (parseEnvLines (TE.decodeUtf8Lenient bs)) $ \(key, val) ->
          setEnv key val True
        k ctx

  kFdOpen targetFd mode opts (PosixVal path) (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd targetFd ctx
    fd <- openFdWith mode opts (T.unpack path)
    moveFd targetFd fd
    k ctx'

  kFdCopy dst src (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd dst ctx
    when (dst /= src) (void (dupTo src dst))
    k ctx'

  kFdMove dst src (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd dst ctx
    moveFd dst src
    k ctx'

  kFdSwap a b (Posix k) = Posix $ \ctx -> do
    ctx1 <- preserveAuditFd a ctx
    ctx2 <- preserveAuditFd b ctx1
    when (a /= b) $ do
      tmp <- dup a
      void (dupTo b a)
      void (dupTo tmp b)
      closeFd tmp
    k ctx2

  kFdClose fd (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd fd ctx
    closeFd fd
    k ctx'

  kFdCloseFrom fd (Posix k) = Posix $ \ctx -> do
    closeRangeFrom (posixAuditSockFd ctx) fd
    k ctx

  kFdHeredoc fd (PosixVal txt) (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd fd ctx
    heredocFd fd txt
    k ctx'

  kFdLock (Fd fd) mode nb (Posix k) = Posix $ \ctx -> do
    let ex = case mode of KT.LockExclusive -> 1; KT.LockShared -> 0
    checkC "fd.lock" (c_flock fd ex (if nb then 1 else 0))
    k ctx

  kFdListenTcp targetFd (PosixVal host) port backlog (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd targetFd ctx
    sfd <- withCString (T.unpack host) $ \chost ->
      c_listen_tcp chost (fromIntegral port) (fromIntegral backlog)
    when (sfd < 0) $ do
      e <- getErrno
      throwIO (errnoToIOError "fd.listen_tcp" e Nothing Nothing)
    moveFd targetFd (Fd sfd)
    k ctx'

  kFdListenUnix targetFd (PosixVal path) backlog (Posix k) = Posix $ \ctx -> do
    ctx' <- preserveAuditFd targetFd ctx
    sfd <- withCString (T.unpack path) $ \cpath ->
      c_listen_unix cpath (fromIntegral backlog)
    when (sfd < 0) $ do
      e <- getErrno
      throwIO (errnoToIOError "fd.listen_unix" e Nothing Nothing)
    moveFd targetFd (Fd sfd)
    k ctx'

  kNoNewPrivs (Posix k) = Posix $ \ctx -> do
    checkC "sec.no_new_privs" c_no_new_privs
    k ctx

  kLandlock rules (Posix k) = Posix $ \ctx -> do
    applyLandlock rules
    let hasNetNone = any (\case KT.LLNetNone -> True; _ -> False) rules
    k ctx { posixOfflineNet = posixOfflineNet ctx || hasNetNone }

  kRlimit lims (Posix k) = Posix $ \ctx -> do
    forM_ lims $ \(kind, val) ->
      checkC ("sec.rlimit " <> T.unpack (KT.rlimitName kind))
        (c_setrlimit (KT.rlimitToCInt kind) val)
    k ctx

  kUidGid (PosixVal u) (PosixVal g) (Posix k) = Posix $ \ctx -> do
    uid <- resolveUid u
    gid <- resolveGid g
    let cKeep = map KT.capToCInt (posixKeptCaps ctx)
    withArray cKeep $ \ptr ->
      checkC "sec.uidgid" (c_uidgid uid gid ptr (fromIntegral (length cKeep)))
    k ctx { posixKeptCaps = [] }

  kCapDrop keep (Posix k) = Posix $ \ctx -> do
    let cCaps = map KT.capToCInt keep
    withArray cCaps $ \ptr ->
      checkC "sec.cap_drop" (c_cap_drop ptr (fromIntegral (length cCaps)))
    k ctx { posixKeptCaps = keep }

  kSeccomp spec (Posix k) = Posix $ \ctx -> do
    let applyDecl pidC denyNames =
          withMany withCString (map T.unpack denyNames) $ \cNames ->
            withArray cNames $ \arrPtr ->
              let nC = fromIntegral (length denyNames)
              in case posixAuditSockFd ctx of
                   Just (Fd sockFd) -> do
                     let auditNet = if posixOfflineNet ctx then 1 else 0
                     nfd <- c_seccomp_apply_unotify pidC arrPtr nC auditNet
                     if nfd >= 0
                       then do
                         void (c_send_fd sockFd nfd)
                         ignoreIO (closeFd (Fd nfd))
                         ignoreIO (closeFd (Fd sockFd))
                         pure ctx { posixAuditSockFd = Nothing }
                       else do
                         e <- getErrno
                         if e == eINVAL || e == eNOSYS
                           then do
                             ignoreIO (closeFd (Fd sockFd))
                             checkC "sec.seccomp" (c_seccomp_apply pidC arrPtr nC)
                             pure ctx { posixAuditSockFd = Nothing }
                           else throwIO (errnoToIOError "sec.seccomp" e Nothing Nothing)
                   Nothing -> do
                     checkC "sec.seccomp" (c_seccomp_apply pidC arrPtr nC)
                     pure ctx
    ctx' <- case spec of
      KT.SeccompByProfile prof ->
        applyDecl (KT.seccompProfileToCInt prof) []
      KT.SeccompComposed mProf denyNames ->
        applyDecl (maybe 0 KT.seccompProfileToCInt mProf) denyNames
      KT.SeccompByFile (PosixVal path) -> do
        withCString (T.unpack path) (checkC "sec.seccomp" . c_seccomp_file)
        pure ctx
    k ctx'

  kUnshare nss mapRoot (Posix k) = Posix $ \ctx -> do
    let nsMask = foldl (.|.) 0 (map KT.nsBit nss)
        mr     = if mapRoot then 1 else 0
        ctx' = ctx
          { posixOfflineNet = posixOfflineNet ctx || KT.NsNet `elem` nss
          , posixKeptCaps   = if KT.NsUser `elem` nss then [] else posixKeptCaps ctx
          }
        continueAfterUnshare cctx
          | KT.NsPid `elem` nss = enterPidNsChild k cctx
          | otherwise           = k cctx
    rc <- c_unshare nsMask mr
    if rc == 0
      then continueAfterUnshare ctx'
      else do
        e <- getErrno
        -- Linux returns EINVAL from unshare(CLONE_NEWUSER) if an RTS helper
        -- thread (such as ghc_ticker) exists in the process. Forking drops to
        -- a strictly single-threaded child so unshare succeeds even when
        -- embedded as a library without +RTS -V0.
        if e == eINVAL && KT.NsUser `elem` nss
          then do
            let child = Posix $ \cctx -> do
                  checkC "ns.unshare" (c_unshare nsMask mr)
                  continueAfterUnshare cctx
            p <- spawnChild child ctx'
            forM_ (posixAuditSockFd ctx') (ignoreIO . closeFd)
            waitForPid p
          else throwIO (errnoToIOError "ns.unshare" e Nothing Nothing)

  kHostname (PosixVal h) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack h) (checkC "ns.hostname" . c_sethostname)
    k ctx

  kMountTmpfs (PosixVal target) msz (Posix k) = Posix $ \ctx -> do
    let sz = maybe 0 id msz
    withCString (T.unpack target) (\ct -> checkC "ns.tmpfs" (c_mount_tmpfs ct sz))
    k ctx

  kMountBind (PosixVal src) (PosixVal dst) ro (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack src) $ \csrc ->
      withCString (T.unpack dst) $ \cdst ->
        checkC (if ro then "ns.bind_ro" else "ns.bind_rw") (c_mount_bind csrc cdst (if ro then 1 else 0))
    k ctx

  kMountSymlink (PosixVal target) (PosixVal linkpath) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack target) $ \ctgt ->
      withCString (T.unpack linkpath) $ \clnk ->
        checkC "ns.symlink" (c_mount_symlink ctgt clnk)
    k ctx

  kPivotRoot (PosixVal newRoot) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack newRoot) (checkC "ns.pivot_root" . c_pivot_root)
    k ctx

  kMountRemountRo (PosixVal target) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack target) (checkC "ns.remount_ro" . c_mount_remount_ro)
    k ctx

  kMountProc (PosixVal target) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack target) (checkC "ns.proc" . c_mount_proc)
    k ctx

  kPdeathsig sig (Posix k) = Posix $ \ctx -> do
    let expected = maybe 0 id (posixExpectedPpid ctx)
    checkC "proc.pdeathsig" (c_set_pdeathsig (KT.sigToCInt sig) expected)
    k ctx

  kSubreaper (Posix k) = Posix $ \ctx -> do
    checkC "proc.subreaper" c_set_subreaper
    k ctx

  kCgroupEnter (PosixVal dir) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack dir) (checkC "proc.cgroup" . c_cgroup_enter)
    k ctx

  kCgroupKill (PosixVal dir) (Posix k) = Posix $ \ctx -> do
    withCString (T.unpack dir) (checkC "proc.cgroup_kill" . c_cgroup_kill)
    k ctx

  kEnvGet name mdef doTake k = Posix $ \ctx -> do
    mv <- getEnv (T.unpack name)
    when doTake (unsetEnv (T.unpack name))
    case mv of
      Just v  -> unPosix (k (PosixVal (T.pack v))) ctx
      Nothing -> case mdef of
        Just d  -> unPosix (k d) ctx
        Nothing -> do
          hPutStrLn stderr ("kline: required env var not set: " <> T.unpack name)
          pure 100

  kCapture sub opts k = Posix $ \ctx -> do
    (r, w) <- createPipe
    flushStd
    p <- forkProcess $ do
      c_child_reset_sigmask
      closeFd r
      moveFd stdOutput w
      code <-
        (unPosix sub ctx { posixChainPrefix = [] }
          `catch` \(ExecFailure prog err) -> do
            hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
            pure (if isDoesNotExistError err then 127 else 126))
          `catch` \(someErr :: SomeException) -> do
            hPutStrLn stderr ("kline: " <> show someErr)
            pure 111
      flushStd
      exitIntImmediately code
    closeFd w
    let effCap = case KT.capMaxBytes opts of
          Nothing              -> Just KT.defaultCaptureMaxBytes
          Just n | n == maxBound -> Nothing
                 | otherwise     -> Just n
    eBs <- readFdBounded effCap r
    case eBs of
      Left limit -> do
        ignoreIO (signalProcess sigTERM p)
        _ <- waitForPid p
        hPutStrLn stderr ("kline: capture exceeded max_bytes limit (" <> show limit <> " bytes)")
        pure 100
      Right bs -> do
        code <- waitForPid p
        if code /= 0 && not (KT.capAllowFail opts)
          then pure code
          else do
            let raw = TE.decodeUtf8Lenient bs
                val = if KT.capChomp opts then chompOne raw else raw
            unPosix (k (PosixVal val)) ctx

  kReadStdin chomp k = Posix $ \ctx -> do
    dupIn <- dup stdInput
    eBs <- readFdBounded (Just KT.defaultStreamMaxBytes) dupIn
    case eBs of
      Left limit -> do
        hPutStrLn stderr ("kline: stdin.read exceeded max_bytes limit (" <> show limit <> " bytes)")
        pure 100
      Right bs -> do
        let raw = TE.decodeUtf8Lenient bs
            val = if chomp then chompOne raw else raw
        unPosix (k (PosixVal val)) ctx

  kGlob (PosixVal pat) allowEmpty k = Posix $ \ctx -> do
    matches <- map T.pack <$> expandGlob (T.unpack pat)
    if null matches && not allowEmpty
      then do
        hPutStrLn stderr ("kline: glob matched no files: " <> T.unpack pat)
        pure 100
      else unPosix (k (PosixList matches)) ctx

  kSplit (PosixVal delim) (PosixVal val) k = Posix $ \ctx ->
    let parts
          | T.null val   = []
          | T.null delim = map T.singleton (T.unpack val)
          | otherwise    = T.splitOn delim val
    in unPosix (k (PosixList parts)) ctx

  kCwd k = Posix $ \ctx -> do
    d <- getWorkingDirectory
    unPosix (k (PosixVal (T.pack d))) ctx

  kPid k = Posix $ \ctx -> do
    p <- getProcessID
    unPosix (k (PosixVal (T.pack (show p)))) ctx

  kArgs k = Posix $ \ctx -> unPosix (k (PosixList (posixArgs ctx))) ctx

  kGuard negated sub (Posix k) = Posix $ \ctx -> do
    p <- spawnChild sub ctx
    code <- waitForPid p
    let ok = if negated then code /= 0 else code == 0
    if ok
      then k ctx
      else pure (if negated then 1 else code)

  kTry sub k = Posix $ \ctx -> do
    p <- spawnChild sub ctx
    code <- waitForPid p
    unPosix (k (PosixVal (T.pack (show code)))) ctx

  kBranch cond thn els k = Posix $ \ctx -> do
    b <- evalCond cond ctx
    p <- spawnChild (if b then thn else els) ctx
    code <- waitForPid p
    unPosix (k (PosixVal (T.pack (show code)))) ctx

  kSplice cond thn els k = Posix $ \ctx -> do
    b <- evalCond cond ctx
    unPosix ((if b then thn else els) k) ctx

  kMatch (PosixVal scrut) arms def k = Posix $ \ctx -> do
    let chosen = pickArm scrut [(map unPosixVal ps, b) | (ps, b) <- arms] def
    p <- spawnChild chosen ctx
    code <- waitForPid p
    unPosix (k (PosixVal (T.pack (show code)))) ctx

  kSpliceMatch (PosixVal scrut) arms def k = Posix $ \ctx ->
    let chosen = pickArm scrut [(map unPosixVal ps, f) | (ps, f) <- arms] def
    in unPosix (chosen k) ctx

  kPipe producer k = Posix $ \ctx -> do
    (r, w) <- createPipe
    flushStd
    p <- forkProcess $ do
      c_child_reset_sigmask
      closeFd r
      moveFd stdOutput w
      code <-
        (unPosix producer ctx { posixChainPrefix = [] }
          `catch` \(ExecFailure prog err) -> do
            hPutStrLn stderr ("kline: exec " <> prog <> ": " <> show err)
            pure (if isDoesNotExistError err then 127 else 126))
          `catch` \(someErr :: SomeException) -> do
            hPutStrLn stderr ("kline: " <> show someErr)
            pure 111
      flushStd
      exitIntImmediately code
    closeFd w
    moveFd stdInput r
    unPosix (k (PosixVal (T.pack (show p)))) ctx

  kSpawn sub k = Posix $ \ctx -> do
    p <- spawnChild sub ctx
    unPosix (k (PosixVal (T.pack (show p)))) ctx

  kWait (PosixVal pidTxt) k = Posix $ \ctx ->
    case reads (T.unpack pidTxt) of
      [(n :: Int, "")] -> do
        code <- waitForPid (fromIntegral n)
        unPosix (k (PosixVal (T.pack (show code)))) ctx
      _ -> do
        hPutStrLn stderr ("kline: invalid pid: " <> T.unpack pidTxt)
        pure 100

  kEach mJobs (PosixList xs) k = Posix $ \ctx -> do
    let maxPar = max 1 (maybe 1 id mJobs)
    if maxPar <= 1
      then goSeq xs ctx
      else goPar maxPar Set.empty 0 xs ctx
    where
      goSeq [] _ = pure 0
      goSeq (v : vs) ctx = do
        p <- spawnChild (k (PosixVal v)) ctx
        code <- waitForPid p
        if code /= 0 then pure code else goSeq vs ctx

      goPar maxPar active firstErr remaining ctx
        | Set.size active < maxPar, (v : vs) <- remaining = do
            p <- spawnChild (k (PosixVal v)) ctx
            goPar maxPar (Set.insert p active) firstErr vs ctx
        | Set.null active = pure firstErr
        | otherwise = do
            mres <- waitAnyTracked active
            case mres of
              Nothing -> pure firstErr
              Just (p, code) ->
                let active' = Set.delete p active
                    err'    = if firstErr == 0 && code /= 0 then code else firstErr
                in goPar maxPar active' err' remaining ctx

  kEachLine (PosixVal delim) k = Posix $ \ctx -> do
    dupIn <- dup stdInput
    eBs <- readFdBounded (Just KT.defaultStreamMaxBytes) dupIn
    case eBs of
      Left limit -> do
        hPutStrLn stderr ("kline: each_line exceeded max_bytes limit (" <> show limit <> " bytes)")
        pure 100
      Right bs -> do
        let raw = TE.decodeUtf8Lenient bs
            trimmed = maybe raw id (T.stripSuffix delim raw)
            items
              | T.null raw   = []
              | T.null delim = [raw]
              | otherwise    = T.splitOn delim trimmed
        go items ctx
    where
      go [] _ = pure 0
      go (v : vs) ctx = do
        p <- spawnChild (k (PosixVal v)) ctx
        code <- waitForPid p
        if code /= 0 then pure code else go vs ctx

  kDefer cleanup k = Posix $ \ctx -> do
    p <- spawnChild k ctx
    (code, interruptedSig) <- alloca $ \codePtr ->
      alloca $ \sigPtr -> do
        rc <- c_wait_pid_defer p codePtr sigPtr
        if rc < 0
          then (, 0) <$> waitForPid p
          else do
            c <- fromIntegral <$> peek codePtr
            s <- fromIntegral <$> peek sigPtr
            pure (c, s)
    pc <- spawnChild cleanup ctx
    ccode <- waitForPid pc
    pure $
      if interruptedSig /= 0
        then KT.exitCodeFromSignal interruptedSig
        else if code /= 0 then code else ccode

  kTimeout ms sig sub (Posix k) = Posix $ \ctx -> do
    p <- spawnChild sub ctx
    code <- waitChildTimeout p ms sig
    if code == 0 then k ctx else pure code

  kTryExec sub k = Posix $ \ctx ->
    unPosix sub ctx `catch` \(_ :: ExecFailure) -> unPosix k ctx

  kChain (PosixVal prog) args (Posix k) = Posix $ \ctx ->
    let added = T.unpack prog : expandArgs args
    in k ctx { posixChainPrefix = posixChainPrefix ctx ++ added }

instance KlineTerm Posix where
  kExec (PosixVal prog) args = Posix $ \ctx -> do
    let cmd = posixChainPrefix ctx ++ (T.unpack prog : expandArgs args)
    case cmd of
      []         -> pure 0
      (p : rest) -> do
        flushStd
        executeFile p True rest Nothing
          `catch` \(err :: IOException) -> throwIO (ExecFailure p err)

  kExit code = Posix $ \_ -> pure code

  kOrElse a b = Posix $ \ctx -> do
    p <- spawnChild a ctx
    code <- waitForPid p
    if code == 0 then pure 0 else unPosix b ctx

  kBranchTail cond thn els = Posix $ \ctx -> do
    b <- evalCond cond ctx
    unPosix (if b then thn else els) ctx

  kMatchTail (PosixVal scrut) arms def = Posix $ \ctx ->
    let chosen = pickArm scrut [(map unPosixVal ps, b) | (ps, b) <- arms] def
    in unPosix chosen ctx

  kRepeatWhile mMax okCodes sub = Posix $ \ctx -> go 1 ctx
    where
      go iters ctx = do
        p <- spawnChild sub ctx
        code <- waitForPid p
        if code `elem` okCodes && maybe True (iters <) mMax
          then go (iters + 1) ctx
          else pure code

  kTimeoutTail ms sig sub = Posix $ \ctx -> do
    p <- spawnChild sub ctx
    waitChildTimeout p ms sig
