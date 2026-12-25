-- | Shared monotonic Linux security and file-descriptor typestate lattice for
-- @kline@.
--
-- Single source of truth shared by the @.kl@ static checker
-- ('Kline.Frontend.Check'), the tagless-final static verifier
-- ('Kline.Backend.Verify'), and the mock-OS simulator ('Kline.Backend.Sim').
module Kline.Typestate
  ( PrivState (..)
  , SecState (..)
  , initialSecState
  , joinSec
  , FdTag (..)
  , FdEntry (..)
  , FdState (..)
  , initialFdState
  , fdLookup
  , fdForChild
  , joinFd
  , Typestate (..)
  , initialTypestate
  , joinTypestate
  , typestateForChild
    -- * Checked FD transitions
  , checkStepFdOpen
  , checkStepFdCopy
  , checkStepFdMove
  , checkStepFdSwap
  , checkStepFdClose
  , checkStepFdCloseFrom
  , checkStepFdHeredoc
  , checkStepFdLock
  , checkStepFdListenTcp
  , checkStepFdListenUnix
    -- * Checked security transitions
  , stepNoNewPrivs
  , checkStepLandlock
  , stepUidGid
  , checkStepCapDrop
  , checkStepSeccomp
  , checkStepUnshare
  , checkStepHostname
  , checkStepMountOp
  , checkStepMountProc
  , checkStepMountSymlink
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import System.Posix.Types (Fd (..))

import Kline.Types

data PrivState = PrivNormal | PrivUnpriv
  deriving (Eq, Show)

-- | Monotonic Linux security typestate tracked statically along every
-- continuation path and joined conservatively across @splice@ branches.
data SecState = SecState
  { secNoNewPrivs     :: !Bool
  , secPriv           :: !PrivState
  , secKeptNetBind    :: !Bool
  , secHasUtsNs       :: !Bool
  , secHasMountNs     :: !Bool
  , secHasNetNs       :: !Bool
  , secHasPidNs       :: !Bool
  , secUserNsCaps     :: !Bool
  , secCapsDropped    :: !Bool
  , secLandlocked     :: !Bool
  , secNetDenied      :: !Bool
  , secSeccomped      :: !Bool
  , secMountBlocked   :: !Bool
  , secUnshareBlocked :: !Bool
  }
  deriving (Eq, Show)

initialSecState :: SecState
initialSecState = SecState
  { secNoNewPrivs     = False
  , secPriv           = PrivNormal
  , secKeptNetBind    = False
  , secHasUtsNs       = False
  , secHasMountNs     = False
  , secHasNetNs       = False
  , secHasPidNs       = False
  , secUserNsCaps     = False
  , secCapsDropped    = False
  , secLandlocked     = False
  , secNetDenied      = False
  , secSeccomped      = False
  , secMountBlocked   = False
  , secUnshareBlocked = False
  }

-- | Conservative meet across control-flow branches:
-- positive monotonic witnesses combine with @&&@; irreversible privilege or
-- capability losses combine with @||@.
joinSec :: SecState -> SecState -> SecState
joinSec a b = SecState
  { secNoNewPrivs     = secNoNewPrivs a && secNoNewPrivs b
  , secPriv           = if secPriv a == PrivUnpriv || secPriv b == PrivUnpriv then PrivUnpriv else PrivNormal
  , secKeptNetBind    = secKeptNetBind a && secKeptNetBind b
  , secHasUtsNs       = secHasUtsNs a && secHasUtsNs b
  , secHasMountNs     = secHasMountNs a && secHasMountNs b
  , secHasNetNs       = secHasNetNs a && secHasNetNs b
  , secHasPidNs       = secHasPidNs a && secHasPidNs b
  , secUserNsCaps     = secUserNsCaps a && secUserNsCaps b
  , secCapsDropped    = secCapsDropped a || secCapsDropped b
  , secLandlocked     = secLandlocked a && secLandlocked b
  , secNetDenied      = secNetDenied a || secNetDenied b
  , secSeccomped      = secSeccomped a && secSeccomped b
  , secMountBlocked   = secMountBlocked a || secMountBlocked b
  , secUnshareBlocked = secUnshareBlocked a || secUnshareBlocked b
  }

-- ---------------------------------------------------------------------------
-- Static FD-liveness & protected-FD typestate

-- | Provenance / protection level of a known-open file descriptor.
data FdTag
  = FdStd     -- ^ Inherited standard descriptor (0, 1, 2)
  | FdRegular -- ^ Explicitly opened/duplicated descriptor
  | FdSealed  -- ^ Kernel-sealed immutable @memfd@ (@fd.heredoc@)
  | FdSocket  -- ^ Pre-bound listening socket (@fd.listen_tcp@ / @fd.listen_unix@)
  | FdLocked  -- ^ Advisory-locked descriptor (@fd.lock@)
  deriving (Eq, Ord, Show)

data FdEntry
  = FdOpen !FdTag
  | FdClosed
  deriving (Eq, Ord, Show)

-- | Finite static descriptor table + optional bulk-close watermark from
-- @fd.close N..@. Unmentioned FDs below 'fdClosedFrom' are unknown inherited
-- descriptors (allowed to be locked/copied/closed).
data FdState = FdState
  { fdMap        :: !(Map Fd FdEntry)
  , fdClosedFrom :: !(Maybe Fd)
  }
  deriving (Eq, Show)

initialFdState :: FdState
initialFdState = FdState
  { fdMap        = Map.fromList [(Fd 0, FdOpen FdStd), (Fd 1, FdOpen FdStd), (Fd 2, FdOpen FdStd)]
  , fdClosedFrom = Nothing
  }

fdLookup :: Fd -> FdState -> Maybe FdEntry
fdLookup fd st =
  case Map.lookup fd (fdMap st) of
    Just e -> Just e
    Nothing -> case fdClosedFrom st of
      Just start | fd >= start -> Just FdClosed
      _                        -> Nothing

isProtectedFd :: Fd -> FdTag -> Bool
isProtectedFd fd = \case
  FdLocked  -> True
  FdSocket  -> True
  FdSealed  -> fd >= Fd 3
  FdStd     -> False
  FdRegular -> False

fdTagLabel :: FdTag -> Text
fdTagLabel = \case
  FdStd     -> "stdio"
  FdRegular -> "open"
  FdSealed  -> "sealed memfd"
  FdSocket  -> "listening socket"
  FdLocked  -> "locked"

fdNumText :: Fd -> Text
fdNumText (Fd n) = T.pack (show n)

-- | When entering a forked child block (@guard@, @capture@, @try@, @pipe@,
-- @spawn@, @defer@, @for@, @timeout@), closing a descriptor in the child does
-- not release the parent's @flock(2)@ or destroy the parent's secret/socket FD.
-- Demote protected tags to 'FdRegular' while preserving known-closed FDs.
fdForChild :: FdState -> FdState
fdForChild st = st { fdMap = Map.map demote (fdMap st) }
  where
    demote (FdOpen FdLocked) = FdOpen FdRegular
    demote (FdOpen FdSocket) = FdOpen FdRegular
    demote (FdOpen FdSealed) = FdOpen FdRegular
    demote other             = other

-- | Conservative meet of 'FdState' across @splice@ / @splice match@ branches.
joinFd :: FdState -> FdState -> FdState
joinFd a b =
  let allKeys = Set.union (Map.keysSet (fdMap a)) (Map.keysSet (fdMap b))
      closedFrom' = case (fdClosedFrom a, fdClosedFrom b) of
        (Just x, Just y) -> Just (max x y)
        _                -> Nothing
      merged = Map.fromList
        [ (fd, entry)
        | fd <- Set.toList allKeys
        , Just entry <- [mergeEntry fd (fdLookup fd a) (fdLookup fd b)]
        ]
  in FdState { fdMap = merged, fdClosedFrom = closedFrom' }
  where
    mergeEntry :: Fd -> Maybe FdEntry -> Maybe FdEntry -> Maybe FdEntry
    mergeEntry _ (Just FdClosed) (Just FdClosed) = Just FdClosed
    mergeEntry _ (Just (FdOpen t1)) (Just (FdOpen t2)) = Just (FdOpen (max t1 t2))
    mergeEntry fd (Just (FdOpen t)) Nothing
      | isProtectedFd fd t = Just (FdOpen t)
      | otherwise          = Nothing
    mergeEntry fd Nothing (Just (FdOpen t))
      | isProtectedFd fd t = Just (FdOpen t)
      | otherwise          = Nothing
    mergeEntry fd (Just (FdOpen t)) (Just FdClosed)
      | isProtectedFd fd t = Just (FdOpen t)
      | otherwise          = Just FdClosed
    mergeEntry fd (Just FdClosed) (Just (FdOpen t))
      | isProtectedFd fd t = Just (FdOpen t)
      | otherwise          = Just FdClosed
    mergeEntry _ (Just FdClosed) Nothing = Just FdClosed
    mergeEntry _ Nothing (Just FdClosed) = Just FdClosed
    mergeEntry _ Nothing Nothing         = Nothing

-- | Combined security + file-descriptor typestate.
data Typestate = Typestate
  { tsSec :: !SecState
  , tsFd  :: !FdState
  }
  deriving (Eq, Show)

initialTypestate :: Typestate
initialTypestate = Typestate
  { tsSec = initialSecState
  , tsFd  = initialFdState
  }

joinTypestate :: Typestate -> Typestate -> Typestate
joinTypestate a b = Typestate
  { tsSec = joinSec (tsSec a) (tsSec b)
  , tsFd  = joinFd (tsFd a) (tsFd b)
  }

typestateForChild :: Typestate -> Typestate
typestateForChild ts = ts { tsFd = fdForChild (tsFd ts) }

-- ---------------------------------------------------------------------------
-- Checked FD transitions

rejectOverwrite :: Text -> Fd -> FdState -> Either Text ()
rejectOverwrite opName fd st = case fdLookup fd st of
  Just (FdOpen tag) | isProtectedFd fd tag ->
    Left $
      "typestate error: '" <> opName <> "' would overwrite protected "
        <> fdTagLabel tag <> " fd " <> fdNumText fd
  _ -> Right ()

rejectClosed :: Text -> Fd -> FdState -> Either Text ()
rejectClosed opName fd st = case fdLookup fd st of
  Just FdClosed ->
    Left ("typestate error: '" <> opName <> "' references closed fd " <> fdNumText fd)
  _ -> Right ()

setFd :: Fd -> FdEntry -> FdState -> FdState
setFd fd e st = st { fdMap = Map.insert fd e (fdMap st) }

checkStepFdOpen :: Fd -> FdState -> Either Text FdState
checkStepFdOpen fd st = do
  rejectOverwrite "fd.open" fd st
  Right (setFd fd (FdOpen FdRegular) st)

checkStepFdCopy :: Fd -> Fd -> FdState -> Either Text FdState
checkStepFdCopy dst src st = do
  rejectClosed "fd.copy" src st
  if dst == src
    then Right st
    else do
      rejectOverwrite "fd.copy" dst st
      Right (setFd dst (FdOpen FdRegular) st)

checkStepFdMove :: Fd -> Fd -> FdState -> Either Text FdState
checkStepFdMove dst src st = do
  rejectClosed "fd.move" src st
  if dst == src
    then Right st
    else do
      rejectOverwrite "fd.move" dst st
      let srcTag = case fdLookup src st of
            Just (FdOpen t) -> t
            _               -> FdRegular
      Right (setFd src FdClosed (setFd dst (FdOpen srcTag) st))

checkStepFdSwap :: Fd -> Fd -> FdState -> Either Text FdState
checkStepFdSwap a b st = do
  rejectClosed "fd.swap" a st
  rejectClosed "fd.swap" b st
  if a == b
    then Right st
    else
      let tagA = case fdLookup a st of Just (FdOpen t) -> t; _ -> FdRegular
          tagB = case fdLookup b st of Just (FdOpen t) -> t; _ -> FdRegular
      in Right (setFd a (FdOpen tagB) (setFd b (FdOpen tagA) st))

checkStepFdClose :: Fd -> FdState -> Either Text FdState
checkStepFdClose fd st = case fdLookup fd st of
  Just (FdOpen FdLocked) ->
    Left ("typestate error: 'fd.close' would release locked fd " <> fdNumText fd)
  _ -> Right (setFd fd FdClosed st)

checkStepFdCloseFrom :: Fd -> FdState -> Either Text FdState
checkStepFdCloseFrom start st =
  let conflicts =
        [ (fd, tag)
        | (fd, FdOpen tag) <- Map.toAscList (fdMap st)
        , fd >= start
        , isProtectedFd fd tag
        ]
  in case conflicts of
       ((fd, tag) : _) ->
         Left $
           "typestate error: 'fd.close " <> fdNumText start <> "..' would close protected "
             <> fdTagLabel tag <> " fd " <> fdNumText fd
       [] ->
         let kept = Map.filterWithKey (\fd _ -> fd < start) (fdMap st)
             cf'  = Just (maybe start (min start) (fdClosedFrom st))
         in Right FdState { fdMap = kept, fdClosedFrom = cf' }

checkStepFdHeredoc :: Fd -> FdState -> Either Text FdState
checkStepFdHeredoc fd st = do
  rejectOverwrite "fd.heredoc" fd st
  Right (setFd fd (FdOpen FdSealed) st)

checkStepFdLock :: Fd -> FdState -> Either Text FdState
checkStepFdLock fd st = do
  rejectClosed "fd.lock" fd st
  Right (setFd fd (FdOpen FdLocked) st)

checkStepFdListenTcp :: Fd -> Int -> Typestate -> Either Text Typestate
checkStepFdListenTcp fd port ts = do
  let sec = tsSec ts
  if secNetDenied sec
    then Left "typestate error: 'fd.listen_tcp' cannot appear after 'sec.landlock { net none }' (pre-bind sockets before locking down networking)"
    else if port > 0 && port < 1024 && (secPriv sec == PrivUnpriv || secCapsDropped sec) && not (secKeptNetBind sec) && not (secHasNetNs sec)
      then Left "typestate error: 'fd.listen_tcp' on privileged port <1024 cannot appear after 'sec.uidgid' or 'sec.cap_drop' (bind before dropping privileges or keep NET_BIND_SERVICE)"
      else do
        rejectOverwrite "fd.listen_tcp" fd (tsFd ts)
        Right ts { tsFd = setFd fd (FdOpen FdSocket) (tsFd ts) }

checkStepFdListenUnix :: Fd -> FdState -> Either Text FdState
checkStepFdListenUnix fd st = do
  rejectOverwrite "fd.listen_unix" fd st
  Right (setFd fd (FdOpen FdSocket) st)

-- ---------------------------------------------------------------------------
-- Checked security transitions

stepNoNewPrivs :: SecState -> SecState
stepNoNewPrivs sec = sec { secNoNewPrivs = True }

checkStepLandlock :: [LandlockRule a] -> SecState -> Either Text SecState
checkStepLandlock rules sec
  | not (secNoNewPrivs sec) =
      Left "typestate error: 'sec.landlock' requires 'sec.no_new_privs' first"
  | null rules =
      Left "'sec.landlock' requires at least one rule"
  | otherwise =
      let hasNetNone = any (\case LLNetNone -> True; _ -> False) rules
          hasTcpBind = any (\case LLNet LLBindTcp _ -> True; _ -> False) rules
      in Right sec
           { secLandlocked = True
           , secNetDenied  = secNetDenied sec || (hasNetNone && not hasTcpBind)
           }

stepUidGid :: SecState -> SecState
stepUidGid sec = sec { secPriv = PrivUnpriv, secUserNsCaps = False }

checkStepCapDrop :: [Cap] -> SecState -> Either Text SecState
checkStepCapDrop keep sec
  | secPriv sec == PrivUnpriv && not (secUserNsCaps sec) =
      Left "typestate error: 'sec.cap_drop' cannot appear after 'sec.uidgid'"
  | otherwise =
      Right sec
        { secKeptNetBind = (secPriv sec == PrivNormal || secHasNetNs sec) && (CapNetBindService `elem` keep)
        , secUserNsCaps  = False
        , secCapsDropped = CapSysAdmin `notElem` keep
        }

checkStepSeccomp :: SeccompSpec a -> SecState -> Either Text SecState
checkStepSeccomp spec sec
  | not (secNoNewPrivs sec) =
      Left "typestate error: 'sec.seccomp' requires 'sec.no_new_privs' first"
  | otherwise = do
      case spec of
        SeccompComposed Nothing [] ->
          Left "'sec.seccomp' requires a profile or at least one denied syscall in 'deny=[...]'"
        SeccompComposed _ ds ->
          case filter (\s -> not (Set.member s knownSeccompSyscalls)) ds of
            (bad : _) -> Left ("unknown seccomp syscall '" <> bad <> "'")
            []        -> Right ()
        _ -> Right ()
      let denied = maybe Set.empty id (seccompDeniedSyscalls spec)
          blocksMount =
            any (`Set.member` denied) ["mount", "pivot_root", "open_tree", "move_mount"]
          blocksUnshare =
            any (`Set.member` denied) ["unshare", "setns"]
      Right sec
        { secSeccomped      = True
        , secMountBlocked   = secMountBlocked sec || blocksMount
        , secUnshareBlocked = secUnshareBlocked sec || blocksUnshare
        }

checkStepUnshare :: [NsKind] -> SecState -> Either Text SecState
checkStepUnshare nss sec
  | secUnshareBlocked sec =
      Left "typestate error: 'ns.unshare' cannot appear after 'sec.seccomp profile=hardened' (which denies unshare/setns syscalls)"
  | (secPriv sec == PrivUnpriv || secCapsDropped sec) && not (secUserNsCaps sec) && NsUser `notElem` nss =
      Left "typestate error: unprivileged 'ns.unshare' requires including 'user' namespace"
  | otherwise =
      let enteredUser = NsUser `elem` nss
      in Right sec
           { secHasUtsNs    = secHasUtsNs sec || (NsUts `elem` nss)
           , secHasMountNs  = secHasMountNs sec || (NsMount `elem` nss)
           , secHasNetNs    = secHasNetNs sec || (NsNet `elem` nss)
           , secHasPidNs    = secHasPidNs sec || (NsPid `elem` nss)
           , secUserNsCaps  = if enteredUser then True else secUserNsCaps sec
           , secCapsDropped = if enteredUser then False else secCapsDropped sec
           }

checkStepHostname :: SecState -> Either Text SecState
checkStepHostname sec
  | secPriv sec == PrivUnpriv && not (secHasUtsNs sec) =
      Left "typestate error: 'ns.hostname' after 'sec.uidgid' requires 'ns.unshare ... uts'"
  | secCapsDropped sec =
      Left "typestate error: 'ns.hostname' cannot appear after 'sec.cap_drop' without SYS_ADMIN"
  | otherwise = Right sec

checkStepMountOp :: Text -> SecState -> Either Text SecState
checkStepMountOp opName sec
  | not (secHasMountNs sec) =
      Left ("typestate error: '" <> opName <> "' requires 'ns.unshare ... mount' first")
  | secMountBlocked sec =
      Left ("typestate error: '" <> opName <> "' cannot appear after 'sec.seccomp profile=hardened' (which denies mount/pivot_root syscalls)")
  | secCapsDropped sec =
      Left ("typestate error: '" <> opName <> "' cannot appear after 'sec.cap_drop' without SYS_ADMIN")
  | otherwise = Right sec

checkStepMountProc :: SecState -> Either Text SecState
checkStepMountProc sec
  | not (secHasMountNs sec) || not (secHasPidNs sec) =
      Left "typestate error: 'ns.proc' requires 'ns.unshare ... pid mount' first"
  | secMountBlocked sec =
      Left "typestate error: 'ns.proc' cannot appear after 'sec.seccomp profile=hardened' (which denies mount syscalls)"
  | secCapsDropped sec =
      Left "typestate error: 'ns.proc' cannot appear after 'sec.cap_drop' without SYS_ADMIN"
  | otherwise = Right sec

checkStepMountSymlink :: SecState -> Either Text SecState
checkStepMountSymlink sec
  | not (secHasMountNs sec) =
      Left "typestate error: 'ns.symlink' requires 'ns.unshare ... mount' first"
  | otherwise = Right sec
