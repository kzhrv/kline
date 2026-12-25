-- | Pure, deterministic mock-OS backend for @kline@.
--
-- Simulates POSIX fork isolation (child mutations to @cwd@, @env@, @umask@,
-- and @fds@ do not leak back to the parent, whereas 'splice' mutates the
-- parent continuation directly) so continuation laws and scripts can be
-- unit-tested in microseconds without touching real syscalls.
module Kline.Backend.Sim
  ( MockOS (..)
  , SimMount (..)
  , SimHandler
  , Sim (..)
  , defaultMockOS
  , defaultHandlers
  , runSim
  ) where

import Control.Monad.State.Strict (State, get, gets, modify', put, runState)
import Data.ByteString qualified as BS
import Data.List (sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word64)
import System.Posix.Types (Fd (..), FileMode)

import Kline.Algebra
import Kline.Backend.Posix (matchGlob)
import Kline.Cont (Closed)
import Kline.Types
import Kline.Typestate

-- | Virtual command handler: takes argv (excluding prog name) and current
-- 'MockOS', returning @(exitCode, stdoutText, updatedOS)@.
type SimHandler = [Text] -> MockOS -> (Int, Text, MockOS)

data SimMount
  = SimTmpfs !Text !(Maybe Word64)
  | SimBind !Text !Text !Bool -- ^ src, dst, readonly?
  | SimSymlink !Text !Text    -- ^ target, linkpath
  | SimPivotRoot !Text        -- ^ newRoot
  | SimRemountRo !Text        -- ^ target
  | SimProc !Text             -- ^ target private procfs
  deriving (Eq, Show)

data MockOS = MockOS
  { simCwd         :: !Text
  , simUmask       :: !FileMode
  , simEnv         :: !(Map Text Text)
  , simFds         :: !(Map Fd Text)
  , simStdin       :: !Text
  , simStdout      :: !Text
  , simFiles       :: !(Map Text Text)
  , simDirs        :: !(Set Text)
  , simArgs        :: ![Text]
  , simPid         :: !Int
  , simNextPid     :: !Int
  , simLog         :: ![Text]
  , simChainPrefix :: ![Text]
  , simNoNewPrivs  :: !Bool
  , simSubreaper   :: !Bool
  , simPdeathsig   :: !(Maybe Sig)
  , simRlimits     :: !(Map RlimitKind Word64)
  , simLandlock    :: ![[LandlockRule Text]]
  , simLockedFds   :: !(Map Fd LockMode)
  , simUidGid      :: !(Maybe (Text, Text))
  , simKeptCaps    :: !(Maybe [Cap])
  , simSeccomp     :: ![SeccompSpec Text]
  , simNamespaces  :: ![NsKind]
  , simHostname    :: !Text
  , simMounts      :: ![SimMount]
  , simCgroup      :: !(Maybe Text)
  , simCgroupKills :: ![Text]
  , simSecState    :: !SecState
  , simMaxSteps    :: !(Maybe Int)
  , simSteps       :: !Int
  , simBudgetHit   :: !Bool
  , simHandlers    :: !(Map Text SimHandler)
  }

defaultHandlers :: Map Text SimHandler
defaultHandlers = Map.fromList
  [ ("true",  \_ st -> (0, "", st))
  , ("false", \_ st -> (1, "", st))
  , ("echo",  \args st -> (0, T.intercalate " " args <> "\n", st))
  , ("printf", \args st -> (0, T.concat args, st))
  , ("cat",   \_ st -> (0, simStdin st, st))
  , ("pwd",   \_ st -> (0, simCwd st <> "\n", st))
  , ("env",   \_ st ->
      let ls = [k <> "=" <> v | (k, v) <- Map.toAscList (simEnv st)]
      in (0, T.unlines ls, st))
  , ("test",  \args st -> case args of
      [a, "=", b]  -> (if a == b then 0 else 1, "", st)
      [a, "!=", b] -> (if a /= b then 0 else 1, "", st)
      ["-n", a]    -> (if not (T.null a) then 0 else 1, "", st)
      ["-z", a]    -> (if T.null a then 0 else 1, "", st)
      ["-f", p]    -> (if Map.member p (simFiles st) then 0 else 1, "", st)
      _            -> (2, "", st))
  , ("grep",  \args st -> case args of
      [pat] ->
        let matched = filter (T.isInfixOf pat) (T.lines (simStdin st))
        in (if null matched then 1 else 0, T.unlines matched, st)
      _ -> (2, "", st))
  ]

defaultMockOS :: MockOS
defaultMockOS = MockOS
  { simCwd         = "/"
  , simUmask       = 0o022
  , simEnv         = Map.empty
  , simFds         = Map.fromList [(Fd 0, "<stdin>"), (Fd 1, "<stdout>"), (Fd 2, "<stderr>")]
  , simStdin       = ""
  , simStdout      = ""
  , simFiles       = Map.empty
  , simDirs        = Set.singleton "/"
  , simArgs        = []
  , simPid         = 100
  , simNextPid     = 101
  , simLog         = []
  , simChainPrefix = []
  , simNoNewPrivs  = False
  , simSubreaper   = False
  , simPdeathsig   = Nothing
  , simRlimits     = Map.empty
  , simLandlock    = []
  , simLockedFds   = Map.empty
  , simUidGid      = Nothing
  , simKeptCaps    = Nothing
  , simSeccomp     = []
  , simNamespaces  = []
  , simHostname    = "simhost"
  , simMounts      = []
  , simCgroup      = Nothing
  , simCgroupKills = []
  , simSecState    = initialSecState
  , simMaxSteps    = Just 10000
  , simSteps       = 0
  , simBudgetHit   = False
  , simHandlers    = defaultHandlers
  }

newtype Sim = Sim { unSim :: State MockOS Int }

runSim :: MockOS -> Closed Sim -> (Int, MockOS)
runSim os (Sim st) = runState st os

consumeSimStep :: State MockOS Bool
consumeSimStep = do
  st <- get
  let next = simSteps st + 1
  case simMaxSteps st of
    Just lim | next > lim -> do
      put st { simSteps = next, simBudgetHit = True }
      pure False
    _ -> do
      put st { simSteps = next }
      pure True

-- | Run a sub-computation in a POSIX-isolated child: cwd/env/umask/fds/stdin
-- mutations stay local to the child, while virtual files, pid counter, trace
-- log, step count, and (optionally) stdout propagate back.
forkSim :: Bool -> Sim -> State MockOS (Int, Text)
forkSim captureOut (Sim child) = do
  ok <- consumeSimStep
  if not ok
    then pure (124, "")
    else do
      parent <- get
      let childPid = simNextPid parent
          childInit = parent
            { simPid         = childPid
            , simNextPid     = childPid + 1
            , simStdout      = ""
            , simChainPrefix = []
            }
          (code, childEnd) = runState child childInit
          parent' = parent
            { simNextPid     = simNextPid childEnd
            , simFiles       = simFiles childEnd
            , simDirs        = simDirs childEnd
            , simLog         = simLog childEnd
            , simCgroupKills = simCgroupKills childEnd
            , simSteps       = simSteps childEnd
            , simBudgetHit   = simBudgetHit parent || simBudgetHit childEnd
            , simStdout      = if captureOut then simStdout parent else simStdout parent <> simStdout childEnd
            }
      put parent'
      pure (code, simStdout childEnd)

evalCondSim :: Cond Sim (Val Sim) -> State MockOS Bool
evalCondSim (CondBlock sub) = do
  (code, _) <- forkSim False sub
  pure (code == 0)
evalCondSim (CondEq (SimVal a) (SimVal b))  = pure (a == b)
evalCondSim (CondNeq (SimVal a) (SimVal b)) = pure (a /= b)
evalCondSim (CondExists (SimVal p)) = gets (simPathExists p)
evalCondSim (CondIsFile (SimVal p)) = gets (simPathIsFile p)
evalCondSim (CondIsDir (SimVal p))  = gets (simPathIsDir p)
evalCondSim (CondNot c)   = not <$> evalCondSim c

normSimPath :: Text -> Text -> Text
normSimPath cwdDir raw =
  let combined =
        if "/" `T.isPrefixOf` raw
          then raw
          else ensureSlash cwdDir <> raw
      segs = resolve [] (filter (not . T.null) (T.splitOn "/" combined))
  in "/" <> T.intercalate "/" segs
  where
    resolve acc []             = reverse acc
    resolve acc ("." : rest)   = resolve acc rest
    resolve [] (".." : rest)   = resolve [] rest
    resolve (_ : xs) (".." : r) = resolve xs r
    resolve acc (s : rest)     = resolve (s : acc) rest

simAncestors :: Text -> [Text]
simAncestors p =
  let segs = filter (not . T.null) (T.splitOn "/" p)
  in "/" : go "" segs
  where
    go _ [] = []
    go acc (s : ss) =
      let next = acc <> "/" <> s
      in next : go next ss

simParentDir :: Text -> Text
simParentDir p =
  let segs = filter (not . T.null) (T.splitOn "/" p)
  in case segs of
       []  -> "/"
       [_] -> "/"
       _   -> "/" <> T.intercalate "/" (init segs)

simPathIsFile :: Text -> MockOS -> Bool
simPathIsFile p st =
  let np = normSimPath (simCwd st) p
  in Map.member np (simFiles st) || Map.member p (simFiles st)

simPathIsDir :: Text -> MockOS -> Bool
simPathIsDir p st =
  let np  = normSimPath (simCwd st) p
      pfx = ensureSlash np
  in np == "/"
       || Set.member np (simDirs st)
       || any (T.isPrefixOf pfx) (Map.keys (simFiles st))
       || any (T.isPrefixOf pfx) (Set.toList (simDirs st))

simPathExists :: Text -> MockOS -> Bool
simPathExists p st = simPathIsFile p st || simPathIsDir p st

expandArgsSim :: [Arg (Val Sim) (ListVal Sim)] -> [Text]
expandArgsSim = concatMap \case
  ArgVal (SimVal v)      -> [v]
  ArgSplice (SimList vs) -> vs

chompOne :: Text -> Text
chompOne t = maybe t id (T.stripSuffix "\n" t)

pickArm :: Eq k => k -> [([k], a)] -> a -> a
pickArm _      []                  def = def
pickArm target ((ks, body) : rest) def
  | target `elem` ks = body
  | otherwise        = pickArm target rest def

parseEnvLines :: Text -> [(Text, Text)]
parseEnvLines = catMaybes . map parseLine . T.lines
  where
    parseLine raw =
      let line = T.strip raw
      in if T.null line || T.isPrefixOf "#" line
           then Nothing
           else case T.breakOn "=" line of
             (k, rest)
               | T.null rest -> Nothing
               | otherwise   -> Just (T.strip k, T.strip (T.drop 1 rest))

landlockAllowsPath :: OpenMode -> Text -> [[LandlockRule Text]] -> Bool
landlockAllowsPath mode path = all layerAllows
  where
    needsWrite = case mode of
      OpenRead -> False
      _        -> True
    layerAllows rules =
      let fsRules = [(acc, p) | LLPath acc p <- rules]
      in null fsRules || any matches fsRules
    matches (acc, root) =
      let under = path == root || T.isPrefixOf (ensureSlash root) path
          okAcc = not needsWrite || acc `elem` [LLReadWrite, LLReadWriteExec]
      in under && okAcc

ensureSlash :: Text -> Text
ensureSlash r = if T.isSuffixOf "/" r then r else r <> "/"

-- | Replay simulated mount transitions (including @pivot_root@ re-rooting and
-- @remount_ro@) into an active mount table and determine whether @path@ falls
-- under a read-only mount via longest-prefix matching (mirroring Linux VFS).
simPathReadOnly :: Text -> [SimMount] -> Bool
simPathReadOnly path mounts =
  let table = foldl applyMount Map.empty mounts
      matches =
        [ (T.length mp, isRo)
        | (mp, isRo) <- Map.toList table
        , path == mp || T.isPrefixOf (ensureSlash mp) path
        ]
  in case matches of
       [] -> False
       _  -> snd (foldl1 (\a b -> if fst b > fst a then b else a) matches)
  where
    applyMount tbl = \case
      SimTmpfs tgt _ ->
        let pfx = ensureSlash tgt
            cleared = Map.filterWithKey (\k _ -> k /= tgt && not (T.isPrefixOf pfx k)) tbl
        in Map.insert tgt False cleared
      SimBind _ dst ro ->
        Map.insert dst ro tbl
      SimSymlink _ _ ->
        tbl
      SimPivotRoot nr ->
        let pfx = ensureSlash nr
            rerooted = Map.fromList $
              [ ("/", ro) | Just ro <- [Map.lookup nr tbl] ] ++
              [ ("/" <> T.drop (T.length pfx) k, ro)
              | (k, ro) <- Map.toList tbl
              , T.isPrefixOf pfx k
              ]
        in rerooted
      SimRemountRo tgt ->
        Map.insert tgt True tbl
      SimProc tgt ->
        let pfx = ensureSlash tgt
            cleared = Map.filterWithKey (\k _ -> k /= tgt && not (T.isPrefixOf pfx k)) tbl
        in Map.insert tgt False cleared

instance KlineOpen Sim where
  newtype Val Sim     = SimVal { unSimVal :: Text }
  newtype ListVal Sim = SimList { unSimList :: [Text] }

  kLit           = SimVal
  kConcat vs     = SimVal (T.concat (map unSimVal vs))
  kLitList vs    = SimList (map unSimVal vs)
  kConcatList ls = SimList (concatMap unSimList ls)

  kCd (SimVal dir) (Sim k) = Sim $ do
    modify' (\s -> s { simCwd = dir })
    k

  kUmask mode (Sim k) = Sim $ do
    modify' (\s -> s { simUmask = mode })
    k

  kFsMkdir (SimVal path) _mode (Sim k) = Sim $ do
    st <- get
    let np = normSimPath (simCwd st) path
    if simPathReadOnly np (simMounts st) || not (landlockAllowsPath OpenWrite np (simLandlock st))
      then pure 111
      else if Map.member np (simFiles st)
        then pure 111
        else do
          modify' (\s -> s { simDirs = foldr Set.insert (simDirs s) (simAncestors np) })
          k

  kFsWrite (SimVal path) (SimVal content) _mode _atomic (Sim k) = Sim $ do
    st <- get
    let np = normSimPath (simCwd st) path
    if simPathReadOnly np (simMounts st) || not (landlockAllowsPath OpenWrite np (simLandlock st))
      then pure 111
      else do
        let parentD = simParentDir np
        modify' $ \s -> s
          { simFiles = Map.insert np content (simFiles s)
          , simDirs  = foldr Set.insert (simDirs s) (simAncestors parentD)
          }
        k

  kEnvSet name (SimVal val) (Sim k) = Sim $ do
    modify' (\s -> s { simEnv = Map.insert name val (simEnv s) })
    k

  kEnvUnset name (Sim k) = Sim $ do
    modify' (\s -> s { simEnv = Map.delete name (simEnv s) })
    k

  kEnvClear keep (Sim k) = Sim $ do
    modify' (\s -> s { simEnv = Map.filterWithKey (\n _ -> n `elem` keep) (simEnv s) })
    k

  kEnvLoad (SimVal path) optional (Sim k) = Sim $ do
    mf <- gets (Map.lookup path . simFiles)
    case mf of
      Nothing
        | optional  -> k
        | otherwise -> pure 111
      Just txt -> do
        let pairs = parseEnvLines txt
        modify' (\s -> s { simEnv = foldr (uncurry Map.insert) (simEnv s) pairs })
        k

  kFdOpen fd mode _opts (SimVal path) (Sim k) = Sim $ do
    ll <- gets simLandlock
    ms <- gets simMounts
    let roBlocked = case mode of
          OpenRead -> False
          _        -> simPathReadOnly path ms
    if roBlocked || not (landlockAllowsPath mode path ll)
      then pure 111
      else case mode of
        OpenRead -> do
          mf <- gets (Map.lookup path . simFiles)
          case mf of
            Nothing  -> pure 111
            Just txt -> do
              modify' $ \s -> s
                { simFds   = Map.insert fd path (simFds s)
                , simStdin = if fd == Fd 0 then txt else simStdin s
                }
              k
        _ -> do
          modify' (\s -> s { simFds = Map.insert fd path (simFds s) })
          k

  kFdCopy dst src (Sim k) = Sim $ do
    mfd <- gets (Map.lookup src . simFds)
    case mfd of
      Nothing -> pure 111
      Just t  -> do
        modify' (\s -> s { simFds = Map.insert dst t (simFds s) })
        k

  kFdMove dst src (Sim k) = Sim $ do
    mfd <- gets (Map.lookup src . simFds)
    case mfd of
      Nothing -> pure 111
      Just t  -> do
        modify' (\s -> s { simFds = Map.insert dst t (Map.delete src (simFds s)) })
        k

  kFdSwap a b (Sim k) = Sim $ do
    ma <- gets (Map.lookup a . simFds)
    mb <- gets (Map.lookup b . simFds)
    case (ma, mb) of
      (Just ta, Just tb) -> do
        modify' (\s -> s { simFds = Map.insert a tb (Map.insert b ta (simFds s)) })
        k
      _ -> pure 111

  kFdClose fd (Sim k) = Sim $ do
    modify' (\s -> s { simFds = Map.delete fd (simFds s) })
    k

  kFdCloseFrom fd (Sim k) = Sim $ do
    modify' (\s -> s { simFds = Map.filterWithKey (\n _ -> n < fd) (simFds s) })
    k

  kFdHeredoc fd (SimVal txt) (Sim k) = Sim $ do
    modify' $ \s -> s
      { simFds   = Map.insert fd "<memfd:sealed>" (simFds s)
      , simStdin = if fd == Fd 0 then txt else simStdin s
      }
    k

  kFdLock fd mode _nb (Sim k) = Sim $ do
    modify' (\s -> s { simLockedFds = Map.insert fd mode (simLockedFds s) })
    k

  kFdListenTcp fd (SimVal host) port _backlog (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepFdListenTcp fd port (Typestate sec initialFdState) of
      Left _ -> pure 111
      Right _ -> do
        let label = "tcp://" <> host <> ":" <> T.pack (show port)
        modify' (\s -> s { simFds = Map.insert fd label (simFds s) })
        k

  kFdListenUnix fd (SimVal path) _backlog (Sim k) = Sim $ do
    modify' (\s -> s { simFds = Map.insert fd ("unix://" <> path) (simFds s) })
    k

  kNoNewPrivs (Sim k) = Sim $ do
    modify' (\s -> s { simNoNewPrivs = True, simSecState = stepNoNewPrivs (simSecState s) })
    k

  kLandlock rules (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepLandlock rules sec of
      Left _ -> pure 111
      Right sec' -> do
        let resolved = map (fmap unSimVal) rules
        modify' (\s -> s { simLandlock = simLandlock s ++ [resolved], simSecState = sec' })
        k

  kRlimit lims (Sim k) = Sim $ do
    modify' (\s -> s { simRlimits = foldr (uncurry Map.insert) (simRlimits s) lims })
    k

  kUidGid (SimVal u) (SimVal g) (Sim k) = Sim $ do
    modify' (\s -> s { simUidGid = Just (u, g), simSecState = stepUidGid (simSecState s) })
    k

  kCapDrop keep (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepCapDrop keep sec of
      Left _ -> pure 111
      Right sec' -> do
        modify' (\s -> s { simKeptCaps = Just keep, simSecState = sec' })
        k

  kSeccomp spec (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepSeccomp spec sec of
      Left _ -> pure 111
      Right sec' -> do
        modify' (\s -> s { simSeccomp = simSeccomp s ++ [fmap unSimVal spec], simSecState = sec' })
        k

  kUnshare nss _mapRoot (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepUnshare nss sec of
      Left _ -> pure 111
      Right sec' -> do
        modify' $ \s -> s
          { simNamespaces = simNamespaces s ++ nss
          , simSecState   = sec'
          , simPid        = if NsPid `elem` nss then 1 else simPid s
          }
        k

  kHostname (SimVal h) (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepHostname sec of
      Left _ -> pure 111
      Right _ -> do
        modify' (\s -> s { simHostname = h })
        k

  kMountTmpfs (SimVal target) msz (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepMountOp "ns.tmpfs" sec of
      Left _ -> pure 111
      Right _ -> do
        let pfx = ensureSlash target
        modify' $ \s -> s
          { simMounts = simMounts s ++ [SimTmpfs target msz]
          , simFiles  = Map.filterWithKey (\p _ -> p /= target && not (T.isPrefixOf pfx p)) (simFiles s)
          , simDirs   = Set.insert target (Set.filter (\p -> p /= target && not (T.isPrefixOf pfx p)) (simDirs s))
          }
        k

  kMountBind (SimVal src) (SimVal dst) ro (Sim k) = Sim $ do
    sec <- gets simSecState
    let opName = if ro then "ns.bind_ro" else "ns.bind_rw"
    case checkStepMountOp opName sec of
      Left _ -> pure 111
      Right _ -> do
        let srcPfx = ensureSlash src
            dstPfx = ensureSlash dst
        modify' $ \s ->
          let mapped = Map.fromList $
                [ (dst, content)
                | Just content <- [Map.lookup src (simFiles s)]
                ] ++
                [ (dstPfx <> T.drop (T.length srcPfx) p, content)
                | (p, content) <- Map.toList (simFiles s)
                , T.isPrefixOf srcPfx p
                ]
              mappedDirs = Set.fromList $
                [ dst | Set.member src (simDirs s) ] ++
                [ dstPfx <> T.drop (T.length srcPfx) d
                | d <- Set.toList (simDirs s)
                , T.isPrefixOf srcPfx d
                ]
          in s
            { simMounts = simMounts s ++ [SimBind src dst ro]
            , simFiles  = Map.union mapped (simFiles s)
            , simDirs   = Set.union mappedDirs (simDirs s)
            }
        k

  kMountSymlink (SimVal target) (SimVal linkpath) (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepMountSymlink sec of
      Left _ -> pure 111
      Right _ -> do
        modify' (\s -> s { simMounts = simMounts s ++ [SimSymlink target linkpath] })
        k

  kPivotRoot (SimVal newRoot) (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepMountOp "ns.pivot_root" sec of
      Left _ -> pure 111
      Right _ -> do
        let rootPfx = ensureSlash newRoot
        modify' $ \s ->
          let rerooted = Map.fromList
                [ ("/" <> T.drop (T.length rootPfx) p, content)
                | (p, content) <- Map.toList (simFiles s)
                , T.isPrefixOf rootPfx p
                ]
              rerootedDirs = Set.insert "/" $ Set.fromList
                [ "/" <> T.drop (T.length rootPfx) d
                | d <- Set.toList (simDirs s)
                , T.isPrefixOf rootPfx d
                ]
          in s
            { simCwd    = "/"
            , simMounts = simMounts s ++ [SimPivotRoot newRoot]
            , simFiles  = rerooted
            , simDirs   = rerootedDirs
            }
        k

  kMountRemountRo (SimVal target) (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepMountOp "ns.remount_ro" sec of
      Left _ -> pure 111
      Right _ -> do
        modify' (\s -> s { simMounts = simMounts s ++ [SimRemountRo target] })
        k

  kMountProc (SimVal target) (Sim k) = Sim $ do
    sec <- gets simSecState
    case checkStepMountProc sec of
      Left _ -> pure 111
      Right _ -> do
        let pfx = ensureSlash target
        modify' $ \s -> s
          { simMounts = simMounts s ++ [SimProc target]
          , simFiles  = Map.filterWithKey (\p _ -> p /= target && not (T.isPrefixOf pfx p)) (simFiles s)
          }
        k

  kPdeathsig sig (Sim k) = Sim $ do
    modify' (\s -> s { simPdeathsig = Just sig })
    k

  kSubreaper (Sim k) = Sim $ do
    modify' (\s -> s { simSubreaper = True })
    k

  kCgroupEnter (SimVal dir) (Sim k) = Sim $ do
    modify' (\s -> s { simCgroup = Just dir })
    k

  kCgroupKill (SimVal dir) (Sim k) = Sim $ do
    modify' (\s -> s { simCgroupKills = simCgroupKills s ++ [dir] })
    k

  kEnvGet name mdef doTake k = Sim $ do
    mv <- gets (Map.lookup name . simEnv)
    if doTake
      then modify' (\s -> s { simEnv = Map.delete name (simEnv s) })
      else pure ()
    case mv of
      Just v  -> unSim (k (SimVal v))
      Nothing -> case mdef of
        Just d  -> unSim (k d)
        Nothing -> pure 100

  kCapture sub opts k = Sim $ do
    (code, out) <- forkSim True sub
    let effCap = case capMaxBytes opts of
          Nothing              -> Just defaultCaptureMaxBytes
          Just n | n == maxBound -> Nothing
                 | otherwise     -> Just n
        outBytes = fromIntegral (BS.length (TE.encodeUtf8 out)) :: Word64
    case effCap of
      Just lim | outBytes > lim -> pure 100
      _ ->
        if code /= 0 && not (capAllowFail opts)
          then pure code
          else
            let val = if capChomp opts then chompOne out else out
            in unSim (k (SimVal val))

  kReadStdin chomp k = Sim $ do
    raw <- gets simStdin
    unSim (k (SimVal (if chomp then chompOne raw else raw)))

  kGlob (SimVal pat) allowEmpty k = Sim $ do
    files <- gets (Map.keys . simFiles)
    let matches = sort (filter (matchGlob (T.unpack pat) . T.unpack) files)
    if null matches && not allowEmpty
      then pure 100
      else unSim (k (SimList matches))

  kSplit (SimVal delim) (SimVal val) k = Sim $
    let parts
          | T.null val   = []
          | T.null delim = map T.singleton (T.unpack val)
          | otherwise    = T.splitOn delim val
    in unSim (k (SimList parts))

  kCwd k  = Sim (gets simCwd >>= unSim . k . SimVal)
  kPid k  = Sim (gets (T.pack . show . simPid) >>= unSim . k . SimVal)
  kArgs k = Sim (gets simArgs >>= unSim . k . SimList)

  kGuard negated sub (Sim k) = Sim $ do
    (code, _) <- forkSim False sub
    let ok = if negated then code /= 0 else code == 0
    if ok then k else pure (if negated then 1 else code)

  kTry sub k = Sim $ do
    (code, _) <- forkSim False sub
    unSim (k (SimVal (T.pack (show code))))

  kBranch cond thn els k = Sim $ do
    b <- evalCondSim cond
    (code, _) <- forkSim False (if b then thn else els)
    unSim (k (SimVal (T.pack (show code))))

  kSplice cond thn els k = Sim $ do
    b <- evalCondSim cond
    unSim ((if b then thn else els) k)

  kMatch (SimVal scrut) arms def k = Sim $ do
    let chosen = pickArm scrut [(map unSimVal ps, b) | (ps, b) <- arms] def
    (code, _) <- forkSim False chosen
    unSim (k (SimVal (T.pack (show code))))

  kSpliceMatch (SimVal scrut) arms def k = Sim $
    let chosen = pickArm scrut [(map unSimVal ps, f) | (ps, f) <- arms] def
    in unSim (chosen k)

  kPipe producer k = Sim $ do
    (_, prodOut) <- forkSim True producer
    pidNum <- gets simNextPid
    modify' (\s -> s { simStdin = prodOut })
    unSim (k (SimVal (T.pack (show (pidNum - 1)))))

  kSpawn sub k = Sim $ do
    pidNum <- gets simNextPid
    _ <- forkSim False sub
    unSim (k (SimVal (T.pack (show pidNum))))

  kWait _pid k = Sim (unSim (k (SimVal "0")))

  kEach _mJobs (SimList xs) k = Sim (go xs)
    where
      go [] = pure 0
      go (v : vs) = do
        (code, _) <- forkSim False (k (SimVal v))
        if code /= 0 then pure code else go vs

  kEachLine (SimVal delim) k = Sim $ do
    raw <- gets simStdin
    let trimmed = maybe raw id (T.stripSuffix delim raw)
        items
          | T.null raw   = []
          | T.null delim = [raw]
          | otherwise    = T.splitOn delim trimmed
    go items
    where
      go [] = pure 0
      go (v : vs) = do
        (code, _) <- forkSim False (k (SimVal v))
        if code /= 0 then pure code else go vs

  kDefer cleanup k = Sim $ do
    (code, _)  <- forkSim False k
    (ccode, _) <- forkSim False cleanup
    pure (if code /= 0 then code else ccode)

  kTimeout _ms _sig sub (Sim k) = Sim $ do
    (code, _) <- forkSim False sub
    if code == 0 then k else pure code

  kTryExec sub k = Sim $ do
    st0 <- get
    code <- unSim sub
    if code == 127
      then put st0 >> unSim k
      else pure code

  kChain (SimVal prog) args (Sim k) = Sim $ do
    let added = prog : expandArgsSim args
    modify' (\s -> s { simChainPrefix = simChainPrefix s ++ added })
    k

instance KlineTerm Sim where
  kExec (SimVal prog) args = Sim $ do
    st <- get
    let full = simChainPrefix st ++ (prog : expandArgsSim args)
    case full of
      [] -> pure 0
      (p : rest) -> do
        let traceEntry = T.unwords (p : rest)
        case Map.lookup p (simHandlers st) of
          Nothing -> pure 127
          Just handler -> do
            let (code, out, st1) = handler rest st { simLog = simLog st ++ [traceEntry] }
            case Map.lookup (Fd 1) (simFds st1) of
              Just target | target /= "<stdout>" ->
                put st1 { simFiles = Map.insertWith (flip (<>)) target out (simFiles st1) }
              _ ->
                put st1 { simStdout = simStdout st1 <> out }
            pure code

  kExit code = Sim (pure code)

  kOrElse a b = Sim $ do
    (code, _) <- forkSim False a
    if code == 0 then pure 0 else unSim b

  kBranchTail cond thn els = Sim $ do
    b <- evalCondSim cond
    unSim (if b then thn else els)

  kMatchTail (SimVal scrut) arms def = Sim $
    let chosen = pickArm scrut [(map unSimVal ps, b) | (ps, b) <- arms] def
    in unSim chosen

  kRepeatWhile mMax okCodes sub = Sim (go 1)
    where
      go iters = do
        (code, _) <- forkSim False sub
        hit <- gets simBudgetHit
        if hit
          then pure 124
          else if code `elem` okCodes && maybe True (iters <) mMax
            then go (iters + 1)
            else pure code

  kTimeoutTail _ms _sig sub = Sim $ do
    (code, _) <- forkSim False sub
    pure code
