-- | Lower a statically checked @.kl@ script directly into the phase-indexed
-- @Kline@ continuation monad.
--
-- Notice that 'lowerPrefix' produces @Prefix r@ (@Kline 'Open r ()@), so GHC
-- itself verifies that lowered @splice@ branches and @env:*@ hooks can never
-- emit undelimited terminal @exec@/@exit@ operations (while still permitting
-- delimited child blocks such as @guard@/@capture@/@defer@ via 'KlineTerm').
module Kline.Frontend.Lower
  ( LowerEnv (..)
  , emptyLowerEnv
  , putScalar
  , putList
  , lowerScript
  , lowerClosed
  , lowerClosedM
  , lowerWithPrefix
  , lowerOpenSeq
  , lowerPrefix
  , lowerPrefixScript
  , lowerVal
  , lowerList
  , lowerScalarRhs
  , lowerListRhs
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Void (Void)

import Kline.Algebra
import Kline.Cont
import Kline.Frontend.Check
import Kline.Types

data LowerEnv r = LowerEnv
  { leScalars :: !(Map Text (Val r))
  , leLists   :: !(Map Text (ListVal r))
  }

emptyLowerEnv :: LowerEnv r
emptyLowerEnv = LowerEnv Map.empty Map.empty

-- | Lower a checked @.kl@ script into a closed @Kline@ computation for any
-- 'KlineTerm' backend (@Posix@, @Sim@, @Plan@, ...).
lowerScript :: KlineTerm r => CheckedClosed -> Closed r
lowerScript prog = closed $ do
  args <- scriptArgs
  let env0 = emptyLowerEnv { leLists = Map.singleton "args" args }
  lowerClosedM env0 prog

-- | Lower a closed block under an existing lexical environment.
lowerClosed :: KlineTerm r => LowerEnv r -> CheckedClosed -> Closed r
lowerClosed env prog = closed (lowerClosedM env prog)

-- | Lower a prefix sequence followed by a closed command under an existing
-- lexical environment (used by interactive scopes, @:plan@, @:audit@, and @:export@).
lowerWithPrefix :: KlineTerm r => LowerEnv r -> [CheckedOpen] -> CheckedClosed -> Closed r
lowerWithPrefix env0 prefixOps prog = closed $
  lowerOpenSeq env0 prefixOps (\env1 -> lowerClosedM env1 prog)

lowerClosedM :: KlineTerm r => LowerEnv r -> CheckedClosed -> Kline 'Closed r Void
lowerClosedM env (CheckedClosed opens term) =
  lowerOpenSeq env opens (`lowerTerm` term)

-- | Lower an open @K -> K@ sequence strictly inside the @'Open@ phase.
lowerPrefix :: KlineTerm r => LowerEnv r -> [CheckedOpen] -> Prefix r
lowerPrefix env opens = lowerOpenSeq env opens (\_ -> pure ())

-- | Lower a checked open prefix script (such as an @env:*@ hook) directly into
-- a @Prefix r@ with @args@ bound from 'scriptArgs'.
lowerPrefixScript :: KlineTerm r => [CheckedOpen] -> Prefix r
lowerPrefixScript opens = do
  args <- scriptArgs
  let env0 = emptyLowerEnv { leLists = Map.singleton "args" args }
  lowerPrefix env0 opens

-- ---------------------------------------------------------------------------
-- CPS lowering of open sequences (threads lexical bindings forward cleanly)

lowerOpenSeq
  :: KlineTerm r
  => LowerEnv r
  -> [CheckedOpen]
  -> (LowerEnv r -> Kline p r a)
  -> Kline p r a
lowerOpenSeq env [] k = k env
lowerOpenSeq env (op : rest) k = case op of
  OCd v            -> cd (lowerVal env v) >> lowerOpenSeq env rest k
  OUmask m         -> umask m >> lowerOpenSeq env rest k
  OFsMkdir p m     -> fsMkdirMode (lowerVal env p) m >> lowerOpenSeq env rest k
  OFsWrite p v m a -> fsWriteWith (lowerVal env p) (lowerVal env v) m a >> lowerOpenSeq env rest k
  OEnvSet n v      -> envSet n (lowerVal env v) >> lowerOpenSeq env rest k
  OEnvUnset n      -> envUnset n >> lowerOpenSeq env rest k
  OEnvClear ks     -> envClear ks >> lowerOpenSeq env rest k
  OEnvLoad p o     -> envLoad (lowerVal env p) o >> lowerOpenSeq env rest k
  OFdOpen f m o p  -> fdOpen f m o (lowerVal env p) >> lowerOpenSeq env rest k
  OFdCopy d s      -> fdCopy d s >> lowerOpenSeq env rest k
  OFdMove d s      -> fdMove d s >> lowerOpenSeq env rest k
  OFdSwap a b      -> fdSwap a b >> lowerOpenSeq env rest k
  OFdClose f       -> fdClose f >> lowerOpenSeq env rest k
  OFdCloseFrom f   -> fdCloseFrom f >> lowerOpenSeq env rest k
  OFdHeredoc f v   -> fdHeredoc f (lowerVal env v) >> lowerOpenSeq env rest k
  OFdLock f m nb      -> fdLock f m nb >> lowerOpenSeq env rest k
  OFdListenTcp f h p b -> fdListenTcp f (lowerVal env h) p b >> lowerOpenSeq env rest k
  OFdListenUnix f p b -> fdListenUnix f (lowerVal env p) b >> lowerOpenSeq env rest k
  ONoNewPrivs         -> noNewPrivs >> lowerOpenSeq env rest k
  OLandlock rs        -> landlock (map (fmap (lowerVal env)) rs) >> lowerOpenSeq env rest k
  ORlimit ls          -> rlimit ls >> lowerOpenSeq env rest k
  OUidGid u g         -> uidgid (lowerVal env u) (lowerVal env g) >> lowerOpenSeq env rest k
  OCapDrop keep       -> capDrop keep >> lowerOpenSeq env rest k
  OSeccomp spec       -> seccomp (fmap (lowerVal env) spec) >> lowerOpenSeq env rest k
  OUnshare nss mr     -> unshare nss mr >> lowerOpenSeq env rest k
  OHostname h         -> setHostname (lowerVal env h) >> lowerOpenSeq env rest k
  OMountTmpfs t msz   -> mountTmpfs (lowerVal env t) msz >> lowerOpenSeq env rest k
  OMountBind s d ro   -> (if ro then mountBindRo else mountBindRw) (lowerVal env s) (lowerVal env d) >> lowerOpenSeq env rest k
  OMountSymlink t l   -> mountSymlink (lowerVal env t) (lowerVal env l) >> lowerOpenSeq env rest k
  OPivotRoot nr       -> pivotRoot (lowerVal env nr) >> lowerOpenSeq env rest k
  OMountRemountRo t   -> mountRemountRo (lowerVal env t) >> lowerOpenSeq env rest k
  OMountProc t        -> mountProc (lowerVal env t) >> lowerOpenSeq env rest k
  OPdeathsig sig      -> pdeathsig sig >> lowerOpenSeq env rest k
  OSubreaper          -> subreaper >> lowerOpenSeq env rest k
  OCgroupEnter d      -> cgroupEnter (lowerVal env d) >> lowerOpenSeq env rest k
  OCgroupKill d       -> cgroupKill (lowerVal env d) >> lowerOpenSeq env rest k

  OLetScalar name rhs -> do
    val <- lowerScalarRhs env rhs
    lowerOpenSeq (putScalar name val env) rest k

  OLetList name rhs -> do
    lval <- lowerListRhs env rhs
    lowerOpenSeq (putList name lval env) rest k

  OGuard neg sub ->
    (if neg then guardNot else guard) (lowerClosed env sub) >> lowerOpenSeq env rest k

  OTry mname sub -> do
    rc <- tryBlock (lowerClosed env sub)
    lowerOpenSeq (maybe env (\n -> putScalar n rc env) mname) rest k

  OBranch mname cond thn els -> do
    rc <- branch (lowerCond env cond) (lowerClosed env thn) (lowerClosed env els)
    lowerOpenSeq (maybe env (\n -> putScalar n rc env) mname) rest k

  OSplice cond thn els -> do
    splice (lowerCond env cond) (lowerPrefix env thn) (lowerPrefix env els)
    lowerOpenSeq env rest k

  OMatch mname scrut arms def -> do
    rc <- match (lowerVal env scrut) [(map (lowerVal env) ps, lowerClosed env b) | (ps, b) <- arms] (lowerClosed env def)
    lowerOpenSeq (maybe env (\n -> putScalar n rc env) mname) rest k

  OSpliceMatch scrut arms def -> do
    spliceMatch (lowerVal env scrut) [(map (lowerVal env) ps, lowerPrefix env bs) | (ps, bs) <- arms] (lowerPrefix env def)
    lowerOpenSeq env rest k

  OPipe mname prod -> do
    p <- pipe (lowerClosed env prod)
    lowerOpenSeq (maybe env (\n -> putScalar n p env) mname) rest k

  OSpawn mname sub -> do
    p <- spawn (lowerClosed env sub)
    lowerOpenSeq (maybe env (\n -> putScalar n p env) mname) rest k

  OWait mname pidVal -> do
    rc <- waitPid (lowerVal env pidVal)
    lowerOpenSeq (maybe env (\n -> putScalar n rc env) mname) rest k

  OEach mJobs name lst -> do
    let lval = lowerList env lst
    item <- maybe (each lval) (`eachPar` lval) mJobs
    lowerOpenSeq (putScalar name item env) rest k

  OEachLine name delim -> do
    line <- eachLine (lowerVal env delim)
    lowerOpenSeq (putScalar name line env) rest k

  ODefer cleanup ->
    defer (lowerClosed env cleanup) >> lowerOpenSeq env rest k

  OTimeout ms sig body ->
    timeout ms sig (lowerClosed env body) >> lowerOpenSeq env rest k

  OTryExec sub ->
    tryExec (lowerClosed env sub) >> lowerOpenSeq env rest k

  OChain prog args ->
    chain (lowerVal env prog) (map (lowerArg env) args) >> lowerOpenSeq env rest k

-- ---------------------------------------------------------------------------
-- Terminal lowering

lowerTerm :: KlineTerm r => LowerEnv r -> CheckedTerm -> Kline 'Closed r Void
lowerTerm env = \case
  TExec prog args ->
    exec (lowerVal env prog) (map (lowerArg env) args)
  TExit code ->
    exit code
  TOrElse a b ->
    orElse (lowerClosed env a) (lowerClosed env b)
  TBranchTail cond thn els ->
    branchTail (lowerCond env cond) (lowerClosed env thn) (lowerClosed env els)
  TMatchTail scrut arms def ->
    matchTail (lowerVal env scrut) [(map (lowerVal env) ps, lowerClosed env b) | (ps, b) <- arms] (lowerClosed env def)
  TRepeatWhile mMax okCodes sub ->
    case mMax of
      Nothing -> repeatWhile okCodes (lowerClosed env sub)
      Just n  -> repeatWhileMax n okCodes (lowerClosed env sub)
  TPipeAll stages ->
    pipeAll (map (lowerClosed env) stages)
  TForList mJobs var lst body -> do
    let lval = lowerList env lst
    item <- maybe (each lval) (`eachPar` lval) mJobs
    lowerClosedM (putScalar var item env) body
  TForStdin var delim body -> do
    line <- eachLine (lowerVal env delim)
    lowerClosedM (putScalar var line env) body
  TTimeout ms sig body ->
    timeoutTail ms sig (lowerClosed env body)

-- ---------------------------------------------------------------------------
-- RHS, condition, and expression helpers

lowerScalarRhs :: KlineTerm r => LowerEnv r -> CheckedScalarRhs -> Kline p r (Val r)
lowerScalarRhs env = \case
  CRhsVal v                  -> pure (lowerVal env v)
  CRhsEnvGet ev mdef False   -> maybe (envGet ev) (envGetOr ev . lowerVal env) mdef
  CRhsEnvGet ev mdef True    -> envTake ev (lowerVal env <$> mdef)
  CRhsCapture opts body      -> captureWith opts (lowerClosed env body)
  CRhsReadStdin chomp        -> readStdin chomp
  CRhsCwd                    -> cwd
  CRhsPid                    -> pid

lowerListRhs :: KlineOpen r => LowerEnv r -> CheckedListRhs -> Kline p r (ListVal r)
lowerListRhs env = \case
  CRhsList l            -> pure (lowerList env l)
  CRhsGlob pat allowE   -> glob (lowerVal env pat) allowE
  CRhsSplit delim val   -> split (lowerVal env delim) (lowerVal env val)

lowerCond :: KlineTerm r => LowerEnv r -> CheckedCond -> Cond r (Val r)
lowerCond env = \case
  CCondBlock b  -> CondBlock (lowerClosed env b)
  CCondEq a b   -> CondEq (lowerVal env a) (lowerVal env b)
  CCondNeq a b  -> CondNeq (lowerVal env a) (lowerVal env b)
  CCondExists p -> CondExists (lowerVal env p)
  CCondIsFile p -> CondIsFile (lowerVal env p)
  CCondIsDir p  -> CondIsDir (lowerVal env p)
  CCondNot c    -> CondNot (lowerCond env c)

lowerVal :: KlineOpen r => LowerEnv r -> CheckedVal -> Val r
lowerVal env = \case
  CValLit t     -> lit t
  CValVar v     -> Map.findWithDefault (lit "") v (leScalars env)
  CValConcat vs -> concatVals (map (lowerVal env) vs)

lowerList :: KlineOpen r => LowerEnv r -> CheckedList -> ListVal r
lowerList env = \case
  CListLit vs    -> litList (map (lowerVal env) vs)
  CListVar v     -> Map.findWithDefault (litList []) v (leLists env)
  CListConcat ls -> concatLists (map (lowerList env) ls)

lowerArg :: KlineOpen r => LowerEnv r -> CheckedArg -> Arg (Val r) (ListVal r)
lowerArg env = \case
  CArgVal v    -> ArgVal (lowerVal env v)
  CArgSplice l -> ArgSplice (lowerList env l)

putScalar :: Text -> Val r -> LowerEnv r -> LowerEnv r
putScalar k v env = env { leScalars = Map.insert k v (leScalars env) }

putList :: Text -> ListVal r -> LowerEnv r -> LowerEnv r
putList k v env = env { leLists = Map.insert k v (leLists env) }
