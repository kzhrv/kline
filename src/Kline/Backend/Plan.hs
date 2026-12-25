-- | Canonical executable @.kl@ assembly & static dry-run continuation backend
-- for @kline@.
--
-- Symbolically evaluates every 'Cont' binder with deterministic fresh names
-- (@v0@, @v1@, ...) and renders strictly valid, canonical, parseable @.kl@
-- syntax without executing any OS syscalls. The emitted assembly round-trips
-- cleanly through @parseScript >=> checkScript@ (and @parseScript >=> checkModule@
-- for multi-entry 'renderModulePlan' modules), so the inspected/attested plan
-- *is* the executable continuation.
module Kline.Backend.Plan
  ( Plan (..)
  , renderPlan
  , renderModulePlan
  , renderMetaBlock
  , planSha256
  , sha256Hex
  ) where

import Control.Monad.State.Strict (State, evalState, state)
import Data.Bits (rotateR, shiftL, shiftR, xor, (.&.), (.|.))
import Data.ByteString (ByteString)
import Data.ByteString qualified as BS
import Data.Char (isDigit)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Word (Word32, Word64)
import Numeric (showHex, showOct)
import System.Posix.Types (Fd (..))

import Kline.Algebra
import Kline.Cont (Closed)
import Kline.Frontend.Meta (Meta, MetaVal (..))
import Kline.Types

newtype Plan = Plan { unPlan :: State Int [Text] }

-- | Render a closed @kline@ program as canonical, parseable @.kl@ assembly.
renderPlan :: Closed Plan -> Text
renderPlan (Plan m) = T.unlines (evalState m 0)

-- | Compute the deterministic FIPS 180-4 SHA-256 hex digest of a closed
-- @kline@ continuation's canonical plan assembly.
planSha256 :: Closed Plan -> Text
planSha256 = sha256Hex . TE.encodeUtf8 . renderPlan

-- | Pure zero-dependency FIPS 180-4 SHA-256 returning 64 lowercase hex chars.
sha256Hex :: ByteString -> Text
sha256Hex msg =
  let bitLen = fromIntegral (BS.length msg) * 8 :: Word64
      padLen = (55 - (BS.length msg `mod` 64) + 64) `mod` 64
      padded = BS.concat
        [ msg
        , BS.singleton 0x80
        , BS.replicate padLen 0x00
        , BS.pack [fromIntegral (shiftR bitLen s) | s <- [56, 48, 40, 32, 24, 16, 8, 0]]
        ]
      (h0, h1, h2, h3, h4, h5, h6, h7) = goBlocks initH padded
  in T.concat (map hexW32 [h0, h1, h2, h3, h4, h5, h6, h7])
  where
    initH =
      ( 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a
      , 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
      ) :: (Word32, Word32, Word32, Word32, Word32, Word32, Word32, Word32)

    goBlocks !hs bs
      | BS.null bs = hs
      | otherwise  =
          let (blk, rest) = BS.splitAt 64 bs
          in goBlocks (compress hs blk) rest

    word32At :: ByteString -> Int -> Word32
    word32At bs i =
      shiftL (fromIntegral (BS.index bs i)) 24
        .|. shiftL (fromIntegral (BS.index bs (i + 1))) 16
        .|. shiftL (fromIntegral (BS.index bs (i + 2))) 8
        .|. fromIntegral (BS.index bs (i + 3))

    compress (a0, b0, c0, d0, e0, f0, g0, h0) blk =
      let w0 = [word32At blk (i * 4) | i <- [0 .. 15]]
          ws = expandW w0
          (a, b, c, d, e, f, g, h) = foldl stepRound (a0, b0, c0, d0, e0, f0, g0, h0) (zip sha256K ws)
      in (a0 + a, b0 + b, c0 + c, d0 + d, e0 + e, f0 + f, g0 + g, h0 + h)

    expandW :: [Word32] -> [Word32]
    expandW initial16 = take 64 ws
      where
        ws = initial16 ++ zipWith4 nextW ws (drop 1 ws) (drop 9 ws) (drop 14 ws)
        nextW w16 w15 w7 w2 =
          let s0 = rotateR w15 7 `xor` rotateR w15 18 `xor` shiftR w15 3
              s1 = rotateR w2 17 `xor` rotateR w2 19 `xor` shiftR w2 10
          in w16 + s0 + w7 + s1
        zipWith4 f (x : xs) (y : ys) (z : zs) (u : us) = f x y z u : zipWith4 f xs ys zs us
        zipWith4 _ _ _ _ _ = []

    stepRound (!a, !b, !c, !d, !e, !f, !g, !h) (k, w) =
      let s1    = rotateR e 6 `xor` rotateR e 11 `xor` rotateR e 25
          ch    = (e .&. f) `xor` ((e `xor` maxBound) .&. g)
          temp1 = h + s1 + ch + k + w
          s0    = rotateR a 2 `xor` rotateR a 13 `xor` rotateR a 22
          maj   = (a .&. b) `xor` (a .&. c) `xor` (b .&. c)
          temp2 = s0 + maj
      in (temp1 + temp2, a, b, c, d + temp1, e, f, g)

    hexW32 :: Word32 -> Text
    hexW32 w =
      let s = showHex w ""
      in T.pack (replicate (8 - length s) '0' <> s)

    sha256K :: [Word32]
    sha256K =
      [ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
      , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
      , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
      , 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
      , 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
      , 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
      , 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
      , 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
      ]

-- | Render a multi-entry @kline@ assembly module (@meta { ... }@ plus named
-- @entry <name> { ... }@ blocks) that parses cleanly via @parseScript >=> checkModule@.
renderModulePlan :: Meta -> [(Text, Closed Plan)] -> Text
renderModulePlan meta entries =
  let metaLines = if Map.null meta then [] else renderMetaLines meta ++ [""]
      entryBlocks = concatMap renderOne entries
  in T.unlines (metaLines ++ entryBlocks)
  where
    renderOne (nm, Plan m) =
      let bodyLs = evalState m 0
      in ("entry " <> nm <> " {") : indent bodyLs ++ ["}", ""]

-- | Render a static 'Meta' map as a valid @meta { ... }@ block.
renderMetaBlock :: Meta -> Text
renderMetaBlock m = T.unlines (renderMetaLines m)

renderMetaLines :: Meta -> [Text]
renderMetaLines m
  | Map.null m = ["meta {}"]
  | otherwise =
      ["meta {"]
        ++ concatMap (renderMetaField 2) (Map.toAscList m)
        ++ ["}"]

renderMetaField :: Int -> (Text, MetaVal) -> [Text]
renderMetaField ind (k, v) =
  let pad = T.replicate ind " "
  in case v of
       MetaObj o ->
         if Map.null o
           then [pad <> k <> " = {}"]
           else [pad <> k <> " = {"]
                  ++ concatMap (renderMetaField (ind + 2)) (Map.toAscList o)
                  ++ [pad <> "}"]
       other ->
         [pad <> k <> " = " <> renderMetaValInline other]

renderMetaValInline :: MetaVal -> Text
renderMetaValInline = \case
  MetaStr s      -> doubleQuoteLit s
  MetaInt n      -> T.pack (show n)
  MetaBool True  -> "true"
  MetaBool False -> "false"
  MetaList xs    -> "[" <> T.intercalate ", " (map renderMetaValInline xs) <> "]"
  MetaObj o      ->
    if Map.null o
      then "{}"
      else "{ " <> T.intercalate ", " [k <> " = " <> renderMetaValInline v | (k, v) <- Map.toAscList o] <> " }"

freshName :: Text -> State Int Text
freshName pfx = state (\n -> (pfx <> T.pack (show n), n + 1))

indent :: [Text] -> [Text]
indent = map ("  " <>)

-- ---------------------------------------------------------------------------
-- Lossless .kl literal & value serialization

isWordChar :: Char -> Bool
isWordChar c =
  c > ' ' && c < '\x7f' && c `notElem` ("#;{}[],\"'$@=<>!|\\" :: String)

-- | True when a literal token lexes back identically as a bare @TokWord@
-- (no special delimiters, no @<digits>..@ range split, and not empty).
isSafeBareWord :: Text -> Bool
isSafeBareWord t
  | T.null t = False
  | not (T.all isWordChar t) = False
  | otherwise =
      let (digs, rest) = T.span isDigit t
      in not (not (T.null digs) && ".." `T.isPrefixOf` rest)

doubleQuoteLit :: Text -> Text
doubleQuoteLit t = "\"" <> escapeDoubleLit t <> "\""

escapeDoubleLit :: Text -> Text
escapeDoubleLit = T.concatMap esc
  where
    esc '\\' = "\\\\"
    esc '"'  = "\\\""
    esc '$'  = "\\$"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c    = T.singleton c

renderLit :: Text -> Text
renderLit t
  | isSafeBareWord t = t
  | not (T.elem '\'' t) && not (T.elem '\n' t) && not (T.elem '\r' t) =
      "'" <> t <> "'"
  | otherwise =
      doubleQuoteLit t

renderVal :: Val Plan -> Text
renderVal (PlanVal pv) = case pv of
  PVLit t  -> renderLit t
  PVVar nm -> "$" <> nm
  PVConcat parts ->
    case coalesceLits (flattenParts parts) of
      []        -> "''"
      [PVLit t] -> renderLit t
      [PVVar v] -> "$" <> v
      ps        -> "\"" <> T.concat (map renderInterpPart ps) <> "\""
  where
    flattenParts = concatMap \case
      PVConcat xs -> flattenParts xs
      PVLit ""    -> []
      x           -> [x]

    coalesceLits = \case
      PVLit a : PVLit b : rest -> coalesceLits (PVLit (a <> b) : rest)
      x : xs                   -> x : coalesceLits xs
      []                       -> []

    renderInterpPart = \case
      PVLit t    -> escapeDoubleLit t
      PVVar nm   -> "${" <> nm <> "}"
      PVConcat _ -> ""

renderListVal :: ListVal Plan -> Text
renderListVal (PlanList pl) = case pl of
  PLLit xs -> "[" <> T.intercalate ", " (map renderVal xs) <> "]"
  PLVar nm -> "@" <> nm
  PLConcat ls -> "[" <> T.intercalate ", " (concatMap renderConcatElems ls) <> "]"
  where
    renderConcatElems = \case
      PLLit xs    -> map renderVal xs
      PLVar nm    -> ["@" <> nm]
      PLConcat ys -> concatMap renderConcatElems ys

renderArgs :: [Arg (Val Plan) (ListVal Plan)] -> Text
renderArgs = T.unwords . map \case
  ArgVal v     -> renderVal v
  ArgSplice lv -> renderListVal lv

renderCondLines :: Cond Plan (Val Plan) -> State Int [Text]
renderCondLines (CondEq a b)  = pure [renderVal a <> " == " <> renderVal b]
renderCondLines (CondNeq a b) = pure [renderVal a <> " != " <> renderVal b]
renderCondLines (CondExists p) = pure ["fs.exists " <> renderVal p]
renderCondLines (CondIsFile p) = pure ["fs.is_file " <> renderVal p]
renderCondLines (CondIsDir p)  = pure ["fs.is_dir " <> renderVal p]
renderCondLines (CondNot c)   = do
  ls <- renderCondLines c
  pure $ case ls of
    []       -> ["! {}"]
    (x : xs) -> ("! " <> x) : xs
renderCondLines (CondBlock (Plan b)) = do
  ls <- b
  pure $ case ls of
    []       -> ["{}"]
    [single] -> ["{ " <> single <> " }"]
    _        -> "{" : indent ls ++ ["}"]

attachHeader :: Text -> [Text] -> Text -> [Text]
attachHeader pfx condLs suffix = case condLs of
  []  -> [pfx <> suffix]
  [x] -> [pfx <> x <> suffix]
  _   ->
    let firstL = pfx <> headOr "" condLs
        midLs  = drop 1 (initSafe condLs)
        lastL  = lastOr "" condLs <> suffix
    in firstL : midLs ++ [lastL]
  where
    headOr d []      = d
    headOr _ (x : _) = x
    initSafe []      = []
    initSafe [_]     = []
    initSafe (x : xs) = x : initSafe xs
    lastOr d []      = d
    lastOr _ [x]     = x
    lastOr d (_ : xs) = lastOr d xs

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
  LLPath LLRead p          -> "ro " <> renderVal p
  LLPath LLReadExec p      -> "rx " <> renderVal p
  LLPath LLReadWrite p     -> "rw " <> renderVal p
  LLPath LLReadWriteExec p -> "rwx " <> renderVal p
  LLNet LLBindTcp port     -> "tcp_bind " <> T.pack (show port)
  LLNet LLConnectTcp port  -> "tcp_connect " <> T.pack (show port)
  LLNet LLBindUdp port     -> "udp_bind " <> T.pack (show port)
  LLNet LLConnectUdp port  -> "udp_connect " <> T.pack (show port)
  LLNetNone                -> "net none"
  LLScope LLScopeSignals      -> "scope signals"
  LLScope LLScopeAbstractUnix -> "scope abstract_unix"

renderLim :: (RlimitKind, Word64) -> Text
renderLim (k, v) =
  rlimitName k <> "=" <> if v == maxBound then "unlimited" else T.pack (show v)

renderMatchArm :: [Val Plan] -> [Text] -> [Text]
renderMatchArm pats bodyLs =
  let patTxt = T.intercalate " | " (map renderMatchPat pats)
  in (patTxt <> " {") : indent bodyLs ++ ["}"]
  where
    renderMatchPat (PlanVal (PVLit "_")) = "'_'"
    renderMatchPat v                     = renderVal v

renderWildcardArm :: [Text] -> [Text]
renderWildcardArm bodyLs = "_ {" : indent bodyLs ++ ["}"]

data PVal
  = PVLit !Text
  | PVVar !Text
  | PVConcat ![PVal]
  deriving (Eq, Show)

data PList
  = PLLit ![Val Plan]
  | PLVar !Text
  | PLConcat ![PList]

instance KlineOpen Plan where
  newtype Val Plan     = PlanVal { unPlanVal :: PVal }
  newtype ListVal Plan = PlanList { unPlanList :: PList }

  kLit           = PlanVal . PVLit
  kConcat vs     = PlanVal (PVConcat (map unPlanVal vs))
  kLitList xs    = PlanList (PLLit xs)
  kConcatList ls = PlanList (flattenLists (map unPlanList ls))
    where
      flattenLists xs = case concatMap (\case PLConcat ys -> ys; y -> [y]) xs of
        [single] -> single
        flat
          | all (\case PLLit _ -> True; _ -> False) flat ->
              PLLit (concat [es | PLLit es <- flat])
          | otherwise -> PLConcat flat

  kCd dir (Plan k)       = Plan ((("fs.cd " <> renderVal dir) :) <$> k)
  kUmask mode (Plan k)   = Plan ((("fs.umask 0" <> T.pack (showOct mode "")) :) <$> k)
  kFsMkdir path mode (Plan k) =
    let mTxt = if mode == 0o755 then "" else " mode=0" <> T.pack (showOct mode "")
    in Plan ((("fs.mkdir " <> renderVal path <> mTxt) :) <$> k)
  kFsWrite path content mode atomic (Plan k) =
    let mTxt = if mode == 0o644 then "" else " mode=0" <> T.pack (showOct mode "")
        aTxt = if atomic then " atomic=true" else ""
    in Plan ((("fs.write " <> renderVal path <> " " <> renderVal content <> mTxt <> aTxt) :) <$> k)
  kEnvSet n v (Plan k)   = Plan ((("env.set " <> n <> " " <> renderVal v) :) <$> k)
  kEnvUnset n (Plan k)   = Plan ((("env.unset " <> n) :) <$> k)
  kEnvClear ks (Plan k)  =
    let keepTxt = if null ks then "" else " keep=[" <> T.intercalate ", " ks <> "]"
    in Plan ((("env.clear" <> keepTxt) :) <$> k)
  kEnvLoad p opt (Plan k) =
    Plan ((("env.load " <> renderVal p <> if opt then " optional=true" else "") :) <$> k)

  kFdOpen fd m opts p (Plan k) =
    let flags =
          (if openNonBlock opts then " nonblock=true" else "")
            <> (if openThenBlock opts then " then_block=true" else "")
    in Plan ((("fd.open " <> renderFd fd <> " " <> renderMode m <> " " <> renderVal p <> flags) :) <$> k)

  kFdCopy dst src (Plan k)       = Plan ((("fd.copy " <> renderFd dst <> " <- " <> renderFd src) :) <$> k)
  kFdMove dst src (Plan k)       = Plan ((("fd.move " <> renderFd dst <> " <- " <> renderFd src) :) <$> k)
  kFdSwap a b (Plan k)           = Plan ((("fd.swap " <> renderFd a <> " " <> renderFd b) :) <$> k)
  kFdClose fd (Plan k)           = Plan ((("fd.close " <> renderFd fd) :) <$> k)
  kFdCloseFrom fd (Plan k)       = Plan ((("fd.close " <> renderFd fd <> "..") :) <$> k)
  kFdHeredoc fd txt (Plan k)     = Plan ((("fd.heredoc " <> renderFd fd <> " " <> renderVal txt) :) <$> k)

  kFdLock fd mode nb (Plan k) =
    let mTxt = case mode of LockExclusive -> "exclusive"; LockShared -> "shared"
        nbTxt = if nb then " nonblock=true" else ""
    in Plan ((("fd.lock " <> renderFd fd <> " " <> mTxt <> nbTxt) :) <$> k)

  kFdListenTcp fd host port backlog (Plan k) =
    Plan ((("fd.listen_tcp " <> renderFd fd <> " host=" <> renderVal host <> " port=" <> T.pack (show port) <> " backlog=" <> T.pack (show backlog)) :) <$> k)

  kFdListenUnix fd path backlog (Plan k) =
    Plan ((("fd.listen_unix " <> renderFd fd <> " " <> renderVal path <> " backlog=" <> T.pack (show backlog)) :) <$> k)

  kNoNewPrivs (Plan k) = Plan (("sec.no_new_privs" :) <$> k)

  kLandlock rules (Plan k) = Plan $ do
    rest <- k
    pure ("sec.landlock {" : indent (map renderRule rules) ++ ["}"] ++ rest)

  kRlimit lims (Plan k) =
    Plan ((("sec.rlimit " <> T.unwords (map renderLim lims)) :) <$> k)

  kUidGid u g (Plan k) =
    Plan ((("sec.uidgid user=" <> renderVal u <> " group=" <> renderVal g) :) <$> k)

  kCapDrop keep (Plan k) =
    let kTxt = if null keep then "" else " keep=[" <> T.intercalate ", " (map capName keep) <> "]"
    in Plan ((("sec.cap_drop all" <> kTxt) :) <$> k)

  kSeccomp spec (Plan k) =
    let sTxt = case spec of
          SeccompByProfile p         -> "profile=" <> seccompProfileName p
          SeccompByFile fp           -> "file=" <> renderVal fp
          SeccompComposed (Just p) [] -> "profile=" <> seccompProfileName p
          SeccompComposed (Just p) ds -> "profile=" <> seccompProfileName p <> " deny=[" <> T.intercalate ", " ds <> "]"
          SeccompComposed Nothing ds  -> "deny=[" <> T.intercalate ", " ds <> "]"
    in Plan ((("sec.seccomp " <> sTxt) :) <$> k)

  kUnshare nss mapRoot (Plan k) =
    let mrTxt = if mapRoot then "" else " map_root=false"
    in Plan ((("ns.unshare " <> T.unwords (map nsName nss) <> mrTxt) :) <$> k)

  kHostname h (Plan k) =
    Plan ((("ns.hostname " <> renderVal h) :) <$> k)

  kMountTmpfs target msz (Plan k) =
    let szTxt = maybe "" (\n -> " size=" <> T.pack (show n)) msz
    in Plan ((("ns.tmpfs " <> renderVal target <> szTxt) :) <$> k)

  kMountBind src dst ro (Plan k) =
    let op = if ro then "ns.bind_ro " else "ns.bind_rw "
    in Plan (((op <> renderVal src <> " " <> renderVal dst) :) <$> k)

  kMountSymlink target linkpath (Plan k) =
    Plan ((("ns.symlink " <> renderVal target <> " " <> renderVal linkpath) :) <$> k)

  kPivotRoot newRoot (Plan k) =
    Plan ((("ns.pivot_root " <> renderVal newRoot) :) <$> k)

  kMountRemountRo target (Plan k) =
    Plan ((("ns.remount_ro " <> renderVal target) :) <$> k)

  kMountProc target (Plan k) =
    Plan ((("ns.proc " <> renderVal target) :) <$> k)

  kPdeathsig sig (Plan k) =
    Plan ((("proc.pdeathsig " <> sigName sig) :) <$> k)

  kSubreaper (Plan k) = Plan (("proc.subreaper" :) <$> k)

  kCgroupEnter dir (Plan k) =
    Plan ((("proc.cgroup " <> renderVal dir) :) <$> k)

  kCgroupKill dir (Plan k) =
    Plan ((("proc.cgroup_kill " <> renderVal dir) :) <$> k)

  kEnvGet name mdef doTake k = Plan $ do
    v <- freshName "v"
    rest <- unPlan (k (PlanVal (PVVar v)))
    let op = if doTake then "env.take " else "env.get "
        defTxt = maybe "" (\d -> " default=" <> renderVal d) mdef
    pure (("let { " <> v <> " = " <> op <> name <> defTxt <> " }") : rest)

  kCapture (Plan sub) opts k = Plan $ do
    v <- freshName "v"
    subLs <- sub
    rest <- unPlan (k (PlanVal (PVVar v)))
    let optTxt =
          (if not (capChomp opts) then " no_chomp=true" else "")
            <> (if capAllowFail opts then " allow_fail=true" else "")
            <> case capMaxBytes opts of
                 Nothing                -> ""
                 Just n | n == maxBound -> " max_bytes=unlimited"
                        | otherwise     -> " max_bytes=" <> T.pack (show n)
    pure $
      ("let { " <> v <> " = capture" <> optTxt <> " {")
        : indent subLs
        ++ ["} }"]
        ++ rest

  kReadStdin chomp k = Plan $ do
    v <- freshName "v"
    rest <- unPlan (k (PlanVal (PVVar v)))
    let optTxt = if chomp then "" else " no_chomp=true"
    pure (("let { " <> v <> " = stdin.read" <> optTxt <> " }") : rest)

  kGlob pat allowEmpty k = Plan $ do
    lv <- freshName "l"
    rest <- unPlan (k (PlanList (PLVar lv)))
    let optTxt = if allowEmpty then " allow_empty=true" else ""
    pure (("let { " <> lv <> " = fs.glob " <> renderVal pat <> optTxt <> " }") : rest)

  kSplit delim val k = Plan $ do
    lv <- freshName "l"
    rest <- unPlan (k (PlanList (PLVar lv)))
    pure (("let { " <> lv <> " = str.split " <> renderVal delim <> " " <> renderVal val <> " }") : rest)

  kCwd k = Plan $ do
    v <- freshName "v"
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("let { " <> v <> " = fs.cwd }") : rest)

  kPid k = Plan $ do
    v <- freshName "v"
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("let { " <> v <> " = proc.pid }") : rest)

  kArgs k = Plan (unPlan (k (PlanList (PLVar "args"))))

  kGuard neg (Plan sub) (Plan k) = Plan $ do
    subLs <- sub
    rest <- k
    let hdr = if neg then "guard ! {" else "guard {"
    pure (hdr : indent subLs ++ ["}"] ++ rest)

  kTry (Plan sub) k = Plan $ do
    v <- freshName "rc"
    subLs <- sub
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("try " <> v <> " = {") : indent subLs ++ ["}"] ++ rest)

  kBranch cond (Plan thn) (Plan els) k = Plan $ do
    v <- freshName "rc"
    cLs <- renderCondLines cond
    thnLs <- thn
    elsLs <- els
    rest <- unPlan (k (PlanVal (PVVar v)))
    let ifBlock =
          attachHeader "if " cLs " {"
            ++ indent thnLs
            ++ ["} else {"]
            ++ indent elsLs
            ++ ["}"]
    pure (("try " <> v <> " = {") : indent ifBlock ++ ["}"] ++ rest)

  kSplice cond thn els k = Plan $ do
    cLs <- renderCondLines cond
    thnLs <- unPlan (thn (Plan (pure [])))
    elsLs <- unPlan (els (Plan (pure [])))
    rest <- unPlan k
    pure $
      attachHeader "splice " cLs " {"
        ++ indent thnLs
        ++ ["} else {"]
        ++ indent elsLs
        ++ ["}"]
        ++ rest

  kMatch scrut arms (Plan def) k = Plan $ do
    v <- freshName "rc"
    armLs <- fmap concat $ mapM (\(ps, Plan b) -> renderMatchArm ps <$> b) arms
    defLs <- def
    rest <- unPlan (k (PlanVal (PVVar v)))
    let matchBlock =
          ("match " <> renderVal scrut <> " {")
            : indent (armLs ++ renderWildcardArm defLs)
            ++ ["}"]
    pure (("try " <> v <> " = {") : indent matchBlock ++ ["}"] ++ rest)

  kSpliceMatch scrut arms def k = Plan $ do
    armLs <- fmap concat $ mapM (\(ps, f) -> renderMatchArm ps <$> unPlan (f (Plan (pure [])))) arms
    defLs <- unPlan (def (Plan (pure [])))
    rest <- unPlan k
    let tailArm = if null defLs then [] else renderWildcardArm defLs
    pure $
      ("splice match " <> renderVal scrut <> " {")
        : indent (armLs ++ tailArm)
        ++ ["}"]
        ++ rest

  kPipe (Plan prod) k = Plan $ do
    v <- freshName "pid"
    prodLs <- prod
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("pipe " <> v <> " = {") : indent prodLs ++ ["}"] ++ rest)

  kSpawn (Plan sub) k = Plan $ do
    v <- freshName "pid"
    subLs <- sub
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("spawn " <> v <> " = {") : indent subLs ++ ["}"] ++ rest)

  kWait pidVal k = Plan $ do
    v <- freshName "rc"
    rest <- unPlan (k (PlanVal (PVVar v)))
    pure (("wait " <> v <> " = " <> renderVal pidVal) : rest)

  kEach mJobs xs k = Plan $ do
    v <- freshName "item"
    body <- unPlan (k (PlanVal (PVVar v)))
    let jTxt = maybe "" (\n -> " jobs=" <> T.pack (show n)) mJobs
    pure (("each " <> v <> " in " <> renderListVal xs <> jTxt) : body)

  kEachLine delim k = Plan $ do
    v <- freshName "line"
    body <- unPlan (k (PlanVal (PVVar v)))
    pure (("each_line " <> v <> " delim=" <> renderVal delim) : body)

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

  kChain prog args (Plan k) = Plan $ do
    rest <- k
    let argTxt = renderArgs args
        line = "chain " <> renderVal prog <> if T.null argTxt then "" else " " <> argTxt
    pure (line : rest)

instance KlineTerm Plan where
  kExec prog args = Plan $
    let argTxt = renderArgs args
    in pure ["exec " <> renderVal prog <> if T.null argTxt then "" else " " <> argTxt]

  kExit code = Plan (pure ["exit " <> T.pack (show code)])

  kOrElse (Plan a) (Plan b) = Plan $ do
    aLs <- a
    bLs <- b
    pure ("or {" : indent aLs ++ ["} {"] ++ indent bLs ++ ["}"])

  kBranchTail cond (Plan thn) (Plan els) = Plan $ do
    cLs <- renderCondLines cond
    thnLs <- thn
    elsLs <- els
    pure $
      attachHeader "if " cLs " {"
        ++ indent thnLs
        ++ ["} else {"]
        ++ indent elsLs
        ++ ["}"]

  kMatchTail scrut arms (Plan def) = Plan $ do
    armLs <- fmap concat $ mapM (\(ps, Plan b) -> renderMatchArm ps <$> b) arms
    defLs <- def
    pure $
      ("match " <> renderVal scrut <> " {")
        : indent (armLs ++ renderWildcardArm defLs)
        ++ ["}"]

  kRepeatWhile mMax okCodes (Plan sub) = Plan $ do
    subLs <- sub
    let okTxt  = "[" <> T.intercalate ", " (map (T.pack . show) okCodes) <> "]"
        maxTxt = maybe "" (\n -> " max=" <> T.pack (show n)) mMax
    pure (("repeat ok=" <> okTxt <> maxTxt <> " {") : indent subLs ++ ["}"])

  kTimeoutTail ms sig (Plan sub) = Plan $ do
    subLs <- sub
    pure (("timeout " <> T.pack (show ms) <> "ms sig=" <> sigName sig <> " {") : indent subLs ++ ["}"])
