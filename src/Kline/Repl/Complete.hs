-- | Pure kind-aware tab completion and live security-typestate preview for
-- @kline@'s interactive REPL ('Kline.Repl').
module Kline.Repl.Complete
  ( CompletionResult (..)
  , LiveHint (..)
  , klineNamespaceCombinators
  , longestCommonPrefix
  , completePure
  , completeAt
  , computeLiveHint
  ) where

import Control.Exception (IOException, try)
import Data.Char (isAlphaNum, isSpace)
import Data.List (nub, sort)
import Data.Map.Strict qualified as Map
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import System.Directory (doesDirectoryExist, getPermissions, listDirectory, executable)
import System.Environment (lookupEnv)
import System.FilePath (splitFileName, splitSearchPath, (</>))

import Kline.Frontend.AST (Script (..), Stmt (..))
import Kline.Frontend.Check
  ( CheckEnv (..)
  , CheckedModule (..)
  , SecState (..)
  , VarKind (..)
  , checkClosed
  , checkOpenSeq
  )
import Kline.Frontend.Parser (parseScript)
import Kline.Frontend.Span (Diag (..), Located (..))

-- | Result of tab completion at a cursor offset inside an input buffer.
data CompletionResult = CompletionResult
  { crReplaceStart :: !Int     -- ^ Character offset in the input buffer where replacement begins
  , crMatches      :: ![Text]  -- ^ Sorted deduplicated replacement candidates
  , crAppendSpace  :: !Bool    -- ^ Append a trailing space when exactly one candidate matches
  }
  deriving (Eq, Show)

-- | Inline diagnostic/preview rendered dimly below the active prompt while typing.
data LiveHint
  = HintNone
  | HintError !Text
  | HintOk !Text
  deriving (Eq, Show)

-- | All built-in namespaced combinators in the @.kl@ surface language.
klineNamespaceCombinators :: [Text]
klineNamespaceCombinators = sort
  [ "env.clear", "env.get", "env.load", "env.set", "env.take", "env.unset"
  , "fd.close", "fd.copy", "fd.heredoc", "fd.listen_tcp", "fd.listen_unix"
  , "fd.lock", "fd.move", "fd.open", "fd.redir", "fd.swap"
  , "fs.cd", "fs.cwd", "fs.exists", "fs.glob", "fs.is_dir", "fs.is_file"
  , "fs.mkdir", "fs.umask", "fs.write"
  , "meta.get", "meta.list"
  , "ns.bind_ro", "ns.bind_rw", "ns.hostname", "ns.pivot_root", "ns.proc", "ns.remount_ro"
  , "ns.symlink", "ns.tmpfs", "ns.unshare"
  , "proc.cgroup", "proc.cgroup_kill", "proc.pdeathsig", "proc.pid", "proc.subreaper"
  , "sec.cap_drop", "sec.landlock", "sec.no_new_privs", "sec.rlimit"
  , "sec.seccomp", "sec.uidgid"
  , "stdin.read", "str.split"
  ]

klineKeywords :: [Text]
klineKeywords =
  [ "bg", "cd", "chain", "def", "defer", "each", "each_line", "env."
  , "exec", "exit", "fd.", "fg", "for", "fs.", "guard", "if", "include"
  , "jobs", "let", "match", "meta", "ns.", "or", "pipe", "proc.", "repeat"
  , "run", "scope", "sec.", "spawn", "splice", "timeout", "try", "try_exec"
  , "umask", "wait"
  ]

replDirectives :: [Text]
replDirectives =
  [ ":audit", ":entries", ":export", ":help", ":load", ":plan", ":quit", ":run", ":step", ":vars", ":verify" ]

scopeSubcommands :: [Text]
scopeSubcommands =
  [ "from-entry", "list", "load", "pop", "push", "scratch", "show" ]

knownNamespaces :: [Text]
knownNamespaces =
  [ "env.", "fd.", "fs.", "meta.", "ns.", "proc.", "sec.", "stdin.", "str." ]

-- | Longest common prefix across a non-empty list of candidates.
longestCommonPrefix :: [Text] -> Text
longestCommonPrefix []       = ""
longestCommonPrefix [x]      = x
longestCommonPrefix (x : xs) = foldl common x xs
  where
    common a b = T.pack (map fst (takeWhile (uncurry (==)) (zip (T.unpack a) (T.unpack b))))

-- ---------------------------------------------------------------------------
-- Pure kind-aware completion engine

isIdentChar :: Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '-'

-- | Pure completion function taking explicit @$PATH@ executable names and
-- directory entries so every completion rule can be unit-tested deterministically.
completePure
  :: CheckEnv
  -> Maybe CheckedModule
  -> [Int]     -- ^ Active job IDs for @fg@ / @bg@
  -> [Text]    -- ^ Available @$PATH@ executables
  -> [Text]    -- ^ Available filesystem entries for the current path prefix
  -> Text      -- ^ Current line buffer
  -> Int       -- ^ Cursor character offset
  -> CompletionResult
completePure env mMod jobIds pathExecs fsEntries buf cursor =
  let before = T.take (max 0 cursor) buf
  in case detectVarContext before of
       Just (repStart, wantKind, braced) ->
         let prefixRaw = T.drop repStart before
             sigil     = case (wantKind, braced) of
                           (KindScalar, False) -> "$"
                           (KindScalar, True)  -> "${"
                           (KindList, False)   -> "@"
                           (KindList, True)    -> "@{"
             stem      = fromMaybe "" (T.stripPrefix sigil prefixRaw)
             names     = sort [k | (k, kd) <- Map.toList (ceVars env), kd == wantKind, stem `T.isPrefixOf` k]
             fmt n     = if braced then sigil <> n <> "}" else sigil <> n
         in CompletionResult repStart (map fmt names) False
       Nothing ->
         let (tokStart, curTok, priorWords) = splitCompletionClause before
         in completeClause env mMod jobIds pathExecs fsEntries tokStart curTok priorWords

-- | Detect whether the cursor is completing @$scalar@, @${scalar@, @\@list@,
-- or @\@{list@ (including inside double-quoted strings).
detectVarContext :: Text -> Maybe (Int, VarKind, Bool)
detectVarContext before =
  let (stemRev, restRev) = T.span isIdentChar (T.reverse before)
      rest = T.reverse restRev
      stemLen = T.length stemRev
  in if T.isSuffixOf "${" rest && not (T.isSuffixOf "\\${" rest)
       then Just (T.length before - stemLen - 2, KindScalar, True)
     else if T.isSuffixOf "@{" rest && not (T.isSuffixOf "\\@{" rest)
       then Just (T.length before - stemLen - 2, KindList, True)
     else if T.isSuffixOf "$" rest && not (T.isSuffixOf "\\$" rest)
       then Just (T.length before - stemLen - 1, KindScalar, False)
     else if T.isSuffixOf "@" rest && not (T.isSuffixOf "\\@" rest)
       then Just (T.length before - stemLen - 1, KindList, False)
     else Nothing

splitCompletionClause :: Text -> (Int, Text, [Text])
splitCompletionClause before =
  let isBreak c = isSpace c || c == ';' || c == '|' || c == '{'
      (tokRev, restRev) = T.span (not . isBreak) (T.reverse before)
      curTok   = T.reverse tokRev
      tokStart = T.length before - T.length curTok
      -- Isolate words within the current clause (after last ';', '|', or '{')
      clauseStart = T.takeWhileEnd (\c -> c /= ';' && c /= '|' && c /= '{') (T.reverse restRev)
      priorWords  = T.words clauseStart
  in (tokStart, curTok, priorWords)

completeClause
  :: CheckEnv
  -> Maybe CheckedModule
  -> [Int]
  -> [Text]
  -> [Text]
  -> Int
  -> Text
  -> [Text]
  -> CompletionResult
completeClause env mMod jobIds pathExecs fsEntries tokStart curTok priorWords
  -- 1. Top-level `:` directives
  | null priorWords && ":" `T.isPrefixOf` curTok =
      mk True (filter (curTok `T.isPrefixOf`) replDirectives)

  -- 2. `scope <subcommand>`
  | priorWords == ["scope"] =
      mk True (filter (curTok `T.isPrefixOf`) scopeSubcommands)

  -- 3. `:run <entry>`, `:step [--ops] [entries...]`, or `scope from-entry [file] <entry>`
  | priorWords == [":run"] =
      mk True (filter (curTok `T.isPrefixOf`) entryNames)
  | priorWords == [":step"] =
      let baseCands = ["--ops"] ++ entryNames ++ [f | null entryNames || "/" `T.isInfixOf` curTok, f <- fsEntries]
          hits      = nub (sort (filter (curTok `T.isPrefixOf`) baseCands))
      in mk (not (any ("/" `T.isSuffixOf`) hits)) hits
  | priorWords == [":step", "--ops"] =
      let baseCands = entryNames ++ [f | null entryNames || "/" `T.isInfixOf` curTok, f <- fsEntries]
          hits      = nub (sort (filter (curTok `T.isPrefixOf`) baseCands))
      in mk (not (any ("/" `T.isSuffixOf`) hits)) hits
  | (":step" : _) <- priorWords =
      mk True (filter (curTok `T.isPrefixOf`) entryNames)
  | ["scope", "from-entry"] `isPrefixOfWords` priorWords && length priorWords >= 2 && not (null entryNames) && not ("/" `T.isInfixOf` curTok) =
      let entHits = filter (curTok `T.isPrefixOf`) entryNames
          allHits = nub (sort (entHits ++ filter (curTok `T.isPrefixOf`) fsEntries))
      in mk (not (any ("/" `T.isSuffixOf`) allHits)) allHits

  -- 4. `fg [%id]` / `bg [%id]`
  | priorWords == ["fg"] || priorWords == ["bg"] =
      let cands = ["%" <> T.pack (show j) | j <- sort jobIds]
      in mk True (filter (curTok `T.isPrefixOf`) cands)

  -- 5. `:export [--snapshot|--replay]` and `:plan [--hash|--diff <e1> <e2>]`
  | priorWords == [":export"] && "-" `T.isPrefixOf` curTok =
      mk True (filter (curTok `T.isPrefixOf`) ["--replay", "--snapshot"])
  | priorWords == [":plan"] && "-" `T.isPrefixOf` curTok =
      mk True (filter (curTok `T.isPrefixOf`) ["--diff", "--hash"])
  | priorWords == [":plan", "--diff"] || (length priorWords == 3 && take 2 priorWords == [":plan", "--diff"]) =
      mk True (filter (curTok `T.isPrefixOf`) entryNames)

  -- 6. `sec.seccomp profile=... [deny=[...]]`
  | priorWords == ["sec.seccomp"] =
      let cands = ["deny=[", "file=", "profile=hardened", "profile=no-io-uring", "profile=no-ptrace"]
          hits  = filter (curTok `T.isPrefixOf`) cands
      in mk (hits /= ["file="] && hits /= ["deny=["]) hits
  | ["sec.seccomp", p] <- priorWords, "profile=" `T.isPrefixOf` p =
      let hits = filter (curTok `T.isPrefixOf`) ["deny=["]
      in mk False hits

  -- 7. `ns.unshare <ns...>`
  | ("ns.unshare" : _) <- priorWords =
      let cands = ["cgroup", "ipc", "map_root=false", "map_root=true", "mount", "net", "pid", "user", "uts"]
      in mk True (filter (curTok `T.isPrefixOf`) cands)

  -- 8. `sec.cap_drop all keep=[...]`
  | priorWords == ["sec.cap_drop"] =
      mk True (filter (curTok `T.isPrefixOf`) ["all"])

  -- 9. Explicit namespace dot prefix (`sec.`, `ns.`, `fd.`, ...)
  | any (`T.isPrefixOf` curTok) knownNamespaces =
      mk True (filter (curTok `T.isPrefixOf`) klineNamespaceCombinators)

  -- 10. Command position (start of clause or immediately after `:audit`/`:plan`/`run`/`exec`/`chain`)
  | isCommandPos priorWords =
      if "/" `T.isInfixOf` curTok
        then
          let hits = filter (curTok `T.isPrefixOf`) fsEntries
          in mk (not (any ("/" `T.isSuffixOf`) hits)) hits
        else
          let defs = Map.keys (ceDefs env)
              pool = nub (sort (klineKeywords ++ klineNamespaceCombinators ++ defs ++ pathExecs))
              hits = filter (curTok `T.isPrefixOf`) pool
              isNsOnly = case hits of
                [single] -> "." `T.isSuffixOf` single
                _        -> False
          in mk (not isNsOnly) hits

  -- 11. Argument position: filesystem path completion
  | otherwise =
      let hits = filter (curTok `T.isPrefixOf`) fsEntries
          addSp = case hits of
            [single] -> not ("/" `T.isSuffixOf` single)
            _        -> False
      in mk addSp hits
  where
    mk addSp ms = CompletionResult tokStart (nub (sort ms)) addSp

    entryNames = case mMod of
      Nothing -> []
      Just cm -> sort (Map.keys (cmEntries cm))

    isPrefixOfWords [] _ = True
    isPrefixOfWords _ [] = False
    isPrefixOfWords (x : xs) (y : ys) = x == y && isPrefixOfWords xs ys

    isCommandPos [] = True
    isCommandPos [w] = w `elem` [":audit", ":plan", ":verify", "run", "exec", "chain"]
    isCommandPos _ = False

-- | IO wrapper for 'completePure' that inspects @$PATH@ executables (only when
-- in command position) and directory listings (only when completing paths).
completeAt
  :: CheckEnv
  -> Maybe CheckedModule
  -> [Int]
  -> FilePath   -- ^ Host working directory
  -> Text       -- ^ Current input buffer
  -> Int        -- ^ Cursor offset
  -> IO CompletionResult
completeAt env mMod jobIds cwdDir buf cursor = do
  let before = T.take (max 0 cursor) buf
  case detectVarContext before of
    Just _ -> pure (completePure env mMod jobIds [] [] buf cursor)
    Nothing -> do
      let (_, curTok, priorWords) = splitCompletionClause before
          needPathExecs = (null priorWords || priorWords `elem` [[":audit"], [":plan"], [":verify"], ["run"], ["exec"], ["chain"]])
                       && not (":" `T.isPrefixOf` curTok)
                       && not ("/" `T.isInfixOf` curTok)
                       && not (any (`T.isPrefixOf` curTok) knownNamespaces)
      pathExecs <- if needPathExecs then listPathExecutables curTok else pure []
      fsEntries <- if not needPathExecs || "/" `T.isInfixOf` curTok
                     then listPathCandidates cwdDir curTok
                     else pure []
      pure (completePure env mMod jobIds pathExecs fsEntries buf cursor)

listPathExecutables :: Text -> IO [Text]
listPathExecutables pfx = do
  mPath <- lookupEnv "PATH"
  let dirs = maybe [] splitSearchPath mPath
  hits <- fmap concat $ mapM scanDir dirs
  pure (nub (sort hits))
  where
    scanDir d = do
      eLs <- try @IOException (listDirectory d)
      case eLs of
        Left _ -> pure []
        Right names ->
          fmap concat $ mapM (\nm ->
            let t = T.pack nm
            in if pfx `T.isPrefixOf` t
                 then do
                   ePerm <- try @IOException (getPermissions (d </> nm))
                   pure [t | Right perm <- [ePerm], executable perm]
                 else pure []) names

listPathCandidates :: FilePath -> Text -> IO [Text]
listPathCandidates cwdDir curTok = do
  let raw = T.unpack curTok
      (dirPart, basePart) = splitFileName raw
      searchDir = case dirPart of
        ""   -> cwdDir
        "./" -> cwdDir
        _    -> if "/" `T.isPrefixOf` T.pack dirPart then dirPart else cwdDir </> dirPart
      emitPrefix = case dirPart of
        "./" -> "./"
        ""   -> ""
        _    -> dirPart
  eEntries <- try @IOException (listDirectory searchDir)
  case eEntries of
    Left _ -> pure []
    Right names -> do
      let baseTxt  = T.pack basePart
          filtered = filter (\nm -> baseTxt `T.isPrefixOf` T.pack nm && (not (null basePart) || not ("." `T.isPrefixOf` T.pack nm))) names
      fmap sort $ mapM (\nm -> do
        isDir <- either (const False) id <$> try @IOException (doesDirectoryExist (searchDir </> nm))
        pure (T.pack (emitPrefix <> nm <> if isDir then "/" else ""))) filtered

-- ---------------------------------------------------------------------------
-- Live security typestate & kind-mismatch preview

-- | Evaluate the current edit buffer (plus any prior multiline lines) against
-- 'CheckEnv' without executing anything, surfacing only high-signal errors
-- (typestate violations, @$@/@\@ kind mismatches, unbound vars, phase errors)
-- or a concise security preview for @scope push { ... }@.
computeLiveHint :: CheckEnv -> Text -> Text -> LiveHint
computeLiveHint env prior cur =
  let combined = if T.null prior then cur else prior <> "\n" <> cur
      trimmed  = T.strip combined
  in if T.null trimmed || "#" `T.isPrefixOf` trimmed
       then HintNone
       else if any (`isWordPrefix` trimmed) [":help", ":h", ":quit", ":q", ":vars", ":entries", ":load", ":export", ":run", ":step", "jobs", "fg", "bg", "scope pop", "scope list", "scope show", "scope load", "scope from-entry", "scope scratch", "exit"]
         then HintNone
       else if "scope push" `isWordPrefix` trimmed
         then previewScopePush env (T.strip (T.drop 10 trimmed))
       else if ":audit" `isWordPrefix` trimmed
         then previewClosed env (T.strip (T.drop 6 trimmed))
       else if ":plan" `isWordPrefix` trimmed
         then
           let rest = T.strip (T.drop 5 trimmed)
           in if "--diff" `isWordPrefix` rest
                then HintNone
                else if "--hash" `isWordPrefix` rest
                  then previewClosed env (T.strip (T.drop 6 rest))
                  else previewClosed env rest
       else if ":verify" `isWordPrefix` trimmed
         then previewClosed env (T.strip (T.drop 7 trimmed))
       else
         previewGeneral env (stripTrailingAmp trimmed)

isWordPrefix :: Text -> Text -> Bool
isWordPrefix kw t = case T.stripPrefix kw t of
  Nothing   -> False
  Just rest -> T.null rest || isSpace (T.head rest)

stripTrailingAmp :: Text -> Text
stripTrailingAmp t =
  let s = T.stripEnd t
  in case T.stripSuffix "&" s of
       Just pre | not (T.isSuffixOf "&" pre) -> T.stripEnd pre
       _ -> s

previewScopePush :: CheckEnv -> Text -> LiveHint
previewScopePush env rest =
  case T.breakOn "{" rest of
    (_, after) | T.null after -> HintNone
    (_, braceBody) ->
      let inner0 = T.drop 1 braceBody
          inner  =
            if countOuterBalance inner0 < 0
              then fromMaybe inner0 (T.stripSuffix "}" (T.stripEnd inner0))
              else inner0
      in if T.null (T.strip inner)
           then HintNone
           else case parseScript "<live>" inner of
             Left (Diag _ msg) ->
               if isDefiniteLexOrKindDiag msg then HintError msg else HintNone
             Right (Script stmts) ->
               case checkOpenSeq env stmts of
                 Left (Diag _ msg) ->
                   if isHighSignalDiag msg then HintError msg else HintNone
                 Right (_, env') ->
                   let delta = summarizeSecDelta (ceSec env) (ceSec env')
                   in if null delta
                        then HintNone
                        else HintOk ("prefix ok: " <> T.intercalate " " delta)
  where
    countOuterBalance :: Text -> Int
    countOuterBalance = go 0 False False . T.unpack
      where
        go d _ _ [] = d
        go d True esc (c : cs)
          | esc       = go d True False cs
          | c == '\\' = go d True True cs
          | c == '"'  = go d False False cs
          | otherwise = go d True False cs
        go d False _ (c : cs) = case c of
          '"'  -> go d True False cs
          '\'' -> go d False False (drop 1 (dropWhile (/= '\'') cs))
          '#'  -> go d False False (dropWhile (/= '\n') cs)
          '{'  -> go (d + 1) False False cs
          '}'  -> go (d - 1) False False cs
          _    -> go d False False cs

previewClosed :: CheckEnv -> Text -> LiveHint
previewClosed env txt
  | T.null txt = HintNone
  | otherwise =
      case parseScript "<live>" (stripTrailingAmp txt) of
        Left (Diag _ msg) ->
          if isDefiniteLexOrKindDiag msg then HintError msg else HintNone
        Right (Script stmts) ->
          case stmts of
            [] -> HintNone
            (Located sp _ : _) ->
              case checkClosed sp env stmts of
                Left (Diag _ msg) ->
                  if isHighSignalDiag msg then HintError msg else HintNone
                Right _ -> HintNone

previewGeneral :: CheckEnv -> Text -> LiveHint
previewGeneral env txt
  | T.null txt = HintNone
  | otherwise =
      case parseScript "<live>" txt of
        Left (Diag _ msg) ->
          if isDefiniteLexOrKindDiag msg then HintError msg else HintNone
        Right (Script stmts) ->
          case stmts of
            [] -> HintNone
            (Located sp _ : _)
              | all isOpenPreviewStmt stmts ->
                  case checkOpenSeq env stmts of
                    Left (Diag _ msg) ->
                      if isHighSignalDiag msg then HintError msg else HintNone
                    Right _ -> HintNone
              | otherwise ->
                  case checkClosed sp env stmts of
                    Left (Diag _ msg) ->
                      if isHighSignalDiag msg then HintError msg else HintNone
                    Right _ -> HintNone

isOpenPreviewStmt :: Located Stmt -> Bool
isOpenPreviewStmt (Located _ s) = case s of
  StmtCd _             -> True
  StmtUmask _          -> True
  StmtEnvSet _ _       -> True
  StmtEnvUnset _       -> True
  StmtEnvClear _       -> True
  StmtEnvLoad _ _      -> True
  StmtFdOpen {}        -> True
  StmtFdCopy _ _       -> True
  StmtFdMove _ _       -> True
  StmtFdSwap _ _       -> True
  StmtFdClose _        -> True
  StmtFdCloseFrom _    -> True
  StmtFdHeredoc _ _    -> True
  StmtFdLock {}        -> True
  StmtFdListenTcp {}   -> True
  StmtFdListenUnix {}  -> True
  StmtNoNewPrivs       -> True
  StmtLandlock _       -> True
  StmtRlimit _         -> True
  StmtUidGid _ _       -> True
  StmtCapDrop _        -> True
  StmtSeccomp _        -> True
  StmtUnshare _ _      -> True
  StmtHostname _       -> True
  StmtMountTmpfs _ _   -> True
  StmtMountBind {}     -> True
  StmtMountSymlink {}  -> True
  StmtPivotRoot _      -> True
  StmtMountRemountRo _ -> True
  StmtMountProc _      -> True
  StmtPdeathsig _      -> True
  StmtSubreaper        -> True
  StmtCgroupEnter _    -> True
  StmtCgroupKill _     -> True
  StmtLet _            -> True
  _                    -> False

isDefiniteLexOrKindDiag :: Text -> Bool
isDefiniteLexOrKindDiag msg =
  any (`T.isInfixOf` msg)
    [ "cannot be used where a scalar value is required"
    , "cannot be used where a list is required"
    , "unknown escape sequence"
    , "bare '$' inside double-quoted string"
    , "unknown seccomp profile"
    , "unknown seccomp syscall"
    , "unknown namespace"
    , "unknown Linux capability"
    , "unknown rlimit resource"
    , "unknown landlock rule"
    , "unknown landlock scope"
    ]

isHighSignalDiag :: Text -> Bool
isHighSignalDiag msg =
  any (`T.isInfixOf` msg)
    [ "typestate error"
    , "unbound variable"
    , "unbound list variable"
    , "is a list;"
    , "is a scalar;"
    , "cannot be used where a scalar value is required"
    , "cannot be used where a list is required"
    , "terminal action"
    , "non-final external command"
    , "recursive def cycle"
    , "unreachable"
    , "metadata key"
    , "'jobs' must be"
    ]

summarizeSecDelta :: SecState -> SecState -> [Text]
summarizeSecDelta before after =
  ["+nnp" | not (secNoNewPrivs before) && secNoNewPrivs after]
    ++ ["+ll" | not (secLandlocked before) && secLandlocked after]
    ++ ["+net:none" | not (secNetDenied before) && secNetDenied after]
    ++ ["+sc" | not (secSeccomped before) && secSeccomped after]
    ++ ["+ns:mnt" | not (secHasMountNs before) && secHasMountNs after]
    ++ ["+ns:pid" | not (secHasPidNs before) && secHasPidNs after]
    ++ ["+ns:net" | not (secHasNetNs before) && secHasNetNs after]
    ++ ["+ns:uts" | not (secHasUtsNs before) && secHasUtsNs after]
    ++ ["+cap_drop" | not (secCapsDropped before) && secCapsDropped after]
