-- | Tiny recursive-descent LL(1) parser for @.kl@ scripts.
module Kline.Frontend.Parser
  ( parseScript
  ) where

import Control.Monad (ap, liftM)
import Data.Char (isDigit, isOctDigit)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as T
import Data.Word (Word64)
import Numeric (readOct)
import System.Posix.Types (Fd (..), FileMode)

import Kline.Frontend.AST
import Kline.Frontend.Lexer (Token (..), lexScript)
import Kline.Frontend.Meta (MetaVal (..))
import Kline.Frontend.Span (Diag (..), Located (..), Pos (..), Span (..))
import Kline.Types

newtype P a = P { unP :: [Located Token] -> Either Diag (a, [Located Token]) }

instance Functor P where
  fmap = liftM

instance Applicative P where
  pure a = P (\ts -> Right (a, ts))
  (<*>)  = ap

instance Monad P where
  P m >>= f = P $ \ts -> case m ts of
    Left e        -> Left e
    Right (a, r)  -> unP (f a) r

parseScript :: FilePath -> Text -> Either Diag Script
parseScript file src = do
  toks <- lexScript file src
  (stmts, rest) <- unP (skipSeps >> parseStmtsUntil TokEOF) toks
  case rest of
    (Located _ TokEOF : _) -> Right (Script stmts)
    (Located sp tok : _)   -> Left (Diag sp ("unexpected token: " <> describeTok tok))
    []                     -> Right (Script stmts)

-- ---------------------------------------------------------------------------
-- Primitives

peek :: P (Located Token)
peek = P $ \case
  t : ts -> Right (t, t : ts)
  []     -> Left (Diag (Span "<eof>" (Pos 1 1) (Pos 1 1)) "unexpected end of input")

peekNext :: P (Maybe (Located Token))
peekNext = P $ \case
  t1 : t2 : ts -> Right (Just t2, t1 : t2 : ts)
  ts           -> Right (Nothing, ts)

next :: P (Located Token)
next = P $ \case
  t : ts -> Right (t, ts)
  []     -> Left (Diag (Span "<eof>" (Pos 1 1) (Pos 1 1)) "unexpected end of input")

failAt :: Span -> Text -> P a
failAt sp msg = P (\_ -> Left (Diag sp msg))

skipSeps :: P ()
skipSeps = do
  t <- peek
  case locVal t of
    TokSep -> next >> skipSeps
    _      -> pure ()

expect :: Token -> Text -> P Span
expect want label = do
  t <- next
  if locVal t == want
    then pure (locSpan t)
    else failAt (locSpan t) ("expected " <> label <> ", got " <> describeTok (locVal t))

expectWord :: Text -> P (Located Text)
expectWord label = do
  t <- next
  case locVal t of
    TokWord w -> pure (Located (locSpan t) w)
    tok       -> failAt (locSpan t) ("expected " <> label <> ", got " <> describeTok tok)

expectKeyword :: Text -> P Span
expectKeyword kw = do
  Located sp w <- expectWord ("'" <> kw <> "'")
  if w == kw
    then pure sp
    else failAt sp ("expected '" <> kw <> "', got '" <> w <> "'")

describeTok :: Token -> Text
describeTok = \case
  TokWord w      -> "'" <> w <> "'"
  TokRawStr _    -> "raw string"
  TokInterpStr _ -> "string"
  TokVar v       -> "'$" <> v <> "'"
  TokListVar v   -> "'@" <> v <> "'"
  TokLBrace      -> "'{'"
  TokRBrace      -> "'}'"
  TokLBrack      -> "'['"
  TokRBrack      -> "']'"
  TokComma       -> "','"
  TokEq          -> "'='"
  TokEqEq        -> "'=='"
  TokNeq         -> "'!='"
  TokLArrow      -> "'<-'"
  TokLt          -> "'<'"
  TokGt          -> "'>'"
  TokGtGt        -> "'>>'"
  TokLtGt        -> "'<>'"
  TokDotDot      -> "'..'"
  TokBang        -> "'!'"
  TokPipe        -> "'|'"
  TokSep         -> "end of statement"
  TokEOF         -> "end of file"

isStmtEnd :: Token -> Bool
isStmtEnd TokSep    = True
isStmtEnd TokRBrace = True
isStmtEnd TokEOF    = True
isStmtEnd TokPipe   = True
isStmtEnd _         = False

spanJoin :: Span -> Span -> Span
spanJoin a b = Span (spanFile a) (spanStart a) (spanEnd b)

-- ---------------------------------------------------------------------------
-- Blocks & statement lists

parseBlock :: P [Located Stmt]
parseBlock = do
  _ <- expect TokLBrace "'{'"
  skipSeps
  stmts <- parseStmtsUntil TokRBrace
  _ <- expect TokRBrace "'}'"
  pure stmts

parseStmtsUntil :: Token -> P [Located Stmt]
parseStmtsUntil stop = do
  skipSeps
  t <- peek
  if locVal t == stop || locVal t == TokEOF
    then pure []
    else do
      s <- parseStmt
      tAfter <- peek
      case locVal tAfter of
        TokSep              -> next >> (s :) <$> parseStmtsUntil stop
        tok | tok == stop   -> pure [s]
            | tok == TokEOF -> pure [s]
            | otherwise     -> failAt (locSpan tAfter) ("expected newline, ';', or end of block, got " <> describeTok tok)

-- ---------------------------------------------------------------------------
-- Statement dispatch

parseStmt :: P (Located Stmt)
parseStmt = do
  t0 <- peek
  case locVal t0 of
    TokLBrace -> do
      blk <- parseBlock
      t1 <- peek
      case locVal t1 of
        TokPipe -> do
          rest <- parsePipeTail
          pure (Located (locSpan t0) (StmtPipe Nothing (blk : rest)))
        _ -> failAt (locSpan t0) "unexpected '{' (use 'guard { ... }' or follow with '|')"
    _ -> do
      s1 <- parseSingleStmt
      t1 <- peek
      case locVal t1 of
        TokPipe -> do
          rest <- parsePipeTail
          pure (Located (locSpan s1) (StmtPipe Nothing ([s1] : rest)))
        _ -> pure s1

parsePipeStage :: P [Located Stmt]
parsePipeStage = do
  t <- peek
  case locVal t of
    TokLBrace -> parseBlock
    _         -> (: []) <$> parseSingleStmt

parsePipeTail :: P [[Located Stmt]]
parsePipeTail = do
  t <- peek
  case locVal t of
    TokPipe -> do
      _ <- next
      skipSeps
      stage <- parsePipeStage
      (stage :) <$> parsePipeTail
    _ -> pure []

parseSingleStmt :: P (Located Stmt)
parseSingleStmt = do
  t <- peek
  case locVal t of
    TokWord w -> case w of
      "meta"             -> parseMeta
      "entry"            -> parseEntry
      "include"          -> parseInclude
      "def"              -> parseDef
      "let"              -> parseLet
      "cd"        -> parseCd
      "fs.cd"     -> parseCd
      "umask"     -> parseUmask
      "fs.umask"  -> parseUmask
      "fs.mkdir"  -> parseFsMkdir
      "fs.write"  -> parseFsWrite
      "env.set"   -> parseEnvSet
      "env.unset" -> parseEnvUnset
      "env.clear" -> parseEnvClear
      "env.load"  -> parseEnvLoad
      "fd.open"   -> parseFdOpen
      "fd.redir"  -> parseFdRedir
      "fd.copy"   -> parseFdCopy
      "fd.move"   -> parseFdMove
      "fd.swap"   -> parseFdSwap
      "fd.close"         -> parseFdClose
      "fd.heredoc"       -> parseFdHeredoc
      "fd.lock"          -> parseFdLock
      "fd.listen_tcp"    -> parseFdListenTcp
      "fd.listen_unix"   -> parseFdListenUnix
      "sec.no_new_privs" -> parseNoNewPrivs
      "sec.landlock"     -> parseLandlock
      "sec.rlimit"       -> parseRlimit
      "sec.uidgid"       -> parseUidGid
      "sec.cap_drop"     -> parseCapDrop
      "sec.seccomp"      -> parseSeccomp
      "ns.unshare"       -> parseUnshare
      "ns.hostname"      -> parseHostname
      "ns.tmpfs"         -> parseMountTmpfs
      "ns.bind_ro"       -> parseMountBind True
      "ns.bind_rw"       -> parseMountBind False
      "ns.symlink"       -> parseMountSymlink
      "ns.pivot_root"    -> parsePivotRoot
      "ns.remount_ro"    -> parseMountRemountRo
      "ns.proc"          -> parseMountProc
      "proc.pdeathsig"   -> parsePdeathsig
      "proc.subreaper"   -> parseSubreaper
      "proc.cgroup"      -> parseCgroupEnter
      "proc.cgroup_kill" -> parseCgroupKill
      "guard"            -> parseGuard
      "run"       -> parseCmdStmt StmtRun
      "try"       -> parseTry
      "or"        -> parseOr
      "if"        -> parseIf
      "splice"    -> parseSplice
      "match"     -> parseMatch
      "pipe"      -> parsePipe
      "spawn"     -> parseSpawn
      "wait"      -> parseWait
      "for"       -> parseFor
      "each"      -> parseEach
      "each_line" -> parseEachLine
      "repeat"    -> parseRepeat
      "defer"     -> parseDefer
      "timeout"   -> parseTimeout
      "try_exec"  -> parseTryExec
      "chain"     -> parseCmdStmt StmtChain
      "exec"      -> parseCmdStmt StmtExec
      "exit"      -> parseExit
      _           -> parseBareStmt
    _ -> parseBareStmt

-- ---------------------------------------------------------------------------
-- Metadata, entries, includes, definitions & let blocks

parseMeta :: P (Located Stmt)
parseMeta = do
  sp0 <- locSpan <$> next
  fields <- parseMetaObjFields
  pure (Located sp0 (StmtMeta fields))

parseMetaObjFields :: P (Map Text (Located MetaVal))
parseMetaObjFields = do
  _ <- expect TokLBrace "'{' opening metadata object"
  skipSeps
  pairs <- parseMetaPairs
  _ <- expect TokRBrace "'}' closing metadata object"
  pure (Map.fromList pairs)

parseMetaPairs :: P [(Text, Located MetaVal)]
parseMetaPairs = do
  skipSeps
  t <- peek
  case locVal t of
    TokRBrace -> pure []
    _ -> do
      Located _ key <- expectWord "metadata field name"
      _ <- expect TokEq "'=' in meta block"
      val <- parseMetaVal
      tAfter <- peek
      case locVal tAfter of
        TokSep    -> next >> ((key, val) :) <$> parseMetaPairs
        TokComma  -> next >> ((key, val) :) <$> parseMetaPairs
        TokRBrace -> pure [(key, val)]
        tok       -> failAt (locSpan tAfter) ("expected newline, ',', or '}' after metadata field, got " <> describeTok tok)

parseMetaVal :: P (Located MetaVal)
parseMetaVal = do
  t <- peek
  case locVal t of
    TokLBrace -> do
      sp <- locSpan <$> peek
      fields <- parseMetaObjFields
      pure (Located sp (MetaObj (fmap locVal fields)))
    TokLBrack -> do
      sp0 <- locSpan <$> next
      items <- parseBracketItems parseMetaVal
      sp1 <- expect TokRBrack "']'"
      pure (Located (spanJoin sp0 sp1) (MetaList (map locVal items)))
    TokRawStr s -> next >> pure (Located (locSpan t) (MetaStr s))
    TokInterpStr parts -> do
      _ <- next
      case traverse (\case PartLit s -> Just s; PartVar _ -> Nothing) parts of
        Just xs -> pure (Located (locSpan t) (MetaStr (T.concat xs)))
        Nothing -> failAt (locSpan t) "dynamic '$var' interpolation is not allowed inside static 'meta' blocks"
    TokWord w -> do
      _ <- next
      let mv = case w of
            "true"  -> MetaBool True
            "false" -> MetaBool False
            _       -> maybe (MetaStr w) MetaInt (parseDecInt w)
      pure (Located (locSpan t) mv)
    tok -> failAt (locSpan t) ("expected static literal in 'meta' block, got " <> describeTok tok)

parseEntry :: P (Located Stmt)
parseEntry = do
  sp0 <- locSpan <$> next
  name <- expectWord "entry name"
  body <- parseBlock
  pure (Located sp0 (StmtEntry name body))

parseInclude :: P (Located Stmt)
parseInclude = do
  sp0 <- locSpan <$> next
  Located psp pexpr <- parseValExpr
  case staticValText pexpr of
    Just path -> pure (Located sp0 (StmtInclude (Located psp path)))
    Nothing   -> failAt psp "'include' requires a static file path literal"

parseDef :: P (Located Stmt)
parseDef = do
  sp0 <- locSpan <$> next
  name <- expectWord "definition name"
  params <- parseDefParams
  body <- parseBlock
  pure (Located sp0 (StmtDef name params body))

parseDefParams :: P [DefParam]
parseDefParams = do
  t <- peek
  case locVal t of
    TokVar v -> do
      _ <- next
      (DefParam (locSpan t) KindScalar v :) <$> parseDefParams
    TokListVar v -> do
      _ <- next
      (DefParam (locSpan t) KindList v :) <$> parseDefParams
    _ -> pure []

parseLet :: P (Located Stmt)
parseLet = do
  sp0 <- locSpan <$> next
  _ <- expect TokLBrace "'{' after 'let'"
  skipSeps
  binds <- parseBindings
  _ <- expect TokRBrace "'}' closing 'let'"
  pure (Located sp0 (StmtLet binds))

parseBindings :: P [LetBinding]
parseBindings = do
  skipSeps
  t <- peek
  case locVal t of
    TokRBrace -> pure []
    _ -> do
      name <- expectWord "binding name"
      _ <- expect TokEq "'=' in let binding"
      rhs <- parseLetRhs
      tAfter <- peek
      case locVal tAfter of
        TokSep    -> next >> (LetBinding name rhs :) <$> parseBindings
        TokRBrace -> pure [LetBinding name rhs]
        tok       -> failAt (locSpan tAfter) ("expected newline or '}' after let binding, got " <> describeTok tok)

parseLetRhs :: P (Located LetRhs)
parseLetRhs = do
  t <- peek
  case locVal t of
    TokLBrack    -> (\l -> Located (locSpan l) (RhsList l)) <$> parseListExpr
    TokListVar _ -> (\l -> Located (locSpan l) (RhsList l)) <$> parseListExpr
    TokWord "env.get" -> do
      sp <- locSpan <$> next
      Located _ var <- expectWord "environment variable name"
      mdef <- parseOptionalKeyVal "default"
      pure (Located sp (RhsEnvGet var mdef False))
    TokWord "env.take" -> do
      sp <- locSpan <$> next
      Located _ var <- expectWord "environment variable name"
      mdef <- parseOptionalKeyVal "default"
      pure (Located sp (RhsEnvGet var mdef True))
    TokWord "capture" -> do
      sp <- locSpan <$> next
      opts <- parseCaptureOpts defaultCaptureOpts
      body <- parseBlock
      pure (Located sp (RhsCapture opts body))
    TokWord "stdin.read" -> do
      sp <- locSpan <$> next
      noChomp <- parseOptionalBoolOpt "no_chomp" False
      pure (Located sp (RhsReadStdin (not noChomp)))
    TokWord "fs.glob" -> do
      sp <- locSpan <$> next
      pat <- parseValExpr
      allowEmpty <- parseOptionalBoolOpt "allow_empty" False
      pure (Located sp (RhsGlob pat allowEmpty))
    TokWord "str.split" -> do
      sp <- locSpan <$> next
      delim <- parseValExpr
      target <- parseValExpr
      pure (Located sp (RhsSplit delim target))
    TokWord "meta.get" -> do
      sp <- locSpan <$> next
      Located _ key <- expectWord "metadata key"
      pure (Located sp (RhsMetaGet key))
    TokWord "meta.list" -> do
      sp <- locSpan <$> next
      Located _ key <- expectWord "metadata list key"
      pure (Located sp (RhsMetaList key))
    TokWord "fs.cwd" -> do
      sp <- locSpan <$> next
      pure (Located sp RhsCwd)
    TokWord "proc.pid" -> do
      sp <- locSpan <$> next
      pure (Located sp RhsPid)
    _ -> (\v -> Located (locSpan v) (RhsVal v)) <$> parseValExpr

parseCaptureOpts :: CaptureOpts -> P CaptureOpts
parseCaptureOpts opts = do
  t <- peek
  case locVal t of
    TokWord "no_chomp" -> do
      _ <- next
      _ <- expect TokEq "'='"
      b <- parseBoolLit
      parseCaptureOpts opts { capChomp = not b }
    TokWord "allow_fail" -> do
      _ <- next
      _ <- expect TokEq "'='"
      b <- parseBoolLit
      parseCaptureOpts opts { capAllowFail = b }
    TokWord "max_bytes" -> do
      _ <- next
      _ <- expect TokEq "'='"
      Located qsp qw <- expectWord "byte limit (e.g. 64KiB, 1MiB, unlimited)"
      case parseQuantity RlimAs qw of
        Just n | n > 0 -> parseCaptureOpts opts { capMaxBytes = Just n }
        _              -> failAt qsp ("invalid capture max_bytes: '" <> qw <> "' (expected positive size or 'unlimited')")
    _ -> pure opts

-- ---------------------------------------------------------------------------
-- State combinators

parseCd :: P (Located Stmt)
parseCd = do
  sp <- locSpan <$> next
  dir <- parseValExpr
  pure (Located sp (StmtCd dir))

parseUmask :: P (Located Stmt)
parseUmask = do
  sp <- locSpan <$> next
  Located wsp w <- expectWord "octal umask (e.g. 0027)"
  case parseOctal w of
    Just m  -> pure (Located sp (StmtUmask m))
    Nothing -> failAt wsp ("invalid octal umask: '" <> w <> "'")

parseFsMkdir :: P (Located Stmt)
parseFsMkdir = do
  sp <- locSpan <$> next
  dir <- parseValExpr
  mode <- parseOptionalOctalOpt "mode" 0o755
  pure (Located sp (StmtFsMkdir dir mode))

parseFsWrite :: P (Located Stmt)
parseFsWrite = do
  sp <- locSpan <$> next
  path <- parseValExpr
  content <- parseValExpr
  (mode, atomic) <- parseFsWriteOpts 0o644 False
  pure (Located sp (StmtFsWrite path content mode atomic))
  where
    parseFsWriteOpts mode atomic = do
      t <- peek
      case locVal t of
        TokWord "mode" -> do
          _ <- next
          _ <- expect TokEq "'='"
          Located msp mw <- expectWord "octal mode (e.g. 0644)"
          case parseOctal mw of
            Just m  -> parseFsWriteOpts m atomic
            Nothing -> failAt msp ("invalid octal mode: '" <> mw <> "'")
        TokWord "atomic" -> do
          _ <- next
          _ <- expect TokEq "'='"
          b <- parseBoolLit
          parseFsWriteOpts mode b
        _ -> pure (mode, atomic)

parseOptionalOctalOpt :: Text -> FileMode -> P FileMode
parseOptionalOctalOpt key defMode = do
  t <- peek
  case locVal t of
    TokWord w | w == key -> do
      _ <- next
      _ <- expect TokEq "'='"
      Located msp mw <- expectWord ("octal " <> key <> " (e.g. 0755)")
      case parseOctal mw of
        Just m  -> pure m
        Nothing -> failAt msp ("invalid octal " <> key <> ": '" <> mw <> "'")
    _ -> pure defMode

parseEnvSet :: P (Located Stmt)
parseEnvSet = do
  sp <- locSpan <$> next
  Located _ name <- expectWord "environment variable name"
  val <- parseValExpr
  pure (Located sp (StmtEnvSet name val))

parseEnvUnset :: P (Located Stmt)
parseEnvUnset = do
  sp <- locSpan <$> next
  Located _ name <- expectWord "environment variable name"
  pure (Located sp (StmtEnvUnset name))

parseEnvClear :: P (Located Stmt)
parseEnvClear = do
  sp <- locSpan <$> next
  t <- peek
  keep <- case locVal t of
    TokWord "keep" -> do
      _ <- next
      _ <- expect TokEq "'='"
      parseNameList
    _ -> pure []
  pure (Located sp (StmtEnvClear keep))

parseEnvLoad :: P (Located Stmt)
parseEnvLoad = do
  sp <- locSpan <$> next
  path <- parseValExpr
  opt <- parseOptionalBoolOpt "optional" False
  pure (Located sp (StmtEnvLoad path opt))

parseFdOpen :: P (Located Stmt)
parseFdOpen = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  Located msp mw <- expectWord "open mode (read|write|append|rw|excl)"
  mode <- case mw of
    "read"   -> pure OpenRead
    "write"  -> pure OpenWrite
    "append" -> pure OpenAppend
    "rw"     -> pure OpenRW
    "excl"   -> pure OpenExcl
    _        -> failAt msp ("unknown fd.open mode '" <> mw <> "' (expected read|write|append|rw|excl)")
  path <- parseValExpr
  opts <- parseOpenOpts defaultOpenOpts
  pure (Located sp (StmtFdOpen fd mode opts path))

parseFdRedir :: P (Located Stmt)
parseFdRedir = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  opTok <- next
  mode <- case locVal opTok of
    TokLt   -> pure OpenRead
    TokGt   -> pure OpenWrite
    TokGtGt -> pure OpenAppend
    TokLtGt -> pure OpenRW
    tok     -> failAt (locSpan opTok) ("expected redirection operator (<, >, >>, <>), got " <> describeTok tok)
  path <- parseValExpr
  opts <- parseOpenOpts defaultOpenOpts
  pure (Located sp (StmtFdOpen fd mode opts path))

parseOpenOpts :: OpenOpts -> P OpenOpts
parseOpenOpts opts = do
  t <- peek
  case locVal t of
    TokWord "nonblock" -> do
      _ <- next
      _ <- expect TokEq "'='"
      b <- parseBoolLit
      parseOpenOpts opts { openNonBlock = b }
    TokWord "then_block" -> do
      _ <- next
      _ <- expect TokEq "'='"
      b <- parseBoolLit
      parseOpenOpts opts { openThenBlock = b }
    _ -> pure opts

parseFdCopy :: P (Located Stmt)
parseFdCopy = do
  sp <- locSpan <$> next
  dst <- parseFdNum
  _ <- expect TokLArrow "'<-'"
  src <- parseFdNum
  pure (Located sp (StmtFdCopy dst src))

parseFdMove :: P (Located Stmt)
parseFdMove = do
  sp <- locSpan <$> next
  dst <- parseFdNum
  _ <- expect TokLArrow "'<-'"
  src <- parseFdNum
  pure (Located sp (StmtFdMove dst src))

parseFdSwap :: P (Located Stmt)
parseFdSwap = do
  sp <- locSpan <$> next
  a <- parseFdNum
  b <- parseFdNum
  pure (Located sp (StmtFdSwap a b))

parseFdClose :: P (Located Stmt)
parseFdClose = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  t <- peek
  case locVal t of
    TokDotDot -> next >> pure (Located sp (StmtFdCloseFrom fd))
    _         -> pure (Located sp (StmtFdClose fd))

parseFdHeredoc :: P (Located Stmt)
parseFdHeredoc = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  txt <- parseValExpr
  pure (Located sp (StmtFdHeredoc fd txt))

parseFdLock :: P (Located Stmt)
parseFdLock = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  Located msp mw <- expectWord "lock mode (shared|exclusive)"
  mode <- case mw of
    "shared"    -> pure LockShared
    "exclusive" -> pure LockExclusive
    _           -> failAt msp ("unknown fd.lock mode '" <> mw <> "' (expected shared|exclusive)")
  nb <- parseOptionalBoolOpt "nonblock" False
  pure (Located sp (StmtFdLock fd mode nb))

parseFdListenTcp :: P (Located Stmt)
parseFdListenTcp = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  t <- peek
  (hostVal, port) <- case locVal t of
    TokWord "host" -> do
      _ <- next
      _ <- expect TokEq "'='"
      h <- parseValExpr
      _ <- expectKeyword "port"
      _ <- expect TokEq "'='"
      p <- parsePortNum
      pure (h, p)
    _ -> do
      Located asp addrExpr <- parseValExpr
      case staticValText addrExpr of
        Just raw -> case splitHostPort raw of
          Just (h, p) -> pure (Located asp (ValLit h), p)
          Nothing     -> failAt asp ("invalid TCP address '" <> raw <> "' (expected host:port, e.g. 127.0.0.1:8080)")
        Nothing -> failAt asp "for dynamic host values, use: fd.listen_tcp <fd> host=$HOST port=8080"
  backlog <- maybe 128 id <$> parseOptionalIntOpt "backlog"
  pure (Located sp (StmtFdListenTcp fd hostVal port backlog))

staticValText :: ValExpr -> Maybe Text
staticValText = \case
  ValLit t              -> Just t
  ValInterp parts       -> T.concat <$> mapM (\case PartLit s -> Just s; PartVar _ -> Nothing) parts
  ValConcat xs          -> T.concat <$> mapM staticValText xs
  ValVar _              -> Nothing

splitHostPort :: Text -> Maybe (Text, Int)
splitHostPort raw
  | Just rest <- T.stripPrefix "[" raw =
      case T.breakOn "]:" rest of
        (h, after) | not (T.null after) -> do
          p <- parseDecInt (T.drop 2 after)
          if p >= 0 && p <= 65535 then Just (h, p) else Nothing
        _ -> Nothing
  | otherwise =
      let (revPort, revHostColon) = T.breakOn ":" (T.reverse raw)
      in if T.null revHostColon
           then Nothing
           else do
             let h = T.reverse (T.drop 1 revHostColon)
             p <- parseDecInt (T.reverse revPort)
             if p >= 0 && p <= 65535 then Just (h, p) else Nothing

parsePortNum :: P Int
parsePortNum = do
  Located sp w <- expectWord "port number (0..65535)"
  case parseDecInt w of
    Just n | n >= 0 && n <= 65535 -> pure n
    _ -> failAt sp ("invalid port number: '" <> w <> "'")

parseFdListenUnix :: P (Located Stmt)
parseFdListenUnix = do
  sp <- locSpan <$> next
  fd <- parseFdNum
  path <- parseValExpr
  backlog <- maybe 128 id <$> parseOptionalIntOpt "backlog"
  pure (Located sp (StmtFdListenUnix fd path backlog))

parseUidGid :: P (Located Stmt)
parseUidGid = do
  sp <- locSpan <$> next
  t <- peek
  (u, g) <- case locVal t of
    TokWord "user" -> do
      _ <- next
      _ <- expect TokEq "'='"
      uv <- parseValExpr
      _ <- expectKeyword "group"
      _ <- expect TokEq "'='"
      gv <- parseValExpr
      pure (uv, gv)
    _ -> do
      uv <- parseValExpr
      gv <- parseValExpr
      pure (uv, gv)
  pure (Located sp (StmtUidGid u g))

parseCapDrop :: P (Located Stmt)
parseCapDrop = do
  sp <- locSpan <$> next
  _ <- expectKeyword "all"
  t <- peek
  keep <- case locVal t of
    TokWord "keep" -> do
      _ <- next
      _ <- expect TokEq "'='"
      _ <- expect TokLBrack "'['"
      cs <- parseBracketItems parseCapLit
      _ <- expect TokRBrack "']'"
      pure cs
    _ -> pure []
  pure (Located sp (StmtCapDrop keep))

parseCapLit :: P Cap
parseCapLit = do
  Located sp w <- expectWord "Linux capability name (e.g. NET_BIND_SERVICE)"
  let norm = T.toUpper (maybe w id (T.stripPrefix "CAP_" (T.toUpper w)))
  case norm of
    "CHOWN"            -> pure CapChown
    "DAC_OVERRIDE"     -> pure CapDacOverride
    "FOWNER"           -> pure CapFowner
    "KILL"             -> pure CapKill
    "SETGID"           -> pure CapSetgid
    "SETUID"           -> pure CapSetuid
    "NET_BIND_SERVICE" -> pure CapNetBindService
    "NET_ADMIN"        -> pure CapNetAdmin
    "NET_RAW"          -> pure CapNetRaw
    "SYS_CHROOT"       -> pure CapSysChroot
    "SYS_PTRACE"       -> pure CapSysPtrace
    "SYS_ADMIN"        -> pure CapSysAdmin
    "SYS_NICE"         -> pure CapSysNice
    "SYS_RESOURCE"     -> pure CapSysResource
    _                  -> failAt sp ("unknown Linux capability: '" <> w <> "'")

parseSeccomp :: P (Located Stmt)
parseSeccomp = do
  sp <- locSpan <$> next
  t0 <- peek
  case locVal t0 of
    TokWord "file" -> do
      _ <- next
      _ <- expect TokEq "'='"
      fp <- parseValExpr
      pure (Located sp (StmtSeccomp (SeccompByFile fp)))
    _ -> do
      (mProf, denies) <- parseSeccompAttrs Nothing []
      spec <- case (mProf, denies) of
        (Nothing, []) ->
          failAt sp "expected 'profile=', 'deny=[...]', or 'file=' after 'sec.seccomp'"
        (Just p, []) ->
          pure (SeccompByProfile p)
        (mp, ds) ->
          pure (SeccompComposed mp ds)
      pure (Located sp (StmtSeccomp spec))
  where
    parseSeccompAttrs mProf denies = do
      t <- peek
      case locVal t of
        TokWord "profile" -> do
          _ <- next
          _ <- expect TokEq "'='"
          Located psp pw <- expectWord "seccomp profile (hardened|no-ptrace|no-io-uring)"
          p <- case pw of
            "hardened"    -> pure SeccompHardened
            "no-ptrace"   -> pure SeccompNoPtrace
            "no-io-uring" -> pure SeccompNoIoUring
            _             -> failAt psp ("unknown seccomp profile '" <> pw <> "' (expected hardened|no-ptrace|no-io-uring)")
          parseSeccompAttrs (Just p) denies
        TokWord "deny" -> do
          _ <- next
          _ <- expect TokEq "'='"
          _ <- expect TokLBrack "'['"
          ds <- parseBracketItems parseSyscallName
          _ <- expect TokRBrack "']'"
          parseSeccompAttrs mProf (denies ++ ds)
        _ -> pure (mProf, denies)

    parseSyscallName = do
      Located nsp nw <- expectWord "Linux syscall name (e.g. clone3, ptrace)"
      if Set.member nw knownSeccompSyscalls
        then pure nw
        else failAt nsp ("unknown seccomp syscall '" <> nw <> "'")

parseUnshare :: P (Located Stmt)
parseUnshare = do
  sp <- locSpan <$> next
  (nss, mapRoot) <- go [] True
  if null nss
    then failAt sp "'ns.unshare' requires at least one namespace (user|net|mount|ipc|uts|pid|cgroup)"
    else pure (Located sp (StmtUnshare (reverse nss) mapRoot))
  where
    go acc mr = do
      t <- peek
      if isStmtEnd (locVal t)
        then pure (acc, mr)
        else case locVal t of
          TokWord "map_root" -> do
            _ <- next
            _ <- expect TokEq "'='"
            b <- parseBoolLit
            go acc b
          _ -> do
            Located nsp nw <- expectWord "namespace (user|net|mount|ipc|uts|pid|cgroup)"
            ns <- case nw of
              "user"   -> pure NsUser
              "net"    -> pure NsNet
              "mount"  -> pure NsMount
              "ipc"    -> pure NsIpc
              "uts"    -> pure NsUts
              "pid"    -> pure NsPid
              "cgroup" -> pure NsCgroup
              _        -> failAt nsp ("unknown namespace: '" <> nw <> "'")
            go (ns : acc) mr

parseHostname :: P (Located Stmt)
parseHostname = do
  sp <- locSpan <$> next
  h <- parseValExpr
  pure (Located sp (StmtHostname h))

parseMountTmpfs :: P (Located Stmt)
parseMountTmpfs = do
  sp <- locSpan <$> next
  target <- parseValExpr
  msz <- do
    t <- peek
    case locVal t of
      TokWord "size" -> do
        _ <- next
        _ <- expect TokEq "'='"
        Located qsp qw <- expectWord "tmpfs size (e.g. 64MiB)"
        case parseQuantity RlimAs qw of
          Just n | n > 0 && n /= maxBound -> pure (Just n)
          _ -> failAt qsp ("invalid tmpfs size: '" <> qw <> "'")
      _ -> pure Nothing
  pure (Located sp (StmtMountTmpfs target msz))

parseMountBind :: Bool -> P (Located Stmt)
parseMountBind ro = do
  sp <- locSpan <$> next
  src <- parseValExpr
  dst <- parseValExpr
  pure (Located sp (StmtMountBind src dst ro))

parseMountSymlink :: P (Located Stmt)
parseMountSymlink = do
  sp <- locSpan <$> next
  tgt <- parseValExpr
  lnk <- parseValExpr
  pure (Located sp (StmtMountSymlink tgt lnk))

parsePivotRoot :: P (Located Stmt)
parsePivotRoot = do
  sp <- locSpan <$> next
  nr <- parseValExpr
  pure (Located sp (StmtPivotRoot nr))

parseMountRemountRo :: P (Located Stmt)
parseMountRemountRo = do
  sp <- locSpan <$> next
  tgt <- parseValExpr
  pure (Located sp (StmtMountRemountRo tgt))

parseMountProc :: P (Located Stmt)
parseMountProc = do
  sp <- locSpan <$> next
  tgt <- parseValExpr
  pure (Located sp (StmtMountProc tgt))

parseCgroupEnter :: P (Located Stmt)
parseCgroupEnter = do
  sp <- locSpan <$> next
  dir <- parseValExpr
  pure (Located sp (StmtCgroupEnter dir))

parseCgroupKill :: P (Located Stmt)
parseCgroupKill = do
  sp <- locSpan <$> next
  dir <- parseValExpr
  pure (Located sp (StmtCgroupKill dir))

parseNoNewPrivs :: P (Located Stmt)
parseNoNewPrivs = do
  sp <- locSpan <$> next
  pure (Located sp StmtNoNewPrivs)

parseSubreaper :: P (Located Stmt)
parseSubreaper = do
  sp <- locSpan <$> next
  pure (Located sp StmtSubreaper)

parsePdeathsig :: P (Located Stmt)
parsePdeathsig = do
  sp <- locSpan <$> next
  sig <- parseSigLit
  pure (Located sp (StmtPdeathsig sig))

parseRlimit :: P (Located Stmt)
parseRlimit = do
  sp <- locSpan <$> next
  lims <- parseRlimitPairs
  if null lims
    then failAt sp "'sec.rlimit' requires at least one limit (e.g. nofile=65536 as=512MiB)"
    else pure (Located sp (StmtRlimit lims))

parseRlimitPairs :: P [(RlimitKind, Word64)]
parseRlimitPairs = do
  t <- peek
  if isStmtEnd (locVal t)
    then pure []
    else do
      Located ksp kw <- expectWord "rlimit resource"
      kind <- case kw of
        "nofile"  -> pure RlimNofile
        "as"      -> pure RlimAs
        "mem"     -> pure RlimAs
        "nproc"   -> pure RlimNproc
        "core"    -> pure RlimCore
        "cpu"     -> pure RlimCpu
        "fsize"   -> pure RlimFsize
        "memlock" -> pure RlimMemlock
        "stack"   -> pure RlimStack
        _         -> failAt ksp ("unknown rlimit resource '" <> kw <> "'")
      _ <- expect TokEq "'='"
      Located vsp vw <- expectWord "rlimit quantity"
      qty <- case parseQuantity kind vw of
        Just q  -> pure q
        Nothing -> failAt vsp ("invalid rlimit quantity: '" <> vw <> "'")
      ((kind, qty) :) <$> parseRlimitPairs

parseLandlock :: P (Located Stmt)
parseLandlock = do
  sp <- locSpan <$> next
  _ <- expect TokLBrace "'{' after 'sec.landlock'"
  skipSeps
  rules <- parseLandlockRules
  _ <- expect TokRBrace "'}' closing 'sec.landlock'"
  pure (Located sp (StmtLandlock rules))

parseLandlockRules :: P [LandlockRule (Located ValExpr)]
parseLandlockRules = do
  skipSeps
  t <- peek
  case locVal t of
    TokRBrace -> pure []
    _ -> do
      Located ksp kw <- expectWord "landlock directive (ro|rx|rw|rwx|tcp_bind|tcp_connect|udp_bind|udp_connect|net|scope)"
      rs <- case kw of
        "ro"          -> map (LLPath LLRead) <$> parseOneOrMoreVals ksp
        "rx"          -> map (LLPath LLReadExec) <$> parseOneOrMoreVals ksp
        "rw"          -> map (LLPath LLReadWrite) <$> parseOneOrMoreVals ksp
        "rwx"         -> map (LLPath LLReadWriteExec) <$> parseOneOrMoreVals ksp
        "tcp_bind"    -> map (LLNet LLBindTcp) <$> parseOneOrMorePorts ksp
        "tcp_connect" -> map (LLNet LLConnectTcp) <$> parseOneOrMorePorts ksp
        "udp_bind"    -> map (LLNet LLBindUdp) <$> parseOneOrMorePorts ksp
        "udp_connect" -> map (LLNet LLConnectUdp) <$> parseOneOrMorePorts ksp
        "net" -> do
          _ <- expectKeyword "none"
          pure [LLNetNone]
        "scope" -> parseScopes ksp
        _ -> failAt ksp ("unknown landlock rule '" <> kw <> "'")
      tAfter <- peek
      case locVal tAfter of
        TokSep    -> next >> (rs ++) <$> parseLandlockRules
        TokRBrace -> pure rs
        tok       -> failAt (locSpan tAfter) ("expected newline or '}' after landlock rule, got " <> describeTok tok)

parseOneOrMoreVals :: Span -> P [Located ValExpr]
parseOneOrMoreVals sp = do
  vs <- go
  if null vs then failAt sp "expected at least one path" else pure vs
  where
    go = do
      t <- peek
      if isStmtEnd (locVal t) then pure [] else (:) <$> parseValExpr <*> go

parseOneOrMorePorts :: Span -> P [Int]
parseOneOrMorePorts sp = do
  ps <- go
  if null ps then failAt sp "expected at least one port number" else pure ps
  where
    go = do
      t <- peek
      if isStmtEnd (locVal t)
        then pure []
        else do
          Located psp pw <- expectWord "port number (0..65535)"
          case parseDecInt pw of
            Just n | n >= 0 && n <= 65535 -> (n :) <$> go
            _ -> failAt psp ("invalid port number: '" <> pw <> "'")

parseScopes :: Span -> P [LandlockRule (Located ValExpr)]
parseScopes sp = do
  ss <- go
  if null ss then failAt sp "expected at least one scope (signals|abstract_unix)" else pure ss
  where
    go = do
      t <- peek
      if isStmtEnd (locVal t)
        then pure []
        else do
          Located ssp sw <- expectWord "landlock scope (signals|abstract_unix)"
          sc <- case sw of
            "signals"       -> pure (LLScope LLScopeSignals)
            "abstract_unix" -> pure (LLScope LLScopeAbstractUnix)
            _               -> failAt ssp ("unknown landlock scope '" <> sw <> "'")
          (sc :) <$> go

parseTimeout :: P (Located Stmt)
parseTimeout = do
  sp <- locSpan <$> next
  Located dsp dw <- expectWord "timeout duration (e.g. 500ms, 5s, 2m)"
  ms <- case parseDurationMs dw of
    Just n | n > 0 -> pure n
    _              -> failAt dsp ("invalid duration: '" <> dw <> "' (expected e.g. 500ms, 5s, 2m)")
  sig <- do
    t <- peek
    case locVal t of
      TokWord "sig" -> do
        _ <- next
        _ <- expect TokEq "'='"
        parseSigLit
      _ -> pure SigTerm
  body <- parseBlock
  pure (Located sp (StmtTimeout ms sig body))

parseSigLit :: P Sig
parseSigLit = do
  Located sp w <- expectWord "signal name (TERM|KILL|INT|HUP|USR1|USR2)"
  case T.toUpper (maybe w id (T.stripPrefix "SIG" (T.toUpper w))) of
    "TERM" -> pure SigTerm
    "KILL" -> pure SigKill
    "INT"  -> pure SigInt
    "HUP"  -> pure SigHup
    "USR1" -> pure SigUsr1
    "USR2" -> pure SigUsr2
    _      -> failAt sp ("unknown signal: '" <> w <> "'")

parseDurationMs :: Text -> Maybe Int
parseDurationMs t
  | Just d <- T.stripSuffix "ms" t = parsePosInt d
  | Just d <- T.stripSuffix "s"  t = (* 1000) <$> parsePosInt d
  | Just d <- T.stripSuffix "m"  t = (* 60000) <$> parsePosInt d
  | Just d <- T.stripSuffix "h"  t = (* 3600000) <$> parsePosInt d
  | otherwise                      = (* 1000) <$> parsePosInt t
  where
    parsePosInt x = case parseDecInt x of
      Just n | n >= 0 -> Just n
      _               -> Nothing

parseQuantity :: RlimitKind -> Text -> Maybe Word64
parseQuantity _ "unlimited" = Just maxBound
parseQuantity RlimCpu t
  | Just d <- T.stripSuffix "s" t = parseWord64 d
  | Just d <- T.stripSuffix "m" t = (* 60) <$> parseWord64 d
  | Just d <- T.stripSuffix "h" t = (* 3600) <$> parseWord64 d
  | otherwise                     = parseWord64 t
parseQuantity _ t
  | Just d <- T.stripSuffix "KiB" t = (* 1024) <$> parseWord64 d
  | Just d <- T.stripSuffix "MiB" t = (* (1024 * 1024)) <$> parseWord64 d
  | Just d <- T.stripSuffix "GiB" t = (* (1024 * 1024 * 1024)) <$> parseWord64 d
  | Just d <- T.stripSuffix "KB"  t = (* 1000) <$> parseWord64 d
  | Just d <- T.stripSuffix "MB"  t = (* 1000000) <$> parseWord64 d
  | Just d <- T.stripSuffix "GB"  t = (* 1000000000) <$> parseWord64 d
  | otherwise                       = parseWord64 t

parseWord64 :: Text -> Maybe Word64
parseWord64 t =
  let s = T.unpack t
  in if not (null s) && all isDigit s then Just (read s) else Nothing

-- ---------------------------------------------------------------------------
-- Control & delimited continuation statements

parseGuard :: P (Located Stmt)
parseGuard = do
  sp <- locSpan <$> next
  t <- peek
  neg <- case locVal t of
    TokBang -> next >> pure True
    _       -> pure False
  body <- parseBlock
  pure (Located sp (StmtGuard neg body))

parseTry :: P (Located Stmt)
parseTry = do
  sp <- locSpan <$> next
  mvar <- parseOptionalAssignVar
  body <- parseBlock
  pure (Located sp (StmtTry mvar body))

parseOr :: P (Located Stmt)
parseOr = do
  sp <- locSpan <$> next
  b1 <- parseBlock
  b2 <- parseBlock
  rest <- parseMoreBlocks
  pure (Located sp (StmtOr (b1 : b2 : rest)))

parseMoreBlocks :: P [[Located Stmt]]
parseMoreBlocks = do
  t <- peek
  case locVal t of
    TokLBrace -> (:) <$> parseBlock <*> parseMoreBlocks
    _         -> pure []

parseIf :: P (Located Stmt)
parseIf = do
  sp <- locSpan <$> next
  cond <- parseCondExpr
  thn <- parseBlock
  mels <- parseOptionalElse (Just ("if", parseIf))
  pure (Located sp (StmtIf cond thn mels))

parseSplice :: P (Located Stmt)
parseSplice = do
  sp <- locSpan <$> next
  t <- peek
  case locVal t of
    TokWord "match" -> do
      _ <- next
      scrut <- parseValExpr
      arms <- parseMatchBlock sp
      pure (Located sp (StmtSpliceMatch scrut arms))
    _ -> do
      cond <- parseCondExpr
      thn <- parseBlock
      mels <- parseOptionalElse (Just ("splice", parseSplice))
      pure (Located sp (StmtSplice cond thn mels))

parseMatch :: P (Located Stmt)
parseMatch = do
  sp <- locSpan <$> next
  scrut <- parseValExpr
  arms <- parseMatchBlock sp
  pure (Located sp (StmtMatch scrut arms))

parseMatchBlock :: Span -> P [MatchArm]
parseMatchBlock hdrSp = do
  _ <- expect TokLBrace "'{' starting match arms"
  skipSeps
  arms <- parseMatchArms
  _ <- expect TokRBrace "'}' closing match"
  if null arms
    then failAt hdrSp "'match' requires at least one arm"
    else pure arms

parseMatchArms :: P [MatchArm]
parseMatchArms = do
  skipSeps
  t <- peek
  case locVal t of
    TokRBrace -> pure []
    _ -> do
      arm <- parseOneMatchArm
      skipSeps
      (arm :) <$> parseMatchArms

parseOneMatchArm :: P MatchArm
parseOneMatchArm = do
  t <- peek
  let sp = locSpan t
  pat <- case locVal t of
    TokWord "_" -> do
      _ <- next
      pure PatWildcard
    _ -> do
      v1 <- parseValExpr
      rest <- parseMoreMatchPats
      pure (PatVals (v1 : rest))
  body <- parseBlock
  pure (MatchArm sp pat body)

parseMoreMatchPats :: P [Located ValExpr]
parseMoreMatchPats = do
  t <- peek
  case locVal t of
    TokPipe -> next >> (:) <$> parseValExpr <*> parseMoreMatchPats
    _       -> pure []

parseOptionalElse :: Maybe (Text, P (Located Stmt)) -> P (Maybe [Located Stmt])
parseOptionalElse mChain = do
  t <- peek
  case locVal t of
    TokWord "else" -> do
      _ <- next
      t2 <- peek
      case (mChain, locVal t2) of
        (Just (kw, chainP), TokWord w) | w == kw -> do
          sub <- chainP
          pure (Just [sub])
        _ -> Just <$> parseBlock
    _ -> pure Nothing

parsePipe :: P (Located Stmt)
parsePipe = do
  sp <- locSpan <$> next
  mvar <- parseOptionalAssignVar
  b1 <- parseBlock
  rest <- parseMoreBlocks
  case (mvar, rest) of
    (Just _, _ : _) ->
      failAt sp "'pipe VAR = { ... }' binds a single producer PID and accepts only one block"
    _ ->
      pure (Located sp (StmtPipe mvar (b1 : rest)))

parseSpawn :: P (Located Stmt)
parseSpawn = do
  sp <- locSpan <$> next
  mvar <- parseOptionalAssignVar
  body <- parseBlock
  pure (Located sp (StmtSpawn mvar body))

parseWait :: P (Located Stmt)
parseWait = do
  sp <- locSpan <$> next
  mvar <- parseOptionalAssignVar
  pidVal <- parseValExpr
  pure (Located sp (StmtWait mvar pidVal))

parseFor :: P (Located Stmt)
parseFor = do
  sp <- locSpan <$> next
  var <- expectWord "loop variable name"
  _ <- expectKeyword "in"
  t <- peek
  case locVal t of
    TokWord "stdin" -> do
      _ <- next
      mdelim <- parseOptionalKeyVal "delim"
      let delim = maybe (Located sp (ValLit "\n")) id mdelim
      body <- parseBlock
      pure (Located sp (StmtForStdin var delim body))
    _ -> do
      lst <- parseListExpr
      mjobs <- parseOptionalIntOpt "jobs"
      body <- parseBlock
      pure (Located sp (StmtForList var lst mjobs body))

parseEach :: P (Located Stmt)
parseEach = do
  sp <- locSpan <$> next
  var <- expectWord "loop variable name"
  _ <- expectKeyword "in"
  lst <- parseListExpr
  mjobs <- parseOptionalIntOpt "jobs"
  pure (Located sp (StmtEach var lst mjobs))

parseEachLine :: P (Located Stmt)
parseEachLine = do
  sp <- locSpan <$> next
  var <- expectWord "line variable name"
  mdelim <- parseOptionalKeyVal "delim"
  let delim = maybe (Located sp (ValLit "\n")) id mdelim
  pure (Located sp (StmtEachLine var delim))

parseRepeat :: P (Located Stmt)
parseRepeat = do
  sp <- locSpan <$> next
  (okCodes, mMax) <- parseRepeatOpts ([0], Nothing)
  body <- parseBlock
  pure (Located sp (StmtRepeat mMax okCodes body))
  where
    parseRepeatOpts (oks, mm) = do
      t <- peek
      case locVal t of
        TokWord "ok" -> do
          _ <- next
          _ <- expect TokEq "'='"
          xs <- parseIntList
          parseRepeatOpts (xs, mm)
        TokWord "max" -> do
          _ <- next
          _ <- expect TokEq "'='"
          Located msp mw <- expectWord "positive max iterations"
          case parseDecInt mw of
            Just n | n >= 1 -> parseRepeatOpts (oks, Just n)
            _               -> failAt msp ("'repeat max' must be >= 1, got '" <> mw <> "'")
        _ -> pure (oks, mm)

parseDefer :: P (Located Stmt)
parseDefer = do
  sp <- locSpan <$> next
  body <- parseBlock
  pure (Located sp (StmtDefer body))

parseTryExec :: P (Located Stmt)
parseTryExec = do
  sp <- locSpan <$> next
  body <- parseBlock
  pure (Located sp (StmtTryExec body))

parseCmdStmt :: (Located ValExpr -> [ArgExpr] -> Stmt) -> P (Located Stmt)
parseCmdStmt ctor = do
  sp <- locSpan <$> next
  prog <- parseValExpr
  args <- parseCmdArgs
  pure (Located sp (ctor prog args))

parseExit :: P (Located Stmt)
parseExit = do
  sp <- locSpan <$> next
  code <- parseIntLit
  pure (Located sp (StmtExit code))

parseBareStmt :: P (Located Stmt)
parseBareStmt = do
  prog <- parseValExpr
  args <- parseCmdArgs
  pure (Located (locSpan prog) (StmtBare prog args))

-- ---------------------------------------------------------------------------
-- Conditions, values, lists, command arguments

parseCondExpr :: P (Located CondExpr)
parseCondExpr = do
  t <- peek
  mt2 <- peekNext
  case (locVal t, fmap locVal mt2) of
    (TokBang, _) -> do
      sp <- locSpan <$> next
      sub <- parseCondExpr
      pure (Located (spanJoin sp (locSpan sub)) (CondExprNot sub))
    (TokLBrace, _) -> do
      sp <- locSpan <$> peek
      body <- parseBlock
      pure (Located sp (CondExprBlock body))
    (TokWord "fs.exists", nextTok) | nextTok /= Just TokEqEq && nextTok /= Just TokNeq -> do
      sp <- locSpan <$> next
      p <- parseValExpr
      pure (Located (spanJoin sp (locSpan p)) (CondExprExists p))
    (TokWord "fs.is_file", nextTok) | nextTok /= Just TokEqEq && nextTok /= Just TokNeq -> do
      sp <- locSpan <$> next
      p <- parseValExpr
      pure (Located (spanJoin sp (locSpan p)) (CondExprIsFile p))
    (TokWord "fs.is_dir", nextTok) | nextTok /= Just TokEqEq && nextTok /= Just TokNeq -> do
      sp <- locSpan <$> next
      p <- parseValExpr
      pure (Located (spanJoin sp (locSpan p)) (CondExprIsDir p))
    _ -> do
      lhs <- parseValExpr
      op <- next
      case locVal op of
        TokEqEq -> do
          rhs <- parseValExpr
          pure (Located (spanJoin (locSpan lhs) (locSpan rhs)) (CondExprEq lhs rhs))
        TokNeq -> do
          rhs <- parseValExpr
          pure (Located (spanJoin (locSpan lhs) (locSpan rhs)) (CondExprNeq lhs rhs))
        tok -> failAt (locSpan op) ("expected '==' or '!=' in condition, got " <> describeTok tok)

parseValExpr :: P (Located ValExpr)
parseValExpr = do
  t <- next
  case locVal t of
    TokWord w      -> pure (Located (locSpan t) (ValLit w))
    TokRawStr s    -> pure (Located (locSpan t) (ValLit s))
    TokInterpStr p -> pure (Located (locSpan t) (ValInterp p))
    TokVar v       -> pure (Located (locSpan t) (ValVar v))
    TokListVar v   -> failAt (locSpan t) ("list variable '@" <> v <> "' cannot be used where a scalar value is required")
    tok            -> failAt (locSpan t) ("expected value, got " <> describeTok tok)

parseListExpr :: P (Located ListExpr)
parseListExpr = do
  t <- peek
  case locVal t of
    TokListVar v -> do
      _ <- next
      pure (Located (locSpan t) (ListVar v))
    TokLBrack -> do
      sp0 <- locSpan <$> next
      items <- parseBracketItems parseListItem
      sp1 <- expect TokRBrack "']'"
      pure (Located (spanJoin sp0 sp1) (ListLit items))
    TokVar v ->
      failAt (locSpan t) ("scalar variable '$" <> v <> "' cannot be used where a list is required")
    tok ->
      failAt (locSpan t) ("expected list literal '[...]' or '@list', got " <> describeTok tok)

parseListItem :: P ArgExpr
parseListItem = do
  t <- peek
  case locVal t of
    TokListVar _ -> ArgExprSplice <$> parseListExpr
    TokLBrack    -> ArgExprSplice <$> parseListExpr
    _            -> ArgExprVal <$> parseValExpr

parseCmdArgs :: P [ArgExpr]
parseCmdArgs = do
  t <- peek
  if isStmtEnd (locVal t)
    then pure []
    else do
      a <- parseOneArg
      (a :) <$> parseCmdArgs

parseOneArg :: P ArgExpr
parseOneArg = do
  t <- peek
  case locVal t of
    TokListVar _ -> ArgExprSplice <$> parseListExpr
    TokLBrack    -> ArgExprSplice <$> parseListExpr
    _ -> do
      v1 <- parseValExpr
      ArgExprVal <$> joinAdjacentEq (locSpan v1) [locVal v1]
  where
    joinAdjacentEq curSpan acc = do
      tEq <- peek
      case locVal tEq of
        TokEq | spanEnd curSpan == spanStart (locSpan tEq) -> do
          _ <- next
          let spAfterEq = spanJoin curSpan (locSpan tEq)
          tRhs <- peek
          if spanEnd (locSpan tEq) == spanStart (locSpan tRhs) && isValTok (locVal tRhs)
            then do
              vNext <- parseValExpr
              joinAdjacentEq (spanJoin spAfterEq (locSpan vNext)) (locVal vNext : ValLit "=" : acc)
            else
              joinAdjacentEq spAfterEq (ValLit "=" : acc)
        _ -> case reverse acc of
          [single] -> pure (Located curSpan single)
          parts    -> pure (Located curSpan (ValConcat parts))

    isValTok (TokWord _)      = True
    isValTok (TokRawStr _)    = True
    isValTok (TokInterpStr _) = True
    isValTok (TokVar _)       = True
    isValTok _                = False

-- ---------------------------------------------------------------------------
-- Option & literal helpers

parseOptionalAssignVar :: P (Maybe (Located Text))
parseOptionalAssignVar = do
  t1 <- peek
  mt2 <- peekNext
  case (locVal t1, fmap locVal mt2) of
    (TokWord w, Just TokEq) -> do
      _ <- next
      _ <- next
      pure (Just (Located (locSpan t1) w))
    _ -> pure Nothing

parseOptionalKeyVal :: Text -> P (Maybe (Located ValExpr))
parseOptionalKeyVal key = do
  t <- peek
  case locVal t of
    TokWord w | w == key -> do
      _ <- next
      _ <- expect TokEq "'='"
      Just <$> parseValExpr
    _ -> pure Nothing

parseOptionalBoolOpt :: Text -> Bool -> P Bool
parseOptionalBoolOpt key def = do
  t <- peek
  case locVal t of
    TokWord w | w == key -> do
      _ <- next
      _ <- expect TokEq "'='"
      parseBoolLit
    _ -> pure def

parseOptionalIntOpt :: Text -> P (Maybe Int)
parseOptionalIntOpt key = do
  t <- peek
  case locVal t of
    TokWord w | w == key -> do
      _ <- next
      _ <- expect TokEq "'='"
      Just <$> parseIntLit
    _ -> pure Nothing

parseBoolLit :: P Bool
parseBoolLit = do
  Located sp w <- expectWord "boolean (true|false)"
  case w of
    "true"  -> pure True
    "false" -> pure False
    _       -> failAt sp ("expected 'true' or 'false', got '" <> w <> "'")

parseIntLit :: P Int
parseIntLit = do
  Located sp w <- expectWord "integer"
  case parseDecInt w of
    Just n  -> pure n
    Nothing -> failAt sp ("invalid integer: '" <> w <> "'")

parseFdNum :: P Fd
parseFdNum = do
  Located sp w <- expectWord "file descriptor number"
  case parseDecInt w of
    Just n | n >= 0 -> pure (Fd (fromIntegral n))
    _               -> failAt sp ("invalid file descriptor: '" <> w <> "'")

parseNameList :: P [Text]
parseNameList = do
  _ <- expect TokLBrack "'['"
  items <- parseBracketItems (expectWord "variable name")
  _ <- expect TokRBrack "']'"
  pure (map locVal items)

parseIntList :: P [Int]
parseIntList = do
  _ <- expect TokLBrack "'['"
  items <- parseBracketItems parseIntLit
  _ <- expect TokRBrack "']'"
  pure items

parseBracketItems :: P a -> P [a]
parseBracketItems itemP = do
  skipSeps
  t <- peek
  case locVal t of
    TokRBrack -> pure []
    _ -> do
      x <- itemP
      skipSeps
      t2 <- peek
      case locVal t2 of
        TokComma  -> next >> skipSeps >> (x :) <$> parseBracketItems itemP
        TokRBrack -> pure [x]
        _         -> (x :) <$> parseBracketItems itemP

parseDecInt :: Text -> Maybe Int
parseDecInt t =
  let s = T.unpack t
  in case s of
       "" -> Nothing
       ('-' : ds) | not (null ds) && all isDigit ds -> Just (read s)
       ds         | all isDigit ds                  -> Just (read s)
       _                                            -> Nothing

parseOctal :: Text -> Maybe FileMode
parseOctal t =
  let s = T.unpack t
  in if not (null s) && all isOctDigit s
       then case readOct s of
              [(n, "")] -> Just n
              _         -> Nothing
       else Nothing
