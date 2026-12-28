-- | Zero-dependency raw-termios line editor and persistent history for
-- @kline@'s interactive REPL ('Kline.Repl').
--
-- Runs strictly in the single-threaded @-V0@ RTS via 'termPollRead',
-- multiplexing TTY input, @signalfd(SIGCHLD)@ job notifications, and active
-- background @seccomp_unotify@ audit sessions without spawning any OS threads.
module Kline.Repl.LineEdit
  ( EditBuf (..)
  , emptyEditBuf
  , ebText
  , ebCursor
  , ebSet
  , ebInsert
  , ebInsertText
  , ebBackspace
  , ebDelete
  , ebLeft
  , ebRight
  , ebHome
  , ebEnd
  , ebWordLeft
  , ebWordRight
  , ebKillToEnd
  , ebKillToStart
  , ebKillWordBack
  , charDisplayWidth
  , displayWidth
  , layoutCursorPos
  , sanitizePastedBytes
  , History (..)
  , emptyHistory
  , defaultHistoryPath
  , encodeHistoryLine
  , decodeHistoryLine
  , loadHistory
  , appendHistory
  , searchHistoryReverse
  , LineEditHooks (..)
  , ReadLineOutcome (..)
  , readLineRaw
  ) where

import Control.Exception (IOException, bracket_, try)
import Control.Monad (forM_, unless, when)
import Data.ByteString qualified as BS
import Data.Char (GeneralCategory (..), generalCategory, isPrint, isSpace, ord)
import Data.Foldable qualified as F
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding qualified as TE
import Data.Text.IO qualified as TIO
import Data.Word (Word8)
import System.Directory (createDirectoryIfMissing, doesFileExist, getHomeDirectory)
import System.Environment (lookupEnv)
import System.FilePath (takeDirectory, (</>))
import System.IO (hFlush, stdout)
import System.Posix.Files (setFileMode)

import Kline.Backend.Posix
  ( AuditSession
  , TermPollEvent (..)
  , termPollRead
  , ttyGetCols
  , ttySetCooked
  , ttySetRaw
  )
import Kline.Repl.Complete
  ( CompletionResult (..)
  , LiveHint (..)
  , longestCommonPrefix
  )

-- ---------------------------------------------------------------------------
-- Pure zipper line buffer

-- | Pure zipper editing buffer: characters before and after the cursor.
data EditBuf = EditBuf
  { ebBefore :: !Text
  , ebAfter  :: !Text
  }
  deriving (Eq, Show)

emptyEditBuf :: EditBuf
emptyEditBuf = EditBuf "" ""

ebText :: EditBuf -> Text
ebText (EditBuf b a) = b <> a

ebCursor :: EditBuf -> Int
ebCursor (EditBuf b _) = T.length b

ebSet :: Text -> EditBuf
ebSet t = EditBuf t ""

ebInsert :: Char -> EditBuf -> EditBuf
ebInsert c (EditBuf b a) = EditBuf (T.snoc b c) a

ebInsertText :: Text -> EditBuf -> EditBuf
ebInsertText t (EditBuf b a) = EditBuf (b <> t) a

ebBackspace :: EditBuf -> EditBuf
ebBackspace (EditBuf b a)
  | T.null b  = EditBuf b a
  | otherwise = EditBuf (T.init b) a

ebDelete :: EditBuf -> EditBuf
ebDelete (EditBuf b a)
  | T.null a  = EditBuf b a
  | otherwise = EditBuf b (T.tail a)

ebLeft :: EditBuf -> EditBuf
ebLeft (EditBuf b a)
  | T.null b  = EditBuf b a
  | otherwise = EditBuf (T.init b) (T.cons (T.last b) a)

ebRight :: EditBuf -> EditBuf
ebRight (EditBuf b a)
  | T.null a  = EditBuf b a
  | otherwise = EditBuf (T.snoc b (T.head a)) (T.tail a)

ebHome :: EditBuf -> EditBuf
ebHome (EditBuf b a) = EditBuf "" (b <> a)

ebEnd :: EditBuf -> EditBuf
ebEnd (EditBuf b a) = EditBuf (b <> a) ""

ebWordLeft :: EditBuf -> EditBuf
ebWordLeft (EditBuf b a) =
  let (spRev, rest1) = T.span isSpace (T.reverse b)
      (wdRev, rest2) = T.span (not . isSpace) rest1
      moved = T.reverse (spRev <> wdRev)
  in EditBuf (T.reverse rest2) (moved <> a)

ebWordRight :: EditBuf -> EditBuf
ebWordRight (EditBuf b a) =
  let (sp, rest1) = T.span isSpace a
      (wd, rest2) = T.span (not . isSpace) rest1
  in EditBuf (b <> sp <> wd) rest2

ebKillToEnd :: EditBuf -> EditBuf
ebKillToEnd (EditBuf b _) = EditBuf b ""

ebKillToStart :: EditBuf -> EditBuf
ebKillToStart (EditBuf _ a) = EditBuf "" a

ebKillWordBack :: EditBuf -> EditBuf
ebKillWordBack (EditBuf b a) =
  let (_, rest1) = T.span isSpace (T.reverse b)
      (_, rest2) = T.span (not . isSpace) rest1
  in EditBuf (T.reverse rest2) a

-- ---------------------------------------------------------------------------
-- Terminal display width, multiline cursor layout & bracketed paste sanitizer

-- | Approximate terminal cell width of a Unicode code point (0 for combining
-- marks & control characters, 2 for East Asian wide/fullwidth & emoji blocks,
-- 1 otherwise).
charDisplayWidth :: Char -> Int
charDisplayWidth c
  | code < 0x20 || (code >= 0x7F && code < 0xA0) = 0
  | cat == NonSpacingMark || cat == EnclosingMark || cat == Format = 0
  | isWideCode code = 2
  | otherwise = 1
  where
    code = ord c
    cat  = generalCategory c
    isWideCode n =
      (n >= 0x1100 && n <= 0x115F)
        || n == 0x2329
        || n == 0x232A
        || (n >= 0x2E80 && n <= 0x303E)
        || (n >= 0x3041 && n <= 0x33FF)
        || (n >= 0x3400 && n <= 0x4DBF)
        || (n >= 0x4E00 && n <= 0x9FFF)
        || (n >= 0xA000 && n <= 0xA4CF)
        || (n >= 0xAC00 && n <= 0xD7A3)
        || (n >= 0xF900 && n <= 0xFAFF)
        || (n >= 0xFE10 && n <= 0xFE6F)
        || (n >= 0xFF00 && n <= 0xFF60)
        || (n >= 0xFFE0 && n <= 0xFFE6)
        || (n >= 0x1F300 && n <= 0x1FAFF)
        || (n >= 0x20000 && n <= 0x2FFFD)
        || (n >= 0x30000 && n <= 0x3FFFD)

-- | Sum of terminal cell widths across a 'Text' (ignoring ANSI CSI escapes).
displayWidth :: Text -> Int
displayWidth = go 0 . T.unpack
  where
    go !acc [] = acc
    go !acc ('\x1b' : '[' : cs) = go acc (dropCsi cs)
    go !acc (c : cs) = go (acc + charDisplayWidth c) cs

    dropCsi [] = []
    dropCsi (c : cs)
      | ord c >= 0x40 && ord c <= 0x7E = cs
      | otherwise                      = dropCsi cs

-- | Compute @(row, col)@ offset after rendering a (possibly multiline) 'Text'
-- inside a terminal of width @cols@.
layoutCursorPos :: Int -> Text -> (Int, Int)
layoutCursorPos cols0 = go 0 0 . T.unpack
  where
    cols = max 1 cols0
    go !r !c [] = (r, c)
    go !r !_ ('\n' : cs) = go (r + 1) 0 cs
    go !r !c ('\x1b' : '[' : cs) = go r c (dropCsi cs)
    go !r !c (ch : cs) =
      let w  = charDisplayWidth ch
          c' = c + w
      in if c' >= cols
           then go (r + c' `div` cols) (c' `mod` cols) cs
           else go r c' cs

    dropCsi [] = []
    dropCsi (x : xs)
      | ord x >= 0x40 && ord x <= 0x7E = xs
      | otherwise                      = dropCsi xs

-- | Sanitize raw bytes received inside a bracketed paste (@CSI 200~ .. 201~@):
-- normalizes @CRLF@/@CR@ to @LF@, expands tabs to spaces, and drops non-print
-- control/escape characters so pasted clipboard data cannot inject ANSI escapes.
sanitizePastedBytes :: BS.ByteString -> Text
sanitizePastedBytes = T.pack . go . T.unpack . TE.decodeUtf8Lenient
  where
    go [] = []
    go ('\r' : '\n' : cs)   = '\n' : go cs
    go ('\r' : cs)          = '\n' : go cs
    go ('\n' : cs)          = '\n' : go cs
    go ('\t' : cs)          = ' ' : ' ' : go cs
    go ('\x1b' : '[' : cs)  = go (dropCsi cs)
    go (c : cs)
      | isPrint c = c : go cs
      | otherwise = go cs

    dropCsi [] = []
    dropCsi (x : xs)
      | ord x >= 0x40 && ord x <= 0x7E = xs
      | otherwise                      = dropCsi xs

-- ---------------------------------------------------------------------------
-- Persistent history ($XDG_STATE_HOME/kline/history)

maxHistoryEntries :: Int
maxHistoryEntries = 2000

-- | In-memory and optional on-disk command history (newest entry at end).
data History = History
  { histEntries :: ![Text]
  , histFile    :: !(Maybe FilePath)
  }
  deriving (Eq, Show)

emptyHistory :: History
emptyHistory = History [] Nothing

defaultHistoryPath :: IO (Maybe FilePath)
defaultHistoryPath = do
  mXdg <- lookupEnv "XDG_STATE_HOME"
  case mXdg of
    Just dir | not (null dir) -> pure (Just (dir </> "kline" </> "history"))
    _ -> do
      eHome <- try @IOException getHomeDirectory
      pure $ case eHome of
        Right h -> Just (h </> ".local" </> "state" </> "kline" </> "history")
        Left _  -> Nothing

-- | Escape backslashes and newlines so multiline entries occupy 1 line on disk.
encodeHistoryLine :: Text -> Text
encodeHistoryLine = T.concatMap \case
  '\\' -> "\\\\"
  '\n' -> "\\n"
  '\r' -> "\\r"
  c    -> T.singleton c

decodeHistoryLine :: Text -> Text
decodeHistoryLine = T.pack . go . T.unpack
  where
    go [] = []
    go ('\\' : '\\' : cs) = '\\' : go cs
    go ('\\' : 'n'  : cs) = '\n' : go cs
    go ('\\' : 'r'  : cs) = '\r' : go cs
    go (c : cs)           = c : go cs

loadHistory :: IO History
loadHistory = do
  mPath <- defaultHistoryPath
  case mPath of
    Nothing -> pure emptyHistory
    Just fp -> do
      eExists <- try @IOException (doesFileExist fp)
      case eExists of
        Right True -> do
          eTxt <- try @IOException (TIO.readFile fp)
          case eTxt of
            Right txt ->
              let ls = filter (not . T.null) (map decodeHistoryLine (T.lines txt))
                  trimmed = takeLast maxHistoryEntries ls
              in pure (History trimmed (Just fp))
            Left _ -> pure (History [] (Just fp))
        _ -> pure (History [] (Just fp))

appendHistory :: Text -> History -> IO History
appendHistory raw h =
  let entry = T.strip raw
  in if T.null entry
       then pure h
       else
         let prev = histEntries h
             isDup = case reverse prev of
               (lastE : _) -> lastE == entry
               []          -> False
             nextEntries = if isDup then prev else takeLast maxHistoryEntries (prev ++ [entry])
         in do
           unless isDup $
             case histFile h of
               Nothing -> pure ()
               Just fp -> do
                 _ <- try @IOException $ do
                   createDirectoryIfMissing True (takeDirectory fp)
                   TIO.writeFile fp (T.unlines (map encodeHistoryLine nextEntries))
                   setFileMode fp 0o600
                 pure ()
           pure h { histEntries = nextEntries }

takeLast :: Int -> [a] -> [a]
takeLast n xs = drop (max 0 (length xs - n)) xs

-- | Incremental reverse search through @entries@ (newest at end) starting at
-- index @startIdx@ downward. Returns @(matchedIndex, matchedEntry)@.
searchHistoryReverse :: Text -> [Text] -> Int -> Maybe (Int, Text)
searchHistoryReverse query entries startIdx
  | T.null query = Nothing
  | otherwise =
      let indexed = reverse (take (max 0 (startIdx + 1)) (zip [0 :: Int ..] entries))
      in case filter (\(_, e) -> query `T.isInfixOf` e) indexed of
           (hit : _) -> Just hit
           []        -> Nothing

-- ---------------------------------------------------------------------------
-- Interactive raw-termios TTY line reader

data LineEditHooks = LineEditHooks
  { lehComplete         :: !(Text -> Int -> IO CompletionResult)
  , lehHint             :: !(Text -> LiveHint)
  , lehGetAuditSessions :: !(IO [AuditSession])
  , lehOnSigChld        :: !(IO [Text])
  }

data ReadLineOutcome
  = LineEntered !Text
  | LineCancelled
  | LineEOF
  deriving (Eq, Show)

data RenderState = RenderState !Int !Bool

data SearchState = SearchState
  { ssQuery    :: !Text
  , ssMatchIdx :: !(Maybe Int)
  , ssSavedBuf :: !EditBuf
  }

data EditorState = EditorState
  { esBuf         :: !EditBuf
  , esHistIdx     :: !(Maybe Int)  -- ^ Nothing = editing fresh draft; Just i = browsing histEntries !! i
  , esDraft       :: !EditBuf
  , esSearch      :: !(Maybe SearchState)
  , esRender      :: !RenderState
  , esPending     :: ![Word8]      -- ^ Buffered unread bytes from previous multi-byte read
  }

data Key
  = KeyChar !Char
  | KeyEnter
  | KeyBackspace
  | KeyDelete
  | KeyTab
  | KeyLeft
  | KeyRight
  | KeyUp
  | KeyDown
  | KeyHome
  | KeyEnd
  | KeyWordLeft
  | KeyWordRight
  | KeyKillEnd
  | KeyKillStart
  | KeyKillWord
  | KeyClearScreen
  | KeyCtrlC
  | KeyCtrlD
  | KeyCtrlG
  | KeyCtrlR
  | KeyEsc
  | KeyPasteStart
  | KeyPasteEnd
  | KeyUnknown
  deriving (Eq, Show)

-- | Read one line interactively in raw TTY mode with history, @Ctrl-R@
-- incremental search, kind-aware Tab completion, inline dim typestate hints,
-- bracketed paste protection, and async @SIGCHLD@ + background
-- @seccomp_unotify@ multiplexing.
readLineRaw :: LineEditHooks -> History -> Text -> IO ReadLineOutcome
readLineRaw hooks hist prompt =
  bracket_
    (ttySetRaw >> writeRaw "\x1b[?2004h")
    (writeRaw "\x1b[?2004l" >> ttySetCooked) $ do
    let es0 = EditorState
          { esBuf     = emptyEditBuf
          , esHistIdx = Nothing
          , esDraft   = emptyEditBuf
          , esSearch  = Nothing
          , esRender  = RenderState 0 False
          , esPending = []
          }
    es1 <- redraw es0
    loop es1
  where
    histVec = histEntries hist
    histLen = length histVec

    writeRaw :: Text -> IO ()
    writeRaw t = TIO.putStr t >> hFlush stdout

    toRawLines :: Text -> Text
    toRawLines = T.replace "\n" "\r\n"

    clearRendered :: RenderState -> IO ()
    clearRendered (RenderState crow _) = do
      when (crow > 0) (writeRaw ("\x1b[" <> T.pack (show crow) <> "A"))
      writeRaw "\r\x1b[J"

    redraw :: EditorState -> IO EditorState
    redraw es = do
      cols <- max 20 <$> ttyGetCols
      clearRendered (esRender es)
      case esSearch es of
        Just ss -> do
          let matched = case ssMatchIdx ss of
                Just i | i >= 0 && i < histLen -> T.replace "\n" " " (histVec !! i)
                _                              -> ""
              sPrompt = "(reverse-i-search)'" <> ssQuery ss <> "': "
              full    = sPrompt <> matched
              disp    = T.take (max 10 (cols - 1)) full
          writeRaw disp
          pure es { esRender = RenderState 0 False }
        Nothing -> do
          let txt       = ebText (esBuf es)
              (cursorRow, cursorCol) = layoutCursorPos cols (prompt <> ebBefore (esBuf es))
              (endRow, _)            = layoutCursorPos cols (prompt <> txt)
              hint      = lehHint hooks txt
              (hasHint, hintRowSeq) = case hint of
                HintNone -> (False, "")
                HintError msg ->
                  let truncated = T.take (max 10 (cols - 2)) ("  " <> msg)
                  in (True, "\r\n\x1b[2;33m" <> truncated <> "\x1b[0m")
                HintOk msg ->
                  let truncated = T.take (max 10 (cols - 2)) ("  " <> msg)
                  in (True, "\r\n\x1b[2;32m" <> truncated <> "\x1b[0m")
              curAfterPrint = endRow + if hasHint then 1 else 0
              upRows        = curAfterPrint - cursorRow
              moveBack =
                (if upRows > 0 then "\x1b[" <> T.pack (show upRows) <> "A" else "")
                  <> "\r"
                  <> (if cursorCol > 0 then "\x1b[" <> T.pack (show cursorCol) <> "C" else "")
          writeRaw (toRawLines (prompt <> txt) <> hintRowSeq <> moveBack)
          pure es { esRender = RenderState cursorRow hasHint }

    -- Clear any hint line and emit clean newline before returning control to REPL.
    finishLine :: EditorState -> Text -> IO ()
    finishLine es suffix = do
      clearRendered (esRender es)
      writeRaw (toRawLines (prompt <> ebText (esBuf es)) <> suffix <> "\r\n")

    readByte :: Int -> EditorState -> IO (Either TermPollEvent (Word8, EditorState))
    readByte timeoutMs es = case esPending es of
      (b : bs) -> pure (Right (b, es { esPending = bs }))
      [] -> do
        auds <- lehGetAuditSessions hooks
        ev <- termPollRead timeoutMs auds
        case ev of
          PollBytes bs -> case BS.unpack bs of
            (b : rest) -> pure (Right (b, es { esPending = rest }))
            []         -> pure (Left PollTimeout)
          other -> pure (Left other)

    readKey :: EditorState -> IO (Either TermPollEvent (Key, EditorState))
    readKey es0 = do
      r <- readByte (-1) es0
      case r of
        Left ev -> pure (Left ev)
        Right (b, es1) -> decodeByte b es1

    decodeByte :: Word8 -> EditorState -> IO (Either TermPollEvent (Key, EditorState))
    decodeByte b es = case b of
      1   -> ok KeyHome es
      2   -> ok KeyLeft es
      3   -> ok KeyCtrlC es
      4   -> ok KeyCtrlD es
      5   -> ok KeyEnd es
      6   -> ok KeyRight es
      7   -> ok KeyCtrlG es
      8   -> ok KeyBackspace es
      9   -> ok KeyTab es
      10  -> ok KeyEnter es
      11  -> ok KeyKillEnd es
      12  -> ok KeyClearScreen es
      13  -> ok KeyEnter es
      14  -> ok KeyDown es
      16  -> ok KeyUp es
      18  -> ok KeyCtrlR es
      21  -> ok KeyKillStart es
      23  -> ok KeyKillWord es
      127 -> ok KeyBackspace es
      27  -> decodeEscape es
      _ | b >= 32 && b < 127 ->
            ok (KeyChar (toEnum (fromIntegral b))) es
        | b >= 0xC0 -> decodeUtf8 b es
        | otherwise -> ok KeyUnknown es
      where
        ok k s = pure (Right (k, s))

    decodeUtf8 :: Word8 -> EditorState -> IO (Either TermPollEvent (Key, EditorState))
    decodeUtf8 b0 es0 =
      let need :: Int
          need
            | b0 >= 0xF0 = 3
            | b0 >= 0xE0 = 2
            | otherwise  = 1
      in go need [b0] es0
      where
        go 0 acc es =
          case T.uncons (TE.decodeUtf8Lenient (BS.pack (reverse acc))) of
            Just (c, _) | isPrint c -> pure (Right (KeyChar c, es))
            _                       -> pure (Right (KeyUnknown, es))
        go n acc es = do
          r <- readByte 25 es
          case r of
            Right (b, es') -> go (n - 1) (b : acc) es'
            Left _         -> pure (Right (KeyUnknown, es))

    decodeEscape :: EditorState -> IO (Either TermPollEvent (Key, EditorState))
    decodeEscape es0 = do
      r1 <- readByte 25 es0
      case r1 of
        Left _ -> pure (Right (KeyEsc, es0))
        Right (b1, es1) -> case b1 of
          91  -> decodeCsi es1  -- '['
          79  -> decodeSs3 es1  -- 'O'
          98  -> pure (Right (KeyWordLeft, es1))  -- Alt-b
          102 -> pure (Right (KeyWordRight, es1)) -- Alt-f
          127 -> pure (Right (KeyKillWord, es1))  -- Alt-Backspace
          8   -> pure (Right (KeyKillWord, es1))  -- Alt-Ctrl-H
          _   -> pure (Right (KeyEsc, es1))

    decodeSs3 :: EditorState -> IO (Either TermPollEvent (Key, EditorState))
    decodeSs3 es0 = do
      r <- readByte 25 es0
      case r of
        Right (72, es1) -> pure (Right (KeyHome, es1)) -- OH
        Right (70, es1) -> pure (Right (KeyEnd, es1))  -- OF
        Right (_,  es1) -> pure (Right (KeyUnknown, es1))
        Left _          -> pure (Right (KeyEsc, es0))

    decodeCsi :: EditorState -> IO (Either TermPollEvent (Key, EditorState))
    decodeCsi es0 = collect [] es0
      where
        collect acc es = do
          r <- readByte 25 es
          case r of
            Left _ -> pure (Right (KeyEsc, es))
            Right (b, es')
              | b >= 0x40 && b <= 0x7E ->
                  let seqBytes = reverse (b : acc)
                  in pure (Right (matchCsi seqBytes, es'))
              | length acc < 16 -> collect (b : acc) es'
              | otherwise -> pure (Right (KeyUnknown, es'))

        matchCsi = \case
          [65]                  -> KeyUp        -- A
          [66]                  -> KeyDown      -- B
          [67]                  -> KeyRight     -- C
          [68]                  -> KeyLeft      -- D
          [72]                  -> KeyHome      -- H
          [70]                  -> KeyEnd       -- F
          [51, 126]             -> KeyDelete    -- 3~
          [49, 126]             -> KeyHome      -- 1~
          [52, 126]             -> KeyEnd       -- 4~
          [55, 126]             -> KeyHome      -- 7~
          [56, 126]             -> KeyEnd       -- 8~
          [49, 59, 53, 67]      -> KeyWordRight -- 1;5C (Ctrl-Right)
          [49, 59, 53, 68]      -> KeyWordLeft  -- 1;5D (Ctrl-Left)
          [49, 59, 51, 67]      -> KeyWordRight  -- 1;3C (Alt-Right)
          [49, 59, 51, 68]      -> KeyWordLeft   -- 1;3D (Alt-Left)
          [50, 48, 48, 126]     -> KeyPasteStart -- 200~ (Bracketed paste start)
          [50, 48, 49, 126]     -> KeyPasteEnd   -- 201~ (Bracketed paste end)
          _                     -> KeyUnknown

    -- Collect raw bytes until `CSI 201~` (bracketed paste end) or safety cap.
    collectBracketedPaste :: EditorState -> IO (Text, EditorState)
    collectBracketedPaste = go 0 []
      where
        maxPasteBytes :: Int
        maxPasteBytes = 1024 * 1024

        endSeqRev :: [Word8]
        endSeqRev = [126, 49, 48, 50, 91, 27] -- reverse "\x1b[201~"

        go !n acc es
          | n >= maxPasteBytes =
              pure (sanitizePastedBytes (BS.pack (reverse acc)), es)
          | otherwise = do
              r <- readByte 250 es
              case r of
                Left _ ->
                  pure (sanitizePastedBytes (BS.pack (reverse acc)), es)
                Right (b, es') ->
                  let acc' = b : acc
                  in if take 6 acc' == endSeqRev
                       then pure (sanitizePastedBytes (BS.pack (reverse (drop 6 acc'))), es')
                       else go (n + 1) acc' es'

    loop :: EditorState -> IO ReadLineOutcome
    loop es = do
      rk <- readKey es
      case rk of
        Left PollEOF -> do
          finishLine es ""
          pure LineEOF
        Left PollSigChld -> do
          notices <- lehOnSigChld hooks
          if null notices
            then loop es
            else do
              clearRendered (esRender es)
              forM_ notices (\ln -> writeRaw (ln <> "\r\n"))
              es' <- redraw es { esRender = RenderState 0 False }
              loop es'
        Left _ -> loop es
        Right (key, es1) ->
          case esSearch es1 of
            Just ss -> handleSearchKey key ss es1
            Nothing -> handleNormalKey key es1

    handleSearchKey :: Key -> SearchState -> EditorState -> IO ReadLineOutcome
    handleSearchKey key ss es =
      let acceptBuf = case ssMatchIdx ss of
            Just i | i >= 0 && i < histLen -> ebSet (histVec !! i)
            _                              -> ssSavedBuf ss
      in case key of
        KeyEnter -> do
          let es' = es { esBuf = acceptBuf, esSearch = Nothing }
          finishLine es' ""
          pure (LineEntered (ebText acceptBuf))
        KeyEsc -> do
          es' <- redraw es { esBuf = ssSavedBuf ss, esSearch = Nothing }
          loop es'
        KeyCtrlG -> do
          es' <- redraw es { esBuf = ssSavedBuf ss, esSearch = Nothing }
          loop es'
        KeyCtrlC -> do
          es' <- redraw es { esBuf = ssSavedBuf ss, esSearch = Nothing }
          loop es'
        KeyCtrlR -> do
          let nextStart = case ssMatchIdx ss of
                Just i  -> i - 1
                Nothing -> histLen - 1
              mHit = searchHistoryReverse (ssQuery ss) histVec nextStart
              ss'  = ss { ssMatchIdx = maybe (ssMatchIdx ss) (Just . fst) mHit }
          es' <- redraw es { esSearch = Just ss' }
          loop es'
        KeyBackspace -> do
          let q' = if T.null (ssQuery ss) then "" else T.init (ssQuery ss)
              mHit = searchHistoryReverse q' histVec (histLen - 1)
              ss' = ss { ssQuery = q', ssMatchIdx = fst <$> mHit }
          es' <- redraw es { esSearch = Just ss' }
          loop es'
        KeyChar c -> do
          let q' = T.snoc (ssQuery ss) c
              mHit = searchHistoryReverse q' histVec (histLen - 1)
              ss' = ss { ssQuery = q', ssMatchIdx = fst <$> mHit }
          es' <- redraw es { esSearch = Just ss' }
          loop es'
        _ -> do
          es' <- redraw es { esBuf = acceptBuf, esSearch = Nothing }
          handleNormalKey key es'

    handleNormalKey :: Key -> EditorState -> IO ReadLineOutcome
    handleNormalKey key es = case key of
      KeyEnter -> do
        finishLine es ""
        pure (LineEntered (ebText (esBuf es)))

      KeyCtrlC -> do
        finishLine es "^C"
        pure LineCancelled

      KeyCtrlD ->
        if T.null (ebText (esBuf es))
          then do
            finishLine es ""
            pure LineEOF
          else do
            es' <- redraw es { esBuf = ebDelete (esBuf es) }
            loop es'

      KeyClearScreen -> do
        writeRaw "\x1b[2J\x1b[H"
        es' <- redraw es { esRender = RenderState 0 False }
        loop es'

      KeyCtrlR -> do
        let ss = SearchState "" Nothing (esBuf es)
        es' <- redraw es { esSearch = Just ss }
        loop es'

      KeyUp -> do
        let es' = historyPrev es
        es'' <- redraw es'
        loop es''

      KeyDown -> do
        let es' = historyNext es
        es'' <- redraw es'
        loop es''

      KeyTab -> do
        es' <- handleTab es
        loop es'

      KeyPasteStart -> do
        (pasted, es1) <- collectBracketedPaste es
        if T.null pasted
          then loop es1
          else do
            es2 <- redraw es1 { esBuf = ebInsertText pasted (esBuf es1) }
            loop es2

      KeyPasteEnd -> loop es

      KeyChar c -> redrawAndLoop (ebInsert c)
      KeyBackspace -> redrawAndLoop ebBackspace
      KeyDelete -> redrawAndLoop ebDelete
      KeyLeft -> redrawAndLoop ebLeft
      KeyRight -> redrawAndLoop ebRight
      KeyHome -> redrawAndLoop ebHome
      KeyEnd -> redrawAndLoop ebEnd
      KeyWordLeft -> redrawAndLoop ebWordLeft
      KeyWordRight -> redrawAndLoop ebWordRight
      KeyKillEnd -> redrawAndLoop ebKillToEnd
      KeyKillStart -> redrawAndLoop ebKillToStart
      KeyKillWord -> redrawAndLoop ebKillWordBack
      KeyEsc -> loop es
      KeyCtrlG -> loop es
      KeyUnknown -> loop es
      where
        redrawAndLoop f = do
          es' <- redraw es { esBuf = f (esBuf es) }
          loop es'

    historyPrev :: EditorState -> EditorState
    historyPrev es
      | histLen == 0 = es
      | otherwise = case esHistIdx es of
          Nothing ->
            let i = histLen - 1
            in es { esHistIdx = Just i, esDraft = esBuf es, esBuf = ebSet (histVec !! i) }
          Just i
            | i > 0 ->
                let i' = i - 1
                in es { esHistIdx = Just i', esBuf = ebSet (histVec !! i') }
            | otherwise -> es

    historyNext :: EditorState -> EditorState
    historyNext es = case esHistIdx es of
      Nothing -> es
      Just i
        | i + 1 < histLen ->
            let i' = i + 1
            in es { esHistIdx = Just i', esBuf = ebSet (histVec !! i') }
        | otherwise ->
            es { esHistIdx = Nothing, esBuf = esDraft es }

    handleTab :: EditorState -> IO EditorState
    handleTab es = do
      let buf = esBuf es
          txt = ebText buf
          cur = ebCursor buf
      CompletionResult repStart matches addSp <- lehComplete hooks txt cur
      case matches of
        [] -> pure es
        [single] -> do
          let ins = single <> if addSp then " " else ""
              newBefore = T.take repStart (ebBefore buf) <> ins
          redraw es { esBuf = EditBuf newBefore (ebAfter buf) }
        many -> do
          let lcp = longestCommonPrefix many
              curSlice = T.drop repStart (ebBefore buf)
              esUpdated =
                if T.length lcp > T.length curSlice
                  then
                    let newBefore = T.take repStart (ebBefore buf) <> lcp
                    in es { esBuf = EditBuf newBefore (ebAfter buf) }
                  else es
          cols <- max 20 <$> ttyGetCols
          clearRendered (esRender es)
          writeRaw (prompt <> ebText (esBuf esUpdated) <> "\r\n")
          printCompletionGrid cols many
          redraw esUpdated { esRender = RenderState 0 False }

    printCompletionGrid :: Int -> [Text] -> IO ()
    printCompletionGrid cols items = do
      let maxW = min 40 (F.foldl' (\acc x -> max acc (displayWidth x)) 1 items + 2)
          perRow = max 1 (cols `div` maxW)
          shown = take 60 items
          rows = chunk perRow shown
      forM_ rows $ \r ->
        writeRaw (T.concat (map (padRight maxW) r) <> "\r\n")
      when (length items > 60) $
        writeRaw ("\x1b[2m... (" <> T.pack (show (length items - 60)) <> " more)\x1b[0m\r\n")
      where
        padRight w t =
          let n = displayWidth t
          in if n >= w then t <> " " else t <> T.replicate (w - n) " "
        chunk _ [] = []
        chunk n xs = take n xs : chunk n (drop n xs)
