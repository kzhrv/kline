-- | Single-pass lexer for @.kl@ scripts with exact line/column spans.
module Kline.Frontend.Lexer
  ( Token (..)
  , lexScript
  ) where

import Data.Char (isAlphaNum, isDigit)
import Data.Text (Text)
import Data.Text qualified as T

import Kline.Frontend.AST (StrPart (..))
import Kline.Frontend.Span (Diag (..), Located (..), Pos (..), Span (..))

data Token
  = TokWord !Text
  | TokRawStr !Text
  | TokInterpStr ![StrPart]
  | TokVar !Text
  | TokListVar !Text
  | TokLBrace
  | TokRBrace
  | TokLBrack
  | TokRBrack
  | TokComma
  | TokEq
  | TokEqEq
  | TokNeq
  | TokLArrow
  | TokLt
  | TokGt
  | TokGtGt
  | TokLtGt
  | TokDotDot
  | TokBang
  | TokPipe
  | TokSep
  | TokEOF
  deriving (Eq, Show)

lexScript :: FilePath -> Text -> Either Diag [Located Token]
lexScript file input = go (Pos 1 1) (T.unpack input) []
  where
    mkSpan s e = Span file s e

    advance :: Pos -> Char -> Pos
    advance (Pos l _) '\n' = Pos (l + 1) 1
    advance (Pos l c) _    = Pos l (c + 1)

    isIdentStart c      = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
    isIdentChar  c      = isAlphaNum c || c == '_' || c == '-'
    isInterpIdentChar c = isAlphaNum c || c == '_'

    isWordChar c =
      c `notElem` (" \t\r\n#;{}[],\"'$@=<>!|\\" :: String)

    emitSep pos acc = case acc of
      (Located _ TokSep : _) -> acc
      _                      -> Located (mkSpan pos (advance pos '\n')) TokSep : acc

    go :: Pos -> String -> [Located Token] -> Either Diag [Located Token]
    go pos [] acc =
      Right (reverse (Located (mkSpan pos pos) TokEOF : acc))
    go pos (' ' : cs) acc  = go (advance pos ' ') cs acc
    go pos ('\t' : cs) acc = go (advance pos '\t') cs acc
    go pos ('\r' : cs) acc = go (advance pos '\r') cs acc
    go pos ('\\' : '\n' : cs) acc =
      go (advance (advance pos '\\') '\n') cs acc
    go pos ('\\' : '\r' : '\n' : cs) acc =
      go (advance (advance (advance pos '\\') '\r') '\n') cs acc
    go pos ('\n' : cs) acc =
      go (advance pos '\n') cs (emitSep pos acc)
    go pos (';' : cs) acc =
      let pos' = advance pos ';'
      in go pos' cs (Located (mkSpan pos pos') TokSep : acc)
    go pos ('#' : cs) acc =
      let (comment, rest) = span (/= '\n') cs
          pos' = foldl advance (advance pos '#') comment
      in go pos' rest acc
    go pos ('{' : cs) acc =
      let pos' = advance pos '{'
      in go pos' cs (Located (mkSpan pos pos') TokLBrace : acc)
    go pos ('}' : cs) acc =
      let pos' = advance pos '}'
      in go pos' cs (Located (mkSpan pos pos') TokRBrace : acc)
    go pos ('[' : cs) acc =
      let pos' = advance pos '['
      in go pos' cs (Located (mkSpan pos pos') TokLBrack : acc)
    go pos (']' : cs) acc =
      let pos' = advance pos ']'
      in go pos' cs (Located (mkSpan pos pos') TokRBrack : acc)
    go pos (',' : cs) acc =
      let pos' = advance pos ','
      in go pos' cs (Located (mkSpan pos pos') TokComma : acc)
    go pos ('=' : '=' : cs) acc =
      let pos' = advance (advance pos '=') '='
      in go pos' cs (Located (mkSpan pos pos') TokEqEq : acc)
    go pos ('!' : '=' : cs) acc =
      let pos' = advance (advance pos '!') '='
      in go pos' cs (Located (mkSpan pos pos') TokNeq : acc)
    go pos ('=' : cs) acc =
      let pos' = advance pos '='
      in go pos' cs (Located (mkSpan pos pos') TokEq : acc)
    go pos ('<' : '-' : cs) acc =
      let pos' = advance (advance pos '<') '-'
      in go pos' cs (Located (mkSpan pos pos') TokLArrow : acc)
    go pos ('<' : '>' : cs) acc =
      let pos' = advance (advance pos '<') '>'
      in go pos' cs (Located (mkSpan pos pos') TokLtGt : acc)
    go pos ('>' : '>' : cs) acc =
      let pos' = advance (advance pos '>') '>'
      in go pos' cs (Located (mkSpan pos pos') TokGtGt : acc)
    go pos ('<' : cs) acc =
      let pos' = advance pos '<'
      in go pos' cs (Located (mkSpan pos pos') TokLt : acc)
    go pos ('>' : cs) acc =
      let pos' = advance pos '>'
      in go pos' cs (Located (mkSpan pos pos') TokGt : acc)
    go pos ('!' : cs) acc =
      let pos' = advance pos '!'
      in go pos' cs (Located (mkSpan pos pos') TokBang : acc)
    go pos ('|' : cs) acc =
      let pos' = advance pos '|'
      in go pos' cs (Located (mkSpan pos pos') TokPipe : acc)
    go pos ('\'' : '\'' : '\'' : cs) acc =
      let pos0 = foldl advance pos ("'''" :: String)
      in lexTripleRaw pos pos0 cs acc
    go pos ('\'' : cs) acc =
      lexSingleRaw pos (advance pos '\'') cs acc
    go pos ('"' : '"' : '"' : cs) acc =
      let pos0 = foldl advance pos ("\"\"\"" :: String)
      in lexTripleInterp pos pos0 cs acc
    go pos ('"' : cs) acc =
      lexDoubleInterp pos (advance pos '"') cs acc
    go pos ('$' : cs) acc =
      lexVar TokVar pos (advance pos '$') cs acc
    go pos ('@' : cs) acc =
      lexVar TokListVar pos (advance pos '@') cs acc
    go pos ('\\' : c : _cs) _ =
      Left (Diag (mkSpan pos (advance (advance pos '\\') c)) ("unexpected backslash escape outside string: \\" <> T.singleton c))
    go pos ['\\'] _ =
      Left (Diag (mkSpan pos (advance pos '\\')) "dangling backslash at end of input")
    go pos cs acc =
      lexWord pos cs acc

    lexVar ctor startPos p ('{' : cs) acc =
      let (name, rest) = span isIdentChar cs
          p1 = advance p '{'
          p2 = foldl advance p1 name
      in case rest of
           ('}' : rest') | not (null name) ->
             let p3 = advance p2 '}'
             in go p3 rest' (Located (mkSpan startPos p3) (ctor (T.pack name)) : acc)
           _ -> Left (Diag (mkSpan startPos p2) "invalid or unterminated braced variable reference")
    lexVar ctor startPos p cs acc =
      case cs of
        (c : _) | isIdentStart c ->
          let (name, rest) = span isIdentChar cs
              p' = foldl advance p name
          in go p' rest (Located (mkSpan startPos p') (ctor (T.pack name)) : acc)
        _ -> Left (Diag (mkSpan startPos p) "expected variable identifier after '$' or '@'")

    lexSingleRaw startPos p cs acc = loop p cs []
      where
        loop cur [] _ =
          Left (Diag (mkSpan startPos cur) "unterminated raw string literal")
        loop cur ('\'' : rest) buf =
          let endPos = advance cur '\''
          in go endPos rest (Located (mkSpan startPos endPos) (TokRawStr (T.pack (reverse buf))) : acc)
        loop cur (c : rest) buf =
          loop (advance cur c) rest (c : buf)

    lexTripleRaw startPos p cs acc =
      let (p1, cs1) = case cs of
            ('\n' : r) -> (advance p '\n', r)
            _          -> (p, cs)
      in loop p1 cs1 []
      where
        loop cur [] _ =
          Left (Diag (mkSpan startPos cur) "unterminated multiline raw string '''...'''")
        loop cur ('\'' : '\'' : '\'' : rest) buf =
          let endPos = foldl advance cur ("'''" :: String)
          in go endPos rest (Located (mkSpan startPos endPos) (TokRawStr (T.pack (reverse buf))) : acc)
        loop cur (c : rest) buf =
          loop (advance cur c) rest (c : buf)

    lexDoubleInterp startPos p cs acc = loop p cs [] []
      where
        flushLit buf parts =
          if null buf then parts else PartLit (T.pack (reverse buf)) : parts
        loop cur [] _ _ =
          Left (Diag (mkSpan startPos cur) "unterminated string literal")
        loop cur ('"' : rest) buf parts =
          let endPos = advance cur '"'
              allParts = reverse (flushLit buf parts)
          in go endPos rest (Located (mkSpan startPos endPos) (TokInterpStr allParts) : acc)
        loop cur ('\\' : rest) buf parts =
          lexEscape startPos cur rest $ \c cur' rest' ->
            loop cur' rest' (c : buf) parts
        loop cur ('$' : rest) buf parts =
          lexInterpVar startPos cur rest $ \v cur' rest' ->
            loop cur' rest' [] (PartVar v : flushLit buf parts)
        loop cur (c : rest) buf parts =
          loop (advance cur c) rest (c : buf) parts

    lexTripleInterp startPos p cs acc =
      let (p1, cs1) = case cs of
            ('\n' : r) -> (advance p '\n', r)
            _          -> (p, cs)
      in loop p1 cs1 [] []
      where
        flushLit buf parts =
          if null buf then parts else PartLit (T.pack (reverse buf)) : parts
        loop cur [] _ _ =
          Left (Diag (mkSpan startPos cur) "unterminated multiline string \"\"\"...\"\"\"")
        loop cur ('"' : '"' : '"' : rest) buf parts =
          let endPos = foldl advance cur ("\"\"\"" :: String)
              allParts = reverse (flushLit buf parts)
          in go endPos rest (Located (mkSpan startPos endPos) (TokInterpStr allParts) : acc)
        loop cur ('\\' : rest) buf parts =
          lexEscape startPos cur rest $ \c cur' rest' ->
            loop cur' rest' (c : buf) parts
        loop cur ('$' : rest) buf parts =
          lexInterpVar startPos cur rest $ \v cur' rest' ->
            loop cur' rest' [] (PartVar v : flushLit buf parts)
        loop cur (c : rest) buf parts =
          loop (advance cur c) rest (c : buf) parts

    lexEscape startPos cur rest k =
      let p1 = advance cur '\\'
      in case rest of
           ('n'  : r) -> k '\n' (advance p1 'n')  r
           ('t'  : r) -> k '\t' (advance p1 't')  r
           ('r'  : r) -> k '\r' (advance p1 'r')  r
           ('\\' : r) -> k '\\' (advance p1 '\\') r
           ('"'  : r) -> k '"'  (advance p1 '"')  r
           ('$'  : r) -> k '$'  (advance p1 '$')  r
           (c    : _) -> Left (Diag (mkSpan cur (advance p1 c)) ("unknown escape sequence: \\" <> T.singleton c))
           []         -> Left (Diag (mkSpan startPos p1) "unterminated escape sequence in string")

    lexInterpVar _startPos cur rest k =
      let p1 = advance cur '$'
      in case rest of
           ('{' : r) ->
             let (name, r2) = span isIdentChar r
                 p2 = foldl advance (advance p1 '{') name
             in case r2 of
                  ('}' : r3) | not (null name) ->
                    k (T.pack name) (advance p2 '}') r3
                  _ -> Left (Diag (mkSpan cur p2) "invalid or unterminated ${...} interpolation")
           (c : _) | isIdentStart c ->
             let (name, r2) = span isInterpIdentChar rest
                 p2 = foldl advance p1 name
             in k (T.pack name) p2 r2
           _ -> Left (Diag (mkSpan cur p1) "bare '$' inside double-quoted string (escape as '\\$' or use single-quoted raw string)")

    lexWord startPos cs acc =
      let (digits, afterDigits) = span isDigit cs
      in case afterDigits of
           ('.' : '.' : rest)
             | not (null digits) && isRangeBoundary rest ->
                 let p1 = foldl advance startPos digits
                     p2 = advance (advance p1 '.') '.'
                     tokNum = Located (mkSpan startPos p1) (TokWord (T.pack digits))
                     tokRng = Located (mkSpan p1 p2) TokDotDot
                 in go p2 rest (tokRng : tokNum : acc)
           _ ->
             let (w, rest) = span isWordChar cs
                 p' = foldl advance startPos w
             in go p' rest (Located (mkSpan startPos p') (TokWord (T.pack w)) : acc)
      where
        isRangeBoundary []      = True
        isRangeBoundary (c : _) = not (isWordChar c)
