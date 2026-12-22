-- | Pure static metadata values (@meta { ... }@) and serializers.
--
-- Metadata blocks contain strictly static literals (strings, integers,
-- booleans, lists, and nested objects)—never commands or variables—so tools
-- can inspect package/recipe/hook metadata with zero code execution.
module Kline.Frontend.Meta
  ( MetaVal (..)
  , Meta
  , metaToText
  , metaText
  , metaInt
  , metaBool
  , metaTextList
  , renderMetaJson
  , renderMetaKV
  ) where

import Data.Char (ord)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import Numeric (showHex)

data MetaVal
  = MetaStr  !Text
  | MetaInt  !Int
  | MetaBool !Bool
  | MetaList ![MetaVal]
  | MetaObj  !(Map Text MetaVal)
  deriving (Eq, Show)

type Meta = Map Text MetaVal

-- | Convert a scalar 'MetaVal' to 'Text' (returns 'Nothing' for lists/objects).
metaToText :: MetaVal -> Maybe Text
metaToText = \case
  MetaStr s     -> Just s
  MetaInt n     -> Just (T.pack (show n))
  MetaBool True -> Just "true"
  MetaBool False -> Just "false"
  MetaList _    -> Nothing
  MetaObj _     -> Nothing

metaText :: Text -> Meta -> Maybe Text
metaText k m = Map.lookup k m >>= metaToText

metaInt :: Text -> Meta -> Maybe Int
metaInt k m = case Map.lookup k m of
  Just (MetaInt n) -> Just n
  _                -> Nothing

metaBool :: Text -> Meta -> Maybe Bool
metaBool k m = case Map.lookup k m of
  Just (MetaBool b) -> Just b
  _                 -> Nothing

metaTextList :: Text -> Meta -> Maybe [Text]
metaTextList k m = case Map.lookup k m of
  Just (MetaList xs) -> traverse metaToText xs
  _                  -> Nothing

-- | Pretty-print a 'Meta' map as standard JSON (zero external dependencies).
renderMetaJson :: Meta -> Text
renderMetaJson m = renderObj 0 m <> "\n"

renderObj :: Int -> Map Text MetaVal -> Text
renderObj ind m
  | Map.null m = "{}"
  | otherwise =
      let pad  = T.replicate ind " "
          pad1 = T.replicate (ind + 2) " "
          kvs  = [ pad1 <> jsonStr k <> ": " <> renderVal (ind + 2) v
                 | (k, v) <- Map.toAscList m
                 ]
      in "{\n" <> T.intercalate ",\n" kvs <> "\n" <> pad <> "}"

renderVal :: Int -> MetaVal -> Text
renderVal ind = \case
  MetaStr s      -> jsonStr s
  MetaInt n      -> T.pack (show n)
  MetaBool True  -> "true"
  MetaBool False -> "false"
  MetaObj o      -> renderObj ind o
  MetaList []    -> "[]"
  MetaList xs    -> "[" <> T.intercalate ", " (map (renderVal ind) xs) <> "]"

jsonStr :: Text -> Text
jsonStr s = "\"" <> T.concatMap esc s <> "\""
  where
    esc '"'  = "\\\""
    esc '\\' = "\\\\"
    esc '\b' = "\\b"
    esc '\f' = "\\f"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c
      | ord c < 0x20 =
          let hex = showHex (ord c) ""
              pad = replicate (4 - length hex) '0'
          in T.pack ("\\u" <> pad <> hex)
      | otherwise = T.singleton c

-- | Render a 'Meta' map as @.SRCINFO@-style @key = value@ lines.
renderMetaKV :: Meta -> Text
renderMetaKV = T.unlines . concatMap (uncurry (renderKV "")) . Map.toAscList
  where
    renderKV pfx k v =
      let key = if T.null pfx then k else pfx <> "." <> k
      in case v of
           MetaList xs -> concatMap (renderKV "" key) xs
           MetaObj o   -> concatMap (uncurry (renderKV key)) (Map.toAscList o)
           scalar      -> [key <> " = " <> maybe "" id (metaToText scalar)]
