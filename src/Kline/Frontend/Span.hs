-- | Source locations and diagnostics for the @.kl@ frontend.
module Kline.Frontend.Span
  ( Pos (..)
  , Span (..)
  , Located (..)
  , Diag (..)
  , formatDiag
  ) where

import Data.Text (Text)
import Data.Text qualified as T

data Pos = Pos
  { posLine :: !Int
  , posCol  :: !Int
  }
  deriving (Eq, Ord, Show)

data Span = Span
  { spanFile  :: !FilePath
  , spanStart :: !Pos
  , spanEnd   :: !Pos
  }
  deriving (Eq, Show)

data Located a = Located
  { locSpan :: !Span
  , locVal  :: !a
  }
  deriving (Eq, Show, Functor)

data Diag = Diag
  { diagSpan :: !Span
  , diagMsg  :: !Text
  }
  deriving (Eq, Show)

formatDiag :: Diag -> Text
formatDiag (Diag sp msg) =
  T.pack (spanFile sp)
    <> ":"
    <> T.pack (show (posLine (spanStart sp)))
    <> ":"
    <> T.pack (show (posCol (spanStart sp)))
    <> ": "
    <> msg
