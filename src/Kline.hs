-- | Top-level re-export for writing @kline@ scripts directly in Haskell.
module Kline
  ( module Kline.Cont
  , module Kline.Types
  , module Kline.Algebra
  , Void
  ) where

import Data.Void (Void)
import Kline.Cont
import Kline.Types
import Kline.Algebra
