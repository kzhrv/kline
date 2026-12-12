-- | Phase-indexed delimited continuation monad at the heart of @kline@.
--
-- A @kline@ script is a continuation transformer @(a -> r) -> r@ where @r@ is
-- the answer type of a closed process or compilation target.
--
-- Indexing by 'Phase' statically separates:
--
-- * @'Kline' ''Open' r ()@ — open @K -> K@ prefixes that transform state or
--   control flow without terminating the continuation (safe to splice via
--   @splice@).
-- * @'Kline' ''Closed' r 'Void'@ — complete scripts/blocks that end in a
--   0-shot terminal action (@exec@, @exit@, @orElse@, @repeatWhile@).
module Kline.Cont
  ( Phase (..)
  , Kline (..)
  , Closed
  , Prefix
  , closed
  , prefix
  , weaken
  , liftOpen
  , liftBind
  , liftAbort
  ) where

import Data.Void (Void, absurd)

-- | Whether a continuation computation is strictly an open @K -> K@ prefix
-- or may invoke 0-shot terminal handoffs (@exec@, @exit@).
data Phase = Open | Closed

-- | The @kline@ continuation monad: @Cont r a@ tagged with its 'Phase'.
--
-- Standard @do@-notation works seamlessly for any fixed @p@: open combinators
-- are polymorphic in @p@, while terminal combinators fix @p ~ ''Closed'@.
newtype Kline (p :: Phase) r a = Kline { runKline :: (a -> r) -> r }

instance Functor (Kline p r) where
  fmap f (Kline g) = Kline (\k -> g (k . f))

instance Applicative (Kline p r) where
  pure a = Kline (\k -> k a)
  Kline gf <*> Kline ga = Kline (\k -> gf (\f -> ga (k . f)))

instance Monad (Kline p r) where
  Kline ga >>= f = Kline (\k -> ga (\a -> runKline (f a) k))

-- | A delimited (closed) computation — the result of @reset@.
type Closed r = r

-- | An open @K -> K@ prefix guaranteed not to contain terminal @exec@/@exit@.
type Prefix r = Kline 'Open r ()

-- | Delimit (@reset@) a closed script/block into its answer type @r@.
closed :: Kline 'Closed r Void -> Closed r
closed (Kline m) = m absurd

-- | Lower an open prefix into a continuation transformer @r -> r@.
prefix :: Prefix r -> (r -> r)
prefix (Kline m) k = m (\() -> k)

-- | Any open computation is valid inside any phase (open or closed).
weaken :: Kline 'Open r a -> Kline p r a
weaken (Kline m) = Kline m

-- | Lift a 1-shot @K -> K@ state transition into @Kline@.
liftOpen :: (r -> r) -> Kline p r ()
liftOpen f = Kline (\k -> f (k ()))

-- | Lift a value-binding continuation @(a -> r) -> r@ into @Kline@.
liftBind :: ((a -> r) -> r) -> Kline p r a
liftBind = Kline

-- | Lift a 0-shot terminal action (which discards the continuation) into
-- the closed phase.
liftAbort :: r -> Kline 'Closed r Void
liftAbort r = Kline (\_ -> r)
