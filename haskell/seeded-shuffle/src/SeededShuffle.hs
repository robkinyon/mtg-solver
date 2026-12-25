{-# LANGUAGE Safe #-}

-- | Shuffles of lists of anything.
module SeededShuffle
  ( shuffle
  , shuffleWith
  ) where

import Control.Monad.Trans.State.Strict (evalState, state)
import Data.Bifunctor (first)
import Data.Foldable (toList)
import Data.Maybe (fromMaybe)
import Data.Sequence qualified as Seq
import Data.Word (Word64)
import SeededShuffle.SplitMix (below, start)

-- | The shuffle that a seed and a stream number fix.
shuffle :: Word64 -> Word64 -> [a] -> [a]
shuffle seed stream items = evalState (shuffleWith (state . draw) items) (start seed stream)
  where
    draw bound = first fromIntegral . below (fromIntegral bound)

-- | A Fisher-Yates shuffle that takes its draws from outside. For @n@ items it
-- asks for a number under @n@, then under @n - 1@, down to 1; the @i@th draw
-- @k@ swaps the items at positions @i@ and @i + k@. A draw that points outside
-- the list swaps nothing.
shuffleWith :: (Monad m) => (Int -> m Int) -> [a] -> m [a]
shuffleWith draw items = do
  let count = length items
  offsets <- traverse draw [count, count - 1 .. 1]
  pure (toList (foldl' swap (Seq.fromList items) (zip [0 ..] offsets)))
  where
    swap current (i, offset) = fromMaybe current $ do
      let j = i + offset
      here <- Seq.lookup i current
      there <- Seq.lookup j current
      pure (Seq.update i there (Seq.update j here current))
