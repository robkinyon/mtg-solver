{-# LANGUAGE Safe #-}

-- | SplitMix64, with its own way of starting a stream. All arithmetic wraps.
module SeededShuffle.SplitMix
  ( Generator (..)
  , gamma
  , mix
  , start
  , next
  , accept
  , below
  ) where

import Data.Bits (shiftR, xor)
import Data.Word (Word64)

-- | A generator is its state.
newtype Generator = Generator Word64

-- | What each step adds to the state. It is odd, so the state visits every word.
gamma :: Word64
gamma = 0x9e3779b97f4a7c15

-- | The output function, a bijection on words.
mix :: Word64 -> Word64
mix z0 = z2 `xor` (z2 `shiftR` 31)
  where
    z1 = (z0 `xor` (z0 `shiftR` 30)) * 0xbf58476d1ce4e5b9
    z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb

-- | The generator of a seed and a stream number.
start :: Word64 -> Word64 -> Generator
start seed stream = Generator (mix (mix (seed + gamma) `xor` stream))

-- | The next word.
next :: Generator -> (Word64, Generator)
next (Generator state) = (mix state', Generator state')
  where
    state' = state + gamma

-- | The number under @bound@ that a uniform word stands for, unless the word is
-- one of the @2^width mod bound@ rejected to leave no bias. A bound of zero
-- stands for @2^width@: every word is itself.
--
-- For unsigned words only. It is general in the width so that the tests can try
-- every 8-bit word.
accept :: (Integral w) => w -> w -> Maybe w
accept 0 word = Just word
accept bound word =
  if word >= negate bound `rem` bound then Just (word `rem` bound) else Nothing

-- | A uniform number under the bound (any word if the bound is zero).
--
-- This ends: the state visits every word and 'mix' is a bijection, so an
-- accepted word comes up.
below :: Word64 -> Generator -> (Word64, Generator)
below bound generator = maybe (below bound generator') (,generator') (accept bound word)
  where
    (word, generator') = next generator
