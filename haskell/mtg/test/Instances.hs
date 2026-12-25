-- The instances only the tests need are here, outside the measured code.
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Comparing and showing the game's values.
module Instances () where

import Mtg.Game

deriving instance Eq Card

deriving instance Ord Card

deriving instance Show Card

deriving instance Eq Side

deriving instance Show Side

deriving instance Eq Player

deriving instance Show Player

deriving instance Eq State

deriving instance Show State
