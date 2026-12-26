-- The instances only the tests need are here, outside the measured code.
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Comparing and showing the game's values.
module Instances () where

import Mtg.Card
import Mtg.Game
import TurnGame (Side (..))

deriving instance Show Colour

deriving instance Show Kind

deriving instance Show ManaCost

deriving instance Show Component

deriving instance Show Effect

deriving instance Show Ability

deriving instance Show Card

deriving instance Eq Side

deriving instance Show Side

deriving instance Show HandCard

deriving instance Eq Permanent

deriving instance Show Permanent

deriving instance Show Phase

deriving instance Eq Player

deriving instance Show Player

deriving instance Eq State

deriving instance Show State

deriving instance Eq Move

deriving instance Show Move

deriving instance Eq View

deriving instance Show View

instance Show Catalog where
  show = show . catalogCards
