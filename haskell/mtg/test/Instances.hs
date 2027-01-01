-- The instances only the tests need are here, outside the measured code.
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Showing the game's values.
module Instances () where

import Mtg.Card
import Mtg.Events
import Mtg.Game
import TurnGame (Side (..))

deriving instance Show Colour

deriving instance Show Kind

deriving instance Show ManaCost

deriving instance Show Component

deriving instance Show Effect

deriving instance Show Ability

deriving instance Show Supertype
deriving instance Show Keyword

deriving instance Show Card

deriving instance Show Side

deriving instance Show HandCard

deriving instance Show Combat

deriving instance Show Permanent

deriving instance Show Phase

deriving instance Show Player

deriving instance Show Window

deriving instance Show Target

deriving instance Show Thing

deriving instance Show Object

deriving instance Show State

deriving instance Show Move

deriving instance Show View

instance Show Catalog where
  show = show . catalogCards

deriving instance Eq Source

deriving instance Show Source

deriving instance Eq Awaited

deriving instance Show Awaited

deriving instance Eq Death

deriving instance Show Death

deriving instance Eq Loss

deriving instance Show Loss

deriving instance Eq Event

deriving instance Show Event
