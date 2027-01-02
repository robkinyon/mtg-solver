{-# LANGUAGE Safe #-}

-- | Sampled games between two decks.
module Mtg.Sample
  ( opening
  , matchStrategies
  , winner
  , run
  ) where

import Data.List (genericTake)
import Data.Word (Word64)
import Mtg.Card
import Mtg.Events (creatureGame)
import Mtg.Game
import Mtg.Strategy
import SeededShuffle (shuffle)
import TurnGame

-- | The start of the game of that number between deck A and deck B, under the
-- run's seed.
opening :: Deck -> Deck -> Word64 -> Word64 -> State
opening deckA deckB seed game = deal opener (library' 0 deckA) (library' 1 deckB)
  where
    opener = if even game then A else B
    library' side = shuffle seed (2 * game + side) . cards

-- | Each player's strategy, which knows their own deck.
matchStrategies :: Deck -> Deck -> Side -> Strategy View Move
matchStrategies deckA deckB = \case
  A -> ofA
  B -> ofB
  where
    ofA = greedy (cards deckA)
    ofB = greedy (cards deckB)

-- | The winner of that game.
winner :: Deck -> Deck -> Word64 -> Word64 -> Side
winner deckA deckB seed game =
  playOut creatureGame (matchStrategies deckA deckB) (opening deckA deckB seed game)

-- | The winners of a run of so many games, from game 0 on.
run :: Deck -> Deck -> Word64 -> Word64 -> [Side]
run deckA deckB seed games = map (winner deckA deckB seed) (genericTake games [0 ..])
