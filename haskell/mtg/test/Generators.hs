-- | The inputs the game's tests run over. A weak generator tests nothing.
module Generators
  ( deckEntries
  , decks
  , anyCard
  , states
  , games
  , opening
  , later
  , emptied
  ) where

import Mtg.Game
import Numeric.Natural (Natural)
import Test.QuickCheck

-- | A deck's entries: up to 5 powers, each once, in any order, with up to 12
-- copies.
deckEntries :: Gen [(Natural, Natural)]
deckEntries = do
  powers <- sublistOf [0 .. 20] >>= shuffle
  mapM (\power -> (,) power <$> upTo 0 12) (take 5 powers)

decks :: Gen Deck
decks = deckEntries `suchThatMap` (either (const Nothing) Just . deck)

-- | A card, a blank half the time.
anyCard :: Gen Card
anyCard = Card <$> oneof [pure 0, upTo 1 20]

-- | Any state between turns, reachable or not. Most are past the first turn,
-- with cards to draw and a game that goes on.
states :: Gen State
states =
  State
    <$> elements [A, B]
    <*> frequency [(1, pure True), (3, pure False)]
    <*> players
    <*> players
  where
    players =
      Player
        <$> upTo 0 20
        <*> frequency [(2, upTo 0 5), (1, upTo 0 40)]
        <*> listOf (Card <$> upTo 1 20)
        <*> upTo 0 5
        <*> frequency [(1, pure []), (4, listOf1 anyCard)]

-- | A game just dealt, and who opens it.
games :: Gen (Side, State)
games = do
  opener <- elements [A, B]
  state <- deal opener <$> listOf anyCard <*> listOf anyCard
  pure (opener, state)

-- | Any state on the first turn.
opening :: Gen State
opening = (\state -> state {firstTurn = True}) <$> states

-- | Any state past the first turn whose mover has a card to draw.
later :: Gen State
later = do
  state <- states
  card <- anyCard
  let player = moving state
  pure state {firstTurn = False, moving = player {library = card : library player}}

-- | Any state past the first turn whose mover has no card to draw.
emptied :: Gen State
emptied = do
  state <- states
  pure state {firstTurn = False, moving = (moving state) {library = []}}

upTo :: Int -> Int -> Gen Natural
upTo low high = fromIntegral <$> chooseInt (low, high)
