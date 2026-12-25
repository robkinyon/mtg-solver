{-# LANGUAGE Safe #-}

-- | Decks of creatures and blank cards, and sampled games between them.
module Mtg.Game
  ( -- * Cards and decks
    Card (..)
  , Deck
  , maxCards
  , deck
  , cards

    -- * A game
  , Side (..)
  , other
  , Player (..)
  , State (..)
  , deal
  , draw
  , receive
  , turn
  , step
  , play

    -- * Sampling
  , winner
  , run
  ) where

import Control.Monad (when)
import Data.List (genericTake)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Word (Word64)
import Numeric.Natural (Natural)
import SeededShuffle (shuffle)

-- | A creature of the given power, or a blank if that is 0.
newtype Card = Card Natural

-- | How many copies there are of each power.
newtype Deck = Deck (Map Natural Natural)

-- | The most cards a deck holds.
maxCards :: Natural
maxCards = 10000

-- | A deck of so many copies of each power, the powers in any order.
deck :: [(Natural, Natural)] -> Either String Deck
deck entries = do
  when (any ((> 20) . fst) entries) $ Left "a power is above 20"
  when (Map.size copies /= length entries) $ Left "a power appears twice"
  when (sum copies > maxCards) $ Left ("counts total more than " <> show maxCards)
  pure (Deck copies)
  where
    copies = Map.fromList entries

-- | The deck in card order: creatures from the highest power down, then blanks.
cards :: Deck -> [Card]
cards (Deck copies) =
  concat [replicate (fromIntegral count) (Card power) | (power, count) <- Map.toDescList copies]

data Side = A | B

other :: Side -> Side
other A = B
other B = A

data Player = Player
  { life :: !Natural
  , attack :: !Natural
  -- ^ The total power of the creatures on the battlefield.
  , creatures :: ![Card]
  -- ^ The creatures in hand.
  , blanks :: !Natural
  -- ^ How many blanks are in hand.
  , library :: ![Card]
  -- ^ The next card to draw first.
  }

-- | A game between two turns.
data State = State
  { mover :: !Side
  -- ^ Whose turn is next.
  , firstTurn :: !Bool
  -- ^ Whether that is the game's first turn.
  , moving :: !Player
  -- ^ The mover.
  , waiting :: !Player
  -- ^ The mover's opponent.
  }

hold :: Player -> Card -> Player
hold player (Card 0) = player {blanks = blanks player + 1}
hold player card = player {creatures = card : creatures player}

-- | The start of a game, from who opens it and the libraries of A and of B.
deal :: Side -> [Card] -> [Card] -> State
deal opener libraryA libraryB = case opener of
  A -> State A True (player libraryA) (player libraryB)
  B -> State B True (player libraryB) (player libraryA)
  where
    player shuffled =
      let (hand, rest) = splitAt 7 shuffled
       in foldl' hold (Player 20 0 [] 0 rest) hand

-- | Takes the card the mover draws this turn off their library. There is none
-- on the first turn, or if the library is empty.
draw :: State -> (Maybe Card, State)
draw state = case (firstTurn state, library (moving state)) of
  (False, card : rest) -> (Just card, state {moving = (moving state) {library = rest}})
  _ -> (Nothing, state)

-- | The mover takes the card drawn, if there is one, into hand.
receive :: Maybe Card -> State -> State
receive drawn state = state {moving = maybe id (flip hold) drawn (moving state)}

-- | The mover's turn, given the card drawn: the winner, or the state the
-- opponent starts from.
turn :: Maybe Card -> State -> Either Side State
turn Nothing state | not (firstTurn state) = Left (other (mover state))
turn drawn state =
  if attack player >= life opponent
    then Left (mover state)
    else
      Right
        State
          { mover = other (mover state)
          , firstTurn = False
          , moving = opponent {life = life opponent - attack player}
          , waiting =
              player
                { attack = attack player + sum [power | Card power <- creatures player]
                , creatures = []
                }
          }
  where
    player = moving (receive drawn state)
    opponent = waiting state

-- | The draw and the turn.
step :: State -> Either Side State
step = uncurry turn . draw

-- | Who wins from a state. This ends: every turn but the first takes a card off
-- a library or is the last.
play :: State -> Side
play = either id play . step

-- | The winner of the game of that number between deck A and deck B, under the
-- run's seed.
winner :: Deck -> Deck -> Word64 -> Word64 -> Side
winner deckA deckB seed game =
  play (deal opener (library' 0 deckA) (library' 1 deckB))
  where
    opener = if even game then A else B
    library' side = shuffle seed (2 * game + side) . cards

-- | The winners of a run of so many games, from game 0 on.
run :: Deck -> Deck -> Word64 -> Word64 -> [Side]
run deckA deckB seed games = map (winner deckA deckB seed) (genericTake games [0 ..])
