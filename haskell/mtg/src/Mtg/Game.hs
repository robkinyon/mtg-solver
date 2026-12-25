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
  , Player (..)
  , State (..)
  , Move (..)
  , View (..)
  , deal
  , draw
  , creatureGame
  , greedy

    -- * Sampling
  , winner
  , run
  ) where

import Control.Monad (when)
import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, genericTake)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (Down (..))
import Data.Word (Word64)
import Numeric.Natural (Natural)
import SeededShuffle (shuffle)
import TurnGame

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
  concat [replicate (fromIntegral n) (Card power) | (power, n) <- Map.toDescList copies]

data Player = Player
  { life :: !Natural
  , attack :: !Natural
  -- ^ The total power of the creatures on the battlefield.
  , creatures :: ![Natural]
  -- ^ The powers of the creatures in hand.
  , blanks :: !Natural
  -- ^ How many blanks are in hand.
  , library :: ![Card]
  -- ^ The next card to draw first.
  }

-- | A game between two moves, in a turn that has begun.
data State = State
  { mover :: !Side
  -- ^ Whose turn it is.
  , moving :: !Player
  -- ^ The mover.
  , waiting :: !Player
  -- ^ The mover's opponent.
  }

data Move
  = -- | Put a creature of this power from hand onto the battlefield.
    Play Natural
  | -- | End the turn.
    End

-- | What the player to move can see. The fields are lazy: a strategy that does
-- not look costs nothing.
data View = View
  { myLife :: Natural
  , theirLife :: Natural
  , myAttack :: Natural
  , theirAttack :: Natural
  , myLibrary :: Natural
  -- ^ How many cards are left to draw.
  , theirLibrary :: Natural
  , myCreatures :: [Natural]
  , myBlanks :: Natural
  }

hold :: Player -> Card -> Player
hold player (Card 0) = player {blanks = blanks player + 1}
hold player (Card power) = player {creatures = power : creatures player}

-- | The start of a game, from who opens it and the libraries of A and of B. The
-- first turn has begun, with no card drawn and nothing to attack with.
deal :: Side -> [Card] -> [Card] -> State
deal opener libraryA libraryB = case opener of
  A -> State A (player libraryA) (player libraryB)
  B -> State B (player libraryB) (player libraryA)
  where
    player shuffled =
      let (hand, rest) = splitAt 7 shuffled
       in foldl' hold (Player 20 0 [] 0 rest) hand

-- | The next card of the player's library, and the player with it in hand. There
-- is none if the library is empty.
draw :: Player -> Maybe (Card, Player)
draw player = case library player of
  [] -> Nothing
  card : rest -> Just (card, hold player {library = rest} card)

-- | Ends the mover's turn and begins the opponent's, who draws and then attacks.
endTurn :: State -> Either Side State
endTurn (State side ending next) = case draw next of
  Nothing -> Left side
  Just (_, drawn) ->
    if attack drawn >= life ending
      then Left (other side)
      else Right (State (other side) drawn ending {life = life ending - attack drawn})

-- | Puts a creature the mover holds onto the battlefield.
place :: Natural -> State -> State
place power state =
  state {moving = player {attack = attack player + power, creatures = delete power (creatures player)}}
  where
    player = moving state

-- | The game of creatures and blank cards.
creatureGame :: Game State Move View
creatureGame =
  Game
    { toMove = mover
    , legalMoves = foldr (NonEmpty.cons . Play) (End :| []) . nubOrd . creatures . moving
    , apply = \move state -> case move of
        Play power -> Right (place power state)
        End -> endTurn state
    , view = \(State _ mine theirs) ->
        View
          { myLife = life mine
          , theirLife = life theirs
          , myAttack = attack mine
          , theirAttack = attack theirs
          , myLibrary = genericLength (library mine)
          , theirLibrary = genericLength (library theirs)
          , myCreatures = creatures mine
          , myBlanks = blanks mine
          }
    , -- A card drawn counts once in hand, so twice in a library.
      count = \(State _ mine theirs) ->
        2 * (genericLength (library mine) + genericLength (library theirs))
          + genericLength (creatures mine)
          + genericLength (creatures theirs)
    }

-- | Plays a creature while it can, the highest power first, then ends the turn.
greedy :: Strategy View Move
greedy = Strategy $ \name _ choices ->
  let best :| _ = NonEmpty.sortWith (Down . strength . name) choices
   in best
  where
    strength (Play power) = power
    strength End = 0

-- | The winner of the game of that number between deck A and deck B, under the
-- run's seed.
winner :: Deck -> Deck -> Word64 -> Word64 -> Side
winner deckA deckB seed game =
  playOut creatureGame (const greedy) (deal opener (library' 0 deckA) (library' 1 deckB))
  where
    opener = if even game then A else B
    library' side = shuffle seed (2 * game + side) . cards

-- | The winners of a run of so many games, from game 0 on.
run :: Deck -> Deck -> Word64 -> Word64 -> [Side]
run deckA deckB seed games = map (winner deckA deckB seed) (genericTake games [0 ..])
