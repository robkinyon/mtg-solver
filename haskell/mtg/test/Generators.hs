-- | The inputs the game's tests run over. A weak generator tests nothing.
module Generators
  ( deckEntries
  , decks
  , anyCard
  , states
  , players
  , games
  , later
  , emptied
  , strategies
  ) where

import Data.Char (ord)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Word (Word64)
import Instances ()
import Mtg.Game
import Numeric.Natural (Natural)
import SeededShuffle.SplitMix (mix)
import Test.QuickCheck
import TurnGame (Side (..), Strategy (..))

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

-- | Any player, reachable or not. Most have cards to draw.
players :: Gen Player
players =
  Player
    <$> upTo 0 20
    <*> frequency [(2, upTo 0 5), (1, upTo 0 40)]
    <*> listOf (upTo 1 20)
    <*> upTo 0 5
    <*> frequency [(1, pure []), (4, listOf1 anyCard)]

-- | Any state between moves, reachable or not. Most have a game that goes on.
states :: Gen State
states = State <$> elements [A, B] <*> players <*> players

-- | A game just dealt: who opens it, the libraries of A and of B, and the state.
games :: Gen (Side, [Card], [Card], State)
games = do
  opener <- elements [A, B]
  libraryA <- listOf anyCard
  libraryB <- listOf anyCard
  pure (opener, libraryA, libraryB, deal opener libraryA libraryB)

-- | Any state whose next turn has a card to draw.
later :: Gen State
later = do
  state <- states
  card <- anyCard
  let player = waiting state
  pure state {waiting = player {library = card : library player}}

-- | Any state whose next turn has no card to draw.
emptied :: Gen State
emptied = do
  state <- states
  pure state {waiting = (waiting state) {library = []}}

-- | Any strategy for each side, one for each number: it takes the move ranked
-- first by a hash of the number, the side and all it is shown.
strategies :: Word64 -> Side -> Strategy View Move
strategies number side = Strategy $ \name view choices ->
  let best :| _ = NonEmpty.sortWith (rank . name) choices
      rank move = foldl' absorb number (show (side, view, move))
   in best
  where
    absorb hash c = mix (hash + fromIntegral (ord c))

upTo :: Int -> Int -> Gen Natural
upTo low high = fromIntegral <$> chooseInt (low, high)
