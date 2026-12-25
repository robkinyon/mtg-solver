-- | The clauses of spec/goals.md up to milestone 4, each as a function that is
-- true of every input if the claim holds.
module Statements
  ( deck_1_1
  , deck_1_2
  , game_1_1
  , game_1_2
  , game_1_3
  , game_1_4
  , game_2_1
  , game_3_1
  , game_3_2
  , sample_1_1
  , sample_1_2
  , play_1_1
  , play_2_1
  , play_2_2
  , play_3_1
  ) where

import Data.List (genericDrop, genericLength, sort)
import Data.List.NonEmpty (toList)
import Data.Maybe (listToMaybe)
import Data.Word (Word64)
import Instances ()
import Mtg.Game
import Numeric.Natural (Natural)
import TurnGame

-- | DECK-1.1: A draw takes one copy of the card drawn from the drawer's
-- library; every other card keeps its count.
deck_1_1 :: Player -> Bool
deck_1_1 player = case draw player of
  Just (card, after) -> sort (library player) == sort (card : library after)
  Nothing -> null (library player)

-- | DECK-1.2: The card drawn joins the drawer's hand, and the draw changes
-- nothing else. (The library is DECK-1.1's.)
deck_1_2 :: Player -> Bool
deck_1_2 player = case draw player of
  Just (card, after) ->
    handOf after == with card (handOf player)
      && after {creatures = creatures player, blanks = blanks player, library = library player}
        == player
  Nothing -> True

-- | GAME-1.1: After a turn that does not end the game, the other player moves.
-- (Until the turn ends, the same player does.)
game_1_1 :: State -> Bool
game_1_1 state =
  all ((== mover state) . mover) (afterPlays state)
    && case apply creatureGame End state of
      Left _ -> True
      Right next ->
        mover next == other (mover state)
          && library (waiting next) == library (moving state)

-- | GAME-1.2: No turn after the first is a first turn: every turn that another
-- ends takes a card.
game_1_2 :: State -> Bool
game_1_2 state = case apply creatureGame End state of
  Left _ -> True
  Right next -> length (library (moving next)) + 1 == length (library (waiting state))

-- | GAME-1.3: The first turn takes no card from a library: both players hold the
-- first 7 cards of theirs, or all of it, and no play takes another.
game_1_3 :: Side -> [Card] -> [Card] -> Bool
game_1_3 opener libraryA libraryB =
  mover state == opener
    && dealt (moving state) opening
    && dealt (waiting state) reply
    && all ((== librariesOf state) . librariesOf) (afterPlays state)
  where
    state = deal opener libraryA libraryB
    (opening, reply) = case opener of
      A -> (libraryA, libraryB)
      B -> (libraryB, libraryA)
    dealt player cardsOf =
      library player == drop 7 cardsOf && handOf player == foldr with ([], 0) (take 7 cardsOf)

-- | GAME-1.4: Every later turn takes the front card of the mover's library, and
-- no play takes another.
game_1_4 :: State -> Bool
game_1_4 state =
  all ((== librariesOf state) . librariesOf) (afterPlays state)
    && case (library (waiting state), apply creatureGame End state) of
      ([], _) -> True
      (card : rest, Right next) ->
        library (moving next) == rest && handOf (moving next) == with card (handOf (waiting state))
      (_, Left side) ->
        side == other (mover state) && attack (waiting state) >= life (moving state)

-- | GAME-2.1: A turn after the first, with an empty library, is won by the
-- opponent. (The turn that begins when this one ends.)
game_2_1 :: State -> Bool
game_2_1 state =
  not (null (library (waiting state))) || apply creatureGame End state == Left (mover state)

-- | GAME-3.1: Playing turn after turn from any state reaches a winner, the one
-- the program reports.
game_3_1 :: State -> Bool
game_3_1 state = winnerInTurns enough state == Just (playOut creatureGame (const greedy) state)
  where
    -- A turn for each card left, and the one that finds none.
    enough = length (library (moving state)) + length (library (waiting state)) + 1
    winnerInTurns :: Int -> State -> Maybe Side
    winnerInTurns 0 _ = Nothing
    winnerInTurns turns from = either Just (winnerInTurns (turns - 1)) (turn from)
    turn from = case step creatureGame (const greedy) from of
      Right next | mover next == mover from -> turn next
      result -> result

-- | GAME-3.2: No state and libraries lead to two different winners.
game_3_2 :: State -> Int -> Int -> Bool
game_3_2 state few many =
  and [a == b | Just a <- [within' few], Just b <- [within' many]]
  where
    within' moves = winnerWithin moves (const greedy) state

-- | SAMPLE-1.1: In a run of any length, entry @n@ is the winner of game @n@.
sample_1_1 :: Deck -> Deck -> Word64 -> Word64 -> Word64 -> Bool
sample_1_1 deckA deckB seed games n =
  genericLength entries == games
    && (n >= games || listToMaybe (genericDrop n entries) == Just (winner deckA deckB seed n))
  where
    entries = run deckA deckB seed games

-- | SAMPLE-1.2: The order a deck's entries are written in changes nothing.
sample_1_2 ::
  [(Natural, Natural)] ->
  [(Natural, Natural)] ->
  [(Natural, Natural)] ->
  [(Natural, Natural)] ->
  Word64 ->
  Word64 ->
  Bool
sample_1_2 entriesA reorderedA entriesB reorderedB seed games =
  sort entriesA /= sort reorderedA
    || sort entriesB /= sort reorderedB
    || played entriesA entriesB == played reorderedA reorderedB
  where
    played a b = do
      deckA <- deck a
      deckB <- deck b
      pure (cards deckA, cards deckB, run deckA deckB seed games)

-- | PLAY-1.1: Each step of a game applies one of the legal moves of its state.
play_1_1 :: (Side -> Strategy View Move) -> State -> Bool
play_1_1 strategies state =
  step creatureGame strategies state
    `elem` [apply creatureGame move state | move <- toList (legalMoves creatureGame state)]

-- | PLAY-2.1: In the creature game, every legal move that does not end it lowers
-- the count.
play_2_1 :: State -> Bool
play_2_1 state =
  and
    [ count creatureGame next < count creatureGame state
    | move <- toList (legalMoves creatureGame state)
    , Right next <- [apply creatureGame move state]
    ]

-- | PLAY-2.2: Making the chosen moves from any state reaches a winner, the one
-- reported.
play_2_2 :: (Side -> Strategy View Move) -> State -> Bool
play_2_2 strategies state =
  winnerWithin enough strategies state == Just (playOut creatureGame strategies state)
  where
    -- By PLAY-2.1, a move for each of the count and the one that ends the game.
    enough = fromIntegral (count creatureGame state) + 1

-- | PLAY-3.1: What a player sees does not change with the order of either
-- library. They see the view and the legal moves.
play_3_1 :: State -> [Card] -> [Card] -> Bool
play_3_1 state mine theirs =
  sort mine /= sort (library (moving state))
    || sort theirs /= sort (library (waiting state))
    || seen reordered == seen state
  where
    reordered =
      state
        { moving = (moving state) {library = mine}
        , waiting = (waiting state) {library = theirs}
        }
    seen from = (view creatureGame from, legalMoves creatureGame from)

-- | The creatures in hand, in any order, and the blanks.
handOf :: Player -> ([Natural], Natural)
handOf player = (sort (creatures player), blanks player)

-- | A hand with one more card.
with :: Card -> ([Natural], Natural) -> ([Natural], Natural)
with (Card 0) (held, blank) = (held, blank + 1)
with (Card power) (held, blank) = (sort (power : held), blank)

-- | The states that playing a creature leads to.
afterPlays :: State -> [State]
afterPlays state =
  [ next
  | move@(Play _) <- toList (legalMoves creatureGame state)
  , Right next <- [apply creatureGame move state]
  ]

librariesOf :: State -> ([Card], [Card])
librariesOf state = (library (moving state), library (waiting state))

-- | The winner, if the game ends within that many moves.
winnerWithin :: Int -> (Side -> Strategy View Move) -> State -> Maybe Side
winnerWithin 0 _ _ = Nothing
winnerWithin moves strategies state =
  either Just (winnerWithin (moves - 1) strategies) (step creatureGame strategies state)
