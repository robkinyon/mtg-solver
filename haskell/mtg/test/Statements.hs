-- | The clauses of spec/goals.md up to milestone 3, each as a function that is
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
  ) where

import Data.List (genericDrop, genericLength, sort)
import Data.Maybe (listToMaybe, maybeToList)
import Data.Word (Word64)
import Instances ()
import Mtg.Game
import Numeric.Natural (Natural)

-- | DECK-1.1: A draw takes one copy of the card drawn from the drawer's
-- library; every other card keeps its count.
deck_1_1 :: State -> Bool
deck_1_1 state = case draw state of
  (Just card, after) -> sort (library (moving state)) == sort (card : library (moving after))
  (Nothing, after) -> library (moving after) == library (moving state)

-- | DECK-1.2: The card drawn joins the drawer's hand, and the draw changes
-- nothing else. (The library is DECK-1.1's.)
deck_1_2 :: State -> Bool
deck_1_2 state =
  sort (creatures new) == sort (filter (/= Card 0) card ++ creatures old)
    && blanks new == blanks old + genericLength (filter (== Card 0) card)
    && held {moving = new {creatures = creatures old, blanks = blanks old, library = library old}}
      == state
  where
    (drawn, taken) = draw state
    held = receive drawn taken
    card = maybeToList drawn
    old = moving state
    new = moving held

-- | GAME-1.1: After a turn that does not end the game, the other player moves.
game_1_1 :: State -> Bool
game_1_1 state = case step state of
  Left _ -> True
  Right next ->
    mover next == other (mover state)
      && library (moving next) == library (waiting state)
      && library (waiting next) == library (moving (snd (draw state)))

-- | GAME-1.2: No turn after the first is a first turn.
game_1_2 :: State -> Bool
game_1_2 state = either (const True) (not . firstTurn) (step state)

-- | GAME-1.3: The first turn takes no card from a library.
game_1_3 :: State -> Bool
game_1_3 state =
  not (firstTurn state)
    || draw state == (Nothing, state)
      && all (== (library (moving state), library (waiting state))) (librariesAfter state)

-- | GAME-1.4: Every later turn takes one card from the mover's library.
game_1_4 :: State -> Bool
game_1_4 state =
  firstTurn state
    || null mine
    || library (moving (snd (draw state))) == drop 1 mine
      && all (== (drop 1 mine, library (waiting state))) (librariesAfter state)
  where
    mine = library (moving state)

-- | GAME-2.1: A turn after the first, with an empty library, is won by the
-- opponent.
game_2_1 :: State -> Bool
game_2_1 state =
  firstTurn state
    || not (null (library (moving state)))
    || step state == Left (other (mover state))

-- | GAME-3.1: Playing turn after turn from any state reaches a winner, the one
-- the program reports.
game_3_1 :: State -> Bool
game_3_1 state = winnerWithin enough state == Just (play state)
  where
    -- A turn for each card, the first turn and the one that finds none.
    enough = length (library (moving state)) + length (library (waiting state)) + 2

-- | GAME-3.2: No state and libraries lead to two different winners.
game_3_2 :: State -> Int -> Int -> Bool
game_3_2 state few many =
  and [a == b | Just a <- [winnerWithin few state], Just b <- [winnerWithin many state]]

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

-- | The winner, if the game ends within that many turns.
winnerWithin :: Int -> State -> Maybe Side
winnerWithin 0 _ = Nothing
winnerWithin turns state = either Just (winnerWithin (turns - 1)) (step state)

-- | The mover's library and the opponent's after the mover's turn, unless that
-- turn ended the game.
librariesAfter :: State -> Maybe ([Card], [Card])
librariesAfter state =
  either (const Nothing) (\next -> Just (library (waiting next), library (moving next))) (step state)
