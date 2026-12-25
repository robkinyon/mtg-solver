-- | Runs each statement over generated inputs. 'cover' with 'checkCoverage'
-- fails a check whose inputs rarely reach what the claim is about.
module Checks (checks) where

import Data.Either (isRight)
import Data.List.NonEmpty (toList)
import Generators
import Mtg.Game
import Statements
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
import TurnGame (apply, legalMoves)

checks :: Spec
checks = describe "the clauses" . modifyMaxSuccess (const 2000) $ do
  -- Spec: "A draw takes one copy of the card drawn from the drawer's library; every other card keeps its count."
  -- Why: DECK-1 allows a draw exactly one copy; a library that kept or lost more would sample the wrong deck.
  prop "DECK-1.1: a draw takes one copy of the card drawn" $
    checkCoverage . forAll players $ \player ->
      cover 60 (not (null (library player))) "a card is drawn" (deck_1_1 player)

  -- Spec: "The card drawn joins the drawer's hand, and the draw changes nothing else."
  -- Why: DECK-1's "changes nothing else": the card must not vanish, and a draw must not touch the board.
  prop "DECK-1.2: the card drawn joins the hand and nothing else changes" $
    checkCoverage . forAll players $ \player ->
      cover 60 (not (null (library player))) "a card is drawn" (deck_1_2 player)

  -- Spec: "After a turn that does not end the game, the other player moves."
  -- Why: GAME-1 says turns alternate between the players.
  prop "GAME-1.1: the other player moves next" $
    checkCoverage . forAll states $ \state ->
      cover 40 (isRight (apply creatureGame End state)) "the game goes on" $
        cover 60 (canPlay state) "a creature can be played" (game_1_1 state)

  -- Spec: "No turn after the first is a first turn."
  -- Why: GAME-1 lets only the opening player skip a draw, so no later turn may skip one.
  prop "GAME-1.2: no later turn is a first turn" $
    checkCoverage . forAll states $ \state ->
      cover 40 (isRight (apply creatureGame End state)) "the game goes on" (game_1_2 state)

  -- Spec: "The first turn takes no card from a library."
  -- Why: GAME-1 says the player who opens skips a draw.
  prop "GAME-1.3: the first turn draws nothing" $
    checkCoverage . forAll games $ \(opener, libraryA, libraryB, state) ->
      cover 40 (length libraryA > 7 && length libraryB > 7) "cards are left" $
        cover 60 (canPlay state) "a creature can be played" (game_1_3 opener libraryA libraryB)

  -- Spec: "Every later turn takes the front card of the mover's library."
  -- Why: GAME-1 says only the opening turn skips the draw.
  prop "GAME-1.4: every later turn draws the front card" $
    checkCoverage . forAll later $ \state ->
      cover 40 (isRight (apply creatureGame End state)) "the game goes on" (game_1_4 state)

  -- Spec: "A turn after the first, with an empty library, is won by the opponent."
  -- Why: GAME-2 says a player who must draw from an empty library loses at once.
  prop "GAME-2.1: drawing from an empty library loses" $
    forAll emptied game_2_1

  -- Spec: "Playing turn after turn from any state reaches a winner, the one the program reports."
  -- Why: GAME-3 says every game ends, so the program's answer must be what the turns lead to.
  prop "GAME-3.1: turn after turn reaches the winner reported" $
    forAll states $ \state -> within 1000000 (game_3_1 state)

  -- Spec: "No state and libraries lead to two different winners."
  -- Why: GAME-3 says exactly one of the two players wins.
  prop "GAME-3.2: no state has two winners" $
    forAll states $ \state (NonNegative few) (NonNegative many) -> game_3_2 state few many

  -- Spec: "Each step of a game applies one of the legal moves of its state."
  -- Why: PLAY-1 allows no other move, whatever the strategy.
  prop "PLAY-1.1: a step applies a legal move" $ \picks ->
    checkCoverage . forAll states $ \state ->
      cover 60 (canPlay state) "there is a choice" (play_1_1 (strategies picks) state)

  -- Spec: "In the creature game, every legal move that does not end it lowers the count."
  -- Why: PLAY-2 says every game ends; a count that only falls cannot fall for ever.
  prop "PLAY-2.1: every move lowers the count" $
    checkCoverage . forAll states $ \state ->
      cover 60 (canPlay state) "a creature can be played" $
        cover 20 (drawsCreature state) "the turn ends with a creature drawn" (play_2_1 state)

  -- Spec: "Making the chosen moves from any state reaches a winner, the one reported."
  -- Why: PLAY-2 says every game ends with one winner, under any strategies.
  prop "PLAY-2.2: the chosen moves reach the winner reported" $ \picks ->
    forAll states $ \state -> within 1000000 (play_2_2 (strategies picks) state)

  -- Spec: "What a player sees does not change with the order of either library."
  -- Why: PLAY-3 lets a choice depend only on what its player can see, and nobody sees what is yet to be drawn.
  prop "PLAY-3.1: the order of a library is not seen" $
    checkCoverage . forAll states $ \state ->
      forAll (shuffle (library (moving state))) $ \mine ->
        forAll (shuffle (library (waiting state))) $ \theirs ->
          cover 50 (mine /= library (moving state) && theirs /= library (waiting state)) "both are reordered" $
            play_3_1 state mine theirs

  -- Spec: "In a run of any length, entry `n` is the winner of game `n`."
  -- Why: SAMPLE-1 makes a result depend on the game's number, not on how many games are played.
  prop "SAMPLE-1.1: entry n of a run is the winner of game n" $
    forAllShow decks (show . cards) $ \deckA ->
      forAllShow decks (show . cards) $ \deckB seed ->
        forAll (chooseInt (0, 60)) $ \count ->
          forAll (chooseInt (0, max 0 (count - 1))) $ \n ->
            sample_1_1 deckA deckB seed (fromIntegral count) (fromIntegral n)

  -- Spec: "The order a deck's entries are written in changes nothing."
  -- Why: SAMPLE-1 makes a result depend on the deck, which is how many of each card, not how it was written.
  prop "SAMPLE-1.2: the order of a deck's entries changes nothing" $
    forAll deckEntries $ \entriesA ->
      forAll (shuffle entriesA) $ \reorderedA ->
        forAll deckEntries $ \entriesB ->
          forAll (shuffle entriesB) $ \reorderedB seed ->
            forAll (chooseInt (1, 30)) $ \count ->
              sample_1_2 entriesA reorderedA entriesB reorderedB seed (fromIntegral count)
  where
    canPlay = (> 1) . length . toList . legalMoves creatureGame
    drawsCreature state = case (library (waiting state), apply creatureGame End state) of
      (Card power : _, Right _) -> power > 0
      _ -> False
