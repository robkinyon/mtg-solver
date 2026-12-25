-- | Tests of the parts of the game that no clause speaks of.
module GameSpec (gameSpec) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, sort, sortOn, unfoldr)
import Data.List.NonEmpty (toList)
import Data.Ord (Down (..))
import Generators
import Instances ()
import Mtg.Game
import Numeric.Natural (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
import TurnGame (Game (..), Side (..), other, step)

gameSpec :: Spec
gameSpec = describe "the game" . modifyMaxSuccess (const 2000) $ do
  prop "lists a deck in card order" $
    forAll deckEntries $ \entries ->
      fmap cards (deck entries)
        === Right
          [ Card power
          | (power, count) <- sortOn (Down . fst) entries
          , _ <- [1 .. count]
          ]

  prop "rejects a power above 20, one that appears twice and too many cards" $
    forAll deckEntries $ \entries ->
      forAll (chooseInt (21, 100)) $ \high ->
        conjoin
          [ rejected ((fromIntegral high, 0) : entries) "a power is above 20"
          , rejected (entries <> [(power', 0) | (power', _) <- take 1 entries] <> [(0, 0), (0, 0)])
              "a power appears twice"
          , rejected [(1, maxCards), (0, 1)] "counts total more than 10000"
          ]

  prop "ends a turn by drawing for the opponent, who then attacks" $
    forAll states $ \state ->
      let ending = moving state
          next = waiting state
          result = apply creatureGame End state
       in case draw next of
            Nothing -> result === Left (mover state)
            Just (_, drawn)
              | attack next >= life ending -> result === Left (other (mover state))
              | otherwise ->
                  result
                    === Right
                      (State (other (mover state)) drawn ending {life = life ending - attack next})

  prop "offers to play each power held, and to end the turn" $
    forAll states $ \state ->
      let offered = toList (legalMoves creatureGame state)
          powers = [power | Play power <- offered]
       in sort powers === nubOrd (sort (creatures (moving state)))
            .&&. length offered === length powers + 1
            .&&. property (End `elem` offered)

  prop "puts the creature played onto the battlefield" $
    forAll states $ \state ->
      let player = moving state
       in conjoin
            [ apply creatureGame (Play power) state
                === Right
                  state
                    { moving =
                        player {attack = attack player + power, creatures = delete power (creatures player)}
                    }
            | power <- creatures player
            ]

  prop "plays the highest power held, and ends the turn when none is" $
    forAll states $ \state ->
      let move = case sortOn Down (creatures (moving state)) of
            power : _ -> Play power
            [] -> End
       in step creatureGame (const greedy) state === apply creatureGame move state

  prop "shows the life totals, battlefields, library sizes and the player's own hand" $
    forAll states $ \state ->
      let mine = moving state
          theirs = waiting state
          seen = view creatureGame state
       in conjoin
            [ map ($ seen) [myLife, theirLife, myAttack, theirAttack]
                === [life mine, life theirs, attack mine, attack theirs]
            , map ($ seen) [myLibrary, theirLibrary] === map (genericLength . library) [mine, theirs]
            , (myCreatures seen, myBlanks seen) === (creatures mine, blanks mine)
            ]

  prop "SAFE-1: no life total goes to zero or below while the game goes on" $
    forAll games $ \(_, _, _, state) ->
      all (\s -> all ((\l -> l >= 1 && l <= 20) . life) [moving s, waiting s]) (trace state)

  prop "deals 7 cards, or the whole library if it holds fewer" $
    forAll (listOf anyCard) $ \libraryA ->
      forAll (listOf anyCard) $ \libraryB ->
        let dealt = deal A libraryA libraryB
            check shuffled player =
              let hand = take 7 shuffled
               in player
                    === Player
                      20
                      0
                      (reverse [power | Card power <- hand, power > 0])
                      (fromIntegral (length (filter (== Card 0) hand)))
                      (drop 7 shuffled)
         in check libraryA (moving dealt) .&&. check libraryB (waiting dealt)

rejected :: [(Natural, Natural)] -> String -> Property
rejected entries problem = either (=== problem) (const (property False)) (deck entries)

-- | A state and those that follow it until the game ends.
trace :: State -> [State]
trace = unfoldr (fmap follow) . Just
  where
    follow state = (state, either (const Nothing) Just (step creatureGame (const greedy) state))
