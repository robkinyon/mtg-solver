-- | Tests of the parts of the game that no clause speaks of.
module GameSpec (gameSpec) where

import Data.List (sortOn, unfoldr)
import Data.Maybe (isNothing)
import Data.Ord (Down (..))
import Generators
import Instances ()
import Mtg.Game
import Numeric.Natural (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck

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

  prop "attacks with the creatures already down, then puts down those in hand" $
    forAll states $ \state ->
      forAll (oneof [Just <$> anyCard, pure Nothing]) $ \drawn ->
        let player = moving state
            opponent = waiting state
            held = maybe id (:) drawn (creatures player)
         in case turn drawn state of
              Left side
                | isNothing drawn && not (firstTurn state) -> side === other (mover state)
                | otherwise -> side === mover state .&&. attack player >= life opponent
              Right next ->
                conjoin
                  [ life (moving next) === life opponent - attack player
                  , moving next === opponent {life = life (moving next)}
                  , waiting next
                      === player
                        { attack = attack player + sum (map strength held)
                        , creatures = []
                        , blanks = blanks player + fromIntegral (length (filter (== Card 0) held))
                        }
                  ]

  prop "SAFE-1: no life total goes to zero or below while the game goes on" $
    forAll games $ \(_, state) ->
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
                      (reverse (filter (/= Card 0) hand))
                      (fromIntegral (length (filter (== Card 0) hand)))
                      (drop 7 shuffled)
         in check libraryA (moving dealt) .&&. check libraryB (waiting dealt)

rejected :: [(Natural, Natural)] -> String -> Property
rejected entries problem = either (=== problem) (const (property False)) (deck entries)

strength :: Card -> Natural
strength (Card value) = value

-- | A state and those that follow it until the game ends.
trace :: State -> [State]
trace = unfoldr (fmap (\state -> (state, either (const Nothing) Just (step state)))) . Just
