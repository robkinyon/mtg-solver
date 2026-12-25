-- The instances only the tests need are here, outside the measured code.
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Tests of the game. Each names the guarantees it demonstrates.
module GameSpec (gameSpec, deckEntries) where

import Data.Either (lefts)
import Data.List (sortOn, unfoldr)
import Data.Maybe (isNothing)
import Data.Ord (Down (..))
import Mtg.Game
import Numeric.Natural (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck

deriving instance Eq Card

deriving instance Show Card

deriving instance Eq Side

deriving instance Show Side

deriving instance Eq Player

deriving instance Show Player

deriving instance Eq State

deriving instance Show State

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

  prop "DECK-1: a draw removes exactly one copy of the card drawn and changes nothing else" $
    forAll states $ \state ->
      let (drawn, state') = draw state
          held = library (moving state)
          left = library (moving state')
          restored = state' {moving = (moving state') {library = held}}
       in restored === state
            .&&. case drawn of
              Nothing -> left === held .&&. (firstTurn state || null held)
              Just card -> sortOn strength held === sortOn strength (card : left) .&&. not (firstTurn state)

  prop "GAME-1: turns alternate, and only the player who opens skips a draw" $
    forAll games $ \(opener, state) ->
      let played = trace state
          drew was now =
            length (library (moving was)) - length (library (waiting now))
       in map mover played === take (length played) (iterate other opener)
            .&&. map firstTurn played === take (length played) (True : repeat False)
            .&&. zipWith drew played (drop 1 played)
              === take (length played - 1) (0 : repeat 1)

  prop "GAME-2: a player who must draw from an empty library loses at once" $
    forAll states $ \state ->
      let empty = state {firstTurn = False, moving = (moving state) {library = []}}
       in step empty === Left (other (mover state))

  prop "GAME-3, SAFE-2: every game ends, with one of the two players winning" $
    forAll games $ \(_, state) ->
      let most = length (library (moving state)) + length (library (waiting state)) + 2
          played = take (most + 1) (trace state)
          won = lefts (map step played)
       in within 1000000 $ length played <= most .&&. length won === 1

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

  -- The type says so too: 'winner' is pure, in a module that Safe Haskell keeps
  -- from unsafePerformIO. There is no choice of strategy yet.
  prop "SAMPLE-1: a game's winner depends only on the decks, the seed and the game's number" $
    forAll deckEntries $ \entriesA ->
      forAll deckEntries $ \entriesB ->
        forAll (shuffle entriesA) $ \reorderedA ->
          forAll (shuffle entriesB) $ \reorderedB seed number ->
              let game a b = winner <$> deck a <*> deck b <*> pure seed <*> pure number
               in game entriesA entriesB === game reorderedA reorderedB

rejected :: [(Natural, Natural)] -> String -> Property
rejected entries problem = either (=== problem) (const (property False)) (deck entries)

strength :: Card -> Natural
strength (Card value) = value

-- | A state and those that follow it until the game ends.
trace :: State -> [State]
trace = unfoldr (fmap (\state -> (state, either (const Nothing) Just (step state)))) . Just

-- | A deck's entries, each power at most once.
deckEntries :: Gen [(Natural, Natural)]
deckEntries = do
  powers <- sublistOf [0 .. 20] >>= shuffle
  mapM (\power -> (,) power . fromIntegral <$> chooseInt (0, 6)) (take 5 powers)

anyCard :: Gen Card
anyCard = Card . fromIntegral <$> oneof [pure 0, chooseInt (1, 20)]

-- | A game just dealt, and who opens it.
games :: Gen (Side, State)
games = do
  opener <- elements [A, B]
  state <- deal opener <$> listOf anyCard <*> listOf anyCard
  pure (opener, state)

-- | Any state between turns.
states :: Gen State
states = State <$> elements [A, B] <*> arbitrary <*> players <*> players
  where
    players =
      Player
        <$> upTo 1 20
        <*> upTo 0 40
        <*> listOf (Card . fromIntegral <$> chooseInt (1, 20))
        <*> upTo 0 5
        <*> oneof [pure [], listOf anyCard]
    upTo low high = fromIntegral <$> chooseInt (low, high)
