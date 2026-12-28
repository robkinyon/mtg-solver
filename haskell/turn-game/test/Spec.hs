-- The instances only the tests need are here, outside the measured code.
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The layer, on a game of its own: players take 1 to 3 counters in turn from
-- a pile, and whoever takes the last one wins.
module Main (main) where

import Data.Either (lefts)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Numeric.Natural (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck (prop)
import Test.QuickCheck
import TurnGame

-- | Who is to move, and the counters left, at least one.
type Pile = (Side, Natural)

deriving instance Show Side

-- | A player sees the counters left.
nim :: Game Pile Natural Natural
nim =
  Game
    { toMove = fst
    , legalMoves = \(_, left) -> 1 :| [n | n <- [2, 3], n <= left]
    , apply = \taken (side, left) ->
        if taken == left then Left side else Right (other side, left - taken)
    , view = snd
    , count = snd
    }

-- | The strategy that takes the move ranked first.
ranked :: (Natural -> Natural -> Int) -> Strategy Natural Natural
ranked rank = Strategy $ \name left choices ->
  let best :| _ = NonEmpty.sortWith (rank left . name) choices
   in best

-- | Leaves the opponent a multiple of 4 whenever it can.
perfect :: Strategy Natural Natural
perfect = ranked (\left taken -> if taken == left `mod` 4 then 0 else 1)

piles :: Gen Pile
piles = (,) <$> elements [A, B] <*> (fromIntegral <$> chooseInt (1, 60))

main :: IO ()
main = hspec . describe "a turn game" $ do
  it "tells the two players apart" $
    [x /= y | x <- [A, B], y <- [A, B]] `shouldBe` [False, True, True, False]

  prop "PLAY-1: a step makes a legal move" $
    forAll piles $ \state (Fun _ rank) ->
      step nim (const (ranked (curry rank))) state
        `elem` [apply nim move state | move <- NonEmpty.toList (legalMoves nim state)]

  prop "PLAY-2: every game ends, in no more moves than the count" $
    forAll piles $ \state (Fun _ rankA) (Fun _ rankB) ->
      let strategies side = ranked (curry (case side of A -> rankA; B -> rankB))
          moves = iterate (>>= step nim strategies) (Right state)
       in take 1 (lefts (take (fromIntegral (count nim state) + 1) moves))
            === [playOut nim strategies state]

  prop "PLAY-3: each player's strategy chooses from the view" $
    forAll piles $ \state@(side, left) ->
      let strategies _ = perfect
       in playOut nim strategies state === if left `mod` 4 == 0 then other side else side

  prop "asks the strategy of the player to move" $
    forAll piles $ \state@(side, left) ->
      let strategies s = if s == side then perfect else ranked (\_ _ -> 0)
       in left `mod` 4 /= 0 ==> playOut nim strategies state === side
