{-# LANGUAGE Safe #-}

-- | How a player chooses among the legal moves.
module Mtg.Strategy (greedy) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, sort, sortOn)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes, isNothing, listToMaybe)
import Data.Ord (Down (..))
import Data.Set qualified as Set
import Mtg.Card
import Mtg.Game
import Numeric.Natural (Natural)
import TurnGame

-- | Plays a land if one is wanted, the best it holds; then casts the creatures
-- it chooses, the strongest first; then ends the turn. It is given the cards of
-- its player's deck.
greedy :: [Card] -> Strategy View Move
greedy own = Strategy $ \name seen choices ->
  let best :| _ = NonEmpty.sortWith (rank seen . name) choices
   in best
  where
    known = nubOrd (filter ((== Creature) . kind) own)

    -- The least is chosen: a wanted land, the best first; then the next creature
    -- it has chosen; then ending the turn.
    rank :: View -> Move -> Either (Down Natural, Card) Int
    rank seen = \case
      PlayLand land | wanted -> Left (Down (score land), land)
      Cast creature spent | next == Just (creature, sort spent) -> Right 0
      End -> Right 1
      _ -> Right 2
      where
        lands = myUntapped seen
        held = filter ((== Creature) . kind) (myHand seen)
        letters = concatMap (pips . cost) held

        -- A land is chosen before any creature, so not once mana has been spent.
        -- A creature that costs nothing changes neither reason for wanting one.
        wanted =
          length lands == length (filter ((== Land) . kind) (myBattlefield seen))
            && not (all ((`canPay` lands) . cost) known && canPay (combined (map cost held)) lands)

        score :: Card -> Natural
        score land = alone * (genericLength letters + 1) + sum (map matched everyColour)
          where
            lands' = land : lands
            alone = genericLength (filter ((`canPay` lands') . cost) held)
            matched colour =
              min
                (genericLength (filter (Set.member colour . taps) lands'))
                (genericLength (filter (== colour) letters))

        chosen = foldl' choose [] (sortOn (\c -> (Down (power c), totalCost (cost c), c)) held)
        choose picked creature =
          if canPay (combined (map cost (creature : picked))) lands
            then picked <> [creature]
            else picked

        -- The first creature chosen, and the lands to tap for it.
        next =
          listToMaybe
            [ (first, sort (payFor later (letterMana <> anyMana) lands))
            | first : others <- [chosen]
            , let letterMana = map Just (sort (pips (cost first)))
                  anyMana = replicate (fromIntegral (generic (cost first))) Nothing
                  later = combined (map cost others)
            ]

-- | The lands tapped for each mana wanted, a colour or any: each the first in
-- card order that makes it and leaves the rest, and the later cost, payable.
payFor :: Cost -> [Maybe Colour] -> [Card] -> [Card]
payFor _ [] _ = []
payFor later (mana : rest) lands =
  concat . take 1 $
    [ land : payFor later rest left
    | land <- sort lands
    , maybe True (`Set.member` taps land) mana
    , let left = delete land lands
    , canPay (combined [later, stillWanted]) left
    ]
  where
    stillWanted = Cost (genericLength (filter isNothing rest)) (catMaybes rest)
