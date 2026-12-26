{-# LANGUAGE Safe #-}

-- | How a player chooses among the legal moves.
module Mtg.Strategy (greedy) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (genericDrop, genericLength, genericReplicate, sort, sortOn, subsequences, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes, isNothing, listToMaybe)
import Data.Ord (Down (..))
import Data.Set (Set)
import Data.Set qualified as Set
import Mtg.Card
import Mtg.Game
import Numeric.Natural (Natural)
import TurnGame

-- | In the second main phase: plays a land if one is wanted, the best it holds;
-- then casts the creatures it chooses, the strongest first, tapping lands for
-- the mana of each; then passes. In other phases it passes: a spell is cast in
-- the first main phase only if it can materially affect combat, and none can
-- yet. It is given the cards of its player's deck.
greedy :: [Card] -> Strategy View Move
greedy own = Strategy $ \name seen choices ->
  let best :| _ = NonEmpty.sortWith (rank seen . name) choices
   in best
  where
    known = nubOrd (filter ((== Creature) . kind) own)

    -- The least is chosen: a wanted land, the best first; then the next mana or
    -- cast of the creature it has chosen; then passing.
    rank :: View -> Move -> Either (Down Natural, Card) Int
    rank seen = \case
      PlayLand land | wanted, not (Set.null (makes land)) -> Left (Down (score land), land)
      Activate place (Ability [TapSelf] (AddMana colour)) _
        | next == Just (place, colour) -> Right 0
      Cast creature _ | listToMaybe chosen == Just creature -> Right 0
      Pass -> Right 1
      _ -> Right 2
      where
        -- The untapped lands with a mana ability, by their places.
        lands =
          [ (place, card)
          | (place, Permanent card False _) <- zip [0 ..] (myBattlefield seen)
          , kind card == Land
          , not (Set.null (makes card))
          ]
        untapped = map (makes . snd) lands
        second = seenPhase seen == SecondMain
        held = [card | second, card <- knownCards (myHand seen), kind card == Creature]
        letters = concatMap (pips . manaCost) held

        -- A land is chosen before any creature, so not once a land is tapped. A
        -- creature that costs nothing changes neither reason for wanting one.
        wanted =
          second
            && and [not (tapped there) | there <- myBattlefield seen, kind (permanentCard there) == Land]
            && not
              ( all ((`canPay` untapped) . manaCost) known
                  && canPay (combined (map manaCost held)) untapped
              )

        score :: Card -> Natural
        score land = alone * (genericLength letters + 1) + sum (map matched everyColour)
          where
            lands' = makes land : untapped
            alone = genericLength (filter ((`canPay` lands') . manaCost) held)
            matched colour =
              min
                (genericLength (filter (Set.member colour) lands'))
                (genericLength (filter (== colour) letters))

        -- Mana already in the pool pays as well as an untapped land.
        sources = untapped <> map Set.singleton (myPool seen)
        chosen =
          foldl' choose [] (sortOn (\c -> (Down (power c), totalCost (manaCost c), c)) held)
        choose picked creature =
          if canPay (combined (map manaCost (creature : picked))) sources
            then picked <> [creature]
            else picked

        -- The land to tap for the next mana of the first creature chosen, and
        -- the colour to make: none once the pool holds what it costs.
        next =
          listToMaybe
            [ (place, colour)
            | first : others <- [chosen]
            , let price = manaCost first
                  surplus = myPool seen \\ pips price
                  missing =
                    map Just (sort (pips price) \\ myPool seen)
                      <> genericDrop (length surplus) (genericReplicate (generic price) Nothing)
            , mana : rest <- [missing]
            , let stillWanted = ManaCost (genericLength (filter isNothing rest)) (catMaybes rest)
                  later = combined (stillWanted : map manaCost others)
            , (place, land) <- sortOn snd lands
            , canPay later [makes card | (there, card) <- lands, there /= place]
            , colour <- take 1 (filter (`Set.member` makes land) (maybe everyColour pure mana))
            ]

-- | Whether the sources of mana, each given by the colours it can make, can pay
-- the cost: there are as many as its total, and each letter can be given its own
-- one of them. By Hall's theorem, that is when no set of colours has more
-- letters than there are sources making one of them.
canPay :: ManaCost -> [Set Colour] -> Bool
canPay price sources =
  totalCost price <= genericLength sources && all enough (subsequences everyColour)
  where
    enough wanted =
      length (filter (`elem` wanted) (pips price))
        <= length (filter (any (`elem` wanted)) sources)
