{-# LANGUAGE Safe #-}

-- | How a player chooses among the legal moves.
module Mtg.Strategy
  ( greedy
  , holding
  , intent
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, sort, sortOn, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe, listToMaybe, mapMaybe)
import Data.Ord (Down (..))
import Data.Set qualified as Set
import Mtg.Card
import Mtg.Game
import Numeric.Natural (Natural)
import TurnGame

-- | The default strategy, which holds nothing back. It is given the cards of its
-- player's deck.
greedy :: [Card] -> Strategy View Move
greedy = holding (ManaCost 0 [])

-- | The same, but paying for everything only in ways that leave this cost
-- payable by the untapped lands.
holding :: ManaCost -> [Card] -> Strategy View Move
holding held own = Strategy $ \name seen choices ->
  let wanted = intent held own seen
      best :| _ = NonEmpty.sortWith ((/= wanted) . name) choices
   in best

-- | The move the strategy means to make. Every one of these is legal.
intent :: ManaCost -> [Card] -> View -> Move
intent held own seen = case seenWindow seen of
  Declaring -> declaration seen
  -- While its own spell or ability is on top of the stack it passes.
  Priority _ _ ->
    if map caster (take 1 (seenStack seen)) == [mySide seen]
      then Pass
      else
        fromMaybe Pass . listToMaybe $
          mapMaybe
            (listToMaybe . mapMaybe (perform held seen))
            [finish, answer, clear]
            <> land own seen
            <> mapMaybe
              (listToMaybe . mapMaybe (perform held seen))
              [pump, creatures, burn]
  where
    them = other (mySide seen)
    now = seenPhase seen
    quiet = null (seenStack seen)
    handCards = sort (knownCards (myHand seen))
    instants = [(card, effect) | card <- nubOrd handCards, Instant effect <- [kind card]]
    mine = inCardOrder (myBattlefield seen)
    spell card aim = Plan (manaCost card) (ManaCost 0 []) Nothing (\spent -> Cast card spent aim)
    ability source used@(Ability price _) aim =
      Plan
        (manaIn price)
        (ManaCost 0 [])
        (Just (number source))
        (\spent -> Activate (number source) used spent aim)
    abilitiesOf from =
      [ (source, used, effect)
      | source <- from
      , used@(Ability price effect) <- abilities (permanentCard source)
      , mayPay price source
      ]

    -- 1. Damage that takes the opponent's life to 0.
    finish =
      [spell card (Just (AtPlayer them)) | (card, Damage points) <- instants, points >= theirLife seen]
        <> [ ability source used (Just (AtPlayer them))
           | (source, used, Damage points) <- abilitiesOf mine
           , points >= theirLife seen
           ]

    -- 2. Destroy or kill a creature, with an instant or else by sacrificing.
    answer = if not quiet || any attacking (theirBattlefield seen) then remove else []
    -- 3. The same to clear a blocker before attacking.
    clear =
      if myTurn seen
        && now == FirstMain
        && quiet
        && any mayAttack (myBattlefield seen)
        && any (\there -> isCreature (permanentCard there) && not (tapped there)) (theirBattlefield seen)
        then remove
        else []
    remove =
      [ spell card (Just (AtPermanent (number victim)))
      | (card, effect) <- instants
      , victim <- take 1 (victims effect)
      ]
        <> [ ability source used (Just (AtPermanent (number victim)))
           | (source, used@(Ability price _), effect@(Damage _)) <- abilitiesOf mine
           , SacrificeSelf `elem` price
           , isCreature (permanentCard source)
           , victim <- take 1 (victims effect)
           ]
    -- The opponent's creatures the effect gets rid of, the strongest first.
    victims effect =
      [ there
      | there <- strongest (theirBattlefield seen)
      , mayAffect effect (permanentCard there)
      , case effect of
          Destroy _ -> True
          Damage points -> points + damage there >= endurance there
          _ -> False
      ]

    -- 5. A pump in the declare blockers step.
    pump =
      if now == DeclareBlockers && quiet
        then
          [ spell card (Just (AtPermanent (number aimed)))
          | aimed <- take 1 (filter (if myTurn seen then attacking else blocking) mine)
          , (card, Pump _ _) <- instants
          ]
        else []

    -- 6. Creatures in the second main, one at a time: the first of those chosen,
    -- keeping the others payable.
    creatures =
      [ (spell first Nothing) {later = combined (map manaCost others)}
      | now == SecondMain && quiet && myTurn seen
      , first : others <- [chosen]
      ]
    chosen =
      foldl'
        choose
        []
        (sortOn (\c -> (Down (power c), totalCost (manaCost c), c)) (filter isCreature handCards))
    choose picked creature =
      if payable held (combined (map manaCost (creature : picked))) (map snd (manaLands seen)) (myPool seen)
        then picked <> [creature]
        else picked

    -- 7. Burn in the second main.
    burn =
      if now == SecondMain && quiet
        then
          [ spell card (Just (maybe (AtPlayer them) (AtPermanent . number) (listToMaybe (victims effect))))
          | (card, effect@(Damage _)) <- instants
          ]
        else []

-- | Attacks with everything that may, blocks as many attackers as it can with
-- one blocker each, divides damage as it must and discards the last card in card
-- order.
declaration :: View -> Move
declaration seen = fromMaybe Done $ case seenPhase seen of
  DeclareAttackers ->
    Attack . number <$> listToMaybe (inCardOrder (filter mayAttack (myBattlefield seen)))
  DeclareBlockers ->
    listToMaybe
      [ Block (number blocker) (number attacker)
      | blocker <- take 1 (inCardOrder (filter mayBlock (myBattlefield seen)))
      , attacker <-
          take 1 (inCardOrder [there | there <- theirBattlefield seen, combat there == Attacking False])
      ]
  CombatDamage ->
    listToMaybe
      [ Assign (number blocker)
      | attacker <- myBattlefield seen
      , attacking attacker
      , let several = [there | there <- theirBattlefield seen, blocks (number attacker) there]
      , length several > 1
      , sum [points | there <- several, Blocking _ points <- [combat there]] < strength attacker
      , blocker <- take 1 several
      ]
  _ -> Discard <$> listToMaybe (sortOn Down (knownCards (myHand seen)))
  where
    blocks wanted there = case combat there of
      Blocking blocked _ -> blocked == wanted
      _ -> False

attacking, blocking :: Permanent -> Bool
attacking there = case combat there of
  Attacking _ -> True
  _ -> False
blocking there = case combat there of
  Blocking _ _ -> True
  _ -> False

-- | By card, then by number.
inCardOrder :: [Permanent] -> [Permanent]
inCardOrder = sortOn (\there -> (permanentCard there, number there))

-- | The highest power first, then card order, then the lowest number.
strongest :: [Permanent] -> [Permanent]
strongest = sortOn (\there -> (Down (strength there), permanentCard there, number there))

-- | A spell or ability the strategy means to use.
data Plan = Plan
  { due :: ManaCost
  , later :: ManaCost
  -- ^ What is to be paid after it, which must stay payable.
  , source :: Maybe Natural
  -- ^ The permanent whose ability it is, which pays no mana for it.
  , using :: [Colour] -> Move
  }

-- | The next move towards using it, if it can be paid for: the cast or
-- activation once the pool allows, and until then tapping a land.
perform :: ManaCost -> View -> Plan -> Maybe Move
perform held seen plan =
  if not (payable held (combined [due plan, later plan]) (map snd lands) (myPool seen))
    then Nothing
    else case enough of
      spent : _ -> Just (using plan spent)
      [] ->
        -- Each letter in the order of the colours, then any mana, from the first
        -- land in card order that leaves the rest payable. One of the mana made now
        -- goes to what this cost still lacks, if anything, and not to what is
        -- later.
        let short = foldl' pay (due plan) (myPool seen)
            total = combined [due plan, later plan]
            (wanted, owed, others) = case pips short of
              letter : _ -> ([letter], total {pips = delete letter (pips total)}, delete)
              [] ->
                if generic short > 0
                  then (everyColour, total {generic = generic total - 1}, delete)
                  else (everyColour, total, const id)
         in listToMaybe
              [ Activate (number there) (Ability [TapSelf] (AddMana made)) [] Nothing
              | (there, _) <- lands
              , colour <- wanted
              , made <- tapMana (permanentCard there)
              , colour `elem` made
              , payable
                  held
                  owed
                  [options | (land', options) <- lands, number land' /= number there]
                  (others colour made <> myPool seen)
              ]
  where
    lands = [both | both@(there, _) <- manaLands seen, Just (number there) /= source plan]
    enough =
      [ spent
      | spent <- payments (due plan) (myPool seen)
      , payable held (later plan) (map snd lands) (myPool seen \\ spent)
      ]

-- | The untapped lands that make mana by tapping, in card order, each with what
-- it can add.
manaLands :: View -> [(Permanent, [[Colour]])]
manaLands seen =
  [ (there, options)
  | there <- inCardOrder (myBattlefield seen)
  , kind (permanentCard there) == Land
  , not (tapped there)
  , let options = tapMana (permanentCard there)
  , not (null options)
  ]

-- | Whether the lands, each with what it can add, and the pool can pay the cost
-- due while lands alone, no mana of which is also counted as due, pay the one
-- held.
payable :: ManaCost -> ManaCost -> [[[Colour]]] -> [Colour] -> Bool
payable held owed lands mana =
  any (\(kept, rest) -> paid kept && paid rest) (foldl' tap [(held, foldl' pay owed mana)] lands)
  where
    paid = (== 0) . totalCost
    -- What can still be owed after each land adds one of its options to one of
    -- the two.
    tap open options =
      Set.toList . Set.fromList $
        [ both
        | (kept, rest) <- open
        , added <- options
        , both <- [(foldl' pay kept added, rest), (kept, foldl' pay rest added)]
        ]

-- | A mana pays a letter of its colour, or else a generic one.
pay :: ManaCost -> Colour -> ManaCost
pay (ManaCost anyColour letters) colour =
  if colour `elem` letters
    then ManaCost anyColour (delete colour letters)
    else ManaCost (anyColour - min 1 anyColour) letters

-- | 4. In a main phase of its own turn: the land to play, if one is wanted.
land :: [Card] -> View -> [Move]
land own seen =
  if myTurn seen
    && mainPhase (seenPhase seen)
    && null (seenStack seen)
    && myLandsPlayed seen < myAllowance seen
    -- Mana in the pool is part of a cast or activation under way (601.2), which
    -- nothing comes between.
    && null (myPool seen)
    && wanted
    then [PlayLand card | (_, card) <- take 1 (sortOn fst [((Down (score card), card), card) | card <- usable])]
    else []
  where
    held = [card | card <- knownCards (myHand seen), isCreature card]
    usable = [card | card <- knownCards (myHand seen), kind card == Land, not (Set.null (makes card))]
    letters = concatMap (pips . manaCost) held
    untapped = map snd (manaLands seen)
    canPay cost = payable (ManaCost 0 []) cost untapped []
    -- A creature of the deck could not be paid for, or those held together.
    wanted =
      not
        ( all (canPay . manaCost) (nubOrd (filter isCreature own))
            && canPay (combined (map manaCost held))
        )
    score :: Card -> Natural
    score card = alone * (genericLength letters + 1) + sum (map matched everyColour)
      where
        with = tapMana card : untapped
        alone = genericLength (filter (\c -> payable (ManaCost 0 []) (manaCost c) with []) held)
        matched colour =
          min
            (genericLength (filter (any (colour `elem`)) with))
            (genericLength (filter (== colour) letters))
