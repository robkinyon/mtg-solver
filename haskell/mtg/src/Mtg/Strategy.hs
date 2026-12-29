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
import Data.Maybe (fromMaybe, isJust, listToMaybe, mapMaybe, maybeToList)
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
-- payable by the untapped sources.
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
          mapMaybe performFirst [finish, answer, clear]
            <> readyPump
            <> mapMaybe performFirst [pump, manaSpells, creatures, burn]
            <> land own seen
  where
    them = other (mySide seen)
    now = seenPhase seen
    quiet = null (seenStack seen)
    handCards = sort (filter (not . duplicateLegend mine) (knownCards (myHand seen)))
    instants = [(card, effect) | card <- nubOrd handCards, Instant effect <- [kind card]]
    mine = inCardOrder (myBattlefield seen)
    performFirst = listToMaybe . mapMaybe (perform held seen)
    spell card aim =
      let cost = castingCost (myBattlefield seen <> theirBattlefield seen) card aim
       in Plan cost (ManaCost 0 []) cost [card] Nothing (\spent -> Cast card spent aim)
    ability source used@(Ability price _) aim =
      Plan
        (manaIn price)
        (ManaCost 0 [])
        (manaIn price)
        []
        -- It makes no mana for itself if it has to tap, nor keeps what is held
        -- payable if it is about to be gone.
        ( if TapSelf `elem` price || (SacrificeSelf `elem` price && totalCost held > 0)
            then Just (number source)
            else Nothing
        )
        (\spent -> Activate (number source) used spent aim)
    counts cost = isJust (landsFor held seen Nothing [] cost cost)
    abilitiesOf from =
      [ (source, used, effect)
      | source <- from
      , used@(Ability price effect) <- abilities (permanentCard source)
      , mayPay price source
      ]

    -- Choose a complete set of targets before pricing the spell. A missing
    -- creature for any instruction rules the whole plan out.
    aimed traits lethal recipients = traverse pick . filter targeted
      where
        pick (Damage _) | lethal = Just (AtPlayer them)
        pick effect@(Damage _) = Just (maybe (AtPlayer them) (AtPermanent . number) (listToMaybe (victims traits effect)))
        pick effect@Destroy {} = AtPermanent . number <$> listToMaybe (victims traits effect)
        pick _ = AtPermanent . number <$> listToMaybe recipients
    allies = filter (isCreature . permanentCard) mine
    damageTotal effects = sum [points | Damage points <- effects]
    -- 1. Damage that takes the opponent's life to 0.
    finish =
      [ spell card aim
      | (card, effects) <- instants
      , damageTotal effects >= theirLife seen
      , Just aim <- [aimed (keywords card) True allies effects]
      ]
        <> [ ability source used aim
           | (source, used, effects) <- abilitiesOf mine
           , damageTotal effects >= theirLife seen
           , Just aim <- [aimed (effective source) True allies effects]
           ]

    -- 2. Destroy or kill a creature, with an instant or else by sacrificing.
    answer = if not quiet || any attacking (theirBattlefield seen) then remove else []
    -- A creature tapped to pay for removal still counts while that mana is in the pool.
    preparingAttack = any prepares mine
    prepares there =
      mayAttack there
        || (not (null (myPool seen)) && mayAttack there {tapped = False}
            && not (null (tapMana (permanentCard there))))

    -- 3. The same to clear a blocker before attacking.
    clear =
      if myTurn seen
        && now == FirstMain
        && quiet
        && preparingAttack
        && any (\there -> isCreature (permanentCard there) && not (tapped there)) (theirBattlefield seen)
        then remove
        else []
    remove =
      [ spell card aim
      | (card, effects) <- instants
      , Just aim <- [removal (keywords card) effects]
      ]
        <> [ ability source used aim
           | (source, used@(Ability price _), effects) <- abilitiesOf mine
           , SacrificeSelf `elem` price
           , isCreature (permanentCard source)
           , damageTotal effects > 0
           , Just aim <- [removal (effective source) effects]
           ]
    removal traits effects
      | not (all (null . victims traits) effects) = aimed traits False allies effects
      | otherwise = Nothing
    -- The opponent's creatures the effect gets rid of, the strongest first.
    victims traits effect =
      [ there
      | there <- strongest (theirBattlefield seen)
      , destructible there
      , mayAffect True effect there
      , case effect of
          Destroy {} -> True
          Damage points -> Set.member Deathtouch traits || points + damage there >= endurance there
          _ -> False
      ]

    -- 4. The lands for a pump, before attacking.
    pumps = [(card, effects) | (card, effects) <- instants, any boosts effects]
    boosts = \case
      Pump {} -> True
      Grant _ -> True
      _ -> False
    readyPump =
      [ PlayLand card
      | myTurn seen && now == FirstMain && preparingAttack
      , cost <- take 1 [manaCost card | (card, _) <- pumps, counts (manaCost card)]
      , lands <- maybeToList (landsFor held seen Nothing [] cost cost)
      , card <- take 1 lands
      ]
    -- 5. A pump in the declare blockers step.
    pump =
      if now == DeclareBlockers && quiet
        then
          [ spell card aim
          | (card, effects) <- pumps
          , Just aim <- [aimed (keywords card) False (filter (if myTurn seen then attacking else blocking) mine) effects]
          ]
        else []

    -- 6. A spell that adds mana, if a creature would then count, which the mana
    -- it is paid with must leave so.
    manaSpells =
      [ (spell card []) {later = rest}
      | now == SecondMain && quiet && myTurn seen
      , (card, effects) <- instants
      , Just made <- [manaOnly effects]
      , rest <-
          take
            1
            [ rest
            | creature <- creatureOrder
            , not (counts (manaCost creature))
            , let rest = foldl' pay (manaCost creature) made
            , isJust (landsFor held seen Nothing [card] (manaCost card) (combined [manaCost card, rest]))
            ]
      ]

    -- 7. Creatures in the second main, one at a time: the first of those chosen,
    -- keeping the others payable, the lands for all of them first.
    creatures =
      [ (spell first []) {later = rest, together = combined [manaCost first, rest], chosen = picked}
      | now == SecondMain && quiet && myTurn seen
      , picked@(first : others) <- [foldl' choose [] creatureOrder]
      , let rest = combined (map manaCost others)
      ]
    creatureOrder =
      sortOn (\c -> (Down (power c), totalCost (manaCost c), c)) (filter isCreature handCards)
    choose picked creature =
      if (Set.notMember Legendary (supertypes creature) || creature `notElem` picked)
        && counts (combined (map manaCost (creature : picked)))
        then picked <> [creature]
        else picked

    -- 8. Burn in the second main.
    burn =
      if now == SecondMain && quiet
        then
          [ spell card aim
          | (card, effects) <- instants
          , damageTotal effects > 0
          , Just aim <- [aimed (keywords card) False allies effects]
          ]
        else []

-- | Attacks with everything that may, blocks as many attackers as it can with
-- one blocker each, divides damage as it must and discards the last card in card
-- order.
declaration :: View -> Move
declaration seen = fromMaybe Done $ case seenPhase seen of
  DeclareAttackers -> listToMaybe (attackMoves (inCardOrder (myBattlefield seen)))
  DeclareBlockers -> listToMaybe (blockMoves (inCardOrder (myBattlefield seen)) (inCardOrder (theirBattlefield seen)))
  damagePhase | damagePhase `elem` [EarlyDamage, CombatDamage] ->
    listToMaybe (assignments damagePhase (myBattlefield seen) (theirBattlefield seen))
  _ -> Discard <$> listToMaybe (sortOn Down (knownCards (myHand seen)))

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
  , together :: ManaCost
  -- ^ What the lands played for it are to pay.
  , chosen :: [Card]
  -- ^ The cards held that it is for.
  , source :: Maybe Natural
  -- ^ A permanent that makes no mana for it.
  , using :: [Colour] -> Move
  }

-- | The next move towards using it, if it counts: a land it needs, then mana,
-- then the cast or activation.
perform :: ManaCost -> View -> Plan -> Maybe Move
perform held seen plan =
  landsFor held seen (source plan) (chosen plan) (together plan) (combined [due plan, later plan])
    >>= \case
      first : _ -> Just (PlayLand first)
      [] -> make (due plan) (myPool seen) []
  where
    lands = sourcesBut (source plan) seen
    -- What is still owed of its cost: each letter in the order of the colours,
    -- then any mana, is set aside from the pool, or else made by the first
    -- ability that leaves the rest payable.
    make left floating aside = case sort (pips left) of
      letter : _ ->
        if letter `elem` floating
          then make left {pips = delete letter (pips left)} (delete letter floating) (letter : aside)
          else tap [letter]
      [] ->
        if generic left == 0
          then Just (using plan (sort aside))
          else
            let less = left {generic = generic left - 1}
             in case [ colour
                     | colour <- everyColour
                     , colour `elem` floating
                     , payable held (combined [less, later plan]) (map snd lands) (delete colour floating)
                     ] of
                  colour : _ -> make less (delete colour floating) (colour : aside)
                  [] -> tap everyColour
      where
        tap wanted =
          listToMaybe
            [ Activate (number there) used [] []
            | (there, _) <- lands
            , (used, made) <- tapAbilities (permanentCard there)
            , colour <- wanted
            , colour `elem` made
            , payable
                held
                (combined [beyond, later plan])
                [rest | (land', rest) <- lands, number land' /= number there]
                (delete colour made <> floating)
            ]
        -- What is left beyond the symbol the new mana is for.
        beyond = case pips left of
          [] -> left {generic = generic left - 1}
          letters -> left {pips = drop 1 (sort letters)}

-- | The lands to play first so that the cost can be paid, if it counts: as few
-- as will, then those with which the most other spells held are payable, then
-- the earliest. They pay what is to be paid together, and leave the total
-- payable with the land plays then left.
landsFor :: ManaCost -> View -> Maybe Natural -> [Card] -> ManaCost -> ManaCost -> Maybe [Card]
landsFor held seen but own together' total =
  listToMaybe
    [ best
    | n <- [0 .. plays]
    , best <- take 1 (sortOn (Down . others) (nubOrd (filter (fits (plays - n)) (ofSize n usable))))
    ]
  where
    plays = fromIntegral (myAllowance seen) - fromIntegral (myLandsPlayed seen) :: Int
    -- The lands held that could be played now.
    usable =
      if myTurn seen && mainPhase (seenPhase seen) && null (seenStack seen)
        then sort (usableLands seen)
        else []
    standing = map snd (sourcesBut but seen)
    paid owed extra = payable held owed (standing <> map tapMana extra) (myPool seen)
    fits spare set =
      paid together' set
        && any (any (paid total . (set <>)) . (`ofSize` (usable \\ set))) [0 .. spare]
    others set =
      length (filter (\card -> kind card /= Land && paid (manaCost card) set) (knownCards (myHand seen) \\ own))

-- | Every way of taking so many of these, in order.
ofSize :: Int -> [a] -> [[a]]
ofSize 0 _ = [[]]
ofSize _ [] = []
ofSize n (first : rest) = map (first :) (ofSize (n - 1) rest) <> ofSize n rest

-- | The untapped permanents that may tap for mana now, in card order, each with
-- what each such ability of its adds.
sources :: View -> [(Permanent, [[Colour]])]
sources seen =
  [ (there, options)
  | there <- inCardOrder (myBattlefield seen)
  , mayPay [TapSelf] there
  , let options = tapMana (permanentCard there)
  , not (null options)
  ]

sourcesBut :: Maybe Natural -> View -> [(Permanent, [[Colour]])]
sourcesBut but seen = [both | both@(there, _) <- sources seen, Just (number there) /= but]

-- | Whether the sources, each with what it can add, and the pool can pay the
-- cost due while sources alone, no mana of which is also counted as due, pay the
-- one held.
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

usableLands :: View -> [Card]
usableLands seen =
  [ card | card <- knownCards (myHand seen), kind card == Land
  , not (duplicateLegend (myBattlefield seen) card), not (null (tapMana card)) ]

-- | 9. In its own second main: the land to play, if one is wanted.
land :: [Card] -> View -> [Move]
land own seen =
  if myTurn seen
    && seenPhase seen == SecondMain
    && null (seenStack seen)
    && myLandsPlayed seen < myAllowance seen
    && wanted
    then [PlayLand card | (_, card) <- take 1 (sortOn fst [((Down (score card), card), card) | card <- usable])]
    else []
  where
    spells = filter ((/= Land) . kind)
    held = spells (knownCards (myHand seen))
    usable = usableLands seen
    letters = concatMap (pips . manaCost) held
    untapped = map snd (sources seen)
    canPay cost = payable (ManaCost 0 []) cost untapped []
    -- A spell of the deck could not be paid for, or those held together.
    wanted =
      not
        ( all (canPay . manaCost) (nubOrd (spells own))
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
