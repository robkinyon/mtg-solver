{-# LANGUAGE Safe #-}

-- | The rules: the state of a game, what may be done and what it does.
module Mtg.Game
  ( HandCard (..)
  , knownCards
  , Combat (..)
  , Permanent (..)
  , strength
  , effective
  , endurance
  , Player (..)
  , Phase (..)
  , phases
  , mainPhase
  , Window (..)
  , Target (..)
  , Thing (..)
  , Object (..)
  , State (..)
  , playerOf
  , Move (..)
  , View (..)
  , deal
  , draw
  , mayAttack
  , attackMoves
  , blockMoves
  , canReach
  , assignments
  , mayPay
  , duplicateLegend
  , destructible
  , mayAffect
  , castingCost
  , payments
  , creatureGame
    -- * For the events, which are reported beside the state
  , onPlayer
  , onBoth
  , onNumber
  , onPermanents
  , heal
  , afterUntap
  , leaveHand
  , arrive
  , bury
  , discarded
  , gain
  , wounded
  , monus
  , aims
  , mover
  , declarations
  , dies
  , chooser
  , strikes
  , combatStrikes
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, find, genericLength, genericTake, group, partition, sort, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe)
import Data.Set qualified as Set
import Mtg.Card
import Numeric.Natural (Natural)
import TurnGame

-- | A card in a hand, as far as whoever looks at it knows.
data HandCard = Known Card | Unknown
  deriving (Eq, Ord)

knownCards :: [HandCard] -> [Card]
knownCards held = [card | Known card <- held]

-- | What a permanent is doing in combat.
data Combat
  = Out
  | -- | Attacking, and whether it has been blocked.
    Attacking Bool
  | -- | Blocking the attacker of that number, with so many points of its damage
    -- given to this blocker so far.
    Blocking Natural Natural
  deriving (Eq, Ord)

-- | One thing on a battlefield.
data Permanent = Permanent
  { number :: Natural
  -- ^ No other permanent of the game has had it.
  , permanentCard :: Card
  , tapped :: Bool
  , ready :: Bool
  -- ^ Whether its controller has had it since their turn began.
  , damage :: Natural
  , bonus :: (Natural, Natural)
  -- ^ Added to power and toughness until end of turn.
  , granted :: Set.Set Keyword
  , struckEarly :: Bool
  , combat :: Combat
  }
  deriving (Eq)

-- | Printed and temporary abilities. The underlying card stays unmodified.
effective :: Permanent -> Set.Set Keyword
effective own = Set.union (keywords (permanentCard own)) (granted own)

strength, endurance :: Permanent -> Natural
strength own = power (permanentCard own) + fst (bonus own)
endurance own = toughness (permanentCard own) + snd (bonus own)

isAttacking :: Permanent -> Bool
isAttacking own = case combat own of
  Attacking _ -> True
  _ -> False

mayAttack, mayBlock :: Permanent -> Bool
mayAttack own = ready own && mayBlock own && Set.notMember Defender (keywords (permanentCard own))
mayBlock own = isCreature (permanentCard own) && not (tapped own) && combat own == Out

-- | Whether the blocker's abilities let it block this attacker.
canReach :: Permanent -> Permanent -> Bool
canReach blocker attacker =
  Set.notMember Flying (keywords (permanentCard attacker))
    || Set.member Flying traits || Set.member Reach traits
  where
    traits = keywords (permanentCard blocker)

-- | Whether the parts of a cost that fall on the permanent can all be paid: it
-- is tapped at most once, a creature only if its controller has had it since
-- their turn began (302.6), and sacrificed at most once.
mayPay :: Cost -> Permanent -> Bool
mayPay price own = times TapSelf <= tappings && times SacrificeSelf <= 1
  where
    times part = length (filter (== part) price)
    tappings = if tapped own || (isCreature (permanentCard own) && not (ready own)) then 0 else 1

data Player = Player
  { life :: !Natural
  , hand :: ![HandCard]
  , library :: ![Card]
  -- ^ The next card to draw first.
  , battlefield :: ![Permanent]
  -- ^ In the order they entered.
  , graveyard :: ![Card]
  -- ^ The last to arrive first.
  , pool :: ![Colour]
  -- ^ The unspent mana, in the order of the colours.
  , allowance :: !Natural
  -- ^ How many lands the player may play in a turn.
  , landsPlayed :: !Natural
  -- ^ How many they have played this turn.
  }
  deriving (Eq)

-- | The steps and phases of a turn. No player has priority in untap or cleanup.
data Phase
  = Untap
  | Upkeep
  | Draw
  | FirstMain
  | BeginCombat
  | DeclareAttackers
  | DeclareBlockers
  | EarlyDamage
  | CombatDamage
  | EndCombat
  | SecondMain
  | End
  | Cleanup
  deriving (Eq, Ord)

-- | In the order a turn goes through them.
phases :: [Phase]
phases =
  [ Untap
  , Upkeep
  , Draw
  , FirstMain
  , BeginCombat
  , DeclareAttackers
  , DeclareBlockers
  , EarlyDamage
  , CombatDamage
  , EndCombat
  , SecondMain
  , End
  , Cleanup
  ]

mainPhase :: Phase -> Bool
mainPhase now = now == FirstMain || now == SecondMain

-- | Who moves next, and how.
data Window
  = -- | What begins or ends the step is being done: declaring attackers or
    -- blockers, dividing combat damage, or discarding.
    Declaring
  | -- | That player has priority. 'True' if the other has just passed.
    Priority Side Bool
  | -- | A legend to keep is being chosen; that player receives priority after.
    Keeping Side
  deriving (Eq)

data Target = AtPlayer Side | AtPermanent Natural
  deriving (Eq)

-- | What is on the stack.
data Thing
  = -- | A card that has been cast and has not yet resolved.
    Spell Card
  | -- | An ability of the permanent of that number and card, with its effect.
    Activated Natural Card [Effect]
  deriving (Eq)

data Object = Object
  { caster :: Side
  , thing :: Thing
  , target :: Maybe Target
  }
  deriving (Eq)

-- | A game between two moves, in a turn that has begun.
data State = State
  { activeSide :: !Side
  -- ^ Whose turn it is.
  , active :: !Player
  , inactive :: !Player
  -- ^ The other player.
  , turnNumber :: !Natural
  , phase :: !Phase
  , window :: !Window
  , stack :: ![Object]
  -- ^ The last put there first.
  , entered :: !Natural
  -- ^ How many permanents have entered, which numbers the next.
  , attacked :: !Bool
  -- ^ Whether a creature has been declared as an attacker this turn, even if
  -- none attacks any more (508.8).
  , grants :: ![(Natural, Keyword)]
  -- ^ What was granted this turn to the permanent of each number, remembered
  -- even once it has left.
  }
  deriving (Eq)

data Move
  = -- | Put a land from hand onto the battlefield.
    PlayLand Card
  | -- | Use an ability of the permanent of that number, paying this mana from
    -- the pool as part of its cost.
    Activate Natural Ability [Colour] (Maybe Target)
  | -- | Cast the card in hand as a spell, paying this mana from the pool.
    Cast Card [Colour] (Maybe Target)
  | -- | Give priority to the other player.
    Pass
  | Attack Natural
  | -- | The first creature blocks the second.
    Block Natural Natural
  | -- | Give one point of combat damage to that blocker.
    Assign Natural
  | -- | End a declaration.
    Done
  | Discard Card
  | -- | Keep the legend of that number over the others of its name.
    Keep Natural
  deriving (Eq)

-- | What the player to move can see. The fields are lazy: a strategy that does
-- not look costs nothing.
data View = View
  { mySide :: Side
  , myTurn :: Bool
  , myLife :: Natural
  , theirLife :: Natural
  , myLibrary :: Natural
  -- ^ How many cards are left to draw.
  , theirLibrary :: Natural
  , seenTurn :: Natural
  , seenPhase :: Phase
  , seenWindow :: Window
  , seenStack :: [Object]
  , myHand :: [HandCard]
  -- ^ In card order.
  , theirHand :: [HandCard]
  , myBattlefield :: [Permanent]
  , theirBattlefield :: [Permanent]
  , myGraveyard :: [Card]
  , theirGraveyard :: [Card]
  , myPool :: [Colour]
  , theirPool :: [Colour]
  , myAllowance :: Natural
  , myLandsPlayed :: Natural
  }
  deriving (Eq)

playerOf :: Side -> State -> Player
playerOf side state = if side == activeSide state then active state else inactive state

onPlayer :: Side -> (Player -> Player) -> State -> State
onPlayer side change state =
  if side == activeSide state
    then state {active = change (active state)}
    else state {inactive = change (inactive state)}

onBoth :: (Player -> Player) -> State -> State
onBoth change state = state {active = change (active state), inactive = change (inactive state)}

onPermanents :: (Permanent -> Permanent) -> Player -> Player
onPermanents change player = player {battlefield = map change (battlefield player)}

-- | Changes the one permanent of that number.
onNumber :: Natural -> (Permanent -> Permanent) -> Player -> Player
onNumber wanted change = onPermanents (\own -> if number own == wanted then change own else own)

-- | The start of a game, from who opens it and the libraries of A and of B. The
-- first turn is in its upkeep, the first step with moves.
deal :: Side -> [Card] -> [Card] -> State
deal opener libraryA libraryB = case opener of
  A -> start (player libraryA) (player libraryB)
  B -> start (player libraryB) (player libraryA)
  where
    start first second =
      State opener first second 1 Upkeep (Priority opener False) [] 0 False []
    player shuffled =
      let (held, rest) = splitAt 7 shuffled
       in Player 20 (map Known held) rest [] [] [] 1 0

-- | The next card of the player's library, and the player with it in hand. There
-- is none if the library is empty.
draw :: Player -> Maybe (Card, Player)
draw player = case library player of
  [] -> Nothing
  card : rest -> Just (card, player {hand = Known card : hand player, library = rest})

-- * Steps

-- | Begins a step or phase, which empties both mana pools, and does what begins
-- it.
enter :: Phase -> State -> Either Side State
enter next before = case next of
  Untap -> enter Upkeep (untapStep state)
  Draw -> drawStep state >>= begin
  DeclareAttackers -> Right declaring
  DeclareBlockers -> Right declaring
  EarlyDamage -> damageStep state
  CombatDamage -> damageStep state
  SecondMain -> begin (onBoth (onPermanents (\own -> own {combat = Out})) state)
  Cleanup -> if length (hand (active state)) > 7 then Right declaring else endTurn state
  _ -> begin state
  where
    state = onBoth (\player -> player {pool = []}) before {phase = next}
    declaring = state {window = Declaring}
    begin from = priority (activeSide from) from

-- | Goes on to the next step or phase.
advance :: State -> Either Side State
advance state = case phase state of
  Upkeep -> enter Draw state
  Draw -> enter FirstMain state
  FirstMain -> enter BeginCombat state
  BeginCombat -> enter DeclareAttackers state
  DeclareAttackers -> enter (if attacked state then DeclareBlockers else EndCombat) state
  DeclareBlockers ->
    let early p = combat p /= Out && strikes EarlyDamage p
        fighting = battlefield (active state) <> battlefield (inactive state)
     in enter (if any early fighting then EarlyDamage else CombatDamage) state
  EarlyDamage ->
    let clear own = case combat own of
          Blocking n _ -> own {combat = Blocking n 0}
          _ -> own
     in enter CombatDamage state {inactive = onPermanents clear (inactive state)}
  CombatDamage -> enter EndCombat state
  EndCombat -> enter SecondMain state
  SecondMain -> enter End state
  -- The end step: no player has priority in untap or cleanup.
  _ -> enter Cleanup state

-- | The end of cleanup: damage and bonuses end, and the other player's turn
-- begins.
endTurn :: State -> Either Side State
endTurn state =
  enter
    Untap
    worn
      { activeSide = other (activeSide state)
      , active = inactive worn
      , inactive = active worn
      , turnNumber = turnNumber state + 1
      , attacked = False
      }
  where
    worn = onBoth (onPermanents heal) state {grants = []}

-- | As cleanup leaves a permanent.
heal :: Permanent -> Permanent
heal own = own {damage = 0, bonus = (0, 0), granted = Set.empty, struckEarly = False, combat = Out}

untapStep :: State -> State
untapStep state =
  state
    { active = afterUntap (active state)
    }

-- | The player after their untap step.
afterUntap :: Player -> Player
afterUntap player =
  (onPermanents (\own -> own {tapped = False, ready = True}) player) {landsPlayed = 0}

-- | The draw that begins the draw step, on every turn but the first.
drawStep :: State -> Either Side State
drawStep state =
  if turnNumber state == 1
    then Right state
    else
      maybe
        (Left (other (activeSide state)))
        (\(_, drawn) -> Right state {active = drawn})
        (draw (active state))

-- * State-based actions

-- | Destruction and lethal damage leave an indestructible permanent in place.
destructible :: Permanent -> Bool
destructible = Set.notMember Indestructible . effective

-- | Whether the field has a legend of that card's name. Catalog names are unique.
duplicateLegend :: [Permanent] -> Card -> Bool
duplicateLegend field card = Set.member Legendary (supertypes card)
  && any ((== cardName card) . cardName . permanentCard) field

-- | A player is about to receive priority: state-based actions first (704).
grant :: Set.Set Natural -> Window -> State -> Either Side State
grant touched next state = case (life (active state) == 0, life (inactive state) == 0) of
  (True, _) -> Left (other (activeSide state))
  (_, True) -> Left (activeSide state)
  _ -> Right (choosing (onBoth (bury (dies touched)) state {window = next}))
  where
    -- Two legends of a name are chosen between before anyone has priority.
    choosing swept = case (next, chooser swept) of
      (Priority side _, Just _) -> swept {window = Keeping side}
      _ -> swept

-- | Whether state-based actions put the creature in the graveyard, those numbered
-- having been dealt damage by deathtouch (704.5f, 704.5g).
dies :: Set.Set Natural -> Permanent -> Bool
dies touched own =
  isCreature (permanentCard own) && (endurance own == 0
    || (destructible own && (damage own >= endurance own || Set.member (number own) touched)))

-- | The permanents the legend rule lets the player keep (704.5j).
keepable :: Player -> [Natural]
keepable player = [number own | own <- battlefield player, shared (permanentCard own)]
  where
    shared card =
      duplicateLegend (battlefield player) card
        && length (filter ((== cardName card) . cardName . permanentCard) (battlefield player)) > 1

-- | Who must choose a legend to keep: the player whose turn it is first.
chooser :: State -> Maybe Side
chooser state =
  find
    (\side -> not (null (keepable (playerOf side state))))
    [activeSide state, other (activeSide state)]

-- | Keeps that permanent: the others with its name go to the graveyard.
keepOne :: Natural -> Player -> Player
keepOne wanted player = bury other' player
  where
    kept = [cardName (permanentCard own) | own <- battlefield player, number own == wanted]
    other' own = number own /= wanted && cardName (permanentCard own) `elem` kept

-- | That player receives priority.
priority :: Side -> State -> Either Side State
priority side = grant Set.empty (Priority side False)

-- | Puts the permanents picked out into the graveyard, all at once.
bury :: (Permanent -> Bool) -> Player -> Player
bury picked player =
  player
    { battlefield = rest
    , graveyard = reverse (map permanentCard gone) <> graveyard player
    }
  where
    (gone, rest) = partition picked (battlefield player)

-- * Combat

-- | Double strike participates twice, first strike only in the earlier step.
strikes :: Phase -> Permanent -> Bool
strikes damagePhase own =
  let traits = effective own
   in Set.member DoubleStrike traits ||
        if damagePhase == EarlyDamage then Set.member FirstStrike traits else not (struckEarly own)

blockersOf :: Natural -> [Permanent] -> [Permanent]
blockersOf attacker defenders =
  [own | own <- defenders, Blocking blocked _ <- [combat own], blocked == attacker]

tramples :: Permanent -> Bool
tramples = Set.member Trample . effective

-- | Marked damage counts toward lethal even on an indestructible blocker.
needsDamage :: Permanent -> Permanent -> Bool
needsDamage attacker blocker =
  damage blocker + given blocker < endurance blocker
    && (given blocker == 0 || Set.notMember Deathtouch (effective attacker))

-- | Put the strategy's preferred moves first. Once every remaining point
-- can trample over, Done sends the excess to the defending player.
assignments :: Phase -> [Permanent] -> [Permanent] -> [Move]
assignments damagePhase attackers defenders =
  case partition fst choices of
    ([], []) -> []
    ([], extra) -> Done : map snd extra
    (needed, extra) -> map snd (needed <> extra)
  where
    choices =
      [ (not (tramples attacker) || needsDamage attacker blocker, Assign (number blocker))
      | attacker <- attackers
      , isAttacking attacker && strikes damagePhase attacker
      , let several = blockersOf (number attacker) defenders
      , tramples attacker || length several > 1
      , sum (map given several) < strength attacker
      , blocker <- several
      ]

damageStep :: State -> Either Side State
damageStep state =
  if null (declarations state) then combatDamage state else Right state {window = Declaring}

-- | The points of damage given to a blocker.
given :: Permanent -> Natural
given own = case combat own of
  Blocking _ points -> points
  _ -> 0

-- | Each creature's damage in a step, what it deals it to and how much: the
-- attackers in the order they entered, each to its blockers and then to the
-- player, and after them the blockers.
combatStrikes :: State -> [(Permanent, Target, Natural)]
combatStrikes state =
  [ hit
  | attacker <- attackers
  , strikes (phase state) attacker
  , let blockers = blockersOf (number attacker) defenders
        share blocker = if not (tramples attacker) && length blockers == 1 then strength attacker else given blocker
        over = strength attacker `monus` sum (map given blockers)
  , hit <-
      [(attacker, AtPermanent (number blocker), share blocker) | blocker <- blockers]
        <> [ (attacker, AtPlayer (other (activeSide state)), over)
           | combat attacker == Attacking False || (tramples attacker && not (any (needsDamage attacker) blockers))
           ]
  ]
    <> [ (blocker, AtPermanent (number attacker), strength blocker)
       | blocker <- defenders
       , Blocking blocked _ <- [combat blocker]
       , attacker <- attackers
       , number attacker == blocked
       , strikes (phase state) blocker
       ]
  where
    attackers = filter isAttacking (battlefield (active state))
    defenders = battlefield (inactive state)

-- | All combat damage at once (510.2).
combatDamage :: State -> Either Side State
combatDamage state =
  grant touched (Priority (activeSide state) False)
    state
      { active = (onPermanents struck (active state)) {life = life (active state) + lifelinkGain True}
      , inactive = (onPermanents struck (inactive state)) {life = monus (life (inactive state) + lifelinkGain False) (sum [amount | (_, AtPlayer _, amount) <- hits])}
      }
  where
    hits = combatStrikes state
    lifelinkGain attackingSide = sum
      [ amount | (source, _, amount) <- hits
      , isAttacking source == attackingSide
      , Set.member Lifelink (effective source) ]
    -- Both sides deal damage before the state-based check for deathtouch.
    touched = Set.fromList
      [ victim | (source, AtPermanent victim, amount) <- hits, amount > 0
      , Set.member Deathtouch (effective source) ]
    -- First strike gained after this step cannot take away the regular strike.
    struck own = (wounded (sum [amount | (_, victim, amount) <- hits, victim == AtPermanent (number own)]) own)
      {struckEarly = phase state == EarlyDamage && strikes EarlyDamage own}

wounded :: Natural -> Permanent -> Permanent
wounded points own = own {damage = damage own + points}

-- | Subtraction that stops at zero.
monus :: Natural -> Natural -> Natural
monus a b = if a > b then a - b else 0

-- * Spells and abilities

-- | Whether the effect may be aimed at that permanent's card.
mayAffect :: Bool -> Effect -> Permanent -> Bool
mayAffect opposing effect own =
  isCreature card
    && (not opposing || Set.notMember Hexproof (effective own))
    && case effect of
      Destroy nonblack nonartifact limit ->
        (not nonblack || Set.notMember Black (colours card))
          && (not nonartifact || kind card /= ArtifactCreature)
          && maybe True (endurance own <=) limit
      _ -> True
  where
    card = permanentCard own

-- | What an effect that goes on the stack may be aimed at.
targets :: Side -> Effect -> State -> [Target]
targets controller effect state = case effect of
  Damage _ -> AtPlayer A : AtPlayer B : creatures
  _ -> creatures
  where
    creatures =
      [ AtPermanent (number own)
      | side <- [activeSide state, other (activeSide state)]
      , own <- battlefield (playerOf side state)
      , mayAffect (side /= controller) effect own
      ]

-- | Each way to aim a list: its effects share one target, which every one that
-- takes a target must accept. A single empty way if none takes one.
aims :: Side -> [Effect] -> State -> [Maybe Target]
aims side effects state =
  case [targets side effect state | effect <- effects, targeted effect] of
    [] -> [Nothing]
    first : rest -> map Just (foldl' (\shared allowed -> filter (`elem` allowed) shared) first rest)

-- | Resolve with the source's abilities even if it was sacrificed to pay the cost.
resolve :: Object -> State -> Either Side State
resolve (Object side what aim) state = case what of
  Spell card -> case kind card of
    -- The instant reaches the graveyard after what it does (608.2n).
    Instant effects -> run (onPlayer side (discarded card)) (keywords card) effects
    _ -> priority (activeSide state) (arrive side card state)
  Activated source card effects ->
    let extra = Set.fromList [trait | (granted', trait) <- grants state, granted' == source]
     in run id (Set.union extra (keywords card)) effects
  where
    -- The target is checked once. State-based actions wait until the whole object resolves.
    run after traits effects =
      if aim `elem` aims side effects state
        then
          let (touched, done) = foldl' (perform traits) (Set.empty, state) effects
           in finish after touched done
        else finish after Set.empty state
    finish after touched = grant touched (Priority (activeSide state) False) . after
    perform _ (touched, current) (AddMana made) = (touched, onPlayer side (gain made) current)
    perform traits (touched, current) effect = case aim of
      Just at
        | not (gone current at) ->
            let (next, hit) = affect traits effect at current
             in (Set.union touched hit, next)
      _ -> (touched, current)
    gone current (AtPermanent wanted) =
      all ((/= wanted) . number) (battlefield (active current) <> battlefield (inactive current))
    gone _ _ = False
    affect traits (Damage points) at current =
      let linked =
            if Set.member Lifelink traits
              then onPlayer side (\player -> player {life = life player + points}) current
              else current
       in case at of
            AtPlayer victim -> (onPlayer victim (\player -> player {life = monus (life player) points}) linked, Set.empty)
            AtPermanent wanted ->
              let touched = if points > 0 && Set.member Deathtouch traits then Set.singleton wanted else Set.empty
               in (onBoth (onNumber wanted (wounded points)) linked, touched)
    affect _ (Grant trait) (AtPermanent wanted) current =
      let give own = own {granted = Set.insert trait (granted own)}
       in (onBoth (onNumber wanted give) current {grants = (wanted, trait) : grants current}, Set.empty)
    affect _ (Pump more tougher) (AtPermanent wanted) current =
      let boost own = own {bonus = (fst (bonus own) + more, snd (bonus own) + tougher)}
       in (onBoth (onNumber wanted boost) current, Set.empty)
    affect _ _ at current =
      (onBoth (bury (\own -> AtPermanent (number own) == at && destructible own)) current, Set.empty)

-- | Adds mana to the player's pool.
gain :: [Colour] -> Player -> Player
gain made player = player {pool = sort (made <> pool player)}

-- | Puts a card in the player's graveyard.
discarded :: Card -> Player -> Player
discarded card player = player {graveyard = card : graveyard player}

-- | Puts a card onto the battlefield as a new permanent, afterUntap.
arrive :: Side -> Card -> State -> State
arrive side card state =
  (onPlayer side with state) {entered = entered state + 1}
  where
    with player =
      player
        { battlefield = battlefield player <> [Permanent (entered state) card False False 0 (0, 0) Set.empty False Out]
        }

leaveHand :: Card -> Player -> Player
leaveHand card player = player {hand = delete (Known card) (hand player)}

-- | Every way of taking the mana a cost asks for from the pool, each once: a
-- mana of its colour for each letter, and any others for the generic part.
payments :: ManaCost -> [Colour] -> [[Colour]]
payments (ManaCost anyColour letters) mana =
  [sort (letters <> others) | null (letters \\ mana), others <- choose anyColour (group (sort (mana \\ letters)))]
  where
    choose 0 _ = [[]]
    choose _ [] = []
    choose wanted (alike : rest) =
      [ some <> more
      | amount <- [0 .. min wanted (genericLength alike)]
      , let some = genericTake amount alike
      , more <- choose (wanted - amount) rest
      ]

-- * Moves

-- | Whose move it is.
mover :: State -> Side
mover state = case window state of
  Priority side _ -> side
  Declaring -> if phase state == DeclareBlockers then other (activeSide state) else activeSide state
  Keeping side -> fromMaybe side (chooser state)

legal :: State -> NonEmpty Move
legal state = case window state of
  Declaring -> case declarations state of
    [] -> Done :| []
    first : rest -> first :| rest
  Priority side _ -> foldr NonEmpty.cons (Pass :| []) (plays side state)
  Keeping _ -> case map Keep (keepable (playerOf (mover state) state)) of
    [] -> Done :| []
    first : rest -> first :| rest

-- | Declarations are built one creature at a time. A lone companion must
-- have a distinct partner available, and cannot finish until it has one.
combatMoves :: [Permanent] -> [(Permanent, Move)] -> [(Permanent, Move)] -> [Move]
combatMoves field preferred extra =
  case filter ((/= Out) . combat) field of
    [] -> case preferred <> extra of
      (own, _) : rest | dependent own && all ((== number own) . number . fst) rest -> [Done]
      _ -> choices [Done]
    [own] | dependent own -> choices []
    _ -> choices [Done]
  where
    dependent = Set.member NeedsCompanion . keywords . permanentCard
    choices finish = map snd preferred <> finish <> map snd extra

attackMoves :: [Permanent] -> [Move]
attackMoves field = combatMoves field [(own, Attack (number own)) | own <- field, mayAttack own] []

-- | Prefer one blocker per attacker but allow a second one to accompany the first.
blockMoves :: [Permanent] -> [Permanent] -> [Move]
blockMoves field attackers = combatMoves field (against False) (against True)
  where
    against blocked =
      [ (own, Block (number own) (number attacker))
      | attacker <- attackers
      , combat attacker == Attacking blocked
      , own <- field
      , mayBlock own
      , canReach own attacker
      ]

declarations :: State -> [Move]
declarations state = case phase state of
  DeclareAttackers -> attackMoves (battlefield (active state))
  DeclareBlockers -> blockMoves (battlefield (inactive state)) (battlefield (active state))
  damagePhase | damagePhase `elem` [EarlyDamage, CombatDamage] ->
    assignments damagePhase (battlefield (active state)) (battlefield (inactive state))
  Cleanup -> map Discard (nubOrd (knownCards (hand (active state))))
  _ -> []

-- | Reduce only the generic cost, using the target at casting time.
castingCost :: [Permanent] -> Card -> Maybe Target -> ManaCost
castingCost field card aim =
  if discount card > 0 && any discounted field
    then cost {generic = generic cost `monus` discount card}
    else cost
  where
    cost = manaCost card
    discounted own = tapped own && aim == Just (AtPermanent (number own))

-- | What the player with priority may do besides passing.
plays :: Side -> State -> [Move]
plays side state = lands <> activations <> casts
  where
    player = playerOf side state
    held = nubOrd (knownCards (hand player))
    -- A main phase of the player's own turn, with the stack empty.
    sorcery = side == activeSide state && mainPhase (phase state) && null (stack state)
    lands =
      [ PlayLand card
      | sorcery
      , landsPlayed player < allowance player
      , card <- held
      , kind card == Land
      ]
    activations =
      [ Activate (number own) ability spent aim
      | own <- battlefield player
      , ability@(Ability price effect) <- nubOrd (abilities (permanentCard own))
      , mayPay price own
      , spent <- payments (manaIn price) (pool player)
      , aim <- aims side effect state
      ]
    field = battlefield (active state) <> battlefield (inactive state)
    casts =
      [ Cast card spent aim
      | card <- held
      , aim <- case kind card of
          Land -> []
          Instant effect -> aims side effect state
          _ -> [Nothing | sorcery]
      , spent <- payments (castingCost field card aim) (pool player)
      ]

-- | Makes a legal move.
make :: Move -> State -> Either Side State
make move state = case move of
  PlayLand card ->
    keep $
      onPlayer
        mine
        (\player -> (leaveHand card player) {landsPlayed = landsPlayed player + 1})
        (arrive mine card state)
  Cast card spent aim ->
    keep (push (Spell card) aim (onPlayer mine (spend spent . leaveHand card) state))
  Activate source (Ability price effect) spent aim ->
    let pay own = if TapSelf `elem` price then own {tapped = True} else own
        gone = bury (\own -> SacrificeSelf `elem` price && number own == source)
        paid = onPlayer mine (gone . onNumber source pay . spend spent) state
     in keep $ case manaOnly effect of
          Just made -> onPlayer mine (gain made) paid
          -- The source was on the battlefield when the ability was activated.
          _ ->
            foldr
              (\own -> push (Activated source (permanentCard own) effect) aim)
              paid
              (filter ((== source) . number) (battlefield (playerOf mine state)))
  Pass -> case (window state, stack state) of
    (Priority _ True, []) -> advance state
    (Priority _ True, top : rest) -> resolve top state {stack = rest}
    _ -> grant Set.empty (Priority (other mine) True) state
  Attack attacker ->
    let declare own = own {tapped = Set.notMember Vigilance (effective own), combat = Attacking False}
     in Right (onPlayer mine (onNumber attacker declare) state {attacked = True})
  Block blocker attacker ->
    Right $
      onBoth
        ( onNumber blocker (\own -> own {combat = Blocking attacker 0})
            . onNumber attacker (\own -> own {combat = Attacking True})
        )
        state
  Assign blocker ->
    let one own = case combat own of
          Blocking blocked points | number own == blocker -> own {combat = Blocking blocked (points + 1)}
          _ -> own
        next = onPlayer (other mine) (onPermanents one) state
     in damageStep next
  Done | phase state `elem` [EarlyDamage, CombatDamage] -> combatDamage state
  Done -> priority (activeSide state) state
  Keep kept -> case window state of
    Keeping side -> priority side (onPlayer mine (keepOne kept) state)
    _ -> Right state
  Discard card ->
    let next = onPlayer mine (discarded card . leaveHand card) state
     in if length (hand (active next)) > 7 then Right next else endTurn next
  where
    mine = mover state
    -- The player keeps priority (117.3c).
    keep = priority mine
    spend spent player = player {pool = pool player \\ spent}
    push what aim from = from {stack = Object mine what aim : stack from}

-- | A measure of a state that every move lowers, when every ability of a card
-- taps or sacrifices. From the most to the least significant: the draws to
-- come, the steps left in the turn, what there is left to use up, and who is to
-- move.
measure :: State -> Natural
measure state = ((drawsLeft * genericLength phases + stepsLeft) * above + unused) * 3 + urgency
  where
    players = [active state, inactive state]
    total :: (Player -> [a]) -> Natural
    total part = sum (map (genericLength . part) players)
    libraries = total library
    spells = sum [1 | Object _ (Spell _) _ <- stack state]
    everyCard =
      libraries + total hand + total battlefield + total graveyard + spells
    -- More than 'unused' can be: cards do not come or go, and a creature's
    -- power grows by at most two pumps of 20 for each of them in a turn.
    above = 100 * (everyCard + 1) * (everyCard + 1)
    -- Each library counts 2, and 1 more until this turn's draw, if it has one,
    -- is behind.
    drawsLeft = 2 * libraries + (if turnNumber state == 1 || phase state > Upkeep then 1 else 0)
    stepsLeft = genericLength (filter (> phase state) phases)
    unused =
      6 * total hand
        + sum [case what of Spell _ -> 5; Activated {} -> 1 | Object _ what _ <- stack state]
        + sum (map worth (concatMap battlefield players))
        + points
    -- A declaration spends a choice even without tapping. Outside declarations
    -- a tapped attacker still outweighs an ability it can be sacrificed for.
    worth own =
      (if tapped own then 2 else 4) + (if window state == Declaring && combat own == Out then 1 else 0)
    -- The points of combat damage still to be divided.
    points =
      if window state == Declaring && phase state `elem` [EarlyDamage, CombatDamage]
        then
          sum (map strength (battlefield (active state)))
            `monus` sum (map given (battlefield (inactive state)))
        else 0
    urgency = case window state of
      Declaring -> 2
      Priority _ passed -> if passed then 0 else 1
      Keeping _ -> 0

-- | The game of lands, creatures and instants.
creatureGame :: Game State Move View
creatureGame =
  Game
    { toMove = mover
    , legalMoves = legal
    , apply = make
    , view = \state ->
        let side = mover state
            mine = playerOf side state
            theirs = playerOf (other side) state
         in View
              { mySide = side
              , myTurn = side == activeSide state
              , myLife = life mine
              , theirLife = life theirs
              , myLibrary = genericLength (library mine)
              , theirLibrary = genericLength (library theirs)
              , seenTurn = turnNumber state
              , seenPhase = phase state
              , seenWindow = window state
              , seenStack = stack state
              , myHand = sort (hand mine)
              , theirHand = map (const Unknown) (hand theirs)
              , myBattlefield = battlefield mine
              , theirBattlefield = battlefield theirs
              , myGraveyard = graveyard mine
              , theirGraveyard = graveyard theirs
              , myPool = pool mine
              , theirPool = pool theirs
              , myAllowance = allowance mine
              , myLandsPlayed = landsPlayed mine
              }
    , count = measure
    }
