{-# LANGUAGE Safe #-}

-- | What the rules say happened, beside the state they give: the events of
-- spec/events.md, how each is applied, and those each move reports. Applying
-- one is bookkeeping and asks nothing of the rules.
module Mtg.Events
  ( Event (..)
  , Source (..)
  , Awaited (..)
  , Death (..)
  , Loss (..)
  , creatureGame
  ) where

import Control.Monad (foldM, guard)
import Data.List (find, (\\))
import Data.Maybe (isJust, listToMaybe)
import Data.Set qualified as Set
import Mtg.Card
import Mtg.Game
import Numeric.Natural (Natural)
import TurnGame

-- | What deals damage.
data Source = FromPermanent Natural | FromSpell Card

-- | What is awaited without priority.
data Awaited
  = Attacks
  | Blocks
  | Division
  | Discarding
  | -- | A legend to keep, and then that player receives priority.
    KeepThen Side

-- | Why a permanent dies: 704.5f, 704.5g and 704.5j.
data Death = NoToughness | LethalDamage | LegendRule

-- | Why a player loses: 704.5a and 704.5b.
data Loss = NoLife | EmptyLibrary

data Event
  = GivenPriority Side Bool
  | Await Side Awaited
  | StepBegun Phase
  | TurnBegun Natural Side
  | Untapped Side
  | PoolEmptied Side
  | Drawn Side Card
  | LandPlayed Side Card Natural
  | SpellCast Side Card (Maybe Target)
  | ManaSpent Side [Colour]
  | BecameTapped Natural
  | Sacrificed Side Natural Card
  | ManaAdded Side [Colour]
  | Activation Side Natural Card Ability (Maybe Target)
  | Resolving
  | IllegalTarget
  | Entering Side Card Natural
  | -- | So much damage, and whether the source has deathtouch.
    Damaged Source Target Natural Bool
  | LifeGained Side Natural
  | CombatDealt
  | Pumped Natural Natural Natural
  | Granting Natural Keyword
  | Destroyed Side Natural Card
  | PutInGraveyard Side Card
  | Declared Natural
  | Blocked Natural Natural
  | Assigned Natural
  | CombatEnded
  | Died Side Natural Card Death
  | Discarded Side Card
  | CleanedUp
  | Lost Side Loss

-- | The permanent of that number and card on the player's battlefield.
owned :: Side -> Natural -> Card -> State -> Maybe Permanent
owned side wanted card =
  find (\own -> number own == wanted && permanentCard own == card) . battlefield . playerOf side

-- | The permanent of that number, on either battlefield.
anywhere :: Natural -> State -> Maybe Permanent
anywhere wanted state =
  find ((== wanted) . number) (battlefield (active state) <> battlefield (inactive state))

-- | The state, if the card is in the player's hand, with it taken out.
fromHand :: Side -> Card -> State -> Maybe State
fromHand side card state =
  onPlayer side (leaveHand card) state <$ guard (Known card `elem` hand (playerOf side state))

-- | What replay remembers of a move for its later events to be checked
-- against: a permanent sacrificed to pay for an ability, the object resolving,
-- and whether a step or phase has begun.
data Memory = Memory
  { sacrificedFor :: Maybe (Side, Natural, Card)
  , resolvingNow :: Maybe Object
  , hasBegun :: Bool
  }

forgotten :: Memory
forgotten = Memory Nothing Nothing False

-- | Who receives priority, other than by a pass: the player whose turn it is
-- after a step, a resolution or a move awaited without priority; after a choice
-- of legend the one it was due to; and otherwise the player who moved.
holder :: Memory -> State -> Side
holder memory state = case window state of
  Keeping side | not (hasBegun memory) -> side
  Priority side _ | not (hasBegun memory), Nothing <- resolvingNow memory -> side
  _ -> activeSide state

-- | Whether a creature of that player with lifelink attacks or blocks.
lifelinking :: Side -> State -> Bool
lifelinking side state = any linked (battlefield (playerOf side state))
  where
    linked own = Set.member Lifelink (effective own) && fighting own
    fighting own = case combat own of
      Attacking _ -> side == activeSide state
      Blocking _ _ -> side /= activeSide state
      Out -> False

-- | Whether the event's player and card agree with the state.
fits :: Memory -> State -> Event -> Bool
fits memory state event = case event of
  GivenPriority side passed -> side == if passed then other (mover state) else holder memory state
  Await side (KeepThen after) -> chooser state == Just side && after == holder memory state
  Await side Blocks -> side == other (activeSide state)
  Await side _ -> side == activeSide state
  LifeGained side _ -> case resolvingNow memory of
    Just (Object controller _ _) -> controller == side
    Nothing -> lifelinking side state
  Untapped side -> side == activeSide state
  Drawn side _ -> side == activeSide state
  Discarded side _ -> side == activeSide state
  LandPlayed side _ _ -> side == mover state
  SpellCast side _ _ -> side == mover state
  ManaSpent side _ -> side == mover state
  ManaAdded side _ -> side == maybe (mover state) caster (resolvingNow memory)
  Activation side source card ability _ ->
    side == mover state
      && (isJust (owned side source card state) || sacrificedFor memory == Just (side, source, card))
      && ability `elem` abilities card
  Entering side card _ -> spell side card
  PutInGraveyard side card -> spell side card
  Lost side NoLife -> life (playerOf side state) == 0
  Lost side EmptyLibrary -> side == activeSide state && null (library (playerOf side state))
  _ -> True
  where
    spell side card = case resolvingNow memory of
      Just (Object controller (Spell cast) _) -> controller == side && cast == card
      _ -> False

noted :: State -> Event -> Memory -> Memory
noted state event memory = case event of
  Sacrificed side wanted card -> memory {sacrificedFor = Just (side, wanted, card)}
  StepBegun _ -> memory {hasBegun = True}
  Resolving -> memory {resolvingNow = listToMaybe (stack state)}
  -- Every move ends by saying who moves, and what it remembered ends with it.
  GivenPriority _ _ -> forgotten
  Await _ _ -> forgotten
  _ -> memory

-- | What one event changes. There is none if the state lacks what it changes.
record :: Event -> State -> Maybe (Either Side State)
record event state = case event of
  GivenPriority side passed -> to state {window = Priority side passed}
  Await _ (KeepThen after) -> to state {window = Keeping after}
  Await _ _ -> to state {window = Declaring}
  StepBegun begun -> to state {phase = begun}
  TurnBegun turn side -> do
    guard (side == other (activeSide state))
    to state {activeSide = side, active = inactive state, inactive = active state, turnNumber = turn, attacked = False}
  Untapped side -> to (onPlayer side afterUntap state)
  PoolEmptied side -> do
    guard (not (null (pool (playerOf side state))))
    to (onPlayer side (\player -> player {pool = []}) state)
  Drawn side card -> do
    (front, drawn) <- draw (playerOf side state)
    guard (front == card)
    to (onPlayer side (const drawn) state)
  LandPlayed side card permanent -> do
    guard (permanent == entered state)
    held <- fromHand side card state
    let played player = player {landsPlayed = landsPlayed player + 1}
    to (onPlayer side played (arrive side card held))
  SpellCast side card aim -> do
    held <- fromHand side card state
    to held {stack = Object side (Spell card) aim : stack held}
  ManaSpent side mana -> do
    guard (null (mana \\ pool (playerOf side state)))
    to (onPlayer side (\player -> player {pool = pool player \\ mana}) state)
  BecameTapped wanted -> change wanted (\own -> own {tapped = True})
  Sacrificed side wanted card -> leaves side wanted card
  ManaAdded side mana -> to (onPlayer side (gain mana) state)
  Activation side source card (Ability _ effects) aim ->
    to state {stack = Object side (Activated source card effects) aim : stack state}
  Resolving -> case stack state of
    [] -> Nothing
    _ : rest -> to state {stack = rest}
  IllegalTarget -> to state
  Entering side card permanent -> do
    guard (permanent == entered state)
    to (arrive side card state)
  Damaged _ (AtPlayer side) amount _ ->
    to (onPlayer side (\player -> player {life = monus (life player) amount}) state)
  Damaged _ (AtPermanent wanted) amount _ -> change wanted (wounded amount)
  LifeGained side amount ->
    to (onPlayer side (\player -> player {life = life player + amount}) state)
  CombatDealt ->
    let struck own =
          if phase state == EarlyDamage then own {struckEarly = strikes EarlyDamage own} else own
     in to (onBoth (onPermanents (unassigned . struck)) state)
  Pumped wanted more tougher ->
    change wanted (\own -> own {bonus = (fst (bonus own) + more, snd (bonus own) + tougher)})
  Granting wanted trait ->
    let give own = own {granted = Set.insert trait (granted own)}
        remember next = next {grants = (wanted, trait) : grants next}
     in (fmap . fmap) remember (change wanted give)
  Destroyed side wanted card -> leaves side wanted card
  PutInGraveyard side card -> to (onPlayer side (discarded card) state)
  Declared attacker ->
    let declare own = own {combat = Attacking False}
     in (fmap . fmap) (\next -> next {attacked = True}) (change attacker declare)
  Blocked blocker attacker ->
    let block own = own {combat = Blocking attacker 0}
        blocked = onBoth (onNumber attacker (\own -> own {combat = Attacking True}))
     in (fmap . fmap) blocked (change blocker block)
  Assigned blocker ->
    let one own = case combat own of
          Blocking at points | number own == blocker -> own {combat = Blocking at (points + 1)}
          _ -> own
     in to (onBoth (onPermanents one) state)
  CombatEnded -> to (onBoth (onPermanents (\own -> own {combat = Out})) state)
  Died side wanted card _ -> leaves side wanted card
  Discarded side card -> do
    held <- fromHand side card state
    to (onPlayer side (discarded card) held)
  CleanedUp -> to (onBoth (onPermanents heal) state {grants = []})
  Lost side _ -> Just (Left (other side))
  where
    to = Just . Right
    change wanted with = do
      _ <- anywhere wanted state
      to (onBoth (onNumber wanted with) state)
    leaves side wanted card = do
      _ <- owned side wanted card state
      to (onPlayer side (bury ((== wanted) . number)) state)

-- | Applies the events in order. There is none if one does not fit, or follows
-- a winner.
replayed :: [Event] -> State -> Maybe (Either Side State)
replayed events start = snd <$> foldM next (forgotten, Right start) events
  where
    next (memory, now) event = do
      state <- either (const Nothing) Just now
      guard (fits memory state event)
      after <- record event state
      pure (noted state event memory, after)

-- | The events, followed by what the rules report of the state they lead to.
andThen :: State -> [Event] -> (State -> [Event]) -> [Event]
andThen state events next = events <> foldMap next (foldM change state events)
  where
    change now event = do
      Right after <- record event now
      pure after

-- | State-based actions and who moves, wherever a player would receive priority,
-- those numbered having been dealt damage by deathtouch.
granting :: Set.Set Natural -> Side -> Bool -> State -> [Event]
granting touched side passed state =
  case [who | who <- [activeSide state, other (activeSide state)], life (playerOf who state) == 0] of
    loser : _ -> [Lost loser NoLife]
    [] -> andThen state deaths choice
  where
    deaths =
      [ Died owner (number own) (permanentCard own) (if endurance own == 0 then NoToughness else LethalDamage)
      | owner <- [A, B]
      , own <- battlefield (playerOf owner state)
      , dies touched own
      ]
    choice swept = case chooser swept of
      Just chosen -> [Await chosen (KeepThen side)]
      Nothing -> [GivenPriority side passed]

priorityTo :: Side -> State -> [Event]
priorityTo side = granting Set.empty side False

-- | A step or phase begins: the pools empty, then what begins it.
entering :: Phase -> State -> [Event]
entering next state = andThen state emptied begins
  where
    emptied =
      [PoolEmptied side | side <- [A, B], not (null (pool (playerOf side state)))] <> [StepBegun next]
    begins now = case next of
      Draw ->
        if turnNumber now == 1
          then priorityTo (activeSide now) now
          else case draw (active now) of
            Nothing -> [Lost (activeSide now) EmptyLibrary]
            Just (card, _) -> andThen now [Drawn (activeSide now) card] (priorityTo (activeSide now))
      DeclareAttackers -> [Await (activeSide now) Attacks]
      DeclareBlockers -> [Await (other (activeSide now)) Blocks]
      EarlyDamage -> damaging now
      CombatDamage -> damaging now
      SecondMain -> andThen now [CombatEnded] (priorityTo (activeSide now))
      Cleanup -> if length (hand (active now)) > 7 then [Await (activeSide now) Discarding] else ending now
      _ -> priorityTo (activeSide now) now

-- | A damage step: its damage is divided first, where there is a choice.
damaging :: State -> [Event]
damaging state =
  if null (declarations state {window = Declaring}) then dealing state else [Await (activeSide state) Division]

-- | Combat damage, and priority.
dealing :: State -> [Event]
dealing state = andThen state dealt (granting touched (activeSide state) False)
  where
    strikes' = combatStrikes state
    attacking own = case combat own of
      Attacking _ -> True
      _ -> False
    gained side =
      sum
        [ amount
        | (source, _, amount) <- strikes'
        , attacking source == (side == activeSide state)
        , Set.member Lifelink (effective source)
        ]
    dealt =
      CombatDealt
        : [LifeGained side (gained side) | side <- [A, B], gained side > 0]
          <> [ Damaged (FromPermanent (number source)) at amount (deadly source)
             | (source, at, amount) <- strikes'
             , amount > 0
             ]
    deadly = Set.member Deathtouch . effective
    touched = lethal dealt

-- | Those dealt damage by deathtouch.
lethal :: [Event] -> Set.Set Natural
lethal events = Set.fromList [victim | Damaged _ (AtPermanent victim) _ True <- events]

-- | The end of a turn, and the start of the next.
ending :: State -> [Event]
ending state = andThen state turning (entering Upkeep)
  where
    next = other (activeSide state)
    turning = [CleanedUp, TurnBegun (turnNumber state + 1) next, Untapped next]

-- | The end of a step or phase, and the next.
advancing :: State -> [Event]
advancing state = case phase state of
  Upkeep -> entering Draw state
  Draw -> entering FirstMain state
  FirstMain -> entering BeginCombat state
  BeginCombat -> entering DeclareAttackers state
  DeclareAttackers -> entering (if attacked state then DeclareBlockers else EndCombat) state
  DeclareBlockers ->
    let early own = combat own /= Out && strikes EarlyDamage own
        fighting = battlefield (active state) <> battlefield (inactive state)
     in entering (if any early fighting then EarlyDamage else CombatDamage) state
  EarlyDamage -> entering CombatDamage state
  CombatDamage -> entering EndCombat state
  EndCombat -> entering SecondMain state
  SecondMain -> entering End state
  _ -> entering Cleanup state

-- | What one effect of a resolving object does.
affecting :: Side -> Source -> Set.Set Keyword -> Maybe Target -> Effect -> State -> [Event]
affecting controller source traits aim effect state = case (effect, aim) of
  (AddMana made, _) -> [ManaAdded controller made]
  (Damage points, Just at)
    | present at, points > 0 ->
        [LifeGained controller points | Set.member Lifelink traits]
          <> [Damaged source at points (Set.member Deathtouch traits)]
  (Grant trait, Just (AtPermanent wanted))
    | present (AtPermanent wanted) -> [Granting wanted trait]
  (Pump more tougher, Just (AtPermanent wanted))
    | present (AtPermanent wanted) -> [Pumped wanted more tougher]
  (Destroy {}, Just (AtPermanent wanted)) ->
    [ Destroyed side wanted (permanentCard own)
    | side <- [A, B]
    , own <- battlefield (playerOf side state)
    , number own == wanted
    , destructible own
    ]
  _ -> []
  where
    present (AtPermanent wanted) = any ((== wanted) . number) (battlefield (active state) <> battlefield (inactive state))
    present (AtPlayer _) = True

-- | The object that has just left the top of the stack does what it does.
resolving :: Object -> State -> [Event]
resolving (Object controller what aim) state = case what of
  Spell card -> case kind card of
    Instant effects -> attempt (FromSpell card) (keywords card) effects [PutInGraveyard controller card]
    _ -> andThen state [Entering controller card (entered state)] (priorityTo (activeSide state))
  Activated source card effects ->
    let extra = Set.fromList [trait | (given, trait) <- grants state, given == source]
     in attempt (FromPermanent source) (Set.union extra (keywords card)) effects []
  where
    -- The effects in the order of the list, if the target is still legal.
    attempt source traits effects after = andThen state (done <> after) finish
      where
        done = if aim `elem` aims controller effects state then each state effects else [IllegalTarget]
        finish = granting (lethal done) (activeSide state) False
        each _ [] = []
        each now (effect : rest) =
          let events = affecting controller source traits aim effect now
           in andThen now events (`each` rest)

-- | The game of lands, creatures and instants.
creatureGame :: Game State Move Event View
creatureGame =
  Game
    { toMove = mover
    , legalMoves = legal
    , apply = moved
    , make = \move state -> (moved move state, reported move state)
    , replay = replayed
    , view = see
    , count = measure
    }

-- | The events of a legal move, in the order things happen.
reported :: Move -> State -> [Event]
reported move state = case move of
  PlayLand card -> andThen state [LandPlayed mine card (entered state)] (priorityTo mine)
  Cast card spent aim -> andThen state [SpellCast mine card aim, ManaSpent mine spent] (priorityTo mine)
  Activate source ability@(Ability price effects) spent aim ->
    let field = battlefield (playerOf mine state)
        used card =
          [ManaSpent mine spent | any isMana price]
            <> [BecameTapped source | TapSelf `elem` price]
            <> [Sacrificed mine source card | SacrificeSelf `elem` price]
            <> case manaOnly effects of
              Just _ -> [ManaAdded mine made | AddMana made <- effects]
              Nothing -> [Activation mine source card ability aim]
     in concat
          [ andThen state (used (permanentCard own)) (priorityTo mine)
          | own <- field
          , number own == source
          ]
  Pass -> case (window state, stack state) of
    (Priority _ True, []) -> advancing state
    (Priority _ True, top : rest) -> Resolving : resolving top state {stack = rest}
    _ -> granting Set.empty (other mine) True state
  Attack attacker ->
    [ BecameTapped attacker
    | own <- battlefield (active state)
    , number own == attacker
    , Set.notMember Vigilance (effective own)
    ]
      <> [Declared attacker]
  Block blocker attacker -> [Blocked blocker attacker]
  Assign blocker -> andThen state [Assigned blocker] $ \now ->
    if null (declarations now) then dealing now else []
  Done ->
    if phase state `elem` [EarlyDamage, CombatDamage] then dealing state else priorityTo (activeSide state) state
  Keep kept ->
    let field = battlefield (playerOf mine state)
        names = [cardName (permanentCard own) | own <- field, number own == kept]
        others =
          [ Died mine (number own) (permanentCard own) LegendRule
          | own <- field
          , number own /= kept
          , cardName (permanentCard own) `elem` names
          ]
     in concat [andThen state others (priorityTo side) | Keeping side <- [window state]]
  Discard card -> andThen state [Discarded mine card] $ \now ->
    if length (hand (active now)) > 7 then [] else ending now
  where
    mine = mover state
    isMana (Mana _) = True
    isMana _ = False
