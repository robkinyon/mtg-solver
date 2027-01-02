-- | Moves whose events the sampled games seldom or never reach, each with the
-- whole list it must report.
module EventsSpec (eventsSpec) where

import Data.Set qualified as Set
import Data.Text qualified as Text
import Instances ()
import Mtg.Card
import Mtg.Events
import Mtg.Game
import Test.Hspec
import Numeric.Natural (Natural)
import TurnGame hiding (replay)
import TurnGame qualified

-- | The events of a legal move.
reported :: Move -> State -> [Event]
reported move = snd . make creatureGame move

-- | What applying the events in order leads to.
replay :: [Event] -> State -> Maybe (Either Side State)
replay = TurnGame.replay creatureGame

card :: String -> Kind -> Natural -> Natural -> [Keyword] -> Card
card name sort' strong tough traits =
  Card (Text.pack name) sort' (ManaCost 0 []) [] strong tough Set.empty (Set.fromList traits) Set.empty 0

onField :: Natural -> Card -> Permanent
onField n held = Permanent n held False True 0 (0, 0) Set.empty False Out

-- | A's turn, past the first, with those permanents.
board :: [Permanent] -> [Permanent] -> State
board own theirs =
  start
    { turnNumber = 3
    , active = (active start) {battlefield = own}
    , inactive = (inactive start) {battlefield = theirs}
    , entered = 10
    }
  where
    start = deal A [] []

-- | The move reports exactly these events, and they give its result.
reports :: State -> Move -> [Event] -> Expectation
reports state move events = do
  reported move state `shouldBe` events
  replay (reported move state) state `shouldBe` Just (apply creatureGame move state)

-- | The state after the move.
following :: Move -> State -> IO State
following move state = case apply creatureGame move state of
  Right next -> pure next
  Left _ -> fail "the game ended"

-- | The state with both players about to pass: A has passed and B holds priority.
passing :: Phase -> State -> State
passing now state = state {phase = now, window = Priority B True}

holding :: [Card] -> State -> State
holding held state = state {active = (active state) {hand = map Known held}}

ogre :: Card
ogre = card "ogre" Creature 3 3 []

eventsSpec :: Spec
eventsSpec = describe "events" $ do
  -- Spec: "`combat_damage`; a `gain` for A and then B, where"
  -- Why: sampled games almost never give a creature first strike, lifelink and deathtouch in a fight.
  it "LOG-1.3: a first striker with lifelink and deathtouch" $ do
    let knight = card "knight" Creature 2 2 [FirstStrike, Lifelink, Deathtouch]
        state =
          (board [(onField 0 knight) {combat = Attacking True}] [(onField 1 ogre) {combat = Blocking 0 0}])
            {phase = DeclareBlockers, window = Priority B True, attacked = True}
    reports
      state
      Pass
      [ StepBegun EarlyDamage
      , CombatDealt
      , LifeGained A 2
      , Damaged (FromPermanent 0) (AtPermanent 1) 2 True
      , Died B 1 ogre LethalDamage
      , GivenPriority A False
      ]
    struck <- following Pass state
    reports struck {window = Priority B True} Pass [StepBegun CombatDamage, CombatDealt, GivenPriority A False]

  -- Spec: "to the player or to"
  -- Why: damage left over for the player is dealt on 'Done', which sampled games seldom reach.
  it "LOG-1.3: a trampler that stops dividing" $ do
    let boar = card "boar" Creature 3 3 [Trample]
        grunt = card "grunt" Creature 1 1 []
        state =
          (board [(onField 0 boar) {combat = Attacking True}] [(onField 1 grunt) {combat = Blocking 0 0}])
            {phase = CombatDamage, window = Declaring, attacked = True}
    reports state (Assign 1) [Assigned 1]
    -- The state after the assignment, reached by its events.
    assigned <- following (Assign 1) state
    reports
      assigned
      Done
      [ CombatDealt
      , Damaged (FromPermanent 0) (AtPermanent 1) 1 False
      , Damaged (FromPermanent 0) (AtPlayer B) 2 False
      , Damaged (FromPermanent 1) (AtPermanent 0) 1 False
      , Died B 1 grunt LethalDamage
      , GivenPriority A False
      ]

  -- Spec: "remembered for its number even once it has left"
  -- Why: a granted source that is sacrificed for its own ability is a narrow case.
  it "LOG-1.4: an ability whose source was granted deathtouch and has left" $ do
    let pinger = card "pinger" Creature 1 1 []
        thrown = Object A (Activated 0 pinger [Damage 1]) (Just (AtPermanent 1))
        state =
          (board [] [onField 1 ogre])
            {phase = FirstMain, window = Priority B True, stack = [thrown], grants = [(1, Vigilance), (0, Deathtouch)]}
    reports
      state
      Pass
      [ Resolving
      , Damaged (FromPermanent 0) (AtPermanent 1) 1 True
      , Died B 1 ogre LethalDamage
      , GivenPriority A False
      ]

  -- Spec: "An effect that does nothing"
  -- Why: a target destroyed by an earlier effect, and no damage, are odd cards.
  it "LOG-1.3: effects that do nothing report nothing" $ do
    let cast effects aim =
          let spell = card "spell" (Instant effects) 0 0 []
           in ( spell
              , (board [onField 0 ogre] [onField 1 ogre])
                  {phase = FirstMain, window = Priority B True, stack = [Object A (Spell spell) (Just aim)]}
              )
        (cull, culled) = cast [Destroy False False Nothing, Pump 1 1] (AtPermanent 1)
        (burn, burned) = cast [Destroy False False Nothing, Damage 1, Grant Lifelink] (AtPermanent 1)
        (fizzle, fizzled) = cast [Damage 0] (AtPlayer B)
        drain = card "drain" (Instant [Damage 2]) 0 0 [Lifelink]
        drained = fizzled {stack = [Object A (Spell drain) (Just (AtPlayer B))]}
    reports
      culled
      Pass
      [Resolving, Destroyed B 1 ogre, PutInGraveyard A cull, GivenPriority A False]
    reports burned Pass [Resolving, Destroyed B 1 ogre, PutInGraveyard A burn, GivenPriority A False]
    reports fizzled Pass [Resolving, PutInGraveyard A fizzle, GivenPriority A False]
    reports
      drained
      Pass
      [ Resolving
      , LifeGained A 2
      , Damaged (FromSpell drain) (AtPlayer B) 2 False
      , PutInGraveyard A drain
      , GivenPriority A False
      ]
    let keeper = card "keeper" Creature 1 1 [Indestructible]
    reports
      culled {inactive = (inactive culled) {battlefield = [onField 1 keeper]}}
      Pass
      [Resolving, Pumped 1 1 1, PutInGraveyard A cull, GivenPriority A False]

  -- Spec: "`tap`, unless it has vigilance, then `attack`."
  -- Why: one of several creatures taps, and one with vigilance does not.
  it "LOG-1.3: attacks with and without vigilance" $ do
    let guard' = card "guard" Creature 1 1 [Vigilance]
        state = (board [onField 0 ogre, onField 1 guard'] []) {phase = DeclareAttackers, window = Declaring}
    reports state (Attack 0) [BecameTapped 0, Declared 0]
    reports state (Attack 1) [Declared 1]

  -- Spec: "`cast`, then `spend`"
  -- Why: a hand-written cast, whatever the sampled games reach.
  it "LOG-1.3: a creature is cast, passed on and enters" $ do
    let held = holding [ogre] (board [onField 0 ogre] []) {phase = FirstMain}
    reports held (Cast ogre [] Nothing) [SpellCast A ogre Nothing, ManaSpent A [], GivenPriority A False]
    cast <- following (Cast ogre [] Nothing) held
    reports cast Pass [GivenPriority B True]
    passed <- following Pass cast
    reports passed Pass [Resolving, Entering A ogre 10, GivenPriority A False]

  -- Spec: "`land`"
  -- Why: as above, for a land.
  it "LOG-1.3: a land is played" $ do
    let field = card "field" Land 0 0 []
        held = holding [field] (board [] []) {phase = FirstMain}
    reports held (PlayLand field) [LandPlayed A field 10, GivenPriority A False]

  -- Spec: "`sacrifice`"
  -- Why: mana from a spell and from a sacrifice, and a pool with something to empty.
  it "LOG-1.3: mana from a spell and a sacrifice, emptied with the step" $ do
    let crack = Ability [SacrificeSelf] [AddMana [White]]
        petal = (card "petal" Creature 0 1 []) {abilities = [crack]}
        ritual = card "ritual" (Instant [AddMana [White]]) 0 0 []
        state = passing FirstMain (board [onField 0 petal] []) {stack = [Object A (Spell ritual) Nothing]}
    reports
      state
      Pass
      [Resolving, ManaAdded A [White], PutInGraveyard A ritual, GivenPriority A False]
    added <- following Pass state
    let sacrificing = Activate 0 crack [] Nothing
    reports added sacrificing [Sacrificed A 0 petal, ManaAdded A [White], GivenPriority A False]
    cracked <- following sacrificing added
    reports (passing FirstMain cracked) Pass [PoolEmptied A, StepBegun BeginCombat, GivenPriority A False]

  -- Spec: "`spend`"
  -- Why: an ability whose cost has mana in it is a narrow case.
  it "LOG-1.3: an ability that costs mana and a tap" $ do
    let ping = Ability [Mana (ManaCost 1 []), TapSelf] [Damage 1]
        pinger = (card "pinger" Creature 1 1 []) {abilities = [ping]}
        start = board [onField 0 pinger, onField 1 ogre] []
        state = start {phase = FirstMain, active = (active start) {pool = [White]}}
        at = Just (AtPlayer B)
    reports
      state
      (Activate 0 ping [White] at)
      [ManaSpent A [White], BecameTapped 0, Activation A 0 pinger ping at, GivenPriority A False]

  -- Spec: "`draw`"
  -- Why: a game ends this way only when a library runs out.
  it "LOG-1.3: the draw, from a library with a card and from an empty one" $ do
    let state = passing Upkeep (board [] [])
    reports state Pass [StepBegun Draw, Lost A EmptyLibrary]
    reports
      state {active = (active state) {library = [ogre]}}
      Pass
      [StepBegun Draw, Drawn A ogre, GivenPriority A False]

  -- Spec: "`lose`"
  -- Why: the last life is taken once a game at most.
  it "LOG-1.3: damage that takes the last life" $ do
    let bolt = card "bolt" (Instant [Damage 1]) 0 0 []
        start = passing FirstMain (board [] [])
        state =
          start
            { inactive = (inactive start) {life = 1}
            , stack = [Object A (Spell bolt) (Just (AtPlayer B))]
            }
    reports
      state
      Pass
      [ Resolving
      , Damaged (FromSpell bolt) (AtPlayer B) 1 False
      , PutInGraveyard A bolt
      , Lost B NoLife
      ]

  -- Spec: "`combat_damage`"
  -- Why: each thing a declaration or a damage step asks for, one at a time.
  it "LOG-1.3: the declarations, from asking for attackers to asking for damage" $ do
    let shield = card "shield" Creature 0 5 []
        bear = card "bear" Creature 2 5 []
        state = board [onField 0 shield, onField 1 bear] [onField 2 bear, onField 3 bear]
        asking = passing BeginCombat state
    reports asking Pass [StepBegun DeclareAttackers, Await A Attacks]
    asked <- following Pass asking
    reports asked Done [GivenPriority A False]
    -- A creature with no power attacks, unblocked, and deals nothing.
    let attacking =
          (board [(onField 0 shield) {tapped = True, combat = Attacking False}] [onField 2 bear])
            {attacked = True}
    reports (passing DeclareAttackers attacking) Pass [StepBegun DeclareBlockers, Await B Blocks]
    reports
      (passing DeclareBlockers attacking)
      Pass
      [StepBegun CombatDamage, CombatDealt, GivenPriority A False]
    -- Two blockers ask for a division.
    let blocker n = (onField n bear) {combat = Blocking 1 0}
        blocked = (board [(onField 1 bear) {combat = Attacking True}] [blocker 2, blocker 3]) {attacked = True}
    reports (passing EarlyDamage blocked) Pass [StepBegun CombatDamage, Await A Division]

  -- Spec: "`block`"
  -- Why: a division completed by its last point, and the combat that then ends.
  it "LOG-1.3: a block, a division completed and the end of combat" $ do
    let bear = card "bear" Creature 2 5 []
        cub = card "cub" Creature 1 5 []
        state =
          (board [(onField 0 bear) {tapped = True, combat = Attacking False}] [onField 1 cub, onField 2 cub])
            {phase = DeclareBlockers, window = Declaring, attacked = True}
    reports state (Block 1 0) [Blocked 1 0]
    one <- following (Block 1 0) state
    reports one (Block 2 0) [Blocked 2 0]
    two <- following (Block 2 0) one
    let dividing = two {phase = CombatDamage}
    reports dividing (Assign 1) [Assigned 1]
    half <- following (Assign 1) dividing
    reports
      half
      (Assign 2)
      [ Assigned 2
      , CombatDealt
      , Damaged (FromPermanent 0) (AtPermanent 1) 1 False
      , Damaged (FromPermanent 0) (AtPermanent 2) 1 False
      , Damaged (FromPermanent 1) (AtPermanent 0) 1 False
      , Damaged (FromPermanent 2) (AtPermanent 0) 1 False
      , GivenPriority A False
      ]
    struck <- following (Assign 2) half
    -- The damage is dealt, and no division of it is left.
    map combat (battlefield (playerOf B struck)) `shouldBe` [Blocking 0 0, Blocking 0 0]
    reports
      (passing EndCombat struck)
      Pass
      [StepBegun SecondMain, CombatEnded, GivenPriority A False]

  -- Spec: "`cleanup`"
  -- Why: a turn's end, with a discard to make and without one.
  it "LOG-1.3: cleanup and the last discard" $ do
    let start = passing End (board [(onField 0 ogre) {damage = 1}] [(onField 1 ogre) {tapped = True}])
        state = start {inactive = (inactive start) {library = [ogre]}}
        turning =
          [CleanedUp, TurnBegun 4 B, Untapped B, StepBegun Upkeep, GivenPriority B False]
    reports state Pass (StepBegun Cleanup : turning)
    let full = holding (replicate 8 ogre) state
    reports full Pass [StepBegun Cleanup, Await A Discarding]
    asked <- following Pass full
    reports asked (Discard ogre) (Discarded A ogre : turning)
    let fuller = holding (replicate 9 ogre) state {phase = Cleanup, window = Declaring}
    reports fuller (Discard ogre) [Discarded A ogre]

  -- Spec: "`keep`"
  -- Why: a second legend of a name is an odd deck.
  it "LOG-1.3: a second legend is chosen between" $ do
    let king = (card "king" Creature 1 1 []) {supertypes = Set.fromList [Legendary]}
        rook = (card "rook" Creature 1 1 []) {supertypes = Set.fromList [Legendary]}
        state = passing FirstMain (board [onField 0 king, onField 1 rook] []) {stack = [Object A (Spell king) Nothing]}
    reports state Pass [Resolving, Entering A king 10, Await A (KeepThen A)]
    choosing <- following Pass state
    reports choosing (Keep 10) [Died A 0 king LegendRule, GivenPriority A False]

  -- Spec: "`illegal_target`"
  -- Why: a target that has left, and a grant and a pump that land.
  it "LOG-1.3: a target that is gone, and effects that stay" $ do
    let boon = card "boon" (Instant [Grant Flying, Pump 1 1]) 0 0 []
        at target' = passing FirstMain (board [onField 0 ogre] []) {stack = [Object A (Spell boon) (Just (AtPermanent target'))]}
    reports (at 7) Pass [Resolving, IllegalTarget, PutInGraveyard A boon, GivenPriority A False]
    reports
      (at 0)
      Pass
      [Resolving, Granting 0 Flying, Pumped 0 1 1, PutInGraveyard A boon, GivenPriority A False]

  -- Spec: "`die`"
  -- Why: a creature with no toughness is an odd card.
  it "LOG-1.4: a creature with no toughness dies of that" $ do
    let wisp = card "wisp" Creature 1 0 []
        state = passing FirstMain (board [] []) {stack = [Object A (Spell wisp) Nothing]}
    reports state Pass [Resolving, Entering A wisp 10, Died A 10 wisp NoToughness, GivenPriority A False]

  -- Spec: "`step`"
  -- Why: each step that follows another with nothing else to say.
  it "LOG-1.3: the steps that only begin" $ do
    let steps now next = reports (passing now (board [] [])) Pass [StepBegun next, GivenPriority A False]
    reports
      (passing Upkeep (board [] [])) {turnNumber = 1}
      Pass
      [StepBegun Draw, GivenPriority A False]
    steps Draw FirstMain
    steps CombatDamage EndCombat
    steps SecondMain End
    steps DeclareAttackers EndCombat
    reports
      (passing DeclareAttackers (board [] [])) {attacked = True}
      Pass
      [StepBegun DeclareBlockers, Await B Blocks]

  -- Spec: "applying an event whose `player` or `card` disagrees with the state fails."
  -- Why: no move's events are ever refused, so the refusals need their own cases.
  it "LOG-1.1: an event that does not fit is refused" $ do
    let state = board [] []
    replay [Resolving] state `shouldBe` Nothing
    replay [Lost A NoLife, CleanedUp] state {active = (active state) {life = 0}} `shouldBe` Nothing
    mapM_
      (\event -> replay [event] state `shouldBe` Nothing)
      [ Await B Attacks
      , Await A (KeepThen A)
      , TurnBegun 4 A
      , PoolEmptied A
      , Drawn A ogre
      , LandPlayed A ogre 10
      , LandPlayed A ogre 9
      , SpellCast A ogre Nothing
      , ManaSpent A [White]
      , Entering A ogre 9
      , BecameTapped 0
      , Sacrificed A 0 ogre
      , Discarded A ogre
      ]
    replay [Drawn A ogre] state {active = (active state) {library = [card "other" Land 0 0 []]}}
      `shouldBe` Nothing

  -- Spec: "applying an event whose `player` or `card` disagrees with the state fails."
  -- Why: a move's own events name the right player and card, so the wrong ones are made up here.
  it "LOG-1.1: the wrong player or card is refused" $ do
    let spark = Ability [TapSelf] [Damage 1]
        spring = card "spring" Land 0 0 []
        well = spring {abilities = [spark]}
        boon = card "boon" (Instant [Pump 1 1]) 0 0 []
        state = (board [onField 0 well] []) {phase = FirstMain, window = Priority A False}
        resolving held = state {stack = [Object A (Spell held) Nothing]}
        refused from events = replay events from `shouldBe` Nothing
    mapM_
      (refused state . (: []))
      [ Untapped B
      , Drawn B ogre
      , Discarded B ogre
      , LandPlayed B spring 10
      , SpellCast B boon Nothing
      , ManaSpent B []
      , ManaAdded B [White]
      , Activation B 0 well spark Nothing
      , Activation A 0 spring spark Nothing
      , Activation A 0 well (Ability [TapSelf] [Damage 2]) Nothing
      , Lost A NoLife
      , Lost B EmptyLibrary
      , GivenPriority B False
      , GivenPriority A True
      , Await B Attacks
      , Await A Blocks
      , Await B Division
      , Await B Discarding
      , LifeGained A 1
      ]
    refused (resolving ogre) [Resolving, Entering B ogre 10]
    refused (resolving ogre) [Resolving, Entering A spring 10]
    refused (resolving boon) [Resolving, PutInGraveyard B boon]
    refused (resolving boon) [Resolving, ManaAdded B [White]]
    -- The life a resolving object's lifelink gains is its caster's.
    refused (resolving boon) [Resolving, LifeGained B 1]
    -- In combat, only a player with lifelink there gains.
    let linked = (card "nun" Creature 1 1 []) {keywords = Set.singleton Lifelink}
        fought = (board [(onField 0 linked) {combat = Attacking False}] [onField 1 ogre]) {attacked = True}
    replay [LifeGained A 1] fought `shouldNotBe` Nothing
    refused fought [LifeGained B 1]
    -- A choice of legend leaves priority with whoever was due it.
    let crown = (card "crown" Land 0 0 []) {supertypes = Set.singleton Legendary}
        two = (board [onField 0 crown, onField 1 crown] []) {window = Priority A False}
    replay [Await A (KeepThen A)] two `shouldNotBe` Nothing
    refused two [Await A (KeepThen B)]
    -- Once a step has begun, priority is the player's whose turn it is.
    let chosen = two {window = Keeping B}
    replay [StepBegun Upkeep, GivenPriority A False] chosen `shouldNotBe` Nothing
    refused chosen [StepBegun Upkeep, GivenPriority B False]

  -- Spec: "applying the events in order to the state before the move gives the state after it."
  -- Why: the source has left by the time its activation is named.
  it "LOG-1.1: a sacrificed source is remembered until the move ends" $ do
    let spark = Ability [SacrificeSelf] [Damage 1]
        bomb = (card "bomb" Land 0 0 []) {abilities = [spark]}
        state = (board [onField 0 bomb] []) {phase = FirstMain, window = Priority A False}
        aim = Just (AtPlayer B)
        named = Activation A 0 bomb spark aim
    replay [Sacrificed A 0 bomb, named] state `shouldNotBe` Nothing
    replay [Sacrificed A 0 bomb, GivenPriority A False, named] state `shouldBe` Nothing
    replay [Sacrificed A 0 bomb, Await A Attacks, named] state `shouldBe` Nothing
    let waiting = state {stack = [Object B (Spell bomb) Nothing]}
    replay [Sacrificed A 0 bomb, Resolving, named] waiting `shouldNotBe` Nothing

  -- Spec: "the note lasts until cleanup."
  -- Why: only the first-strike step writes it.
  it "LOG-1.1: the regular damage step leaves the first-strike note" $ do
    let state = (board [onField 0 ogre] []) {phase = CombatDamage}
    replay [CombatDealt] state `shouldBe` Just (Right state)

