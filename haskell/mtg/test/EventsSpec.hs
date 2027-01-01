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
import TurnGame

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

  -- Spec: "applying an event whose `player` or `card` disagrees with the state fails."
  -- Why: no move's events are ever refused, so the refusals need their own cases.
  it "LOG-1.1: an event that does not fit is refused" $ do
    let state = board [] []
    replay [Resolving] state `shouldBe` Nothing
    replay [Lost A NoLife, CleanedUp] state `shouldBe` Nothing
