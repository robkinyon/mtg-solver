-- | Tests of the parts of the game that no clause speaks of.
module GameSpec (gameSpec, creature, instantCard, onField, attacking, board, after, choose') where

import Data.Foldable (for_)
import Data.Containers.ListUtils (nubOrd)
import Data.Either (fromLeft)
import Data.List (genericLength, sort, unfoldr)
import Data.List.NonEmpty (toList)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Document
import Generators
import Instances ()
import Mtg.Card
import Mtg.Events (creatureGame)
import Mtg.Game hiding (aims)
import Mtg.Strategy
import Numeric.Natural (Natural)
import Test.Hspec hiding (after)
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck hiding (Discard)
import TurnGame (Game (..), Side (..), Strategy (..))

gameSpec :: Spec
gameSpec = modifyMaxSuccess (const 2000) $ do
  describe "a card file" cardFile
  describe "the game" rules
  describe "the strategy" strategy

-- | Whether every comparison says what 'compare' does.
agree :: Ord a => a -> a -> Property
agree x y =
  [x == y, x /= y, x < y, x <= y, x > y, x >= y]
    === [order == EQ, order /= EQ, order == LT, order /= GT, order == GT, order /= LT]
    .&&. property (max x y == (if order == GT then x else y))
    .&&. property (min x y == (if order == GT then y else x))
  where
    order = compare x y

-- | Whether '/=' says what '==' does not.
consistent :: Eq a => a -> a -> Property
consistent x y = let same = x == y in (x /= y) === not same

read' :: String -> Either String Catalog
read' = readCatalog . Text.pack

namesOf :: [Toml] -> Either String [String]
namesOf file = map (Text.unpack . cardName) . catalogCards <$> readCatalog (render file)

-- | A card's table from its name, type, mana cost and whatever else.
entry :: String -> String -> String -> [(String, Toml)] -> Toml
entry name kind' cost more = T ([("name", S name), ("type", S kind'), ("mana_cost", S cost)] <> more)

creatureEntry :: String -> String -> Integer -> Integer -> String -> Toml
creatureEntry name cost strong tough colouring =
  entry name "Creature" cost [("power", I strong), ("toughness", I tough), ("colors", S colouring)]

landEntry :: String -> [String] -> String -> Toml
landEntry name adds colouring =
  entry name "Land" "0" $
    ("colors", S colouring)
      : [("ability", L [abilityEntry [T [("tap", Flag True)]] [("add_mana", S add)] | add <- adds])]

abilityEntry :: [Toml] -> [(String, Toml)] -> Toml
abilityEntry price effect = T [("cost", L price), ("effect", L [T effect])]

cardFile :: Spec
cardFile = do
  -- Each pair of neighbours is told apart by one rule of card order, and the
  -- rules after it would often say otherwise.
  it "lists cards in card order" $ do
    let twoLetters = words "GG RG RR BG BR BB UG UR UB UU WG WR WB WU WW"
        ordered =
          [ creatureEntry "total" "3" 0 0 ""
          , creatureEntry "power" "2" 2 1 ""
          , creatureEntry "toughness" "2" 1 2 ""
          ]
            <> [creatureEntry letters letters 1 1 "" | letters <- twoLetters]
            <> [ creatureEntry "generic" "1G" 1 1 ""
               , creatureEntry "more generic" "2" 1 1 ""
               -- A land, then a creature, then an instant that tie so far.
               , landEntry "zz bare" [] ""
               , creatureEntry "not white" "0" 0 0 ""
               , entry "a zap" "Instant" "0" [("effect", L [T [("damage", I 1), ("target", S "any")]]), ("colors", S "")]
               , creatureEntry "white" "0" 0 0 "W"
               ]
            <> [landEntry ('m' : c) [c] "W" | c <- words "G R B U"]
            <> [landEntry ('c' : c) ["W"] c | c <- words "G R B U W"]
            <> [landEntry "two" ["GR"] ""]
        nameIn (T (("name", S name) : _)) = name
        nameIn _ = ""
        -- An instant comes after a creature, but colour is compared later.
        expected = map nameIn ordered
    namesOf (reverse ordered) `shouldBe` Right (swap "a zap" "white" expected)

  it "orders names by character code" $
    namesOf [creatureEntry n "0" 1 1 "" | n <- ["a", "Z", "A"]] `shouldBe` Right ["A", "Z", "a"]

  it "accepts an empty file, default colours, a land with no ability and a number before letters" $ do
    namesOf [] `shouldBe` Right []
    let file =
          [ entry "a b" "Land" "0" []
          , entry "c" "Creature" "0R" [("power", I 20), ("toughness", I 20)]
          , entry "d" "Creature" "12RG" [("power", I 0), ("toughness", I 0), ("colors", S "B")]
          ]
    fmap (map colours . catalogCards) (readCatalog (render file))
      `shouldBe` Right [Set.singleton Black, Set.singleton Red, Set.empty]

  it "reads abilities and effects, cost items and abilities in their order" $ do
    let file =
          "[[card]]\nname = 'x'\ntype = 'Creature'\nmana_cost = '1'\npower = 1\ntoughness = 1\n\
          \[[card.ability]]\ncost = [{sacrifice = true}, {tap = true}, {mana = '1GR'}]\n\
          \effect = [{destroy = true, target = 'creature', nonblack = false}]\n\
          \[[card.ability]]\ncost = [{tap = true}]\neffect = [{pump = [0, 20], target = 'creature'}]\n\
          \[[card.ability]]\ncost = [{sacrifice = true}]\neffect = [{damage = 20, target = 'any'}]\n\
          \[[card.ability]]\ncost = [{tap = true}]\neffect = [{add_mana = 'GR'}]\n"
    fmap (map abilities . catalogCards) (read' file)
      `shouldBe` Right
        [ [ Ability [Mana (ManaCost 1 [Red, Green]), TapSelf, SacrificeSelf] [Destroy False False Nothing]
          , Ability [TapSelf] [AddMana [Red, Green]]
          , Ability [TapSelf] [Pump 0 20]
          , Ability [SacrificeSelf] [Damage 20]
          ]
        ]

  it "puts grants between pumps and destroys, in the order chapter 7 lists them" $ do
    let written = "destroy = true" : reverse grants ++ ["pump = [1, 1]"]
        grants = ["grant = '" <> name <> "'" | name <- ["first_strike", "trample", "indestructible", "hexproof", "deathtouch", "lifelink", "vigilance"]]
        ability effect = "[[card.ability]]\ncost = [{tap = true}]\neffect = [{" <> effect <> ", target = 'creature'}]\n"
        file = "[[card]]\nname = 'x'\ntype = 'Land'\nmana_cost = '0'\n" <> concatMap ability written
    fmap (map abilities . catalogCards) (read' file)
      `shouldBe` Right
        [ map (Ability [TapSelf] . pure) $
            Pump 1 1
              : map Grant [FirstStrike, Trample, Indestructible, Hexproof, Deathtouch, Lifelink, Vigilance]
                ++ [Destroy False False Nothing]
        ]

  it "accepts distinct supertypes on any card" $ do
    let parse names = map supertypes . catalogCards <$> read'
          ("[[card]]\nname='Peak'\ntype='Land'\nmana_cost='0'\nsupertypes=" <> names)
    parse "['Basic','Legendary']" `shouldBe` Right [Set.fromList [Basic, Legendary]]
    parse "['Basic','Basic']" `shouldBe` Left "card 1: repeated supertype"
    parse "['Rare']" `shouldBe` Left "card 1: unknown supertype"
    ( catalogCards
        <$> read' "[[card]]\nname='Bolt'\ntype='Instant'\nmana_cost='R'\nsupertypes=['Legendary']\neffect=[{add_mana='R'}]"
      )
      `shouldBe` Left "card 1: a legendary instant"

  it "accepts distinct creature keywords and rejects unknown or repeated names" $ do
    let parse names = map keywords . catalogCards <$> read'
          ("[[card]]\nname='Guard'\ntype='Creature'\nmana_cost='0'\npower=1\ntoughness=1\nkeywords=" <> names)
    parse "['deathtouch','defender','double_strike','first_strike','flying','hexproof','indestructible','lifelink','needs_companion','reach','trample','vigilance']" `shouldBe` Right [Set.fromList [Deathtouch, Defender, DoubleStrike, FirstStrike, Flying, Hexproof, Indestructible, Lifelink, NeedsCompanion, Reach, Trample, Vigilance]]
    parse "['flying','flying']" `shouldBe` Left "card 1: repeated keyword"
    parse "['unknown']" `shouldBe` Left "card 1: unknown keyword"

  it "reads a discount on a tapped target" $ do
    let source = "[[card]]\nname='Kill'\ntype='Instant'\nmana_cost='2B'\neffect=[{destroy=true,target='creature'}]\n"
    (map discount . catalogCards <$> read' (source <> "discount={target='tapped',generic=3}")) `shouldBe` Right [3]

  it "reads only the grantable keyword names" $ do
    let parse name = map kind . catalogCards <$> read'
          ("[[card]]\nname='Gift'\ntype='Instant'\nmana_cost='0'\neffect=[{grant='" <> name <> "',target='creature'}]")
    parse "first_strike" `shouldBe` Right [Instant [Grant FirstStrike]]
    parse "flying" `shouldBe` Left "card 1: keyword cannot be granted"

  it "refuses a file that is not TOML, or has a key no file has" $ do
    let problem = fromLeft "accepted" . read'
    problem "name\tx" `shouldBe` "the file is not TOML"
    problem "cards = 1" `shouldBe` "the key \"cards\" is not allowed"
    problem "card = 1" `shouldBe` "not a list"
    problem "card = [1]" `shouldBe` "card 1: not a table"

  it "refuses a name that appears twice" $
    namesOf (replicate 2 (landEntry "a" [] "")) `shouldBe` Left "a name appears twice"

  it "holds one to six effects in a list" $ do
    let listing count = namesOf
          [entry "a" "Instant" "0" [("effect", L (replicate count (T [("add_mana", S "R")])))]]
    listing 6 `shouldBe` Right ["a"]
    listing 7 `shouldBe` Left "card 1: more than six effects in a list"

  it "holds at most six items in a cost" $ do
    let costing count = namesOf
          [entry "a" "Land" "0" [("ability", L [abilityEntry (replicate count (T [("tap", Flag True)])) [("add_mana", S "R")]])]]
    costing 6 `shouldBe` Right ["a"]
    costing 7 `shouldBe` Left "card 1: more than six items in a cost"

  it "refuses a list that names two targets" $
    namesOf
      [entry "a" "Instant" "0"
        [("effect", L [T [("damage", I 1), ("target", S "any")], T [("pump", L [I 1, I 1]), ("target", S "creature")]])]]
      `shouldBe` Left "card 1: an effect list names one target"

  it "refuses a list that pumps or grants and also destroys" $
    for_ [("pump", L [I 1, I 1]), ("grant", S "indestructible")] $ \boost ->
      namesOf
        [entry "a" "Instant" "0"
          [("effect", L [T [boost, ("target", S "creature")], T [("destroy", Flag True), ("target", S "creature")]])]]
        `shouldBe` Left "card 1: an effect list cannot both pump or grant and destroy"

  it "refuses a card that breaks a rule, naming it" $ do
    let good = [("name", S "a"), ("type", S "Creature"), ("mana_cost", S "0"), ("power", I 1), ("toughness", I 1)]
        with key value = T (filter ((/= key) . fst) good <> [(key, value)])
        without key = T (filter ((/= key) . fst) good)
        ability' price effect = with "ability" (L [abilityEntry price effect])
        tapping = [T [("tap", Flag True)]]
        add = [("add_mana", S "R")]
        spell effects = entry "a" "Instant" "0" [("effect", L (map T effects))]
        bad =
          [ with "name" (S "")
          , with "name" (S "a,b")
          , with "name" (S "a=b")
          , with "name" (I 1)
          , without "name"
          , without "type"
          , without "mana_cost"
          , without "power"
          , without "toughness"
          , with "type" (S "Spell")
          , with "mana_cost" (S "")
          , with "mana_cost" (S "R1")
          , with "mana_cost" (S "1X")
          , with "mana_cost" (S "10000G")
          , with "mana_cost" (I 0)
          , with "colors" (S "0")
          , with "power" (I 21)
          , with "power" (I (-1))
          , with "power" (S "1")
          , with "toughness" (I 21)
          , with "effect" (L [])
          , with "extra" (I 1)
          , with "ability" (I 1)
          , with "ability" (L [I 1])
          , entry "a" "Land" "1" []
          , entry "a" "Land" "0" [("power", I 0)]
          , entry "a" "Instant" "0" []
          , spell []
          , entry "a" "Instant" "0" [("effect", L [I 1])]
          , ability' [] add
          , ability' [T [("mana", S "R")]] add
          , ability' [T [("tap", Flag False)]] add
          , ability' [T [("sacrifice", I 1)]] add
          , ability' [T [("tap", Flag True), ("sacrifice", Flag True)]] add
          , ability' [T []] add
          , ability' [I 1] add
          , ability' [T [("mana", S "x")], T [("tap", Flag True)]] add
          , ability' tapping []
          , ability' tapping [("add_mana", S "")]
          , ability' tapping [("add_mana", S (replicate 21 'R'))]
          , ability' tapping [("add_mana", S "R"), ("target", S "any")]
          , ability' tapping [("damage", I 0), ("target", S "any")]
          , ability' tapping [("damage", I 21), ("target", S "any")]
          , ability' tapping [("damage", I 1)]
          , ability' tapping [("damage", I 1), ("target", S "creature")]
          , ability' tapping [("damage", I 1), ("target", S "any"), ("extra", I 1)]
          , ability' tapping [("pump", L [I 1]), ("target", S "creature")]
          , ability' tapping [("pump", L [I 0, I 0]), ("target", S "creature")]
          , ability' tapping [("pump", L [I 1, I 21]), ("target", S "creature")]
          , ability' tapping [("pump", L [I 21, I 1]), ("target", S "creature")]
          , ability' tapping [("pump", I 1), ("target", S "creature")]
          , ability' tapping [("pump", L [I 1, I 1]), ("target", S "any")]
          , ability' tapping [("pump", L [I 1, I 1]), ("target", S "creature"), ("extra", I 1)]
          , ability' tapping [("destroy", Flag False), ("target", S "creature")]
          , ability' tapping [("destroy", Flag True), ("target", S "any")]
          , ability' tapping [("destroy", Flag True), ("target", S "creature"), ("nonblack", I 1)]
          , ability' tapping [("destroy", Flag True), ("target", S "creature"), ("extra", I 1)]
          , with "ability" (L [T [("cost", L tapping)]])
          , with "ability" (L [T [("effect", L [T add])]])
          , with "ability" (L [T [("cost", L tapping), ("effect", L [T add]), ("extra", I 1)]])
          ]
    map (\card -> fromLeft "accepted" (namesOf [landEntry "ok" [] "", card])) bad
      `shouldBe` map
        ("card 2: " <>)
        ["not a name", "not a name", "not a name", "not a string", "the key \"name\" is missing",
        "the key \"type\" is missing", "the key \"mana_cost\" is missing",
        "the key \"power\" is missing", "the key \"toughness\" is missing", "not a type",
        "not a mana cost", "not colour letters", "not colour letters", "a cost is at most 10000", "not a string",
        "not colour letters", "not a number from 0 to 20", "not a number from 0 to 20",
        "not a number from 0 to 20", "not a number from 0 to 20",
        "the key \"effect\" is not allowed", "the key \"extra\" is not allowed", "not a list",
        "not a table", "a land with a mana cost", "the key \"power\" is not allowed",
        "the key \"effect\" is missing", "empty effect list",
        "not a table", "an ability that neither taps nor sacrifices",
        "an ability that neither taps nor sacrifices", "not true", "not true or false",
        "not a cost", "not a cost", "not a table", "not colour letters", "not an effect",
        "not 1 to 20 letters", "not 1 to 20 letters", "the key \"target\" is not allowed",
        "not a number from 1 to 20", "not a number from 1 to 20", "the key \"target\" is missing",
        "not a target", "the key \"extra\" is not allowed", "not a power and a toughness",
        "a power and a toughness of 0", "not a number from 0 to 20", "not a number from 0 to 20", "not a list", "not a target",
        "the key \"extra\" is not allowed", "not true", "not a target", "not true or false",
        "the key \"extra\" is not allowed", "the key \"effect\" is missing",
        "the key \"cost\" is missing", "the key \"extra\" is not allowed"
        ]
    namesOf [T good] `shouldBe` Right ["a"]
  where
    swap a b = map (\name -> if name == a then b else if name == b then a else name)

rules :: Spec
rules = do
  let traits = [Deathtouch, Defender, DoubleStrike, FirstStrike, Flying, Hexproof, Indestructible, Lifelink, NeedsCompanion, Reach, Trample, Vigilance]
  let each = [AddMana [Red], Damage 1, Pump 1 1, Grant Flying, Destroy False False Nothing]
  prop "compares keywords, colours, costs, cards, permanents' states and targets consistently" $
    forAll (vectorOf 2 anyCard) $ \case
      [a, b] ->
        conjoin
          [ agree a b
          , agree (kind a) (kind b)
          , agree (manaCost a) (manaCost b)
          , conjoin [agree x y | x <- traits, y <- traits]
          , conjoin [agree x y | x <- [Basic, Legendary], y <- [Basic, Legendary]]
          , conjoin [agree x y | x <- everyColour, y <- everyColour]
          , conjoin [agree x y | x <- abilities a, y <- abilities b]
          , conjoin [agree x y | Ability p _ <- abilities a, Ability q _ <- abilities b, x <- p, y <- q]
          , conjoin [agree x y | Ability _ x <- abilities a, Ability _ y <- abilities b]
          , conjoin [agree x y | Ability _ xs <- abilities a, Ability _ ys <- abilities b, x <- xs, y <- ys]
          , conjoin [agree x y | x <- each, y <- each]
          , conjoin [agree x y | x <- [Unknown, Known a], y <- [Unknown, Known b]]
          , conjoin [agree x y | x <- phases, y <- phases]
          , conjoin [agree x y | x <- combats, y <- combats]
          , conjoin [(x /= y) =/= (x == y) | x <- aims, y <- aims] -- targets have no order
          ]
      _ -> property False

  prop "tells states, views and moves apart" $
    forAll (vectorOf 2 states) $ \case
      [a, b] ->
        conjoin
          [ consistent a b
          , consistent (active a) (active b)
          , consistent (window a) (window b)
          , conjoin [consistent x y | x <- stack a, y <- stack b]
          , conjoin [consistent (thing x) (thing y) | x <- stack a, y <- stack b]
          , conjoin [consistent x y | x <- battlefield (active a), y <- battlefield (active b)]
          , consistent (view creatureGame a) (view creatureGame b)
          , conjoin [consistent x y | x <- moves a, y <- moves b]
          ]
      _ -> property False

  prop "lists a deck in card order, however its entries are written" $
    forAll matchups $ \(catalog, entries, _) ->
      fmap cards (deck catalog entries)
        === Right
          ( sort
              [ card
              | (name, copies) <- entries
              , card <- catalogCards catalog
              , cardName card == name
              , _ <- [1 .. copies]
              ]
          )

  it "rejects a name no card has, one that appears twice and too many cards" $ do
    let file = [landEntry "a" ["R"] "", landEntry "b" ["G"] ""]
        problem entries = do
          catalog <- readCatalog (render file)
          either Right (const (Left "accepted")) (deck catalog entries)
        copies name number' = (Text.pack name, number')
    problem [copies "c" 0] `shouldBe` Right "no card is named \"c\""
    problem [copies "a" 0, copies "a" 0] `shouldBe` Right "a name appears twice"
    problem [copies "a" maxCards, copies "b" 1] `shouldBe` Right "counts total more than 10000"
    problem [copies "a" maxCards] `shouldBe` Left "accepted"

  it "starts in the upkeep of turn 1, the opener with priority" $
    let state = deal B [] []
     in (turnNumber state, phase state == Upkeep, activeSide state, window state == Priority B False, entered state)
          `shouldBe` (1, True, B, True, 0)

  prop "deals 7 cards, or the whole library if it holds fewer" $
    forAll (listOf anyCard) $ \libraryA ->
      forAll (listOf anyCard) $ \libraryB ->
        let dealt = deal A libraryA libraryB
            check shuffled someone =
              someone === Player 20 (map Known (take 7 shuffled)) (drop 7 shuffled) [] [] [] 1 0
         in check libraryA (active dealt) .&&. check libraryB (inactive dealt)

  it "goes through a turn's steps, each player passing, and skips blocks with no attacker" $ do
    let start = (deal A [] []) {turnNumber = 2, active = emptyPlayer {library = [mountain]}}
        passing state = case window state of
          Priority _ _ -> Pass
          Declaring -> Done
          Keeping _ -> Done
        walk = unfoldr (fmap (\state -> (state, either (const Nothing) Just (apply creatureGame (passing state) state)))) (Just start)
        seen = nubOrd [(phase state, activeSide state == A) | state <- take 40 walk]
    take 11 seen
      `shouldBe` [ (now, True)
                 | now <- [Upkeep, Draw, FirstMain, BeginCombat, DeclareAttackers, EndCombat, SecondMain, End]
                 ]
        <> [(Upkeep, False)]

  it "keeps declare blockers and combat damage when the only attacker leaves" $ do
    let fanatic = (creature "fanatic" 1 1) {abilities = [fling]}
    declared <- after [Attack 0, Done] (attacking [onField 0 fanatic] [])
    sacrificed <- after [Activate 0 fling [] (Just (AtPlayer B))] declared
    count creatureGame sacrificed `shouldSatisfy` (< count creatureGame declared)
    gone <- after [Pass, Pass] sacrificed
    battlefield (active gone) `shouldBe` []
    blocking' <- after [Pass, Pass] gone
    phase blocking' `shouldBe` DeclareBlockers
    damage' <- after [Done, Pass, Pass] blocking'
    phase damage' `shouldBe` CombatDamage

  it "attacks, blocks and deals all combat damage at once" $ do
    let big = creature "big" 3 3
        small = creature "small" 1 1
        state =
          attacking
            [onField 0 big, onField 1 big]
            [onField 2 small, onField 3 big]
    declared <- after [Attack 0, Attack 1, Done] state
    map (\own -> (tapped own, combat own)) (battlefield (active declared))
      `shouldBe` [(True, Attacking False), (True, Attacking False)]
    blocked <- after [Pass, Pass, Block 2 0, Done] declared
    phase blocked `shouldBe` DeclareBlockers
    dealt <- after [Pass, Pass] blocked
    phase dealt `shouldBe` CombatDamage
    life (inactive dealt) `shouldBe` 17
    map number (battlefield (active dealt)) `shouldBe` [0, 1]
    map damage (battlefield (active dealt)) `shouldBe` [1, 0]
    map number (battlefield (inactive dealt)) `shouldBe` [3]
    graveyard (inactive dealt) `shouldBe` [small]
    over <- after [Pass, Pass, Pass, Pass] dealt
    phase over `shouldBe` SecondMain
    map combat (battlefield (active over)) `shouldBe` [Out, Out]

  -- Spec: "A creature that requires a companion neither attacks nor blocks alone."
  -- Why: two such creatures can pair up, including against a single attacker.
  it "KEY-1.11 requires a distinct eligible companion to finish declaring" $ do
    let pack n = onField n ((creature "pack" 3 3) {keywords = Set.singleton NeedsCompanion})
        bear n = onField n (creature "bear" 2 2)
    moves (attacking [pack 0] []) `shouldBe` [Done]
    first <- after [Attack 0] (attacking [pack 0, pack 1] [])
    moves first `shouldBe` [Attack 1]
    both <- after [Attack 1] first
    moves both `shouldBe` [Done]
    alone <- after [Attack 0, Attack 1, Done, Pass, Pass] (attacking [bear 0, bear 1] [pack 2])
    moves alone `shouldBe` [Done]
    forced <- after [Attack 0, Done, Pass, Pass, Block 1 0] (attacking [bear 0] [pack 1, pack 2])
    moves forced `shouldBe` [Block 2 0]
    choose' forced `shouldBe` Block 2 0

  -- Spec: "Only creatures with first strike or double strike as the first damage step begins deal damage in that step. In the second step, creatures deal damage if they had neither ability at the start of the first step or now have double strike."
  -- Why: the blocker dies before striking and only double strike hits the player again.
  it "KEY-1.4 grants priority between damage steps" $ do
    let fight trait = do
          let asp = (creature "asp" 1 1) {keywords = Set.singleton trait}
              start = attacking [onField 0 asp, onField 1 asp] [onField 2 (creature "bear" 1 1)]
          early <- after [Attack 0, Attack 1, Done, Pass, Pass, Block 2 0, Done, Pass, Pass] start
          phase early `shouldBe` EarlyDamage
          battlefield (inactive early) `shouldBe` []
          map damage (battlefield (active early)) `shouldBe` [0, 0]
          life (inactive early) `shouldBe` 19
          late <- after [Pass, Pass] early
          phase late `shouldBe` CombatDamage
          pure (life (inactive late))
    fight FirstStrike `shouldReturn` 19
    fight DoubleStrike `shouldReturn` 18

  it "divides double strike damage afresh among surviving blockers" $ do
    let asp = (creature "asp" 1 3) {keywords = Set.singleton DoubleStrike}
        bear n = onField n (creature "bear" 1 4)
        start = attacking [onField 0 asp] [bear 1, bear 2, bear 3]
    early <- after [Attack 0, Done, Pass, Pass, Block 1 0, Block 2 0, Done, Pass, Pass] start
    choose' early `shouldBe` Assign 1
    late <- after [Assign 1, Pass, Pass] early
    moves late `shouldBe` [Assign 1, Assign 2]
    dealt <- after [Assign 2] late
    map damage (battlefield (inactive dealt)) `shouldBe` [1, 1, 0]
    map damage (battlefield (active dealt)) `shouldBe` [2]

  -- Spec: "A trampling attacker deals the player damage only when every blocker left has been given lethal damage."
  -- Why: deathtouch needs one point per blocker, and the excess is optional.
  it "KEY-1.6 permits trample only after every blocker has lethal damage" $ do
    let beast = (creature "beast" 4 4) {keywords = Set.fromList [Trample, Deathtouch, Lifelink]}
        bear n = onField n (creature "bear" 1 3)
        start = attacking [onField 0 beast] [bear 1, bear 2]
    blocked <- after [Attack 0, Done, Pass, Pass, Block 1 0, Block 2 0, Done, Pass, Pass] start
    first <- after [Assign 1] blocked
    moves first `shouldNotContain` [Done]
    choose' first `shouldBe` Assign 2
    lethal <- after [Assign 2] first
    choose' lethal `shouldBe` Done
    dealt <- after [Done] lethal
    life (inactive dealt) `shouldBe` 18
    life (active dealt) `shouldBe` 24
    excess <- after [Assign 2, Done] lethal
    life (inactive excess) `shouldBe` 19

  it "counts marked damage toward trample across both strike steps" $ do
    let beast = (creature "beast" 2 4) {keywords = Set.fromList [Trample, DoubleStrike]}
        start = attacking [onField 0 beast] [onField 1 (creature "bear" 1 3)]
    late <- after [Attack 0, Done, Pass, Pass, Block 1 0, Done, Pass, Pass,
                   Assign 1, Assign 1, Pass, Pass, Assign 1] start
    choose' late `shouldBe` Done
    dealt <- after [Done] late
    life (inactive dealt) `shouldBe` 19

  -- Spec: "A player's life rises by the damage their lifelink creatures deal."
  -- Why: the blocker saves its controller even though it dies.
  it "KEY-1.7 counts combat damage to creatures and players simultaneously" $ do
    let cat = (creature "cat" 1 1) {keywords = Set.singleton Lifelink}
        start = attacking [onField 0 cat, onField 1 cat] [onField 2 cat]
    dealt <- after [Attack 0, Attack 1, Done, Pass, Pass, Block 2 0, Done, Pass, Pass]
      start {inactive = (inactive start) {life = 1}}
    life (active dealt) `shouldBe` 22
    life (inactive dealt) `shouldBe` 1

  -- Spec: "A creature dealt damage by a creature with deathtouch leaves the battlefield unless it is indestructible."
  -- Why: A blocker with zero power deals no damage, and both creatures strike together.
  it "KEY-1.5 requires positive damage and respects indestructible" $ do
    let asp n = (creature "asp" n 1) {keywords = Set.singleton Deathtouch}
        bear = creature "bear" 1 4
        fight n card = after [Attack 0, Done, Pass, Pass, Block 1 0, Done, Pass, Pass]
          (attacking [onField 0 card] [onField 1 (asp n)])
    killed <- fight 1 bear
    battlefield (active killed) `shouldBe` []
    battlefield (inactive killed) `shouldBe` []
    spared <- fight 0 bear
    map damage (battlefield (active spared)) `shouldBe` [0]
    saved <- fight 1 (bear {keywords = Set.singleton Indestructible})
    map damage (battlefield (active saved)) `shouldBe` [1]

  it "divides an attacker's damage among its blockers as its controller likes" $ do
    let big = creature "big" 3 9
        small = creature "small" 1 2
        state = attacking [onField 0 big] [onField 1 small, onField 2 small]
    blocked <- after [Attack 0, Done, Pass, Pass, Block 1 0, Block 2 0, Done, Pass, Pass] state
    window blocked `shouldBe` Declaring
    moves blocked `shouldBe` [Assign 1, Assign 2]
    some <- after [Assign 1, Assign 2] blocked
    window some `shouldBe` Declaring
    dealt <- after [Assign 1] some
    window dealt `shouldBe` Priority A False
    map number (battlefield (inactive dealt)) `shouldBe` [2]
    map damage (battlefield (inactive dealt)) `shouldBe` [1]
    map damage (battlefield (active dealt)) `shouldBe` [2]

  it "goes on to the next attacker's blockers once one attacker's damage is divided" $ do
    let big = creature "big" 1 9
        small = creature "small" 0 9
        state = attacking [onField 0 big, onField 1 big] [onField n small | n <- [2 .. 5]]
    blocked <-
      after [Attack 0, Attack 1, Done, Pass, Pass, Block 2 0, Block 3 0, Block 4 1, Block 5 1, Done, Pass, Pass] state
    next <- after [Assign 2] blocked
    moves next `shouldBe` [Assign 4, Assign 5]
    choose' next `shouldBe` Assign 4

  it "leaves a blocked attacker blocked when its blocker is gone, and a creature killed stops attacking" $ do
    let big = creature "big" 3 3
        fanatic = (creature "fanatic" 1 1) {abilities = [Ability [SacrificeSelf] [Damage 1]]}
        state = attacking [onField 0 big] [onField 1 fanatic]
    gone <- after [Attack 0, Done, Pass, Pass, Block 1 0, Done, Pass, Activate 1 (Ability [SacrificeSelf] [Damage 1]) [] (Just (AtPermanent 0))] state
    dealt <- after [Pass, Pass, Pass, Pass] gone
    phase dealt `shouldBe` CombatDamage
    life (inactive dealt) `shouldBe` 20
    let lone = attacking [onField 0 (creature "weak" 1 1)] [onField 1 fanatic]
    killed <- after [Attack 0, Done, Pass, Activate 1 (Ability [SacrificeSelf] [Damage 1]) [] (Just (AtPermanent 0)), Pass, Pass] lone
    map combat (battlefield (active killed)) `shouldBe` []

  it "gives the effects of a list one target between them" $ do
    let text = "[[card]]\nname='Trick'\ntype='Instant'\nmana_cost='0'\n"
            <> "effect=[{pump=[0,1],target='creature'},{add_mana='R'},{grant='trample',target='creature'}]"
    [spell] <- either fail (pure . catalogCards) (read' text)
    let own = onField 0 (creature "bear" 2 2)
        start = board [spell] [own] [onField 9 (creature "other" 2 2)]
        cast on = Cast spell [] (Just (AtPermanent on))
    moves start `shouldBe` [cast 0, cast 9, Pass]
    done <- after [cast 0, Pass, Pass] start
    map bonus (battlefield (active done)) `shouldBe` [(0, 1)]
    map (Set.toList . granted) (battlefield (active done)) `shouldBe` [[Trample]]
    map bonus (battlefield (inactive done)) `shouldBe` [(0, 0)]
    pool (active done) `shouldBe` [Red]

  it "does none of a list once its target is gone, and nothing more to what it destroys" $ do
    let source = onField 0 ((creature "source" 1 1) {abilities = [fling]})
        listing effects = (instantCard "list" [] (Damage 1)) {kind = Instant effects}
        spell = listing [Pump 0 1, AddMana [Red]]
        cast card = Cast card [] (Just (AtPermanent 0))
        sacrifice = Activate 0 fling [] (Just (AtPlayer B))
    fizzled <- after [cast spell, sacrifice, Pass, Pass, Pass, Pass] (board [spell] [source] [])
    pool (active fizzled) `shouldBe` []
    let end = listing [Destroy False False Nothing, Pump 1 1]
    ended <- after [cast end, Pass, Pass] (board [end] [source, onField 1 (creature "other" 2 2)] [])
    map number (battlefield (active ended)) `shouldBe` [1]

  it "puts spells on the stack, resolves the last first, and an illegal target does nothing" $ do
    let bear = creature "bear" 2 2
        bolt = instantCard "bolt" [Red] (Damage 3)
        growth = instantCard "growth" [Green] (Pump 3 3)
        start =
          (deal A [] [])
            { phase = FirstMain
            , active = emptyPlayer {hand = [Known bolt, Known bolt], pool = [Red, Red]}
            , inactive = emptyPlayer {hand = [Known growth], pool = [Green], battlefield = [onField 0 bear]}
            , entered = 1
            }
    pumped <- after [Cast bolt [Red] (Just (AtPermanent 0)), Pass, Cast growth [Green] (Just (AtPermanent 0)), Pass, Pass] start
    map (\own -> (strength own, endurance own, damage own)) (battlefield (inactive pumped)) `shouldBe` [(5, 5, 0)]
    survived <- after [Pass, Pass] pumped
    map damage (battlefield (inactive survived)) `shouldBe` [3]
    graveyard (active survived) `shouldBe` [bolt]
    graveyard (inactive survived) `shouldBe` [growth]
    twice <- after [Cast bolt [Red] (Just (AtPermanent 0)), Pass, Pass] survived
    battlefield (inactive twice) `shouldBe` []
    graveyard (inactive twice) `shouldBe` [bear, growth]

  it "destroys, but not a black creature when it must not" $ do
    let black = (creature "black" 1 1) {colours = Set.singleton Black}
        terror = instantCard "terror" [] (Destroy True False Nothing)
        murder = instantCard "murder" [] (Destroy False False Nothing)
        start =
          (deal A [] [])
            { active = emptyPlayer {hand = [Known terror, Known murder]}
            , inactive = emptyPlayer {battlefield = [onField 0 black, onField 1 (creature "white" 1 1)]}
            , entered = 2
            }
    moves start
      `shouldBe` [Cast terror [] (Just (AtPermanent 1)), Cast murder [] (Just (AtPermanent 0)), Cast murder [] (Just (AtPermanent 1)), Pass]
    gone <- after [Cast murder [] (Just (AtPermanent 0)), Pass, Pass] start
    map number (battlefield (inactive gone)) `shouldBe` [1]
    graveyard (inactive gone) `shouldBe` [black]

  it "loses a player at 0 life as soon as a player would receive priority" $ do
    let bolt = instantCard "bolt" [] (Damage 3)
        start = (deal B [] []) {active = emptyPlayer {hand = [Known bolt]}, inactive = emptyPlayer {life = 3}}
    cast <- after [Cast bolt [] (Just (AtPlayer A)), Pass] start
    apply creatureGame Pass cast `shouldBe` Left B
    apply creatureGame Pass start {active = emptyPlayer {life = 0}} `shouldBe` Left A

  it "discards down to seven, then removes damage and bonuses" $ do
    let hurt' = (onField 0 (creature "bear" 2 2)) {damage = 1, bonus = (1, 1)}
        state =
          (deal A [] [])
            { phase = End
            , window = Priority B True
            , active = emptyPlayer {hand = replicate 9 (Known mountain), battlefield = [hurt']}
            , inactive = emptyPlayer {library = [mountain]}
            , entered = 1
            }
    cleaning <- after [Pass] state
    (phase cleaning, window cleaning) `shouldBe` (Cleanup, Declaring)
    moves cleaning `shouldBe` [Discard mountain]
    next <- after [Discard mountain, Discard mountain] cleaning
    (turnNumber next, activeSide next, phase next) `shouldBe` (2, B, Upkeep)
    map (\own -> (damage own, bonus own)) (battlefield (inactive next)) `shouldBe` [(0, (0, 0))]
    length (hand (inactive next)) `shouldBe` 7

  it "does not let a creature new this turn tap for an ability, and numbers each permanent anew" $ do
    let ping = Ability [TapSelf] [Damage 1]
        pinger = (creature "pinger" 1 1) {abilities = [ping]}
        state =
          (deal A [] [])
            { phase = FirstMain
            , active = emptyPlayer {hand = [Known pinger], battlefield = [onField 0 mountain]}
            , entered = 1
            }
    resolved <- after [Cast pinger [] Nothing, Pass, Pass] state
    map number (battlefield (active resolved)) `shouldBe` [0, 1]
    entered resolved `shouldBe` 2
    moves resolved `shouldBe` [Activate 0 (manaAbility Red) [] Nothing, Pass]

  it "pays every part of an ability's cost, however it is made up" $ do
    let free = Ability [] [AddMana [White]]
        dear = Ability [Mana (ManaCost 1 []), Mana (ManaCost 0 [Red])] [AddMana [Green]]
        twice = Ability [TapSelf, TapSelf] [AddMana [Blue]]
        rock = (landCard "rock" []) {abilities = [free, dear, twice]}
        state mana = (deal A [] []) {active = emptyPlayer {battlefield = [onField 0 rock], pool = mana}, entered = 1}
        offered mana = [move | move@Activate {} <- moves (state mana)]
    offered [Red] `shouldBe` [Activate 0 free [] Nothing]
    offered [Blue, Red] `shouldBe` [Activate 0 free [] Nothing, Activate 0 dear [Blue, Red] Nothing]
    paid <- after [Activate 0 dear [Blue, Red] Nothing] (state [Blue, Red, Red])
    pool (active paid) `shouldBe` [Red, Green]

  prop "shows everything but the order of the libraries and the opponent's cards" $
    forAll states $ \state ->
      let me = toMove creatureGame state
          mine = playerOf me state
          theirs = playerOf (if me == A then B else A) state
          seen = view creatureGame state
       in conjoin
            [ map ($ seen) [myLife, theirLife, myLibrary, theirLibrary, seenTurn, myAllowance, myLandsPlayed]
                === [ life mine
                    , life theirs
                    , genericLength (library mine)
                    , genericLength (library theirs)
                    , turnNumber state
                    , allowance mine
                    , landsPlayed mine
                    ]
            , (mySide seen, myTurn seen) === (me, me == activeSide state)
            , (seenPhase seen, seenWindow seen, seenStack seen) === (phase state, window state, stack state)
            , myHand seen === sort (hand mine)
            , theirHand seen === (Unknown <$ hand theirs)
            , map ($ seen) [myBattlefield, theirBattlefield] === [battlefield mine, battlefield theirs]
            , map ($ seen) [myGraveyard, theirGraveyard] === [graveyard mine, graveyard theirs]
            , map ($ seen) [myPool, theirPool] === [pool mine, pool theirs]
            ]

  prop "offers each move once" $
    forAll states $ \state ->
      let offered = map show (moves state)
       in length (nubOrd offered) === length offered

  prop "SAFE-1: no life total is zero while the game goes on" $
    forAll playedGames $ \(PlayedGame _ _ steps) ->
      all (\(_, _, next) -> all ((\l -> l >= 1 && l <= 20) . life) [active next, inactive next]) steps

strategy :: Spec
strategy = do
  prop "only ever means a legal move" $
    forAll (oneof [states, turnStarts, pooled, dividing]) $ \state ->
      forAll (listOf anyCard) $ \known ->
        forAll (elements [ManaCost 0 [], ManaCost 0 [Red]]) $ \held ->
          intent held known (view creatureGame state) `elem` moves state

  modifyMaxSuccess (const 300) $
    prop "only ever means a legal move in a game" $
      forAll playedGames $ \(PlayedGame _ _ steps) ->
        conjoin
          [ property (intent (ManaCost 0 []) [] (view creatureGame state) `elem` moves state)
          | (state, _, _) <- steps
          ]

  it "1: takes the opponent's life to 0, with a spell before an ability" $ do
    let bolt = instantCard "bolt" [] (Damage 3)
        fanatic = (creature "fanatic" 1 1) {abilities = [fling]}
        state hand' = (board hand' [onField 0 fanatic] []) {inactive = emptyPlayer {life = 1}}
    choose' (state [bolt]) `shouldBe` Cast bolt [] (Just (AtPlayer B))
    choose' (state []) `shouldBe` Activate 0 fling [] (Just (AtPlayer B))

  it "discounts only generic mana and only for a tapped target" $ do
    let kill = (instantCard "kill" [Black] (Destroy False False Nothing)) {manaCost = ManaCost 2 [Black], discount = 3}
        bear = creature "bear" 2 2
        initial = board [kill] [] [attacker (onField 1 bear), onField 2 bear]
        state = initial {active = (active initial) {pool = [Black]}, phase = DeclareAttackers}
    choose' state `shouldBe` Cast kill [Black] (Just (AtPermanent 1))
    moves state `shouldNotContain` [Cast kill [Black] (Just (AtPermanent 2))]
    moves initial `shouldNotContain` [Cast kill [] (Just (AtPermanent 1))]

  it "2: answers with an instant, else a sacrifice, at the strongest creature it can kill" $ do
    let zap = instantCard "zap" [] (Damage 2)
        dear = instantCard "dear" [Black, Black] (Destroy False False Nothing)
        fanatic = (creature "fanatic" 1 1) {abilities = [fling]}
        theirs = [attacker (onField 1 (creature "weak" 1 1)), attacker (onField 2 (creature "mid" 2 2)), onField 3 (creature "huge" 9 9)]
        state hand' = (board hand' [onField 0 fanatic] theirs) {window = Priority A False, phase = DeclareAttackers}
    choose' (state [dear, zap]) `shouldBe` Cast zap [] (Just (AtPermanent 2))
    choose' (state []) `shouldBe` Activate 0 fling [] (Just (AtPermanent 1))

  -- Spec: KEY-1.5 and KEY-1.7 "Any damage from it is lethal."
  -- Why: the sacrificed source is gone before damage resolves.
  it "uses deathtouch to clear a larger blocker and gains life from the ability" $ do
    let asp = (creature "asp" 1 1) {abilities = [fling], keywords = Set.fromList [Lifelink, Deathtouch]}
        state = (board [] [onField 0 asp] [onField 1 (creature "bear" 2 2)]) {phase = FirstMain}
        action = Activate 0 fling [] (Just (AtPermanent 1))
    choose' state `shouldBe` action
    result <- after [action, Pass, Pass] state
    battlefield (inactive result) `shouldBe` []
    life (active result) `shouldBe` 21

  -- Spec: SPELL-4.1 "Resolving with an illegal target changes only the stack and, for a spell, its owner's graveyard."
  -- Why: a creature can grow beyond the spell's limit in response.
  it "checks artifact type and current toughness on cast and resolution" $ do
    let kill = instantCard "kill" [] (Destroy False True (Just 2))
        grow = instantCard "grow" [] (Pump 0 1)
        bear = creature "bear" 2 2
        golem = (creature "golem" 2 2) {kind = ArtifactCreature}
        state = board [kill, grow] [] [onField 0 bear, onField 1 golem]
        cast card n = Cast card [] (Just (AtPermanent n))
    moves state `shouldNotContain` [cast kill 1]
    result <- after [cast kill 0, cast grow 0, Pass, Pass, Pass, Pass] state
    map endurance (battlefield (inactive result)) `shouldBe` [3, 2]

  it "3: clears a blocker in its first main phase only if it has an attacker" $ do
    let zap = instantCard "zap" [] (Damage 2)
        theirs = [onField 1 (creature "bear" 2 2)]
        state own = (board [zap] own theirs) {phase = FirstMain}
    choose' (state [onField 0 (creature "bear" 2 2)]) `shouldBe` Cast zap [] (Just (AtPermanent 1))
    choose' (state []) `shouldBe` Pass

  it "finishes clearing a blocker after tapping its only attacker for mana" $ do
    let source = (creature "source" 1 1) {abilities = [manaAbility Red]}
        zap = instantCard "zap" [Red] (Damage 2)
        state = (board [zap] [onField 0 source] [onField 1 (creature "bear" 2 2)]) {phase = FirstMain}
    take 2 (turnMoves state) `shouldBe` [tap 0 Red, Cast zap [Red] (Just (AtPermanent 1))]

  it "4: plays a land for a creature or instant of its deck that could not be paid for" $ do
    intentOf [twoRed] (board [mountain] [onField 0 mountain] []) `shouldBe` PlayLand mountain
    intentOf [oneRed] (board [mountain] [onField 0 mountain] []) `shouldBe` Pass
    intentOf [] (board [mountain] [] []) `shouldBe` Pass
    intentOf [instantCard "rr" [Red, Red] (Damage 1)] (board [mountain] [onField 0 mountain] []) `shouldBe` PlayLand mountain
    intentOf [twoRed] (board [landCard "Barrens" []] [] []) `shouldBe` Pass

  it "4: judges by the untapped lands at every choice" $ do
    let spent = board [mountain] [(onField 0 mountain) {tapped = True}] []
    intentOf [oneRed] spent `shouldBe` PlayLand mountain

  it "4: plays the land that lets most be cast, then matches most letters, then the first" $ do
    -- Pump spells, which no step but the last plays a land for here.
    let first' hand' = intentOf [] (board hand' [] [])
        pump name anyColour letters = (instantCard name letters (Pump 1 1)) {manaCost = ManaCost anyColour letters}
        oneR = pump "r" 0 [Red]
        green = pump "g" 0 [Green]
        twoR = creature' "rr" (ManaCost 0 [Red, Red]) 1
    first' [mountain, forest, taiga, pump "1g" 1 [Green], oneR] `shouldBe` PlayLand taiga
    first' [mountain, forest, green, oneR] `shouldBe` PlayLand forest
    -- One spell that can be cast outweighs any number of matched letters.
    first' [mountain, forest, green, twoR] `shouldBe` PlayLand forest

  it "5: pumps its first attacker, or its first blocker, in the declare blockers step" $ do
    let growth = instantCard "growth" [] (Pump 3 3)
        bear = creature "bear" 2 2
        own = [onField 0 bear, attacker (onField 1 bear), (onField 2 bear) {combat = Blocking 3 0}]
        state side = (board [growth] own [onField 3 bear]) {phase = DeclareBlockers, window = Priority side False}
    choose' (state A) `shouldBe` Cast growth [] (Just (AtPermanent 1))
    choose' (state A) {activeSide = B, active = inactive (state A), inactive = active (state A)}
      `shouldBe` Cast growth [] (Just (AtPermanent 2))

  it "grants lifelink to an attacker for this turn only" $ do
    let gift = instantCard "gift" [] (Grant Lifelink)
        bear = creature "bear" 2 2
        state = (board [gift] [attacker (onField 0 bear)] []) {phase = DeclareBlockers, attacked = True}
        cast = Cast gift [] (Just (AtPermanent 0))
    choose' state `shouldBe` cast
    dealt <- after [cast, Pass, Pass, Pass, Pass] state
    life (active dealt) `shouldBe` 22
    ended <- after [Pass, Pass] (dealt {phase = End})
    map effective (battlefield (inactive ended)) `shouldBe` [Set.empty]

  it "keeps a regular strike when first strike was granted after early damage" $ do
    let gift = instantCard "gift" [] (Grant FirstStrike)
        bear = creature "bear" 2 2
        quick = bear {keywords = Set.singleton FirstStrike}
        state = (board [gift] [attacker (onField 0 quick), attacker (onField 1 bear)] [])
          {phase = DeclareBlockers, attacked = True}
    early <- after [Pass, Pass] state
    life (inactive early) `shouldBe` 18
    late <- after [Cast gift [] (Just (AtPermanent 1)), Pass, Pass, Pass, Pass] early
    life (inactive late) `shouldBe` 16

  it "uses the source's last known traits for an ability already on the stack" $ do
    let ping = Ability [TapSelf] [Damage 1]
        asp = (creature "asp" 1 1) {abilities = [ping, fling]}
        gift = instantCard "gift" [] (Grant Deathtouch)
        bear = creature "bear" 2 2
        state = board [gift] [onField 0 asp, onField 2 asp] [onField 1 bear, onField 3 bear]
    boosted <- after [Activate 2 ping [] (Just (AtPermanent 3)), Activate 0 ping [] (Just (AtPermanent 1)),
                      Cast gift [] (Just (AtPermanent 0)), Pass, Pass] state
    map thing (stack boosted) `shouldBe` [Activated 0 asp [Damage 1], Activated 2 asp [Damage 1]]
    grants boosted `shouldBe` [(0, Deathtouch)]
    gone <- after [Activate 0 fling [] (Just (AtPlayer B)), Pass, Pass, Pass, Pass] boosted
    other <- after [Pass, Pass] gone
    map number (battlefield (inactive other)) `shouldBe` [3]

  it "saves a mana spell for the turn on which it can cast the creature" $ do
    let ritual = instantCard "ritual" [] (AddMana [Red, Red])
        state = board [ritual, twoRed] [] []
    choose' state `shouldBe` Cast ritual [] Nothing
    choose' state {activeSide = B, active = inactive state, inactive = active state} `shouldBe` Pass

  it "6: casts the highest power, then the lowest total cost, then the earliest card, one at a time" $ do
    let big = creature' "big" (ManaCost 2 []) 3
        cheap = creature' "cheap" (ManaCost 0 [Red]) 2
        dear = creature' "dear" (ManaCost 2 []) 2
        early = creature' "a" (ManaCost 0 [Red]) 2
        casts held = [card | Cast card _ _ <- turnMoves (board held [onField n mountain | n <- [0 .. 8]] [])]
    casts [dear, cheap, big] `shouldBe` [big, cheap, dear]
    casts [cheap, early] `shouldBe` [early, cheap]

  it "6: passes over a creature it cannot pay for as well as those before it" $ do
    let big = creature' "big" (ManaCost 0 [Red]) 3
        second = creature' "second" (ManaCost 0 [Red]) 2
        small = creature' "small" (ManaCost 1 []) 1
    turnMoves (board [small, second, big] [onField 0 mountain, onField 1 forest] [])
      `shouldBe` [tap 0 Red, Cast big [Red] Nothing, Pass, Pass, tap 1 Green, Cast small [Green] Nothing, Pass, Pass, Pass]

  it "makes mana so that no creature chosen is left without its own" $ do
    let one = creature' "one" (ManaCost 1 []) 2
        green = creature' "g" (ManaCost 0 [Green]) 1
    take 1 (turnMoves (board [green, one] [onField 0 forest, onField 1 mountain] [])) `shouldBe` [tap 1 Red]

  it "makes letters in the order of the colours, then any, from the earlier of two lands" $ do
    let card = creature' "c" (ManaCost 1 [Red, Green]) 1
    take 4 (turnMoves (board [card] [onField n taiga | n <- [0 .. 2]] []))
      `shouldBe` [tap 0 Red, tap 1 Green, tap 2 Red, Cast card [Red, Red, Green] Nothing]

  it "spends from two mana at once what leaves the other creature payable" $ do
    let both = (landCard "both" []) {abilities = [Ability [TapSelf] [AddMana [Red, Green]]]}
        first' = creature' "first" (ManaCost 1 []) 3
        second = creature' "second" (ManaCost 0 [Red]) 2
    take 2 (turnMoves (board [first', second] [onField 0 both] []))
      `shouldBe` [Activate 0 (Ability [TapSelf] [AddMana [Red, Green]]) [] Nothing, Cast first' [Green] Nothing]

  it "7: burns in the second main phase the strongest creature it can kill, else the opponent" $ do
    let zap = instantCard "zap" [] (Damage 2)
    intentOf [] (board [zap] [] [onField 1 (creature "bear" 2 2)]) `shouldBe` Cast zap [] (Just (AtPermanent 1))
    intentOf [] (board [zap] [] [onField 1 (creature "huge" 9 9)]) `shouldBe` Cast zap [] (Just (AtPlayer B))

  it "passes while its own spell is on top of the stack" $ do
    let zap = instantCard "zap" [] (Damage 2)
    intentOf [] ((board [zap] [] []) {stack = [Object A (Spell zap) (Just (AtPlayer B))]}) `shouldBe` Pass

  it "keeps a held cost payable" $ do
    let state = board [oneRed] [onField 0 mountain] []
    intent (ManaCost 0 [Red]) [] (view creatureGame state) `shouldBe` Pass
    intent (ManaCost 0 []) [] (view creatureGame state) `shouldBe` tap 0 Red

  -- Spec: "Damage never takes an indestructible creature from the battlefield."
  -- Why: Damage remains marked, but zero toughness still puts the creature in the graveyard.
  it "KEY-1.8 retains lethal damage, ignores destruction and still dies at zero toughness" $ do
    let protected tough = (creature "guard" 1 tough) {keywords = Set.singleton Indestructible}
        murder = instantCard "murder" [] (Destroy False False Nothing)
        zap = instantCard "zap" [] (Damage 2)
        start = board [murder, zap] [] [onField 0 (protected 1), onField 1 (protected 0)]
        cast spell = Cast spell [] (Just (AtPermanent 0))
    choose' start `shouldNotBe` cast murder
    hurtGuard <- after [cast zap, Pass, Pass] start
    map damage (battlefield (inactive hurtGuard)) `shouldBe` [2]
    saved <- after [cast murder, Pass, Pass] hurtGuard
    battlefield (inactive saved) `shouldBe` battlefield (inactive hurtGuard)

  -- Spec: "No target of a player's spell or ability is a hexproof creature of the opponent's."
  -- Why: Target legality depends on the controller even when both creatures have the same card.
  it "KEY-1.9 allows only the controller to target a hexproof creature" $ do
    let guard = (creature "guard" 1 1) {keywords = Set.singleton Hexproof}
        murder = instantCard "murder" [] (Destroy False False Nothing)
        start = board [murder] [onField 0 guard] [onField 1 guard]
        cast = Cast murder [] (Just (AtPermanent 0))
    moves start `shouldBe` [cast, Pass]
    choose' start `shouldBe` Pass
    gone <- after [cast, Pass, Pass] start
    graveyard (active gone) `shouldContain` [guard]

  it "keeps defenders home and declares a vigilant attacker only once" $ do
    let guardWith trait = (creature "guard" 1 1) {keywords = Set.singleton trait}
        state = (board [] [onField 0 (guardWith Defender), onField 1 (guardWith Vigilance)] [])
          {phase = DeclareAttackers, window = Declaring}
    moves state `shouldBe` [Attack 1, Done]
    next <- after [Attack 1] state
    count creatureGame next `shouldSatisfy` (< count creatureGame state)
    map tapped (battlefield (active next)) `shouldBe` [False, False]
    moves next `shouldBe` [Done]

  -- Spec: "After state-based actions no player controls two legendary permanents of one name."
  -- Why: a duplicate may be cast; its controller chooses which one remains, even with indestructible.
  it "KEY-1.10 keeps one legend per player and skips a duplicate cast" $ do
    let hero = (creature "hero" 2 2) {supertypes = Set.singleton Legendary, keywords = Set.singleton Indestructible}
        start = board [hero] [onField 0 hero] [onField 1 hero]
    intentOf [] (board [hero, hero] [] []) `shouldBe` Cast hero [] Nothing
    let shrine = (landCard "shrine" [Red]) {supertypes = Set.singleton Legendary}
    intentOf [instantCard "rr" [Red, Red] (Damage 1)] (board [shrine] [onField 0 shrine] []) `shouldBe` Pass
    choose' start `shouldBe` Pass
    choosing <- after [Cast hero [] Nothing, Pass, Pass] start
    moves choosing `shouldBe` [Keep 0, Keep 20]
    choose' choosing `shouldBe` Keep 20
    next <- after [Keep 20] choosing
    count creatureGame next `shouldSatisfy` (< count creatureGame choosing)
    window next `shouldBe` Priority A False
    map number (battlefield (active next)) `shouldBe` [20]
    map number (battlefield (inactive next)) `shouldBe` [1]
    graveyard (active next) `shouldBe` [hero]

  it "pairs flyers only with creatures that have flying or reach" $ do
    let flyer = (creature "flyer" 4 4) {keywords = Set.singleton Flying}
        bear = creature "bear" 2 2
        state blocker = (board [] [attacker (onField 0 flyer), attacker (onField 1 bear)] [onField 2 blocker])
          {phase = DeclareBlockers, window = Declaring}
    moves (state bear) `shouldBe` [Block 2 1, Done]
    choose' (state bear) `shouldBe` Block 2 1
    choose' (state flyer) `shouldBe` Block 2 0
    choose' (state (bear {keywords = Set.singleton Reach})) `shouldBe` Block 2 0

  it "attacks with everything, blocks in card order one each and discards the last card" $ do
    let big = creature "big" 3 3
        small = creature "small" 1 1
        declaring now own theirs = (board [] own theirs) {phase = now, window = Declaring}
    intentOf [] (declaring Cleanup [] []) `shouldBe` Done
    choose' (declaring DeclareAttackers [onField 0 small, onField 1 big] []) `shouldBe` Attack 1
    let blocks =
          declaring DeclareBlockers [attacker (onField 0 small), attacker (onField 1 big)] [onField 2 small, onField 3 big]
    choose' blocks `shouldBe` Block 3 1
    fmap choose' (apply creatureGame (Block 3 1) blocks) `shouldBe` Right (Block 2 0)
    choose' ((board [big, small] [] []) {phase = Cleanup, window = Declaring, active = emptyPlayer {hand = replicate 8 (Known big) <> [Known small]}})
      `shouldBe` Discard small
  it "counts a creature that needs a companion as an attacker only beside another" $ do
    let zap = instantCard "zap" [] (Damage 2)
        shy = (creature "shy" 2 2) {keywords = Set.singleton NeedsCompanion}
        state own = (board [zap] own [onField 9 (creature "bear" 2 2)]) {phase = FirstMain}
    choose' (state [onField 0 shy]) `shouldBe` Pass
    choose' (state [onField 0 shy, onField 1 shy]) `shouldBe` Cast zap [] (Just (AtPermanent 9))

  it "blocks with two that need a companion, or with others instead of a lone one" $ do
    -- Before the bear in card order.
    let shy = (creature "ally" 2 2) {keywords = Set.singleton NeedsCompanion}
        bear = creature "bear" 2 2
        state own =
          (board [] [attacker (onField 0 bear)] own) {phase = DeclareBlockers, window = Declaring}
    let pair = state [onField 1 shy, onField 2 shy]
    choose' pair `shouldBe` Block 1 0
    -- Asked directly: the second block is then the only legal move.
    fmap (intentOf []) (apply creatureGame (Block 1 0) pair) `shouldBe` Right (Block 2 0)
    intentOf [] (state [onField 1 shy]) `shouldBe` Done
    choose' (state [onField 1 shy, onField 2 bear]) `shouldBe` Block 2 0

  it "blocks a double striker ahead of a creature with more power" $ do
    let twice = (creature "twice" 2 2) {keywords = Set.singleton DoubleStrike}
        big = creature "big" 3 3
        state =
          (board [] [attacker (onField 0 big), attacker (onField 1 twice)] [onField 2 big])
            {phase = DeclareBlockers, window = Declaring}
    choose' state `shouldBe` Block 2 1

  it "aims a mana spell that does more as the rest of it asks" $ do
    let ritual effect = (instantCard "ritual" [] effect) {kind = Instant [effect, AddMana [Red, Red]]}
        cast effect own theirs = choose' (board [ritual effect, twoRed] own theirs)
        aimedAt effect = Cast (ritual effect) [] . Just
        bear = creature "bear" 2 2
        kill = Destroy False False Nothing
    cast kill [] [onField 1 bear] `shouldBe` aimedAt kill (AtPermanent 1)
    cast (Damage 1) [] [] `shouldBe` aimedAt (Damage 1) (AtPlayer B)
    cast (Pump 1 1) [onField 0 bear] [] `shouldBe` aimedAt (Pump 1 1) (AtPermanent 0)

  it "aims a mana spell only where it cannot help the opponent" $ do
    let spark effect = (instantCard "spark" [] effect) {kind = Instant [effect, AddMana [Red, Red]], manaCost = ManaCost 1 [], discount = 1}
        cast effect = choose' (board [spark effect, twoRed] [] [(onField 1 (creature "bear" 2 2)) {tapped = True}])
    cast (Damage 1) `shouldBe` Cast (spark (Damage 1)) [] (Just (AtPermanent 1))
    cast (Grant Lifelink) `shouldBe` Pass

  it "keeps a tapped legend when every copy is tapped, past other permanents" $ do
    let shrine = (landCard "shrine" []) {supertypes = Set.singleton Legendary}
        spent n = (onField n shrine) {tapped = True}
        state = (board [] [onField 0 mountain, spent 1, spent 2] []) {window = Keeping A}
    choose' state `shouldBe` Keep 2

  it "replaces a legendary land only when the one controlled is tapped" $ do
    let shrine = (landCard "shrine" [Red]) {supertypes = Set.singleton Legendary}
        goblin = creature' "goblin" (ManaCost 0 [Red]) 1
        position field = board [shrine, goblin] [field] []
    intentOf [] (position ((onField 0 shrine) {tapped = True})) `shouldBe` PlayLand shrine

  it "hands priority over before each damage step is followed" $ do
    let early = onField 0 ((creature "quick" 1 9) {keywords = Set.singleton FirstStrike})
    first <- after [Attack 0, Done, Pass, Pass, Block 1 0, Done, Pass, Pass] (attacking [early] [onField 1 (creature "slow" 1 9)])
    phase first `shouldBe` EarlyDamage
    passed <- after [Pass] first
    (phase passed, toMove creatureGame passed) `shouldBe` (EarlyDamage, B)

  -- The blocker did not strike in the first step, so it strikes in the second.
  it "lets a blocker granted first strike between steps still hit" $ do
    let early = onField 0 ((creature "quick" 1 9) {keywords = Set.singleton FirstStrike})
        quicken = instantCard "quicken" [] (Grant FirstStrike)
        start = attacking [early] [onField 1 (creature "slow" 3 9)]
        held = start {inactive = (inactive start) {hand = [Known quicken]}}
    done <-
      after
        [Attack 0, Done, Pass, Pass, Block 1 0, Done, Pass, Pass, Pass, Cast quicken [] (Just (AtPermanent 1)), Pass, Pass, Pass, Pass]
        held
    map damage (battlefield (active done)) `shouldBe` [3]

  it "keeps a granted keyword through a later pump" $ do
    let charge = instantCard "charge" [] (Grant Trample)
        swell = instantCard "swell" [] (Pump 1 1)
        aim = Just (AtPermanent 0)
    grown <- after [Cast charge [] aim, Pass, Pass, Cast swell [] aim, Pass, Pass] (board [charge, swell] [onField 0 (creature "bear" 2 2)] [])
    map granted (battlefield (active grown)) `shouldBe` [Set.singleton Trample]

  it "does nothing with a spell whose target has since gained hexproof" $ do
    let spark = instantCard "spark" [] (Damage 1)
        veil = instantCard "veil" [] (Grant Hexproof)
        start = board [spark] [] [onField 1 (creature "bear" 2 2)]
        held = start {inactive = (inactive start) {hand = [Known veil]}}
        aim = Just (AtPermanent 1)
    done <- after [Cast spark [] aim, Pass, Cast veil [] aim, Pass, Pass, Pass, Pass] held
    map damage (battlefield (inactive done)) `shouldBe` [0]

  it "destroys with a limited spell unless the creature has grown past it" $ do
    let fell = instantCard "fell" [] (Destroy False False (Just 2))
        swell = instantCard "swell" [] (Pump 0 1)
        start = board [fell, swell] [onField 0 (creature "bear" 2 2)] []
        aim = Just (AtPermanent 0)
    died <- after [Cast fell [] aim, Pass, Pass] start
    map number (battlefield (active died)) `shouldBe` []
    lived <- after [Cast fell [] aim, Cast swell [] aim, Pass, Pass, Pass, Pass] start
    map number (battlefield (active lived)) `shouldBe` [0]

  it "offers a destroy in a list, and resolves it, with its restrictions" $
    for_ [id, reverse] $ \order -> do
      let listed = order [Destroy False False (Just 2), AddMana [Red]]
          kill = (instantCard "kill" [Red] (Damage 1)) {kind = Instant listed, manaCost = ManaCost 1 [Red], discount = 1}
          grow = instantCard "grow" [] (Pump 0 1)
          small = (onField 0 (creature "bear" 2 2)) {tapped = True}
          big = (onField 1 (creature "ox" 3 3)) {tapped = True}
          initial = board [kill, grow] [] [small, big]
          state = initial {active = (active initial) {pool = [Red]}}
          aimed = Cast kill [Red] (Just (AtPermanent 0))
          left next = (map number (battlefield (inactive next)), pool (active next))
      moves state `shouldNotContain` [Cast kill [Red] (Just (AtPermanent 1))]
      done <- after [aimed, Pass, Pass] state
      left done `shouldBe` ([1], [Red])
      saved <- after [aimed, Cast grow [] (Just (AtPermanent 0)), Pass, Pass, Pass, Pass] state
      left saved `shouldBe` ([0, 1], [])

  it "adds a resolving spell's mana beside what the pool holds" $ do
    let spark = (instantCard "spark" [] (Damage 1)) {kind = Instant [AddMana [Red], Damage 1]}
        initial = board [spark] [] []
    done <- after [Cast spark [] (Just (AtPlayer B)), Pass, Pass] initial {active = (active initial) {pool = [Green]}}
    (life (inactive done), sort (pool (active done))) `shouldBe` (19, sort [Red, Green])

  it "discounts an instant only against a tapped creature" $ do
    let zap = (instantCard "zap" [Red] (Damage 1)) {manaCost = ManaCost 1 [Red], discount = 1}
        bear = onField 1 (creature "bear" 2 2)
        price aim there = generic (castingCost [there] zap (Just aim))
    price (AtPermanent 1) bear {tapped = True} `shouldBe` 0
    price (AtPermanent 1) bear `shouldBe` 1
    price (AtPlayer B) bear {tapped = True} `shouldBe` 1

  it "keeps the newest untapped of three legends" $ do
    let shrine = (landCard "shrine" []) {supertypes = Set.singleton Legendary}
        state = (board [] [onField 0 shrine, onField 1 shrine, (onField 2 shrine) {tapped = True}] []) {window = Keeping A}
    choose' state `shouldBe` Keep 1

  it "has nothing to keep without two legends of a name" $ do
    let state = board [] [] []
        keeping = state {window = Keeping A}
    toMove creatureGame keeping `shouldBe` A
    moves keeping `shouldBe` [Done]
    intentOf [] keeping `shouldBe` Done
    fmap moves (apply creatureGame (Keep 0) state) `shouldBe` Right (moves state)

  where
    twoRed = creature' "rr" (ManaCost 0 [Red, Red]) 1
    oneRed = creature' "r" (ManaCost 0 [Red]) 1
    forest = landCard "Forest" [Green]
    taiga = landCard "Taiga" [Red, Green]
    attacker own = own {tapped = True, combat = Attacking False}
    intentOf known state = intent (ManaCost 0 []) known (view creatureGame state)
    -- The moves of A's strategy, B passing, until A passes with nothing on the stack.
    turnMoves state
      | toMove creatureGame state == B = Pass : follow Pass
      | otherwise = case choose' state of
          Pass | null (stack state) -> [Pass]
          move -> move : follow move
      where
        follow move = either (const []) turnMoves (apply creatureGame move state)

-- A's second main phase, A with priority.
board :: [Card] -> [Permanent] -> [Permanent] -> State
board held own theirs =
  (deal A [] [])
    { turnNumber = 3
    , phase = SecondMain
    , active = emptyPlayer {hand = map Known held, battlefield = own}
    , inactive = emptyPlayer {battlefield = theirs}
    , entered = 20
    }

emptyPlayer :: Player
emptyPlayer = Player 20 [] [] [] [] [] 1 0

mountain :: Card
mountain = landCard "Mountain" [Red]

manaAbility :: Colour -> Ability
manaAbility colour = Ability [TapSelf] [AddMana [colour]]

-- | Tapping the land of that number for a mana of that colour.
tap :: Natural -> Colour -> Move
tap source colour = Activate source (manaAbility colour) [] Nothing

landCard :: String -> [Colour] -> Card
landCard name made = Card (Text.pack name) Land (ManaCost 0 []) (map manaAbility made) 0 0 Set.empty Set.empty Set.empty 0

creature' :: String -> ManaCost -> Natural -> Card
creature' name cost strong = Card (Text.pack name) Creature cost [] strong 1 Set.empty Set.empty Set.empty 0

-- | A free creature of that power and toughness.
creature :: String -> Natural -> Natural -> Card
creature name strong tough = Card (Text.pack name) Creature (ManaCost 0 []) [] strong tough Set.empty Set.empty Set.empty 0

instantCard :: String -> [Colour] -> Effect -> Card
instantCard name letters effect = Card (Text.pack name) (Instant [effect]) (ManaCost 0 letters) [] 0 0 Set.empty Set.empty Set.empty 0

onField :: Natural -> Card -> Permanent
onField n card = Permanent n card False True 0 (0, 0) Set.empty False Out

-- | A's declare attackers step, A to declare.
attacking :: [Permanent] -> [Permanent] -> State
attacking own theirs =
  (deal A [] [])
    { phase = DeclareAttackers
    , window = Declaring
    , active = emptyPlayer {battlefield = own}
    , inactive = emptyPlayer {battlefield = theirs}
    , entered = 10
    }

fling :: Ability
fling = Ability [SacrificeSelf] [Damage 1]

combats :: [Combat]
combats = [Out, Attacking False, Attacking True, Blocking 0 0, Blocking 0 1]

aims :: [Target]
aims = [AtPlayer A, AtPlayer B, AtPermanent 0, AtPermanent 1]

moves :: State -> [Move]
moves = toList . legalMoves creatureGame

-- | The state after these moves, each of which must be legal.
after :: [Move] -> State -> IO State
after [] state = pure state
after (move : more) state = do
  moves state `shouldContain` [move]
  case apply creatureGame move state of
    Left _ -> fail ("the game ended at " <> show move)
    Right next -> after more next

-- | The move the greedy strategy makes.
choose' :: State -> Move
choose' state = case greedy [] of
  Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)
