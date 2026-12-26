-- | Tests of the parts of the game that no clause speaks of.
module GameSpec (gameSpec) where

import Data.Containers.ListUtils (nubOrd)
import Data.Either (fromLeft)
import Data.List (delete, genericLength, sort, unfoldr)
import Data.List.NonEmpty (toList)
import Data.Set qualified as Set
import Data.Text qualified as Text
import Generators
import Instances ()
import Mtg.Card
import Mtg.Game
import Mtg.Strategy
import Numeric.Natural (Natural)
import Test.Hspec
import Test.Hspec.QuickCheck (modifyMaxSuccess, prop)
import Test.QuickCheck
import TurnGame (Game (..), Side (..), Strategy (..), other, step)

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

-- | The line of a card, from its fields separated by spaces, after its name.
line :: String -> String -> Text.Text
line name fields = Text.pack (name <> concatMap ('\t' :) (words fields))

namesOf :: [Text.Text] -> Either String [String]
namesOf rows = map (Text.unpack . cardName) . catalogCards <$> readCatalog (cardText rows)

cardFile :: Spec
cardFile = do
  -- Each pair of neighbours is told apart by one rule of card order, and the
  -- rules after it would often say otherwise.
  it "lists cards in card order" $ do
    let creature name costField power toughness colors =
          line name (unwords ["Creature", costField, "0", power, toughness, colors])
        inFile name made colors = line name (unwords ["Land", "0", made, "0", "0", colors])
        twoLetters =
          words "GG RG RR BG BR BB UG UR UB UU WG WR WB WU WW"
        ordered =
          [ creature "total" "3" "0" "0" "0"
          , creature "power" "2" "2" "1" "0"
          , creature "toughness" "2" "1" "2" "0"
          ]
            <> [creature letters letters "1" "1" "0" | letters <- twoLetters]
            <> [ creature "generic" "1G" "1" "1" "0"
               , creature "more generic" "2" "1" "1" "0"
               -- A land before a creature that ties with it so far.
               , line "zz bare" "Land 0 0 0 0 0"
               , creature "not white" "0" "0" "0" "0"
               , creature "white" "0" "0" "0" "W"
               ]
            <> [inFile ('m' : c) c "W" | c <- words "G R B U"]
            <> [inFile ('c' : c) "W" c | c <- words "G R B U W"]
            <> [inFile "two" "GR" "0"]
        expected =
          [name | row <- ordered, let name = Text.unpack (Text.takeWhile (/= '\t') row)]
    namesOf (reverse ordered) `shouldBe` Right expected

  it "orders names by character code" $
    namesOf [line n "Creature 0 0 1 1 0" | n <- ["a", "Z", "A"]] `shouldBe` Right ["A", "Z", "a"]

  it "accepts empty lines, a land with no mana ability and a number before letters" $ do
    namesOf [Text.empty, line "a b" "Land 0 RR 0 0 0", line "c" "Land 0 0 0 0 0", Text.empty]
      `shouldBe` Right ["c", "a b"]
    namesOf [line "x" "Creature 0R 0 20 20 RG", line "y" "Creature 12 0 0 1 0"]
      `shouldBe` Right ["y", "x"]

  it "refuses a file without the header" $
    mapM_
      (\text -> fromLeft "accepted" (readCatalog text) `shouldBe` "the first line is not the header")
      [Text.empty, line "a" "Land 0 R 0 0 0"]

  it "refuses a name that appears twice" $
    namesOf (replicate 2 (line "a" "Land 0 R 0 0 0"))
      `shouldBe` Left "a name appears twice"

  it "refuses a line that breaks a rule, naming it" $ do
    let bad =
          [ line "" "Land 0 R 0 0 0"
          , line "a,b" "Land 0 R 0 0 0"
          , line "a=b" "Land 0 R 0 0 0"
          , line "a" "Spell 0 0 0 0 0"
          , line "a" "Land 1 R 0 0 0"
          , line "a" "Land R R 0 0 0"
          , line "a" "Land 0 R 1 0 0"
          , line "a" "Land 0 R 0 1 0"
          , line "a" "Creature 0 0 20 0 0"
          , line "a" "Creature 10000G 0 1 1 0"
          , line "a" "Creature 0 R 0 0 0"
          , line "a" "Creature R1 0 0 0 0"
          , line "a" "Creature 1X 0 0 0 0"
          , line "a" "Creature r 0 0 0 0"
          , line "a" "Creature 0 0 21 0 0"
          , line "a" "Creature 0 0 0 21 0"
          , line "a" "Creature 0 0 -1 0 0"
          , line "a" "Creature 0 0 1.5 0 0"
          , line "a" "Creature 0 0 0 0 C"
          , line "a" "Creature 0 0 0 0 00"
          , line "a" "Creature 0 0 0 0"
          , line "a" "Creature 0 0 0 0 0 0"
          , line "a" "Creature 0 0 0 0 0" <> Text.pack "\r"
          ]
            -- An empty field.
            <> [ Text.intercalate (Text.pack "\t") (map Text.pack ([name, "Creature"] <> fields))
               | place <- [0 .. 4]
               , let fields = [if i == place then "" else "0" | i <- [0 .. 4 :: Int]]
                     name = "a"
               ]
    mapM_
      (\row -> (row, namesOf [Text.empty, row]) `shouldBe` (row, Left "line 3 is not a card"))
      bad

rules :: Spec
rules = do
  prop "compares colours, kinds, costs, hands and cards consistently" $
    forAll (vectorOf 2 fileCard) $ \case
      [a, b] ->
        conjoin
          [ agree a b
          , consistent (kind a) (kind b)
          , conjoin [agree x y | x <- everyColour, y <- everyColour]
          , consistent (cost a) (cost b)
          , consistent (manaCost a) (manaCost b)
          , consistent (abilities a) (abilities b)
          , conjoin [consistent x y | x <- cost a, y <- cost b]
          , conjoin [consistent x y | x <- abilities a, y <- abilities b]
          , conjoin [consistent x y | Ability _ x <- abilities a, Ability _ y <- abilities b]
          , conjoin [agree x y | x <- [Unknown, Known a], y <- [Unknown, Known b]]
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
    let text = cardText [line "a" "Land 0 R 0 0 0", line "b" "Land 0 G 0 0 0"]
        problem entries = do
          catalog <- readCatalog text
          either Right (const (Left "accepted")) (deck catalog entries)
        entry name copies = (Text.pack name, copies)
    problem [entry "c" 0] `shouldBe` Right "no card is named \"c\""
    problem [entry "a" 0, entry "a" 0] `shouldBe` Right "a name appears twice"
    problem [entry "a" maxCards, entry "b" 1] `shouldBe` Right "counts total more than 10000"
    problem [entry "a" maxCards] `shouldBe` Left "accepted"

  it "starts in the upkeep of turn 1" $
    let state = deal B [] []
     in (turnNumber state, phase state == Upkeep, mover state) `shouldBe` (1, True, B)

  prop "deals 7 cards, or the whole library if it holds fewer" $
    forAll (listOf anyCard) $ \libraryA ->
      forAll (listOf anyCard) $ \libraryB ->
        let dealt = deal A libraryA libraryB
            check shuffled player =
              player === Player 20 (map Known (take 7 shuffled)) (drop 7 shuffled) [] [] 1 0
         in check libraryA (moving dealt) .&&. check libraryB (waiting dealt)

  prop "begins the next turn by untapping" $
    forAll states $ \state ->
      let ending = state {phase = End}
          next = waiting state
          untapped = [own {tapped = False, ready = True} | own <- battlefield next]
       in apply creatureGame Pass ending
            === Right
              ( State
                  (other (mover state))
                  next {battlefield = untapped, pool = [], landsPlayed = 0}
                  (moving state) {pool = []}
                  (turnNumber state + 1)
                  Upkeep
              )

  it "draws after the upkeep, and attacks as combat begins, with those that may" $ do
    let fresh = creatureCard "fresh" 0 [] 1
        old = creatureCard "old" 0 [] 4
        board attacked =
          [ Permanent fresh False False
          , Permanent old attacked True
          , Permanent old True True
          ]
        state now mine theirs = State A mine theirs 2 now
        attacker = emptyPlayer {battlefield = board False}
    apply creatureGame Pass (state Upkeep emptyPlayer {library = [fresh]} emptyPlayer)
      `shouldBe` Right (state Draw emptyPlayer {hand = [Known fresh]} emptyPlayer)
    apply creatureGame Pass (state Draw attacker emptyPlayer)
      `shouldBe` Right (state FirstMain attacker emptyPlayer)
    apply creatureGame Pass (state FirstMain attacker emptyPlayer)
      `shouldBe` Right (state Combat attacker {battlefield = board True} emptyPlayer {life = 16})
    apply creatureGame Pass (state FirstMain attacker emptyPlayer {life = 4}) `shouldBe` Left A

  prop "offers lands within the allowance, every tap ability that can be paid, casts and passing" $
    forAll fileStates $ \state ->
      let player = moving state
          offered = toList (legalMoves creatureGame state)
          held = nubOrd (sort (knownCards (hand player)))
          main = phase state `elem` [FirstMain, SecondMain]
       in sort [card | PlayLand card <- offered]
            === [card | card <- held, kind card == Land, main, landsPlayed player < allowance player]
            .&&. [(place, ability) | Activate place ability [] <- offered]
              === [ (place, ability)
                  | phase state /= Untap
                  , (place, Permanent card False _) <- zip [0 ..] (battlefield player)
                  , ability <- abilities card
                  ]
            .&&. property (all (`elem` held) [card | Cast card _ <- offered])
            .&&. filter (== Pass) offered === [Pass]
            .&&. length (nubOrd (map show offered)) === length offered

  it "pays every part of an ability's cost, however it is made up" $ do
    let free = Ability [] (AddMana White)
        dear = Ability [Mana (ManaCost 1 []), Mana (ManaCost 0 [Red])] (AddMana Green)
        twice = Ability [TapSelf, TapSelf] (AddMana Blue)
        rock = (landCard "rock" []) {abilities = [free, dear, twice]}
        state pool' = State A emptyPlayer {battlefield = [Permanent rock False True], pool = pool'} emptyPlayer 3 Upkeep
        offered pool' = [move | move@Activate {} <- toList (legalMoves creatureGame (state pool'))]
    offered [Red] `shouldBe` [Activate 0 free []]
    offered [Blue, Red] `shouldBe` [Activate 0 free [], Activate 0 dear [Blue, Red]]
    apply creatureGame (Activate 0 dear [Blue, Red]) (state [Blue, Red, Red])
      `shouldBe` Right (state [Red, Green])

  prop "puts the card played onto the battlefield, untapped and new" $
    forAll states $ \state ->
      let player = moving state
          arrived card = battlefield player <> [Permanent card False False]
          outcome move = fmap (\next -> (hand (moving next), battlefield (moving next))) (apply creatureGame move state)
          offered = toList (legalMoves creatureGame state)
       in conjoin
            [ outcome move === Right (delete (Known card) (hand player), arrived card)
            | move <- offered
            , card <- case move of
                PlayLand card -> [card]
                Cast card _ -> [card]
                _ -> []
            ]

  prop "shows everything but the order of the libraries and the opponent's cards" $
    forAll states $ \state ->
      let mine = moving state
          theirs = waiting state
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
            , seenPhase seen === phase state
            , myHand seen === sort (hand mine)
            , theirHand seen === (Unknown <$ hand theirs)
            , map ($ seen) [myBattlefield, theirBattlefield] === [battlefield mine, battlefield theirs]
            , map ($ seen) [myPool, theirPool] === [pool mine, pool theirs]
            ]

  prop "SAFE-1: no life total goes to zero or below while the game goes on" $
    forAll games $ \(_, _, _, state) ->
      forAll (listOf anyCard) $ \known ->
        all (\s -> all ((\l -> l >= 1 && l <= 20) . life) [moving s, waiting s]) (trace known state)

strategy :: Spec
strategy = do
  prop "plays at most one land in the second main phase, then taps and casts, then passes" $
    forAll turnStarts $ \state ->
      forAll (listOf anyCard) $ \known ->
        let moves = phaseMoves known state
         in counterexample (show moves) $
              all tapsOrCasts (drop 1 (init' moves))
                .&&. Pass `notElem` init' moves
                .&&. take 1 (reverse moves) === [Pass]

  prop "leaves nothing it can cast from its pool when it passes the second main phase" $
    forAll turnStarts $ \state ->
      forAll (listOf anyCard) $ \known ->
        not (any isCast (toList (legalMoves creatureGame (beforePass known state))))

  it "passes in every other phase" $
    mapM_
      (\now -> phaseMoves [twoRed] (holding [mountain, oneRed] [mountain]) {phase = now} `shouldBe` [Pass])
      [Upkeep, Draw, FirstMain, Combat, End]

  it "plays no land that no creature needs, nor one without a mana ability" $ do
    phaseMoves [] (holding [mountain] []) `shouldBe` [Pass]
    phaseMoves [oneRed] (holding [mountain] [mountain]) `shouldBe` [Pass]
    phaseMoves [twoRed] (holding [landCard "Barrens" []] []) `shouldBe` [Pass]

  it "plays a land for a creature of its deck that could not be paid for" $
    phaseMoves [twoRed] (holding [mountain] [mountain]) `shouldBe` [PlayLand mountain, Pass]

  it "plays a land when the creatures held could not be paid for together" $
    phaseMoves [oneRed] (holding [mountain, oneRed, oneRed] [mountain])
      `shouldBe` [PlayLand mountain, tap 0 Red, Cast oneRed [Red], tap 1 Red, Cast oneRed [Red], Pass]

  it "does not go back to a land after making mana or casting" $ do
    phaseMoves [twoRed] (holding [mountain, oneRed] [mountain])
      `shouldBe` [PlayLand mountain, tap 0 Red, Cast oneRed [Red], Pass]
    phaseMoves [oneRed] (holding [mountain, oneRed] [mountain]) `shouldBe` [tap 0 Red, Cast oneRed [Red], Pass]

  it "plays the land that lets most be cast, then matches most letters, then the first" $ do
    let first hand' = take 1 (phaseMoves [] (holding hand' []))
        green = creatureCard "g" 0 [Green] 1
    first [mountain, forest, taiga, creatureCard "1g" 1 [Green] 1, oneRed] `shouldBe` [PlayLand taiga]
    first [mountain, forest, green, oneRed] `shouldBe` [PlayLand forest]
    -- One creature that can be cast outweighs any number of matched letters.
    first [mountain, forest, green, creatureCard "rr" 0 [Red, Red] 1] `shouldBe` [PlayLand forest]

  it "casts the highest power, then the lowest total cost, then the earliest card" $ do
    let big = creatureCard "big" 2 [] 3
        cheap = creatureCard "cheap" 0 [Red] 2
        dear = creatureCard "dear" 2 [] 2
        early = creatureCard "a" 0 [Red] 2
        casts held = [card | Cast card _ <- phaseMoves [] (holding held (replicate 9 mountain))]
    casts [dear, cheap, big] `shouldBe` [big, cheap, dear]
    casts [cheap, early] `shouldBe` [early, cheap]

  it "passes over a creature it cannot pay for as well as those before it" $ do
    let big = creatureCard "big" 0 [Red] 3
        second = creatureCard "second" 0 [Red] 2
        small = creatureCard "small" 1 [] 1
    phaseMoves [] (holding [small, second, big] [mountain, forest])
      `shouldBe` [tap 0 Red, Cast big [Red], tap 1 Green, Cast small [Green], Pass]

  it "makes mana so that no creature chosen is left without its own" $ do
    let one = creatureCard "one" 1 [] 2
        green = creatureCard "g" 0 [Green] 1
    phaseMoves [] (holding [green, one] [forest, mountain])
      `shouldBe` [tap 1 Red, Cast one [Red], tap 0 Green, Cast green [Green], Pass]

  -- Mana made for one creature's generic cost must not take a land that a
  -- later creature needs for its letter.
  it "keeps a later creature's letter when paying an earlier one's generic cost" $ do
    let ogre = creatureCard "Ogre" 2 [Red] 3
        bears = creatureCard "Bears" 1 [Green] 2
    phaseMoves [ogre, bears] (holding [bears, ogre] [forest, forest, mountain, mountain, mountain])
      `shouldBe` [ tap 2 Red
                 , tap 0 Green
                 , tap 3 Red
                 , Cast ogre [Red, Red, Green]
                 , tap 1 Green
                 , tap 4 Red
                 , Cast bears [Red, Green]
                 , Pass
                 ]

  it "makes letters in the order of the colours, then any, from the earlier of two lands" $
    phaseMoves [] (holding [creatureCard "c" 1 [Red, Green] 1] [taiga, taiga, taiga])
      `shouldBe` [tap 0 Red, tap 1 Green, tap 2 Red, Cast (creatureCard "c" 1 [Red, Green] 1) [Red, Red, Green], Pass]
  where
    isCast (Cast _ _) = True
    isCast _ = False
    tapsOrCasts (Activate {}) = True
    tapsOrCasts move = isCast move
    init' moves = reverse (drop 1 (reverse moves))
    mountain = landCard "Mountain" [Red]
    forest = landCard "Forest" [Green]
    taiga = landCard "Taiga" [Red, Green]
    oneRed = creatureCard "r" 0 [Red] 1
    twoRed = creatureCard "rr" 0 [Red, Red] 1
    holding held onBattlefield =
      State
        A
        emptyPlayer {hand = map Known held, battlefield = [Permanent card False True | card <- onBattlefield]}
        emptyPlayer
        3
        SecondMain

emptyPlayer :: Player
emptyPlayer = Player 20 [] [] [] [] 1 0

-- | Tapping the land in that place for a mana of that colour.
tap :: Int -> Colour -> Move
tap place colour = Activate place (Ability [TapSelf] (AddMana colour)) []

landCard :: String -> [Colour] -> Card
landCard name made =
  Card (Text.pack name) Land [Mana (ManaCost 0 [])] [Ability [TapSelf] (AddMana c) | c <- made] 0 0 Set.empty

creatureCard :: String -> Natural -> [Colour] -> Natural -> Card
creatureCard name number letters strength =
  Card (Text.pack name) Creature [Mana (ManaCost number letters)] [] strength 1 Set.empty

-- | The move the greedy strategy makes.
choose' :: [Card] -> State -> Move
choose' known state = case greedy known of
  Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)

-- | The moves it makes until it passes.
phaseMoves :: [Card] -> State -> [Move]
phaseMoves known state = case (choose' known state, apply creatureGame (choose' known state) state) of
  (Pass, _) -> [Pass]
  (move, result) -> move : either (const []) (phaseMoves known) result

-- | The state in which it passes.
beforePass :: [Card] -> State -> State
beforePass known state = case (choose' known state, apply creatureGame (choose' known state) state) of
  (Pass, _) -> state
  (_, result) -> either (const state) (beforePass known) result

-- | A state and those that follow it until the game ends.
trace :: [Card] -> State -> [State]
trace known = unfoldr (fmap follow) . Just
  where
    follow state =
      (state, either (const Nothing) Just (step creatureGame (const (greedy known)) state))
