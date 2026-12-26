-- | Tests of the parts of the game that no clause speaks of.
module GameSpec (gameSpec) where

import Data.Containers.ListUtils (nubOrd)
import Data.Either (fromLeft)
import Data.List (delete, genericLength, sort, unfoldr, (\\))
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

  it "accepts empty lines, repeated letters of a land and a number before letters" $ do
    namesOf [Text.empty, line "a b" "Land 0 RR 0 0 0", Text.empty] `shouldBe` Right ["a b"]
    namesOf [line "x" "Creature 0R 0 20 20 RG", line "y" "Creature 12 0 0 0 0"]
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
          , line "a" "Land 0 0 0 0 0"
          , line "a" "Land 0 R 1 0 0"
          , line "a" "Land 0 R 0 1 0"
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
  prop "compares colours, kinds, costs and cards consistently" $
    forAll (vectorOf 2 anyCard) $ \case
      [a, b] ->
        conjoin
          [ agree a b
          , let same = kind a == kind b in (kind a /= kind b) === not same
          , conjoin [agree x y | x <- everyColour, y <- everyColour]
          , let same = cost a == cost b in (cost a /= cost b) === not same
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

  it "starts at turn 1 with no land played" $
    let state = deal B [] []
     in (turnNumber state, landPlayed state, mover state) `shouldBe` (1, False, B)

  prop "deals 7 cards, or the whole library if it holds fewer" $
    forAll (listOf anyCard) $ \libraryA ->
      forAll (listOf anyCard) $ \libraryB ->
        let dealt = deal A libraryA libraryB
            check shuffled player =
              player === Player 20 (take 7 shuffled) (drop 7 shuffled) [] [] []
         in check libraryA (moving dealt) .&&. check libraryB (waiting dealt)

  prop "ends a turn: the opponent untaps, draws and then attacks" $
    forAll states $ \state ->
      let ending = moving state
          next = waiting state
          attack = sum (map power (creatures next))
          result = apply creatureGame End state
       in case library next of
            [] -> result === Left (mover state)
            card : rest
              | attack >= life ending -> result === Left (other (mover state))
              | otherwise ->
                  result
                    === Right
                      ( State
                          (other (mover state))
                          next
                            { hand = card : hand next
                            , library = rest
                            , untapped = untapped next <> tapped next
                            , tapped = []
                            }
                          ending {life = life ending - attack}
                          (turnNumber state + 1)
                          False
                      )

  prop "offers each land while none is played, casts of creatures held, and to end the turn" $
    forAll states $ \state ->
      let player = moving state
          offered = toList (legalMoves creatureGame state)
          held = nubOrd (sort (hand player))
       in sort [card | PlayLand card <- offered]
            === [card | card <- held, kind card == Land, not (landPlayed state)]
            .&&. property (all (`elem` held) [card | Cast card _ <- offered])
            .&&. filter (== End) offered === [End]
            .&&. length (nubOrd (map show offered)) === length offered

  prop "puts the card played onto the battlefield" $
    forAll states $ \state ->
      let player = moving state
          landed card =
            apply creatureGame (PlayLand card) state
              === Right
                state
                  { moving =
                      player {hand = delete card (hand player), untapped = card : untapped player}
                  , landPlayed = True
                  }
          summoned (card, spent) =
            apply creatureGame (Cast card spent) state
              === Right
                state
                  { moving =
                      player
                        { hand = delete card (hand player)
                        , creatures = card : creatures player
                        , untapped = untapped player \\ spent
                        , tapped = spent <> tapped player
                        }
                  }
          offered = toList (legalMoves creatureGame state)
       in conjoin [landed card | PlayLand card <- offered]
            .&&. conjoin [summoned (card, spent) | Cast card spent <- offered]

  it "lets any lands that hold the letters pay, each way once" $ do
    let red = landCard "Mountain" [Red]
        green = landCard "Forest" [Green]
        both = landCard "Taiga" [Red, Green]
        ways number letters = payments (Cost number letters)
    sort (ways 1 [Red] [both, red, green, red])
      `shouldBe` sort [[red, red], [green, red], [red, both], [green, both]]
    ways 0 [Red, Green] [both, green] `shouldBe` [[green, both]]
    ways 0 [Green, Green] [both, red] `shouldBe` []
    ways 0 [] [red] `shouldBe` [[]]
    ways (10 ^ (30 :: Int)) [] [green] `shouldBe` []
    -- Three letters, two lands between them.
    ways 0 [White, Blue, Black] [landCard "WUB" [White, Blue, Black], landCard "WU" [White, Blue], red]
      `shouldBe` []

  prop "shows the turn, the life totals, battlefields, library sizes and the player's own cards" $
    forAll states $ \state ->
      let mine = moving state
          theirs = waiting state
          board p = sort (creatures p <> untapped p <> tapped p)
          seen = view creatureGame state
       in conjoin
            [ map ($ seen) [myLife, theirLife, myLibrary, theirLibrary, seenTurn, theirHand]
                === [ life mine
                    , life theirs
                    , genericLength (library mine)
                    , genericLength (library theirs)
                    , turnNumber state
                    , genericLength (hand theirs)
                    ]
            , map ($ seen) [myHand, myBattlefield, theirBattlefield, myUntapped, theirUntapped]
                === [ sort (hand mine)
                    , board mine
                    , board theirs
                    , sort (untapped mine)
                    , sort (untapped theirs)
                    ]
            , myLandPlayed seen === landPlayed state
            ]

  prop "SAFE-1: no life total goes to zero or below while the game goes on" $
    forAll games $ \(_, _, _, state) ->
      forAll (listOf anyCard) $ \known ->
        all (\s -> all ((\l -> l >= 1 && l <= 20) . life) [moving s, waiting s]) (trace known state)

strategy :: Spec
strategy = do
  prop "plays at most one land, then casts while it can, then ends the turn" $
    forAll turnStarts $ \state ->
      forAll (listOf anyCard) $ \known ->
        let moves = turn known state
         in counterexample (show moves) $
              all isCast (drop 1 (init' moves))
                .&&. End `notElem` init' moves
                .&&. take 1 (reverse moves) === [End]

  prop "leaves nothing castable when it ends the turn" $
    forAll turnStarts $ \state ->
      forAll (listOf anyCard) $ \known ->
        not (any isCast (toList (legalMoves creatureGame (beforeEnd known state))))

  it "plays no land that no creature needs" $ do
    turn [] (holding [mountain] []) `shouldBe` [End]
    turn [oneRed] (holding [mountain] [mountain]) `shouldBe` [End]

  it "plays a land for a creature of its deck that could not be paid for" $
    turn [twoRed] (holding [mountain] [mountain]) `shouldBe` [PlayLand mountain, End]

  it "plays a land when the creatures held could not be paid for together" $
    turn [oneRed] (holding [mountain, oneRed, oneRed] [mountain])
      `shouldBe` [PlayLand mountain, Cast oneRed [mountain], Cast oneRed [mountain], End]

  it "does not go back to a land after casting" $ do
    turn [twoRed] (holding [mountain, oneRed] [mountain]) `shouldBe` [PlayLand mountain, Cast oneRed [mountain], End]
    turn [oneRed] (holding [mountain, oneRed] [mountain]) `shouldBe` [Cast oneRed [mountain], End]

  it "plays the land that lets most be cast, then matches most letters, then the first" $ do
    let first hand' = take 1 (turn [] (holding hand' []))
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
        ready held = (holding held (replicate 9 mountain)) {landPlayed = True}
    turn [] (ready [dear, cheap, big])
      `shouldBe` [ Cast big [mountain, mountain]
                 , Cast cheap [mountain]
                 , Cast dear [mountain, mountain]
                 , End
                 ]
    turn [] (ready [cheap, early]) `shouldBe` [Cast early [mountain], Cast cheap [mountain], End]

  it "passes over a creature it cannot pay for as well as those before it" $ do
    let big = creatureCard "big" 0 [Red] 3
        second = creatureCard "second" 0 [Red] 2
        small = creatureCard "small" 1 [] 1
    turn [] (holding [small, second, big] [mountain, forest]) {landPlayed = True}
      `shouldBe` [Cast big [mountain], Cast small [forest], End]

  it "pays so that no creature chosen is left without its mana" $ do
    let one = creatureCard "one" 1 [] 2
        green = creatureCard "g" 0 [Green] 1
    turn [] (holding [green, one] [forest, mountain]) {landPlayed = True}
      `shouldBe` [Cast one [mountain], Cast green [forest], End]
  where
    isCast (Cast _ _) = True
    isCast _ = False
    init' moves = reverse (drop 1 (reverse moves))
    mountain = landCard "Mountain" [Red]
    forest = landCard "Forest" [Green]
    taiga = landCard "Taiga" [Red, Green]
    oneRed = creatureCard "r" 0 [Red] 1
    twoRed = creatureCard "rr" 0 [Red, Red] 1
    holding held onBattlefield =
      State A (Player 20 held [] [] onBattlefield []) (Player 20 [] [] [] [] []) 3 False

landCard :: String -> [Colour] -> Card
landCard name made = Card (Text.pack name) Land (Cost 0 []) (Set.fromList made) 0 0 Set.empty

creatureCard :: String -> Natural -> [Colour] -> Natural -> Card
creatureCard name number letters strength =
  Card (Text.pack name) Creature (Cost number letters) Set.empty strength 1 Set.empty

-- | The move the greedy strategy makes.
choose' :: [Card] -> State -> Move
choose' known state = case greedy known of
  Strategy pick -> pick id (view creatureGame state) (legalMoves creatureGame state)

-- | The moves it makes in one turn.
turn :: [Card] -> State -> [Move]
turn known state = case (choose' known state, apply creatureGame (choose' known state) state) of
  (End, _) -> [End]
  (move, result) -> move : either (const []) (turn known) result

-- | The state in which it ends the turn.
beforeEnd :: [Card] -> State -> State
beforeEnd known state = case (choose' known state, apply creatureGame (choose' known state) state) of
  (End, _) -> state
  (_, result) -> either (const state) (beforeEnd known) result

-- | A state and those that follow it until the game ends.
trace :: [Card] -> State -> [State]
trace known = unfoldr (fmap follow) . Just
  where
    follow state =
      (state, either (const Nothing) Just (step creatureGame (const (greedy known)) state))
