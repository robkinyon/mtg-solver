-- | The inputs the game's tests run over. A weak generator tests nothing.
module Generators
  ( anyCard
  , fileCard
  , casting
  , pooled
  , players
  , states
  , fileStates
  , statesFrom
  , catalogs
  , turnStarts
  , games
  , later
  , emptied
  , strategies
  , catalogRows
  , reorderLetters
  , cardText
  , lineOf
  , matchups
  , deckEntries
  ) where

import Data.Char (ord)
import Data.List (sort)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Word (Word64)
import Instances ()
import Mtg.Card
import Mtg.Game
import Numeric.Natural (Natural)
import SeededShuffle.SplitMix (mix)
import Test.QuickCheck
import TurnGame (Side (..), Strategy (..))

upTo :: Int -> Int -> Gen Natural
upTo low high = fromIntegral <$> chooseInt (low, high)

between :: Int -> Int -> Gen a -> Gen [a]
between low high item = chooseInt (low, high) >>= (`vectorOf` item)

-- | Mostly two colours, so that costs can often be paid.
colour :: Gen Colour
colour = frequency [(5, pure Red), (5, pure Green), (1, pure White), (1, pure Blue), (1, pure Black)]

colourSet :: Int -> Int -> Gen (Set.Set Colour)
colourSet low high = Set.fromList <$> between low high colour

-- | Few names, powers and costs, so that cards often tie.
cardNames :: [Text]
cardNames = map Text.pack ["a", "b", "B", "Jackal Pup", "Æther", "z", "zz", "7"]

land :: Gen Card
land = do
  name <- elements cardNames
  made <- frequency [(7, colourSet 1 1), (3, colourSet 2 3), (1, pure Set.empty)]
  Card name Land [Mana (ManaCost 0 [])] (manaAbilities made) 0 0 <$> colourSet 0 1

manaAbilities :: Set.Set Colour -> [Ability]
manaAbilities = map (Ability [TapSelf] . AddMana) . Set.toList

creature :: Gen Card
creature =
  Card
    <$> elements cardNames
    <*> pure Creature
    <*> (pure . Mana <$> (ManaCost <$> upTo 0 2 <*> (sort <$> between 0 2 colour)))
    <*> pure []
    <*> oneof [upTo 0 3, upTo 0 20]
    <*> upTo 0 3
    <*> colourSet 0 2

-- | A card as a card file can give it.
fileCard :: Gen Card
fileCard = oneof [land, creature]

-- | An ability with any cost: nothing, tapping once or twice, mana or both.
ability :: Gen Ability
ability = Ability <$> between 0 2 component <*> (AddMana <$> colour)
  where
    component = oneof [pure TapSelf, Mana <$> (ManaCost <$> upTo 0 1 <*> between 0 1 colour)]

-- | Any card: now and then with abilities no card file gives.
anyCard :: Gen Card
anyCard = do
  card <- fileCard
  frequency
    [(3, pure card), (1, (\more -> card {abilities = abilities card <> more}) <$> between 1 2 ability)]

-- | The few lands and creatures that a state's cards are copies of.
data Pool = Pool [Card] [Card]

pools :: Gen Pool
pools = Pool <$> between 1 3 land <*> between 1 4 creature

-- | As 'pools', now and then with abilities no card file gives.
odderPools :: Gen Pool
odderPools = Pool <$> between 1 3 (odd' land) <*> between 1 4 (odd' creature)
  where
    odd' card = do
      made <- card
      frequency
        [(3, pure made), (2, (\more -> made {abilities = abilities made <> more}) <$> between 1 2 ability)]

anyOf :: Pool -> Gen Card
anyOf (Pool someLands someCreatures) = oneof [elements someLands, elements someCreatures]

player :: Pool -> Gen Player
player pool'@(Pool someLands someCreatures) =
  Player
    <$> upTo 0 20
    <*> between 0 8 (Known <$> anyOf pool')
    <*> frequency [(1, pure []), (4, between 1 20 (anyOf pool'))]
    <*> board
    <*> frequency [(1, pure []), (3, mana 1 5)]
    <*> frequency [(1, pure 0), (6, pure 1), (2, upTo 2 3)]
    <*> upTo 0 2
  where
    board = do
      creatures' <- between 0 4 (elements someCreatures)
      lands <- between 0 7 (elements someLands)
      shuffle (creatures' <> lands) >>= mapM permanent
    permanent card = Permanent card <$> frequency [(2, pure False), (1, pure True)] <*> arbitrary

mana :: Int -> Int -> Gen [Colour]
mana low high = sort <$> between low high colour

-- | Any player, reachable or not. Most have cards to draw.
players :: Gen Player
players = pools >>= player

-- | Mostly the main phases, where the most can be done.
anyPhase :: Gen Phase
anyPhase =
  frequency
    [ (1, pure Untap)
    , (2, pure Upkeep)
    , (2, pure Draw)
    , (6, pure FirstMain)
    , (2, pure Combat)
    , (6, pure SecondMain)
    , (3, pure End)
    ]

-- | A state between moves of cards from these.
statesOf :: Pool -> Gen State
statesOf pool' =
  State
    <$> elements [A, B]
    <*> player pool'
    <*> player pool'
    <*> frequency [(1, pure 1), (9, upTo 2 30)]
    <*> anyPhase

-- | Any state between moves, reachable or not. Most have a game that goes on.
states :: Gen State
states = odderPools >>= statesOf

-- | The same with cards a card file can give, so that every game ends.
fileStates :: Gen State
fileStates = pools >>= statesOf

-- | A state of the cards given, lands and creatures both among them.
statesFrom :: [Card] -> Gen State
statesFrom listed =
  statesOf (Pool (filter ((== Land) . kind) listed) (filter ((== Creature) . kind) listed))

-- | A state where the mover has several cheap creatures, and untapped lands of
-- one and two colours for them, so that which lands make which mana matters.
casting :: Gen State
casting = do
  state <- fileStates
  -- Mostly the phase the strategy casts in.
  main <- frequency [(1, pure FirstMain), (4, pure SecondMain)]
  let creature' price low =
        Card (Text.pack (show price)) Creature [Mana price] []
          <$> upTo low (low + 1)
          <*> pure 1
          <*> pure Set.empty
      -- Those that any colour pays for are the stronger, so are paid first.
      cheap =
        oneof
          [creature' (ManaCost 1 []) 2, elements [[Red], [Green]] >>= \letters -> creature' (ManaCost 0 letters) 1]
      source made =
        Card (Text.pack (concatMap show made)) Land [Mana (ManaCost 0 [])] (manaAbilities (Set.fromList made)) 0 0 Set.empty
  held <- between 2 4 (Known <$> cheap)
  lands <- between 2 4 (source <$> elements [[Red], [Green], [Red, Green]])
  let untapped = [Permanent made False True | made <- lands]
  pure state {moving = (moving state) {hand = held, battlefield = untapped, pool = []}, phase = main}

-- | The same with mana in the pool to cast them with.
pooled :: Gen State
pooled = do
  state <- casting
  made <- mana 1 5
  pure state {moving = (moving state) {pool = made}}

-- | A state as the second main phase begins: nothing of the mover's tapped, no mana, no
-- land played and an allowance of one.
turnStarts :: Gen State
turnStarts = do
  state <- fileStates
  let mine = moving state
      theirs = waiting state
      untapped = [own {tapped = False, ready = True} | own <- battlefield mine]
  pure
    state
      { moving = mine {battlefield = untapped, pool = [], allowance = 1, landsPlayed = 0}
      , waiting = theirs {pool = []}
      , phase = SecondMain
      }

-- | A game just dealt: who opens it, the libraries of A and of B, and the state.
games :: Gen (Side, [Card], [Card], State)
games = do
  opener <- elements [A, B]
  pool' <- pools
  libraryA <- between 0 30 (anyOf pool')
  libraryB <- between 0 30 (anyOf pool')
  pure (opener, libraryA, libraryB, deal opener libraryA libraryB)

-- | Any state whose next turn has a card to draw.
later :: Gen State
later = do
  state <- states
  card <- anyCard
  let next = waiting state
  pure state {waiting = next {library = card : library next}}

-- | Any state whose next turn has no card to draw.
emptied :: Gen State
emptied = do
  state <- states
  pure state {waiting = (waiting state) {library = []}}

-- | Any strategy for each side, one for each number: it takes the move ranked
-- first by a hash of the number, the side, the move and a summary of what it is
-- shown. (All of it would be too slow to hash at every move.)
strategies :: Word64 -> Side -> Strategy View Move
strategies number side = Strategy $ \name view choices ->
  let best :| _ = NonEmpty.sortWith (rank . name) choices
      shown =
        foldl' absorb number $
          show
            ( side
            , (myLife view, theirLife view, seenTurn view, seenPhase view)
            , (myLibrary view, length (myHand view), length (myBattlefield view), myPool view)
            )
      rank move = foldl' absorb shown (show move)
   in best
  where
    absorb hash c = mix (hash + fromIntegral (ord c))

-- | The line of a card, its colour letters in the usual order.
lineOf :: Card -> Text
lineOf card =
  Text.intercalate
    (Text.pack "\t")
    ( cardName card
        : map
          Text.pack
          [ show (kind card)
          , costField
          , set (makes card)
          , show (power card)
          , show (toughness card)
          , set (colours card)
          ]
    )
  where
    ManaCost number colouredPips = manaCost card
    costField
      | null colouredPips = show number
      | otherwise = (if number == 0 then "" else show number) <> map letter colouredPips
    set made
      | Set.null made = "0"
      | otherwise = map letter (Set.toList made)
    letter c = case c of
      White -> 'W'
      Blue -> 'U'
      Black -> 'B'
      Red -> 'R'
      Green -> 'G'

-- | The line of a card, its colour letters in any order and its generic mana
-- sometimes written when there is none.
row :: Card -> Gen Text
row card = do
  line <- reorderLetters (lineOf card)
  zero <- arbitrary
  pure $ case Text.split (== '\t') line of
    name : kindField : costField : rest
      | zero, Text.all (`elem` "WUBRG") costField ->
          Text.intercalate (Text.pack "\t") (name : kindField : Text.cons '0' costField : rest)
    _ -> line

-- | The lines of cards, no two with a name.
validRows :: Gen [Text]
validRows = do
  names <- sublistOf cardNames >>= shuffle
  mapM (\name -> fileCard >>= \card -> row card {cardName = name}) names

-- | The lines of a card file after its header: most often all cards, sometimes
-- with empty lines among them, sometimes with a line that breaks a rule.
catalogRows :: Gen [Text]
catalogRows = do
  rows <- validRows
  spaced <- frequency [(4, pure rows), (1, shuffle (Text.empty : Text.empty : rows))]
  frequency [(3, pure spaced), (1, broken spaced >>= \bad -> shuffle (bad : spaced))]
  where
    broken rows = do
      spoiled <- row =<< fileCard
      let fields = Text.split (== '\t') spoiled
      place <- chooseInt (0, 6)
      value <- elements (map Text.pack ["", "a,b", "a=b", "X", "21", "-1", "1.5", "Spell", "R1"])
      let changed = [if i == place then value else field | (i, field) <- zip [0 ..] fields]
      elements (Text.intercalate (Text.pack "\t") changed : take 1 (filter (not . Text.null) rows))

-- | A line with the colour letters of its cost, tap_mana and colors reordered.
reorderLetters :: Text -> Gen Text
reorderLetters line = do
  fields <- mapM reorder (zip [0 :: Int ..] (Text.split (== '\t') line))
  pure (Text.intercalate (Text.pack "\t") fields)
  where
    reorder (place, field)
      | place `notElem` [2, 3, 6] = pure field
      | otherwise = do
          let chars = Text.unpack field
          letters <- shuffle (filter isColour chars)
          pure (Text.pack (refill chars letters))
    isColour = (`elem` "WUBRG")
    -- Puts the letters, in order, where the colour letters were.
    refill (old : rest) letters@(new : more)
      | isColour old = new : refill rest more
      | otherwise = old : refill rest letters
    refill rest _ = rest

-- | The text of a card file with these lines after the header.
cardText :: [Text] -> Text
cardText rows = Text.intercalate (Text.pack "\n") (header : rows)

-- | A card file that is accepted.
catalogs :: Gen Catalog
catalogs = validRows `suchThatMap` (either (const Nothing) Just . readCatalog . cardText)

-- | Up to 5 of the catalog's names, in any order, with up to 12 copies.
deckEntries :: Catalog -> Gen [(Text, Natural)]
deckEntries catalog = do
  names <- shuffle (map cardName (catalogCards catalog))
  count <- chooseInt (0, 5)
  mapM (\name -> (,) name <$> upTo 0 12) (take count names)

-- | A card file and the entries of two decks of its cards.
matchups :: Gen (Catalog, [(Text, Natural)], [(Text, Natural)])
matchups = do
  catalog <- catalogs
  (,,) catalog <$> deckEntries catalog <*> deckEntries catalog
