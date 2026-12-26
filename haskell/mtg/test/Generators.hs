-- | The inputs the game's tests run over. A weak generator tests nothing.
module Generators
  ( anyCard
  , casting
  , players
  , states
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
  made <- frequency [(7, colourSet 1 1), (3, colourSet 2 3)]
  Card name Land (Cost 0 []) made 0 0 <$> colourSet 0 1

creature :: Gen Card
creature =
  Card
    <$> elements cardNames
    <*> pure Creature
    <*> (Cost <$> upTo 0 2 <*> (sort <$> between 0 2 colour))
    <*> pure Set.empty
    <*> oneof [upTo 0 3, upTo 0 20]
    <*> upTo 0 3
    <*> colourSet 0 2

anyCard :: Gen Card
anyCard = oneof [land, creature]

-- | The few lands and creatures that a state's cards are copies of.
data Pool = Pool [Card] [Card]

pools :: Gen Pool
pools = Pool <$> between 1 3 land <*> between 1 4 creature

anyOf :: Pool -> Gen Card
anyOf (Pool someLands someCreatures) = oneof [elements someLands, elements someCreatures]

player :: Pool -> Gen Player
player pool@(Pool someLands someCreatures) =
  Player
    <$> upTo 0 20
    <*> between 0 8 (anyOf pool)
    <*> frequency [(1, pure []), (4, between 1 20 (anyOf pool))]
    <*> between 0 4 (elements someCreatures)
    <*> between 0 5 (elements someLands)
    <*> between 0 2 (elements someLands)

-- | Any player, reachable or not. Most have cards to draw.
players :: Gen Player
players = pools >>= player

-- | Any state between moves, reachable or not. Most have a game that goes on.
states :: Gen State
states = do
  pool <- pools
  State <$> elements [A, B] <*> player pool <*> player pool <*> upTo 1 30 <*> arbitrary

-- | A state where the mover has several cheap creatures and lands of one and two
-- colours, so that which lands pay for which creature matters.
casting :: Gen State
casting = do
  state <- states
  let creature' price low =
        Card (Text.pack (show price)) Creature price Set.empty <$> upTo low (low + 1) <*> pure 1 <*> pure Set.empty
      -- Those that any colour pays for are the stronger, so are paid first.
      cheap = oneof [creature' (Cost 1 []) 2, elements [[Red], [Green]] >>= \letters -> creature' (Cost 0 letters) 1]
      source made = Card (Text.pack (concatMap show made)) Land (Cost 0 []) (Set.fromList made) 0 0 Set.empty
  held <- between 2 4 cheap
  untappedLands <- between 2 4 (source <$> elements [[Red], [Green], [Red, Green]])
  pure state {moving = (moving state) {hand = held, untapped = untappedLands}}

-- | A state as a turn begins: nothing tapped and no land played.
turnStarts :: Gen State
turnStarts = do
  state <- states
  let mine = moving state
  pure state {moving = mine {untapped = untapped mine <> tapped mine, tapped = []}, landPlayed = False}

-- | A game just dealt: who opens it, the libraries of A and of B, and the state.
games :: Gen (Side, [Card], [Card], State)
games = do
  opener <- elements [A, B]
  pool <- pools
  libraryA <- between 0 30 (anyOf pool)
  libraryB <- between 0 30 (anyOf pool)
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
-- first by a hash of the number, the side and all it is shown.
strategies :: Word64 -> Side -> Strategy View Move
strategies number side = Strategy $ \name view choices ->
  let best :| _ = NonEmpty.sortWith (rank . name) choices
      rank move = foldl' absorb number (show (side, view, move))
   in best
  where
    absorb hash c = mix (hash + fromIntegral (ord c))

-- | The line of a card, its colour letters in the usual order.
lineOf :: Card -> Text
lineOf card =
  Text.intercalate
    (Text.pack "\t")
    (cardName card : map Text.pack [show (kind card), costField, set (taps card), show (power card), show (toughness card), set (colours card)])
  where
    Cost number colouredPips = cost card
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
  mapM (\name -> anyCard >>= \card -> row card {cardName = name}) names

-- | The lines of a card file after its header: most often all cards, sometimes
-- with empty lines among them, sometimes with a line that breaks a rule.
catalogRows :: Gen [Text]
catalogRows = do
  rows <- validRows
  spaced <- frequency [(4, pure rows), (1, shuffle (Text.empty : Text.empty : rows))]
  frequency [(3, pure spaced), (1, broken spaced >>= \bad -> shuffle (bad : spaced))]
  where
    broken rows = do
      spoiled <- row =<< anyCard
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
