{-# LANGUAGE Safe #-}

-- | Cards, the card file that names them, and decks of them.
module Mtg.Card
  ( -- * Cards
    Colour (..)
  , everyColour
  , Kind (..)
  , ManaCost (..)
  , totalCost
  , combined
  , Component (..)
  , Cost
  , Effect (..)
  , Ability (..)
  , Card (..)
  , manaIn
  , manaCost
  , makes

    -- * The card file
  , Catalog
  , header
  , readCatalog
  , catalogCards

    -- * Decks
  , Deck
  , maxCards
  , deck
  , cards
  ) where

import Control.Monad (unless, when)
import Data.Char (isDigit)
import Data.Containers.ListUtils (nubOrd)
import Data.List (find, sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (Down (..), comparing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read (decimal)
import Numeric.Natural (Natural)

-- | The colours, in the order a cost's letters are paid.
data Colour = White | Blue | Black | Red | Green
  deriving (Eq, Ord)

everyColour :: [Colour]
everyColour = [White, Blue, Black, Red, Green]

data Kind = Land | Creature
  deriving (Eq)

-- | So much mana of any colour, and one of its colour for each letter.
data ManaCost = ManaCost
  { generic :: Natural
  , pips :: [Colour]
  }
  deriving (Eq)

-- | How much mana a cost takes.
totalCost :: ManaCost -> Natural
totalCost (ManaCost anyColour letters) = anyColour + fromIntegral (length letters)

-- | The costs added together.
combined :: [ManaCost] -> ManaCost
combined costs = ManaCost (sum (map generic costs)) (concatMap pips costs)

-- | One thing that paying a cost takes.
data Component
  = -- | Mana from the pool.
    Mana ManaCost
  | -- | Tapping the permanent that has the cost.
    TapSelf
  deriving (Eq)

-- | Things that must all be paid.
type Cost = [Component]

-- | What an ability does: add one mana to its controller's pool.
newtype Effect = AddMana Colour
  deriving (Eq)

-- | A cost, and the effect paying it has.
data Ability = Ability Cost Effect
  deriving (Eq)

data Card = Card
  { cardName :: Text
  , kind :: Kind
  , cost :: Cost
  -- ^ What casting it costs.
  , abilities :: [Ability]
  , power :: Natural
  , toughness :: Natural
  , colours :: Set Colour
  }
  deriving (Eq)

-- | The mana a cost asks for, all told.
manaIn :: Cost -> ManaCost
manaIn price = combined [due | Mana due <- price]

-- | The mana casting the card costs.
manaCost :: Card -> ManaCost
manaCost = manaIn . cost

-- | The colours of mana it can make by tapping alone.
makes :: Card -> Set Colour
makes card =
  Set.fromList [colour | Ability price (AddMana colour) <- abilities card, price == [TapSelf]]

-- | Card order.
instance Ord Card where
  compare = comparing key
    where
      key card =
        ( (Down (totalCost (manaCost card)), Down (power card), Down (toughness card))
        , (Set.size (makes card), kind card /= Land, generic (manaCost card))
        , [length (filter (== colour) (pips (manaCost card))) | colour <- everyColour]
        , [Set.member colour (makes card) | colour <- everyColour]
        , [Set.member colour (colours card) | colour <- everyColour]
        , cardName card
        )

-- | The cards of a card file, in card order.
newtype Catalog = Catalog [Card]

catalogCards :: Catalog -> [Card]
catalogCards (Catalog listed) = listed

-- | The first line of a card file.
header :: Text
header = Text.pack "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors"

-- | Reads a card file, or says which rule it breaks.
readCatalog :: Text -> Either String Catalog
readCatalog text = case Text.split (== '\n') text of
  first : rows | first == header -> do
    listed <- traverse readRow [row | row <- zip [2 :: Int ..] rows, not (Text.null (snd row))]
    let names = map cardName listed
    when (length (nubOrd names) /= length names) $ Left "a name appears twice"
    pure (Catalog (sort listed))
  _ -> Left "the first line is not the header"
  where
    readRow (number, row) =
      maybe (Left ("line " <> show number <> " is not a card")) Right (readCard row)

-- | The card of a line, if it keeps every rule.
readCard :: Text -> Maybe Card
readCard row = case Text.split (== '\t') row of
  [name, kindField, costField, tapField, powerField, toughnessField, colourField] -> do
    card <-
      Card name
        <$> lookup (Text.unpack kindField) [("Land", Land), ("Creature", Creature)]
        <*> (pure . Mana <$> readCost costField)
        <*> (map (Ability [TapSelf] . AddMana) . Set.toList <$> readColours tapField)
        <*> readStrength powerField
        <*> readStrength toughnessField
        <*> readColours colourField
    let allowed = case kind card of
          Land ->
            manaCost card == ManaCost 0 [] && power card == 0 && toughness card == 0
          Creature -> null (abilities card) && toughness card > 0 && totalCost (manaCost card) <= 10000
    unless (allowed && not (Text.null name) && Text.all (`notElem` ",=") name) Nothing
    pure card
  _ -> Nothing

-- | A number, letters, or a number and then letters.
readCost :: Text -> Maybe ManaCost
readCost field = do
  let (digits, letters) = Text.span isDigit field
  when (Text.null field) Nothing
  ManaCost <$> (if Text.null digits then Just 0 else readNumber digits) <*> readLetters letters

readColours :: Text -> Maybe (Set Colour)
readColours field = case Text.unpack field of
  "0" -> Just Set.empty
  "" -> Nothing
  _ -> Set.fromList <$> readLetters field

-- | The colours of the letters, in the order they are paid.
readLetters :: Text -> Maybe [Colour]
readLetters = fmap sort . traverse (`lookup` zip "WUBRG" everyColour) . Text.unpack

readStrength :: Text -> Maybe Natural
readStrength field = find (<= 20) (readNumber field)

-- | An unsigned decimal number, digits only, of any size.
readNumber :: Text -> Maybe Natural
readNumber field = case decimal field of
  Right (number, rest) | Text.null rest -> Just number
  _ -> Nothing

-- | How many copies there are of each of some cards.
newtype Deck = Deck (Map Card Natural)

-- | The most cards a deck holds.
maxCards :: Natural
maxCards = 10000

-- | A deck of so many copies of each named card, the names in any order.
deck :: Catalog -> [(Text, Natural)] -> Either String Deck
deck catalog entries = do
  copies <- Map.fromList <$> traverse named entries
  when (Map.size copies /= length entries) $ Left "a name appears twice"
  when (sum copies > maxCards) $ Left ("counts total more than " <> show maxCards)
  pure (Deck copies)
  where
    byName = Map.fromList [(cardName card, card) | card <- catalogCards catalog]
    named (name, count) =
      maybe
        (Left ("no card is named " <> show name))
        (\card -> Right (card, count))
        (Map.lookup name byName)

-- | The deck in card order.
cards :: Deck -> [Card]
cards (Deck copies) =
  concat [replicate (fromIntegral n) card | (card, n) <- Map.toAscList copies]
