{-# LANGUAGE Safe #-}

-- | Cards, the card file that names them, and decks of them.
module Mtg.Card
  ( -- * Cards
    Colour (..)
  , everyColour
  , Kind (..)
  , Cost (..)
  , totalCost
  , combined
  , canPay
  , payments
  , Card (..)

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
import Data.List (find, genericLength, genericTake, group, sort, subsequences)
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
data Cost = Cost
  { generic :: Natural
  , pips :: [Colour]
  }
  deriving (Eq)

-- | How much mana a cost takes.
totalCost :: Cost -> Natural
totalCost (Cost anyColour letters) = anyColour + fromIntegral (length letters)

-- | The costs added together.
combined :: [Cost] -> Cost
combined costs = Cost (sum (map generic costs)) (concatMap pips costs)

-- | Whether each letter can be given its own one of the lands that makes its
-- colour: by Hall's theorem, when no set of colours has more letters than there
-- are lands making one of them.
assignable :: [Colour] -> [Card] -> Bool
assignable letters lands = all enough (subsequences everyColour)
  where
    enough wanted =
      length (filter (`elem` wanted) letters)
        <= length (filter (any (`Set.member` wanted') . taps) lands)
      where
        wanted' = Set.fromList wanted

-- | Whether some set of the lands pays the cost.
canPay :: Cost -> [Card] -> Bool
canPay price lands = totalCost price <= genericLength lands && assignable (pips price) lands

-- | Every set of the lands that pays the cost, each once, as copies of each land
-- card in card order. A set pays when it holds as many lands as the cost's total
-- and can be given its letters; its other lands pay the generic part.
payments :: Cost -> [Card] -> [[Card]]
payments price lands =
  if canPay price lands
    then filter (assignable (pips price)) (take' (totalCost price) alike)
    else []
  where
    alike = group (sort lands)
    take' 0 _ = [[]]
    take' _ [] = []
    take' wanted (copies : others) =
      [ some <> rest
      | number <- [0 .. min wanted (genericLength copies)]
      , let some = genericTake number copies
      , rest <- take' (wanted - number) others
      ]

data Card = Card
  { cardName :: Text
  , kind :: Kind
  , cost :: Cost
  , taps :: Set Colour
  -- ^ The colours a land can make.
  , power :: Natural
  , toughness :: Natural
  , colours :: Set Colour
  }
  deriving (Eq)

-- | Card order. Lands coming before creatures never decides it: a land makes a
-- colour and a creature none, so the number of colours made has already.
instance Ord Card where
  compare = comparing key
    where
      key card =
        ( (Down (totalCost (cost card)), Down (power card), Down (toughness card))
        , (Set.size (taps card), generic (cost card))
        , [length (filter (== colour) (pips (cost card))) | colour <- everyColour]
        , [Set.member colour (taps card) | colour <- everyColour]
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
        <*> readCost costField
        <*> readColours tapField
        <*> readStrength powerField
        <*> readStrength toughnessField
        <*> readColours colourField
    let allowed = case kind card of
          Land ->
            cost card == Cost 0 [] && not (Set.null (taps card)) && power card == 0 && toughness card == 0
          Creature -> Set.null (taps card)
    unless (allowed && not (Text.null name) && Text.all (`notElem` ",=") name) Nothing
    pure card
  _ -> Nothing

-- | A number, letters, or a number and then letters.
readCost :: Text -> Maybe Cost
readCost field = do
  let (digits, letters) = Text.span isDigit field
  when (Text.null field) Nothing
  Cost <$> (if Text.null digits then Just 0 else readNumber digits) <*> readLetters letters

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
