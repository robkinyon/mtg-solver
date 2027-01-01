{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE Safe #-}

-- | Cards, the card file that names them, and decks of them.
module Mtg.Card
  ( -- * Cards
    Colour (..)
  , everyColour
  , Kind (..)
  , Keyword (..)
  , Supertype (..)
  , ManaCost (..)
  , totalCost
  , combined
  , Component (..)
  , Cost
  , Effect (..)
  , targeted
  , manaOnly
  , Ability (..)
  , Card (..)
  , manaIn
  , isCreature
  , makes
  , tapAbilities
  , tapMana

    -- * The card file
  , Catalog
  , readCatalog
  , catalogCards

    -- * Decks
  , Deck
  , maxCards
  , deck
  , cards
  ) where

import Control.Monad (unless, when, (>=>))
import Data.Char (isDigit)
import Data.Containers.ListUtils (nubOrd)
import Data.List (sort)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Ord (Down (..), comparing)
import Data.Set (Set)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Text.Read (decimal)
import Mtg.Toml qualified as Toml
import Numeric.Natural (Natural)

-- | The colours, in the order a cost's letters are paid.
data Colour = White | Blue | Black | Red | Green
  deriving (Eq, Ord)

everyColour :: [Colour]
everyColour = [White, Blue, Black, Red, Green]

-- | So much mana of any colour, and one of its colour for each letter.
data ManaCost = ManaCost
  { generic :: Natural
  , pips :: [Colour]
  }
  deriving (Eq, Ord)

-- | How much mana a cost takes.
totalCost :: ManaCost -> Natural
totalCost (ManaCost anyColour letters) = anyColour + fromIntegral (length letters)

-- | The costs added together.
combined :: [ManaCost] -> ManaCost
combined costs = ManaCost (sum (map generic costs)) (concatMap pips costs)

-- | One thing that paying a cost takes. Their order here is the order abilities
-- are compared by.
data Component
  = -- | Mana from the pool.
    Mana ManaCost
  | -- | Tapping the permanent that has the cost.
    TapSelf
  | -- | Putting it into its owner's graveyard.
    SacrificeSelf
  deriving (Eq, Ord)

-- | Things that must all be paid.
type Cost = [Component]

-- | The mana a cost asks for, all told.
manaIn :: Cost -> ManaCost
manaIn price = combined [due | Mana due <- price]

-- | What an ability or an instant does.
data Effect
  = -- | Add these to its controller's pool.
    AddMana [Colour]
  | -- | So much damage to a player or creature.
    Damage Natural
  | -- | +power/+toughness to a creature until end of turn.
    Pump Natural Natural
  | Grant Keyword
  | -- | Destroy with nonblack, nonartifact and maximum toughness filters.
    Destroy Bool Bool (Maybe Natural)
  deriving (Eq, Ord)

-- | A cost, and the effect paying it has.
data Ability = Ability Cost [Effect]
  deriving (Eq, Ord)

data Kind = Land | Creature | ArtifactCreature | Instant [Effect]
  deriving (Eq, Ord)

data Supertype = Basic | Legendary
  deriving (Eq, Ord)

-- | Those that can be granted come first, in the order grants are compared by.
data Keyword = FirstStrike | Trample | Indestructible | Hexproof | Deathtouch | Lifelink | Vigilance | Flying | Reach | Defender | DoubleStrike | NeedsCompanion
  deriving (Eq, Ord)

data Card = Card
  { cardName :: Text
  , kind :: Kind
  , manaCost :: ManaCost
  -- ^ What casting it costs.
  , abilities :: [Ability]
  -- ^ In their order, as are the items of each cost.
  , power :: Natural
  , toughness :: Natural
  , colours :: Set Colour
  , keywords :: Set Keyword
  , supertypes :: Set Supertype
  , discount :: Natural
  -- ^ Generic mana saved when the target is tapped.
  }
  deriving (Eq)

isCreature :: Card -> Bool
isCreature card = kind card `elem` [Creature, ArtifactCreature]

-- | Whether the effect applies to the target its list names.
targeted :: Effect -> Bool
targeted (AddMana _) = False
targeted _ = True

manaOnly :: [Effect] -> Maybe [Colour]
manaOnly effects =
  if any targeted effects then Nothing else Just (concat [made | AddMana made <- effects])

-- | All colours the card can produce, even as part of a longer spell.
makes :: Card -> Set Colour
makes card = Set.fromList [colour | AddMana made <- effects, colour <- made]
  where
    effects = concat [items | Ability _ items <- abilities card] <> case kind card of
      Instant items -> items
      _ -> []

-- | What each mana ability adds whose one cost is tapping.
tapAbilities :: Card -> [(Ability, [Colour])]
tapAbilities card = [(used, made) | used@(Ability [TapSelf] items) <- abilities card, Just made <- [manaOnly items]]

tapMana :: Card -> [[Colour]]
tapMana = map snd . tapAbilities

-- | Card order.
instance Ord Card where
  compare = comparing key
    where
      key card =
        ( (Down (totalCost (manaCost card)), Down (power card), Down (toughness card))
        , (Set.size (makes card), rank (kind card), generic (manaCost card))
        , [length (filter (== colour) (pips (manaCost card))) | colour <- everyColour]
        , [Set.member colour (makes card) | colour <- everyColour]
        , [Set.member colour (colours card) | colour <- everyColour]
        , cardName card
        , -- No two cards of a file share a name; this only agrees with '=='.
          (kind card, abilities card, keywords card, supertypes card)
        )
      rank :: Kind -> Int
      rank = \case
        Land -> 0
        Creature -> 1
        ArtifactCreature -> 1
        Instant _ -> 2

-- | The cards of a card file, in card order.
newtype Catalog = Catalog [Card]

catalogCards :: Catalog -> [Card]
catalogCards (Catalog listed) = listed

-- | Reads a card file, or says which rule it breaks.
readCatalog :: Text -> Either String Catalog
readCatalog text = do
  file <- maybe (Left "the file is not TOML") Right (Toml.parse text)
  onlyKeys ["card"] file
  listed <- case Map.lookup "card" file of
    Nothing -> Right []
    Just value -> traverse numbered . zip [1 :: Int ..] =<< list value
  let names = map cardName listed
  when (length (nubOrd names) /= length names) $ Left "a name appears twice"
  pure (Catalog (sort listed))
  where
    numbered (place, value) =
      either (\problem -> Left ("card " <> show place <> ": " <> problem)) Right (readCard =<< table value)

-- | The keys of a table and their values.
type Table = Map Text Toml.Value

-- | Reads the value of a key.
type Reader a = Toml.Value -> Either String a

readCard :: Table -> Either String Card
readCard entry = do
  name <- required "name" string entry
  when (Text.null name || Text.any (\c -> c == ',' || c == '=') name) $ Left "not a name"
  cost <- required "mana_cost" readCost entry
  colouring <- case Map.lookup "colors" entry of
    Nothing -> Right (Set.fromList (pips cost))
    Just value -> Set.fromList <$> coloured value
  supers <- distinct "supertype" readSupertype (Map.lookup "supertypes" entry)
  let card k had strength endurance traits = Card name k cost had strength endurance colouring traits supers 0
      common = ["name", "type", "mana_cost", "colors", "supertypes"]
      written = case Map.lookup "ability" entry of
        Nothing -> Right []
        Just value -> fmap sort . traverse readAbility =<< list value
  required "type" string entry >>= \case
    "Land" -> do
      onlyKeys ("ability" : common) entry
      unless (cost == ManaCost 0 []) $ Left "a land with a mana cost"
      (\had -> card Land had 0 0 Set.empty) <$> written
    ty | ty `elem` ["Creature", "Artifact Creature"] -> do
      onlyKeys ("keywords" : "ability" : "power" : "toughness" : common) entry
      strength <- required "power" (number 0 20) entry
      endurance <- required "toughness" (number 0 20) entry
      traits <- distinct "keyword" readKeyword (Map.lookup "keywords" entry)
      (\had -> card (if ty == "Creature" then Creature else ArtifactCreature) had strength endurance traits) <$> written
    "Instant" -> do
      onlyKeys ("discount" : "effect" : common) entry
      -- Casting one asks for a legendary creature, which is not supported.
      when (Set.member Legendary supers) $ Left "a legendary instant"
      effect <- required "effect" readEffects entry
      reduction <- case Map.lookup "discount" entry of
        Nothing -> Right 0
        Just value -> do
          fields <- table value
          onlyKeys ["target", "generic"] fields
          required "target" (word "tapped") fields
          required "generic" (number 0 20) fields
      pure ((card (Instant effect) [] 0 0 Set.empty) {discount = reduction})
    _ -> Left "not a type"

distinct :: Ord a => String -> Reader a -> Maybe Toml.Value -> Either String (Set a)
distinct label parse values = do
  items <- maybe (Right []) (list >=> traverse parse) values
  let unique = Set.fromList items
  unless (Set.size unique == length items) $ Left ("repeated " <> label)
  pure unique

readSupertype :: Reader Supertype
readSupertype value = string value >>= \case
  "Basic" -> Right Basic
  "Legendary" -> Right Legendary
  _ -> Left "unknown supertype"

readKeyword :: Reader Keyword
readKeyword value = string value >>= \case
  "flying" -> Right Flying
  "reach" -> Right Reach
  "defender" -> Right Defender
  "vigilance" -> Right Vigilance
  "hexproof" -> Right Hexproof
  "indestructible" -> Right Indestructible
  "deathtouch" -> Right Deathtouch
  "first_strike" -> Right FirstStrike
  "double_strike" -> Right DoubleStrike
  "lifelink" -> Right Lifelink
  "trample" -> Right Trample
  "needs_companion" -> Right NeedsCompanion
  _ -> Left "unknown keyword"

readAbility :: Reader Ability
readAbility value = do
  entry <- table value
  onlyKeys ["cost", "effect"] entry
  written <- required "cost" list entry
  when (length written > 6) $ Left "more than six items in a cost"
  price <- sort <$> traverse readComponent written
  unless (TapSelf `elem` price || SacrificeSelf `elem` price) $
    Left "an ability that neither taps nor sacrifices"
  Ability price <$> required "effect" readEffects entry

readComponent :: Reader Component
readComponent value =
  table value >>= \entry -> case Map.toList entry of
    [("mana", due)] -> Mana <$> readCost due
    [("tap", yes)] -> TapSelf <$ true yes
    [("sacrifice", yes)] -> SacrificeSelf <$ true yes
    _ -> Left "not a cost"

readEffects :: Reader [Effect]
readEffects value = list value >>= \case
  [] -> Left "empty effect list"
  items ->
    if length items > 6
      then Left "more than six effects in a list"
      else do
        effects <- traverse (table >=> readEffect) items
        -- Damage is to any target and every other targeted effect to a
        -- creature: two clauses, which would need two targets.
        let hits effect = case effect of
              Damage _ -> True
              _ -> False
        when (any hits effects && any (\effect -> targeted effect && not (hits effect)) effects) $
          Left "an effect list names one target"
        -- Nothing is both made larger or given a keyword and destroyed.
        let boosts effect = case effect of
              Pump _ _ -> True
              Grant _ -> True
              _ -> False
            destroys effect = case effect of
              Destroy {} -> True
              _ -> False
        when (any boosts effects && any destroys effects) $
          Left "an effect list cannot both pump or grant and destroy"
        pure effects

readEffect :: Table -> Either String Effect
readEffect entry = case filter (`Map.member` entry) ["add_mana", "damage", "pump", "grant", "destroy"] of
  "add_mana" : _ -> do
      onlyKeys ["add_mana"] entry
      made <- required "add_mana" coloured entry
      when (null made || length made > 20) $ Left "not 1 to 20 letters"
      pure (AddMana made)
  "damage" : _ -> do
      onlyKeys ["damage", "target"] entry
      required "target" (word "any") entry
      Damage <$> required "damage" (number 1 20) entry
  "pump" : _ -> do
      onlyKeys ["pump", "target"] entry
      required "target" (word "creature") entry
      required "pump" list entry >>= \case
        [first, second] -> do
          up <- number 0 20 first
          tougher <- number 0 20 second
          when (up == 0 && tougher == 0) $ Left "a power and a toughness of 0"
          pure (Pump up tougher)
        _ -> Left "not a power and a toughness"
  "grant" : _ -> do
      onlyKeys ["grant", "target"] entry
      required "target" (word "creature") entry
      trait <- required "grant" readKeyword entry
      unless (trait `elem` [FirstStrike, Trample, Indestructible, Hexproof, Deathtouch, Lifelink, Vigilance]) $
        Left "keyword cannot be granted"
      pure (Grant trait)
  "destroy" : _ -> do
      onlyKeys ["destroy", "target", "nonblack", "nonartifact", "max_toughness"] entry
      required "destroy" true entry
      required "target" (word "creature") entry
      nonblack <- maybe (Right False) boolean (Map.lookup "nonblack" entry)
      nonartifact <- traverse true (Map.lookup "nonartifact" entry)
      Destroy nonblack (nonartifact == Just ()) <$> traverse (number 0 20) (Map.lookup "max_toughness" entry)
  _ -> Left "not an effect"

onlyKeys :: [Text] -> Table -> Either String ()
onlyKeys allowed entry = mapM_ refuse (filter (`notElem` allowed) (Map.keys entry))
  where
    refuse key = Left ("the key " <> show key <> " is not allowed")

required :: Text -> Reader a -> Table -> Either String a
required key reader entry =
  maybe (Left ("the key " <> show key <> " is missing")) reader (Map.lookup key entry)

table :: Reader Table
table = \case
  Toml.Table entry -> Right entry
  _ -> Left "not a table"

list :: Reader [Toml.Value]
list = \case
  Toml.Array values -> Right values
  _ -> Left "not a list"

string :: Reader Text
string = \case
  Toml.String chars -> Right chars
  _ -> Left "not a string"

boolean :: Reader Bool
boolean = \case
  Toml.Boolean value -> Right value
  _ -> Left "not true or false"

true :: Reader ()
true value = boolean value >>= \yes -> unless yes (Left "not true")

word :: Text -> Reader ()
word expected value = string value >>= \found -> unless (found == expected) (Left "not a target")

number :: Integer -> Integer -> Reader Natural
number low high = \case
  Toml.Integer found | found >= low, found <= high -> Right (fromInteger found)
  _ -> Left ("not a number from " <> show low <> " to " <> show high)

-- | A number, letters, or a number and then letters.
readCost :: Reader ManaCost
readCost value = do
  field <- string value
  let (digits, rest) = Text.span isDigit field
  when (Text.null field) $ Left "not a mana cost"
  anyColour <- case decimal digits of
    Right (found, _) -> Right found
    Left _ -> Right 0
  cost <- ManaCost anyColour <$> colourLetters rest
  when (totalCost cost > 10000) $ Left "a cost is at most 10000"
  pure cost

-- | The colours of a string of letters, in the order they are paid.
coloured :: Reader [Colour]
coloured value = string value >>= colourLetters

colourLetters :: Text -> Either String [Colour]
colourLetters =
  maybe (Left "not colour letters") (Right . sort)
    . traverse (`lookup` zip "WUBRG" everyColour)
    . Text.unpack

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
