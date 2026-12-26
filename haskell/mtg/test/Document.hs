-- | A card file as a tree, so that the statements can speak of one file being a
-- reordering of another.
module Document
  ( Toml (..)
  , render
  , unordered
  , lettersSorted
  ) where

import Data.List (mapAccumL, intercalate, sort)
import Data.Text (Text)
import Data.Text qualified as Text

data Toml
  = S String
  | I Integer
  | Flag Bool
  | L [Toml]
  | T [(String, Toml)]
  deriving (Eq, Ord, Show)

-- | The text of a file with these cards, keys and items in the order given.
render :: [Toml] -> Text
render = Text.pack . concatMap card
  where
    card (T keys) = "[[card]]\n" <> concatMap line keys
    card other = "card = " <> value other <> "\n"
    line (key, held) = key <> " = " <> value held <> "\n"
    value = \case
      S chars -> "\"" <> concatMap escaped chars <> "\""
      I number -> show number
      Flag yes -> if yes then "true" else "false"
      L items -> "[" <> intercalate ", " (map value items) <> "]"
      T keys -> "{" <> intercalate ", " [key <> " = " <> value held | (key, held) <- keys] <> "}"

    escaped c
      | c `elem` "\"\\" = ['\\', c]
      | otherwise = [c]

-- | The file with what has no order put in one: the cards, the keys of every
-- table, a card's abilities and a cost's items.
unordered :: [Toml] -> [Toml]
unordered = sort . map inside
  where
    inside (T keys) = T (sort [(key, under key (inside held)) | (key, held) <- keys])
    inside (L items) = L (map inside items)
    inside other = other
    under key (L items) | key `elem` ["ability", "cost"] = L (sort items)
    under _ held = held

-- | The file with every string of colour letters in one order: those of
-- mana_cost, colors, mana and add_mana. Anything else stays where it is.
lettersSorted :: [Toml] -> [Toml]
lettersSorted = map inside
  where
    inside (T keys) = T [(key, under key (inside held)) | (key, held) <- keys]
    inside (L items) = L (map inside items)
    inside other = other
    under key (S chars)
      | key `elem` ["mana_cost", "colors", "mana", "add_mana"] =
          S (snd (mapAccumL place (sort (filter letter chars)) chars))
    under _ held = held
    letter = (`elem` "WUBRG")
    place (next : left) c | letter c = (left, next)
    place left c = (left, c)
