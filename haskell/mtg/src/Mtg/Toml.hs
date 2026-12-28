{-# LANGUAGE Trustworthy #-}

-- | The part of the TOML package the card file needs, for modules under Safe
-- Haskell. The package itself is trusted here.
module Mtg.Toml
  ( Value (..)
  , parse
  ) where

import Data.Map.Strict (Map)
import Data.Text (Text)
import TOML (Value (..), decode)

-- | The keys of a file, if it is TOML.
parse :: Text -> Maybe (Map Text Value)
parse text = case decode text of
  Right (Table keys) -> Just keys
  _ -> Nothing
