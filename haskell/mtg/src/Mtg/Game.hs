{-# LANGUAGE Safe #-}

-- | The rules: the state of a game, what may be done and what it does.
module Mtg.Game
  ( Player (..)
  , State (..)
  , Move (..)
  , View (..)
  , deal
  , draw
  , creatureGame
  ) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (delete, genericLength, sort, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Mtg.Card
import Numeric.Natural (Natural)
import TurnGame

data Player = Player
  { life :: !Natural
  , hand :: ![Card]
  , library :: ![Card]
  -- ^ The next card to draw first.
  , creatures :: ![Card]
  -- ^ The creatures on the battlefield.
  , untapped :: ![Card]
  -- ^ The untapped lands on the battlefield.
  , tapped :: ![Card]
  -- ^ The tapped lands on the battlefield.
  }

-- | A game between two moves, in a turn that has begun.
data State = State
  { mover :: !Side
  -- ^ Whose turn it is.
  , moving :: !Player
  -- ^ The mover.
  , waiting :: !Player
  -- ^ The mover's opponent.
  , turnNumber :: !Natural
  , landPlayed :: !Bool
  -- ^ Whether the mover has played a land this turn.
  }

data Move
  = -- | Put a land from hand onto the battlefield.
    PlayLand Card
  | -- | Tap these untapped lands, which pay for the creature in hand, and put it
    -- onto the battlefield.
    Cast Card [Card]
  | -- | End the turn.
    End

-- | What the player to move can see. The fields are lazy: a strategy that does
-- not look costs nothing.
data View = View
  { myLife :: Natural
  , theirLife :: Natural
  , myLibrary :: Natural
  -- ^ How many cards are left to draw.
  , theirLibrary :: Natural
  , seenTurn :: Natural
  , theirHand :: Natural
  -- ^ How many cards the opponent holds.
  , myHand :: [Card]
  -- ^ This and the lists below are in card order.
  , myBattlefield :: [Card]
  , theirBattlefield :: [Card]
  , myUntapped :: [Card]
  , theirUntapped :: [Card]
  , myLandPlayed :: Bool
  }

-- | The start of a game, from who opens it and the libraries of A and of B. The
-- first turn has begun, with no card drawn and nothing to attack with.
deal :: Side -> [Card] -> [Card] -> State
deal opener libraryA libraryB = case opener of
  A -> start (player libraryA) (player libraryB)
  B -> start (player libraryB) (player libraryA)
  where
    start first second = State opener first second 1 False
    player shuffled =
      let (held, rest) = splitAt 7 shuffled
       in Player 20 held rest [] [] []

-- | The next card of the player's library, and the player with it in hand. There
-- is none if the library is empty.
draw :: Player -> Maybe (Card, Player)
draw player = case library player of
  [] -> Nothing
  card : rest -> Just (card, player {hand = card : hand player, library = rest})

-- | Ends the mover's turn and begins the opponent's, who untaps, draws and then
-- attacks.
endTurn :: State -> Either Side State
endTurn (State side ending next number _) = case draw untappedNext of
  Nothing -> Left side
  Just (_, drawn) ->
    let attack = sum (map power (creatures drawn))
     in if attack >= life ending
          then Left (other side)
          else Right (State (other side) drawn ending {life = life ending - attack} (number + 1) False)
  where
    untappedNext = next {untapped = untapped next <> tapped next, tapped = []}

-- | Puts a land the mover holds onto the battlefield.
playLand :: Card -> State -> State
playLand card state =
  state
    { moving = player {hand = delete card (hand player), untapped = card : untapped player}
    , landPlayed = True
    }
  where
    player = moving state

-- | Taps the lands and puts a creature the mover holds onto the battlefield.
cast :: Card -> [Card] -> State -> State
cast card spent state =
  state
    { moving =
        player
          { hand = delete card (hand player)
          , creatures = card : creatures player
          , untapped = untapped player \\ spent
          , tapped = spent <> tapped player
          }
    }
  where
    player = moving state

legal :: State -> NonEmpty Move
legal state = foldr NonEmpty.cons (End :| []) (lands <> spells)
  where
    player = moving state
    held = nubOrd (hand player)
    lands = [PlayLand card | not (landPlayed state), card <- held, kind card == Land]
    spells =
      [ Cast card spent
      | card <- held
      , kind card == Creature
      , spent <- payments (cost card) (untapped player)
      ]

-- | The game of lands and creatures.
creatureGame :: Game State Move View
creatureGame =
  Game
    { toMove = mover
    , legalMoves = legal
    , apply = \move state -> case move of
        PlayLand card -> Right (playLand card state)
        Cast card spent -> Right (cast card spent state)
        End -> endTurn state
    , view = \(State _ mine theirs number played) ->
        View
          { myLife = life mine
          , theirLife = life theirs
          , myLibrary = genericLength (library mine)
          , theirLibrary = genericLength (library theirs)
          , seenTurn = number
          , theirHand = genericLength (hand theirs)
          , myHand = sort (hand mine)
          , myBattlefield = battlefield mine
          , theirBattlefield = battlefield theirs
          , myUntapped = sort (untapped mine)
          , theirUntapped = sort (untapped theirs)
          , myLandPlayed = played
          }
    , -- A card drawn counts once in hand, so twice in a library.
      count = \state ->
        let mine = moving state
            theirs = waiting state
         in 2 * (genericLength (library mine) + genericLength (library theirs))
              + genericLength (hand mine)
              + genericLength (hand theirs)
    }
  where
    battlefield player = sort (creatures player <> untapped player <> tapped player)
