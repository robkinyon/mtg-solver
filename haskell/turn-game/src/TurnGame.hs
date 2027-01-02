{-# LANGUAGE Safe #-}

-- | Games of two players who move one at a time, until one of them wins. What is
-- random is settled in the starting state, so a game is a function of its rules,
-- its strategies and that state.
module TurnGame
  ( Side (..)
  , other
  , Game (..)
  , Strategy (..)
  , step
  , playOut
  ) where

import Data.List.NonEmpty (NonEmpty)
import Numeric.Natural (Natural)

-- | One of the two players.
data Side = A | B
  deriving (Eq)

other :: Side -> Side
other A = B
other B = A

-- | The rules of a game.
data Game state move event view = Game
  { toMove :: state -> Side
  -- ^ Whose move it is.
  , legalMoves :: state -> NonEmpty move
  , apply :: move -> state -> Either Side state
  -- ^ The winner, or the next state. Only asked of a legal move. Collects no
  -- events, as sampling does not.
  , make :: move -> state -> (Either Side state, [event])
  -- ^ The same move with the events that say what happened.
  , replay :: [event] -> state -> Maybe (Either Side state)
  -- ^ What applying the events in order leads to; none if one does not fit.
  , view :: state -> view
  -- ^ What the player to move can see.
  , count :: state -> Natural
  -- ^ Every legal move that does not end the game lowers this, so every game
  -- ends.
  }

-- | A player's way of choosing a move from the view and the legal moves. It is
-- given nothing else. The choices are of a type it knows nothing of but the
-- move each one stands for, so what it returns is one of those it was given.
newtype Strategy view move
  = Strategy (forall choice. (choice -> move) -> view -> NonEmpty choice -> choice)

-- | Makes the move that the strategy of the player to move picks.
step :: Game state move event view -> (Side -> Strategy view move) -> state -> Either Side state
step game strategies state = case strategies (toMove game state) of
  Strategy pick -> apply game (pick id (view game state) (legalMoves game state)) state

-- | Who wins from a state.
playOut :: Game state move event view -> (Side -> Strategy view move) -> state -> Side
playOut game strategies = either id (playOut game strategies) . step game strategies
