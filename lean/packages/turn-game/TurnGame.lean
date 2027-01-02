/-! Two-player turn games: what a game gives, what a strategy is given, and how a game is played
out. Reviewed by a person.

A game is a function of its rules, its strategies and its starting state: there is no chance
here, so whatever is random must be settled in that state. -/

namespace TurnGame

/-- One of the two players. -/
inductive Side where
  | a
  | b

def Side.other : Side → Side
  | .a => .b
  | .b => .a

/-- What a move leads to. -/
inductive Outcome (State : Type) where
  | next (state : State)
  | won (winner : Side)

/-- The rules of a game. A `State` is the game between two moves. -/
structure Game (State Move View Event : Type) where
  /-- Whose move it is. -/
  mover : State → Side
  /-- The legal moves. -/
  moves : State → List Move
  /-- There is always a legal move. -/
  some_move : ∀ state, moves state ≠ []
  /-- What a move does. Only its results on legal moves are ever used. -/
  apply : State → Move → Outcome State
  /-- What a move does, with the events that say how: what whoever makes a move calls. -/
  make : State → Move → Outcome State × List Event
  /-- Making a move does what `apply` says. Sampling calls `apply`, which collects no events. -/
  make_apply : ∀ state move, (make state move).1 = apply state move
  /-- What the events of a move lead to, or nothing when one of them does not fit. -/
  replay : List Event → State → Option (Outcome State)
  /-- What the player to move can see. -/
  view : State → View
  /-- Some number is lowered by every legal move that does not end the game. It is only ever
  needed to show that games end, so it is never computed. -/
  counted : ∃ count : State → Nat, ∀ state move next, move ∈ moves state →
    apply state move = .next next → count next < count state

/-- Picks one of the legal moves. It is given these and the view, and nothing else. -/
abbrev Strategy (View Move : Type) :=
  View → (moves : List Move) → moves ≠ [] → { move // move ∈ moves }

variable {State Move View Event : Type}

/-- The move that the strategy of the player to move picks. -/
def Game.choice (game : Game State Move View Event) (strategies : Side → Strategy View Move)
    (state : State) : Move :=
  (strategies (game.mover state) (game.view state) (game.moves state) (game.some_move state)).val

/-- The winner, each player moving by their strategy from `state` on. -/
def Game.play (game : Game State Move View Event) (strategies : Side → Strategy View Move)
    (state : State) : Side :=
  match _moved : game.apply state (game.choice strategies state) with
  | .won winner => winner
  | .next next => game.play strategies next
termination_by Classical.choose game.counted state
decreasing_by
  exact Classical.choose_spec game.counted _ _ _ (Subtype.property _) _moved

end TurnGame
