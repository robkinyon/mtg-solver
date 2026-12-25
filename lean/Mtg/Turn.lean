import Mtg.Deck

/-! What a turn is, between two decks of creatures and blanks. Reviewed by a person.

A turn is a function of the state and the card drawn. The libraries are not part of the state:
`play` holds them and draws from them.

SAFE-1: nothing is indexed, and life, a `Nat`, stops at 0. -/

namespace Mtg

inductive Side where
  | a
  | b

def Side.other : Side → Side
  | .a => .b
  | .b => .a

/-- A player. Only how many blanks they hold and the total power on their battlefield can
matter, so that is what is kept of those. -/
structure Player where
  life : Nat
  creatures : List Card
  blanks : Nat
  power : Nat

/-- The player with `card` added to their hand. -/
def Player.take (player : Player) (card : Card) : Player :=
  if card = 0 then { player with blanks := player.blanks + 1 }
  else { player with creatures := card :: player.creatures }

def startingLife : Nat := 20

def handSize : Nat := 7

/-- A player at the start, holding the first cards of their library. -/
def Player.deal (library : List Card) : Player :=
  (library.take handSize).foldl Player.take ⟨startingLife, [], 0, 0⟩

/-- Every creature in hand enters the battlefield. -/
def Player.deploy (player : Player) : Player :=
  { player with creatures := [], power := player.power + player.creatures.sum }

/-- The game between two turns. -/
structure State where
  /-- Whose turn is next. -/
  mover : Side
  /-- Whether that turn is the game's first. -/
  opening : Bool
  /-- The player about to move. -/
  me : Player
  /-- Their opponent. -/
  them : Player

/-- The draw of a turn: none on the game's first; `none` stands for an empty library. -/
def State.draw (state : State) (drawn : Option Card) : Except Side State :=
  if state.opening then .ok state
  else match drawn with
    | none => .error state.mover.other
    | some card => .ok { state with me := state.me.take card }

/-- The attack and the creatures played, then the opponent is to move. -/
def State.act (state : State) : Except Side State :=
  let life := state.them.life - state.me.power
  if life = 0 then .error state.mover
  else .ok ⟨state.mover.other, false, { state.them with life }, state.me.deploy⟩

/-- A turn: the next state, or the winner. -/
def State.turn (state : State) (drawn : Option Card) : Except Side State :=
  state.draw drawn >>= State.act

end Mtg
