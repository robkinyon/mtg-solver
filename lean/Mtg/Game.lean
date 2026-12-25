import Mtg.Deck
import SeededShuffle

/-! A game between two decks of creatures and blanks.

A turn is a function of the state and the card drawn. The libraries are not part of the state:
`play` holds them and draws from them.

SAFE-1: nothing is indexed, and life, a `Nat`, stops at 0.
SAFE-2: `play` recurses on the cards left to draw. -/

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

/-! ## Turns -/

/-- GAME-1, turns alternate, and no later turn is the game's first. -/
theorem State.turn_alternates (state next : State) (drawn : Option Card)
    (continues : state.turn drawn = .ok next) :
    next.mover = state.mover.other ∧ next.opening = false := by
  have mover : ∀ drew, state.draw drawn = .ok drew → drew.mover = state.mover := by
    intro drew same
    unfold State.draw at same
    split at same
    · cases same
      rfl
    · cases drawn with
      | none => cases same
      | some card =>
        cases same
        rfl
  unfold State.turn at continues
  cases drew : state.draw drawn with
  | error winner =>
    rw [drew] at continues
    cases continues
  | ok after =>
    rw [drew] at continues
    change after.act = .ok next at continues
    unfold State.act at continues
    dsimp only at continues
    split at continues
    · cases continues
    · cases continues
      exact ⟨congrArg Side.other (mover after drew), rfl⟩

/-- GAME-2, the turn: a player due a card from an empty library loses. -/
theorem State.turn_empty (state : State) (later : state.opening = false) :
    state.turn none = .error state.mover.other := by
  simp only [State.turn, State.draw, later]
  rfl

/-- The library to draw from and what is left of it, if this turn draws. -/
def State.fromLibrary (state : State) (library : List Card) : Option Card × List Card :=
  if state.opening then (none, library) else (library.head?, library.tail)

/-- DECK-1: a draw removes exactly one copy of the card drawn and changes nothing else. The
library loses its front card, so every other card stays, as often and in the same order. -/
theorem State.fromLibrary_removes (state : State) (library rest : List Card) (card : Card)
    (drawn : state.fromLibrary library = (some card, rest)) :
    library = card :: rest ∧
      ∀ other, library.count other = rest.count other + if card = other then 1 else 0 := by
  unfold State.fromLibrary at drawn
  split at drawn
  · cases drawn
  · obtain ⟨first, rfl⟩ := Prod.mk.inj drawn
    have whole : library = card :: library.tail := by
      cases library with
      | nil => cases first
      | cons head tail =>
        cases first
        rfl
    refine ⟨whole, fun other => ?_⟩
    have counted : (card :: library.tail).count other
        = library.tail.count other + if card = other then 1 else 0 := by
      simp [List.count_cons]
    rwa [← whole] at counted

/-- DECK-1, the hand: the draw of a turn puts the card there and changes nothing else. -/
theorem State.draw_takes (state : State) (card : Card) (later : state.opening = false) :
    state.draw (some card) = .ok { state with me := state.me.take card } := by
  simp [State.draw, later]

/-! ## Games -/

/-- The winner, from `state` with `mine` the library of the player to move.

GAME-3: this is a total function into the two sides, so every game ends and has one winner. -/
def play (state : State) (mine theirs : List Card) : Side :=
  match _turn : state.turn (state.fromLibrary mine).1 with
  | .error winner => winner
  | .ok next => play next theirs (state.fromLibrary mine).2
termination_by mine.length + theirs.length + state.opening.toNat
decreasing_by
  have later := (state.turn_alternates next _ _turn).2
  cases opening : state.opening with
  | true => simp [State.fromLibrary, opening, later]; omega
  | false =>
    cases mine with
    | nil =>
      simp [State.fromLibrary, opening, state.turn_empty opening] at _turn
    | cons card rest => simp [State.fromLibrary, opening, later]; omega

/-- One turn of `play`, without the termination bookkeeping. -/
theorem play_turn (state : State) (mine theirs : List Card) :
    play state mine theirs =
      match state.turn (state.fromLibrary mine).1 with
      | .error winner => winner
      | .ok next => play next theirs (state.fromLibrary mine).2 := by
  rw [play]
  split <;> rename_i same <;> rw [same]

/-- GAME-1, the first turn: it leaves the library as it was. -/
theorem play_opening (state : State) (mine theirs : List Card) (first : state.opening = true) :
    play state mine theirs =
      match state.turn none with
      | .error winner => winner
      | .ok next => play next theirs mine := by
  rw [play_turn]
  simp only [State.fromLibrary, first, ↓reduceIte]

/-- GAME-1, every other turn: it draws the front card of the mover's library. -/
theorem play_later (state : State) (card : Card) (rest theirs : List Card)
    (later : state.opening = false) :
    play state (card :: rest) theirs =
      match state.turn (some card) with
      | .error winner => winner
      | .ok next => play next theirs rest := by
  rw [play_turn]
  simp only [State.fromLibrary, later, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
    List.tail_cons]

/-- GAME-2: a player who must draw from an empty library loses at once. -/
theorem play_empty (state : State) (theirs : List Card) (later : state.opening = false) :
    play state [] theirs = state.mover.other := by
  rw [play_turn]
  simp only [State.fromLibrary, later, Bool.false_eq_true, ↓reduceIte, List.head?_nil,
    state.turn_empty later]

/-- A opens even games and B odd ones. -/
def opener (number : Nat) : Side :=
  if number % 2 = 0 then .a else .b

/-- The library each side starts game `number` with. -/
def library (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side → List Card
  | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
  | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short

/-- The state before the first turn, with `mine` the library of the player who opens. -/
def State.start (first : Side) (mine theirs : List Card) : State :=
  ⟨first, true, .deal mine, .deal theirs⟩

/-- The winner of game `number`.

SAMPLE-1: a function of the decks, the seed and the game's number; the one strategy, to play
every creature, is part of the rules. -/
def game (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Side :=
  let first := opener number
  let mine := library deckA deckB seed number first
  let theirs := library deckA deckB seed number first.other
  play (.start first mine theirs) (mine.drop handSize) (theirs.drop handSize)

/-- GAME-3: exactly one of the two players wins. -/
theorem game_one_winner (deckA deckB : Deck) (seed : UInt64) (number : Nat) :
    (game deckA deckB seed number = .a ∨ game deckA deckB seed number = .b) ∧
      ¬(game deckA deckB seed number = .a ∧ game deckA deckB seed number = .b) := by
  cases game deckA deckB seed number <;> simp

/-- The winners of games 0 to `games - 1`. -/
def winners (deckA deckB : Deck) (seed : UInt64) (games : Nat) : List Side :=
  (List.range games).map (game deckA deckB seed)

/-- SAMPLE-1, the run: a game's winner does not depend on how many games are played. -/
theorem winners_game (deckA deckB : Deck) (seed : UInt64) (games number : Nat)
    (played : number < games) :
    (winners deckA deckB seed games)[number]? = some (game deckA deckB seed number) := by
  simp [winners, played]

end Mtg
