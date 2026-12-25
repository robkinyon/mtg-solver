import Mtg.Game

/-! The clauses of `spec/goals.md`, as statements without proofs. People review this file;
`Mtg/Guarantees.lean` proves each one. -/

namespace Mtg.Spec

/-- What a game is: turns, drawing from the front of the mover's library after the first, until
one of them has a winner. -/
inductive Reaches : State → List Card → List Card → Side → Prop where
  | firstEnds {state mine theirs winner} : state.opening = true →
      state.turn none = .error winner → Reaches state mine theirs winner
  | firstContinues {state next mine theirs winner} : state.opening = true →
      state.turn none = .ok next → Reaches next theirs mine winner →
      Reaches state mine theirs winner
  | empty {state theirs} : state.opening = false → Reaches state [] theirs state.mover.other
  | laterEnds {state card rest theirs winner} : state.opening = false →
      state.turn (some card) = .error winner → Reaches state (card :: rest) theirs winner
  | laterContinues {state next card rest theirs winner} : state.opening = false →
      state.turn (some card) = .ok next → Reaches next theirs rest winner →
      Reaches state (card :: rest) theirs winner

def DECK_1_1 : Prop :=
  ∀ (state : State) (library rest : List Card) (card : Card),
    state.fromLibrary library = (some card, rest) →
      ∀ other, library.count other = rest.count other + if card = other then 1 else 0

def DECK_1_2 : Prop :=
  ∀ (state : State) (card : Card), state.opening = false →
    state.draw (some card) = .ok { state with me := state.me.take card }

def GAME_1_1 : Prop :=
  ∀ (state next : State) (drawn : Option Card),
    state.turn drawn = .ok next → next.mover = state.mover.other

def GAME_1_2 : Prop :=
  ∀ (state next : State) (drawn : Option Card),
    state.turn drawn = .ok next → next.opening = false

def GAME_1_3 : Prop :=
  ∀ (state : State) (library : List Card), state.opening = true →
    state.fromLibrary library = (none, library)

def GAME_1_4 : Prop :=
  ∀ (state : State) (card : Card) (rest : List Card), state.opening = false →
    state.fromLibrary (card :: rest) = (some card, rest)

def GAME_2_1 : Prop :=
  ∀ state : State, state.opening = false → state.turn none = .error state.mover.other

def GAME_3_1 : Prop :=
  ∀ (state : State) (mine theirs : List Card), Reaches state mine theirs (play state mine theirs)

def GAME_3_2 : Prop :=
  ∀ (state : State) (mine theirs : List Card) (first second : Side),
    Reaches state mine theirs first → Reaches state mine theirs second → first = second

def SAMPLE_1_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (games number : Nat), number < games →
    (winners deckA deckB seed games)[number]? = some (game deckA deckB seed number)

def SAMPLE_1_2 : Prop :=
  ∀ first second : List String, first.Perm second → Deck.ofTexts? first = Deck.ofTexts? second

end Mtg.Spec
