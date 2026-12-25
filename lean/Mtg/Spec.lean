import Mtg.Game

/-! The clauses of `spec/goals.md`, as statements without proofs. People review this file;
`Mtg/Guarantees.lean` proves each one. -/

namespace Mtg.Spec

open TurnGame

/-- What a game is: the move chosen is made, again and again, until one has a winner. -/
inductive Reaches {State Move View : Type} (game : Game State Move View)
    (strategies : Side → Strategy View Move) : State → Side → Prop where
  | won {state winner} : game.apply state (game.choice strategies state) = .won winner →
      Reaches game strategies state winner
  | next {state next winner} : game.apply state (game.choice strategies state) = .next next →
      Reaches game strategies next winner → Reaches game strategies state winner

def DECK_1_1 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    ∃ after, player.draw = some after ∧
      ∀ other, player.library.cards.count other
        = after.library.cards.count other + if card = other then 1 else 0

def DECK_1_2 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    player.draw = some ({ player with library := .ofList rest }.take card)

def GAME_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.mover = match move with
      | .play _ => state.mover
      | .endTurn => state.mover.other

def GAME_1_2 : Prop :=
  ∀ state next : State, state.apply .endTurn = .next next →
    ∃ card, state.them.library.cards = card :: next.me.library.cards

def GAME_1_3 : Prop :=
  (∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).me.library.cards = mine.drop handSize ∧
      (State.start first mine theirs).them.library.cards = theirs.drop handSize) ∧
  ∀ (state : State) (creature : Card), ∃ next, state.apply (.play creature) = .next next ∧
    next.me.library = state.me.library ∧ next.them.library = state.them.library

def GAME_1_4 : Prop :=
  ∀ (state next : State) (card : Card) (rest : List Card),
    state.them.library.cards = card :: rest → state.apply .endTurn = .next next →
      next.me = { state.them with library := .ofList rest }.take card

def GAME_2_1 : Prop :=
  ∀ state : State, state.them.library.cards = [] → state.apply .endTurn = .won state.mover

def GAME_3_1 : Prop :=
  ∀ (strategies : Side → Strategy View Move) (state : State),
    Reaches creatureGame strategies state (creatureGame.play strategies state)

def GAME_3_2 : Prop :=
  ∀ (strategies : Side → Strategy View Move) (state : State) (first second : Side),
    Reaches creatureGame strategies state first →
      Reaches creatureGame strategies state second → first = second

def SAMPLE_1_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (games number : Nat), number < games →
    (winners deckA deckB seed games)[number]? = some (game deckA deckB seed number)

def SAMPLE_1_2 : Prop :=
  ∀ first second : List String, first.Perm second → Deck.ofTexts? first = Deck.ofTexts? second

def PLAY_1_1 : Prop :=
  ∀ (State Move View : Type) (game : Game State Move View)
    (strategies : Side → Strategy View Move) (state : State),
    game.choice strategies state ∈ game.moves state ∧
      game.play strategies state
        = match game.apply state (game.choice strategies state) with
          | .won winner => winner
          | .next next => game.play strategies next

def PLAY_2_1 : Prop :=
  ∀ (state : State) (move : Move) (next : State), move ∈ state.moves →
    state.apply move = .next next → next.count < state.count

def PLAY_2_2 : Prop :=
  ∀ (State Move View : Type) (game : Game State Move View)
    (strategies : Side → Strategy View Move) (state : State),
    Reaches game strategies state (game.play strategies state)

def PLAY_3_1 : Prop :=
  ∀ (state : State) (mine theirs : List Card),
    mine.Perm state.me.library.cards → theirs.Perm state.them.library.cards →
      let reordered : State := { state with
        me := { state.me with library := .ofList mine }
        them := { state.them with library := .ofList theirs } }
      creatureGame.view reordered = creatureGame.view state ∧
        creatureGame.moves reordered = creatureGame.moves state

end Mtg.Spec
