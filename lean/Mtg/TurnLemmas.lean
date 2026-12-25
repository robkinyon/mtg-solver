import Mtg.Turn

/-! Facts about the moves that the game cannot be defined without. Checked by Lean; nothing here
needs review. -/

namespace Mtg

/-- Spec: chapter 3, "a library is drawn from the front"; DECK-1.
Why: a library is nothing but its cards, so the clauses can say what one holds by its cards
alone. -/
theorem Library.eq_ofList (library : Library) : library = .ofList library.cards := by
  obtain ⟨cards, size, rfl⟩ := library
  rfl

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.2 is this, and ending a turn needs it to show that games end. -/
theorem Player.draw_cons (player : Player) (card : Card) (rest : List Card)
    (front : player.library.cards = card :: rest) :
    player.draw = some ({ player with library := .ofList rest }.take card) := by
  obtain ⟨life, creatures, blanks, power, library⟩ := player
  rw [library.eq_ofList, front]
  rfl

/-- Spec: GAME-2, "a player who must draw from an empty library loses at once".
Why: GAME-2.1, and GAME-1.2, which needs that a turn that goes on did draw. -/
theorem Player.draw_nil (player : Player) (empty : player.library.cards = []) :
    player.draw = none := by
  obtain ⟨life, creatures, blanks, power, library⟩ := player
  rw [library.eq_ofList, empty]
  rfl

/-- Spec: chapter 4, "the legal moves from a state, at least one"; PLAY-2, SAFE-2.
Why: the layer only takes a game that always has a move; ending the turn is one. -/
theorem State.some_move (state : State) : state.moves ≠ [] := by
  simp [State.moves]

/-- Spec: chapter 4, "ending the turn begins the opponent's turn"; chapter 3, turn steps 1 and 2.
Why: PLAY-2.1, GAME-1.1, 1.2 and 1.4 all need what a turn ended into holds: the opponent has
drawn, and the attack has changed only the life of the player who ended. -/
theorem State.endTurn_draws {state next : State} (ended : state.apply .endTurn = .next next) :
    next.mover = state.mover.other ∧ state.them.draw = some next.me ∧
      next.them.creatures = state.me.creatures ∧ next.them.library = state.me.library := by
  simp only [State.apply, State.begin, State.pass] at ended
  cases drawn : state.them.draw with
  | none => simp [drawn] at ended
  | some me =>
    simp only [drawn] at ended
    by_cases dead : state.me.life - me.power = 0
    · simp [dead] at ended
    · simp only [dead, ↓reduceIte] at ended
      cases ended
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Spec: PLAY-2.1, "every legal move that does not end the game lowers the count"; SAFE-2.
Why: the layer only takes a game with such a count, which is what makes `play` end. -/
theorem State.apply_lowers (state : State) (move : Move) (next : State)
    (legal : move ∈ state.moves) (moved : state.apply move = .next next) :
    next.count < state.count := by
  cases move with
  | play creature =>
    have held : creature ∈ state.me.creatures := by
      simpa [State.moves] using legal
    cases moved
    have := List.length_pos_of_mem held
    simp only [State.count, Player.deploy, List.length_erase_of_mem held]
    omega
  | endTurn =>
    obtain ⟨_, drawn, hand, deck⟩ := State.endTurn_draws moved
    cases library : state.them.library.cards with
    | nil => simp [state.them.draw_nil library] at drawn
    | cons card rest =>
      rw [state.them.draw_cons card rest library, Option.some.injEq] at drawn
      simp only [State.count, hand, deck, ← drawn, Player.take, library, List.length_cons]
      split <;> simp [Library.ofList] <;> omega

end Mtg
