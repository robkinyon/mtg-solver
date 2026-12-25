import Mtg.Turn

/-! Facts about a turn that `play` needs to end. Checked by Lean; nothing here needs review. -/

namespace Mtg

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

end Mtg
