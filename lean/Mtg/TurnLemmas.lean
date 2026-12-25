import Mtg.Turn

/-! Facts about a turn that `play` needs to end. Checked by Lean; nothing here needs review. -/

namespace Mtg

/-- Spec: GAME-1.1 and 1.2; SAFE-2, "every loop and recursion ends".
Why: both clauses rest on it, and `play` needs it to end: a first turn, which draws nothing,
happens once. -/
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

/-- Spec: GAME-2.1; SAFE-2.
Why: `play` needs it to end: with no card left to draw, the turn cannot continue. -/
theorem State.turn_empty (state : State) (later : state.opening = false) :
    state.turn none = .error state.mover.other := by
  simp only [State.turn, State.draw, later]
  rfl

end Mtg
