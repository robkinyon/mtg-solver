/-! Parallel evaluation of a pure function. A task's value is by definition the
value of its function, so order preservation is a theorem and not a contract. -/
namespace Mtg

def chunks (n : Nat) (l : List α) : List (List α) :=
  if _h : n = 0 ∨ (l.drop n).isEmpty then [l] else l.take n :: chunks n (l.drop n)
termination_by l.length
decreasing_by simp [List.drop_eq_nil_iff] at _h ⊢; omega

def parMap (grain : Nat) (f : α → β) (l : List α) : List β :=
  let tasks := (chunks grain l).map fun chunk => Task.spawn fun _ => chunk.map f
  tasks.flatMap Task.get

theorem chunks_flatten (n : Nat) (l : List α) : (chunks n l).flatten = l := by
  induction l using chunks.induct (n := n) with
  | case1 l h => rw [chunks, dite_eq_left h]; simp
  | case2 l h ih => rw [chunks, dite_eq_right h]; simp [ih]

@[simp] theorem parMap_eq (grain : Nat) (f : α → β) (l : List α) : parMap grain f l = l.map f := by
  have : ∀ cs : List (List α),
      ((cs.map fun c => Task.spawn fun _ => c.map f).flatMap Task.get) = cs.flatten.map f := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp [ih]; rfl
  rw [parMap, this, chunks_flatten]

end Mtg
