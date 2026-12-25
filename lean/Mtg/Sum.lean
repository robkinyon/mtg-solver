/-! Weighted sums over lists: the measure every counting invariant is stated in. -/
namespace Mtg

/-- The sum of each item's weight times its measure. -/
def wsum (m : α → Nat) (l : List (Nat × α)) : Nat := (l.map fun p => p.1 * m p.2).sum

variable {α β : Type} {m n : α → Nat} {l r : List (Nat × α)}

@[simp] theorem wsum_nil : wsum m [] = 0 := rfl
@[simp] theorem wsum_cons (p : Nat × α) : wsum m (p :: l) = p.1 * m p.2 + wsum m l := by
  simp [wsum]
@[simp] theorem wsum_append : wsum m (l ++ r) = wsum m l + wsum m r := by
  simp [wsum, List.sum_append]

theorem wsum_congr (h : ∀ p ∈ l, m p.2 = n p.2) : wsum m l = wsum n l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp_all

theorem wsum_le (h : ∀ p ∈ l, m p.2 ≤ n p.2) : wsum m l ≤ wsum n l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp at h ⊢
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (ih fun q hq => h.2 _ _ hq)

/-- The value of dense outcome counts under a valuation of their indexes. -/
def tallyFrom (f : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, c :: cs => c * f i + tallyFrom f (i + 1) cs

def tally (f : Nat → Nat) (counts : Array Nat) : Nat := tallyFrom f 0 counts.toList

theorem tallyFrom_modify (f : Nat → Nat) (a : Nat) :
    ∀ (cs : List Nat) (i o : Nat), o < cs.length →
      tallyFrom f i (cs.modify o (· + a)) = tallyFrom f i cs + a * f (i + o)
  | c :: cs, i, 0, _ => by simp [tallyFrom, Nat.add_mul]; omega
  | c :: cs, i, o + 1, h => by
    have := tallyFrom_modify f a cs (i + 1) o (by simpa using h)
    simp [tallyFrom, this, Nat.add_assoc, Nat.add_comm 1 o]

theorem tally_modify (f : Nat → Nat) (counts : Array Nat) (o a : Nat) (h : o < counts.size) :
    tally f (counts.modify o (· + a)) = tally f counts + a * f o := by
  simpa [tally] using tallyFrom_modify f a counts.toList 0 o (by simpa using h)

theorem tally_zero (f : Nat → Nat) (n : Nat) : tally f (Array.replicate n 0) = 0 := by
  have : ∀ i, tallyFrom f i (List.replicate n 0) = 0 := by
    induction n with
    | zero => simp [tallyFrom]
    | succ n ih => intro i; simp [List.replicate_succ, tallyFrom, ih]
  simpa [tally] using this 0

theorem tally_one (counts : Array Nat) : tally (fun _ => 1) counts = counts.toList.sum := by
  have : ∀ (l : List Nat) i, tallyFrom (fun _ => 1) i l = l.sum := by
    intro l; induction l <;> simp [tallyFrom, *]
  exact this _ _

end Mtg
