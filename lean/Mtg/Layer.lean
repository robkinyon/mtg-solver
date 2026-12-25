import Std.Data.HashMap
import Mtg.Sum

/-! A weight map over packed keys. The Dafny solver assumes this contract of
hand-written Rust and Go tables; here the table is ordinary Lean and the contract
is proved. Entries keep the order the native tables use, so that a state budget
sets the same states aside. -/
namespace Mtg

structure Layer where
  entries : Array (ByteArray × Nat) := #[]
  index : Std.HashMap ByteArray Nat := {}
  /-- The index covers the entries. It is dropped while a layer drains. -/
  indexed : Bool := true
  /-- The entries run heaviest first, so the last is lightest. -/
  ordered : Bool := false

namespace Layer

def size (l : Layer) : Nat := l.entries.size

/-- The sum of each stored weight times the measure of its key. -/
def sum (l : Layer) (m : ByteArray → Nat) : Nat := (l.entries.toList.map fun e => e.2 * m e.1).sum

def All (l : Layer) (p : ByteArray → Prop) : Prop := ∀ e ∈ l.entries.toList, p e.1

def reindex (entries : Array (ByteArray × Nat)) : Std.HashMap ByteArray Nat :=
  (entries.foldl (fun (acc : Std.HashMap ByteArray Nat × Nat) e => (acc.1.insert e.1 acc.2, acc.2 + 1))
    ({}, 0)).1

/-- Merge equal keys. The index is only a hint: a position is used after its key
is compared, so no invariant of the hash map is needed for the sums to be right. -/
def add (l : Layer) (key : ByteArray) (amount : Nat) : Layer :=
  let ⟨entries, index, indexed, _⟩ := l
  let index := if indexed then index else reindex entries
  match index[key]? with
  | some i =>
    if h : i < entries.size then
      if entries[i].1 = key then
        ⟨entries.modify i fun e => (e.1, e.2 + amount), index, true, false⟩
      else ⟨entries.push (key, amount), index.insert key entries.size, true, false⟩
    else ⟨entries.push (key, amount), index.insert key entries.size, true, false⟩
  | none => ⟨entries.push (key, amount), index.insert key entries.size, true, false⟩

/-- Remove the last entry, and the index with it. -/
def pop (l : Layer) : Option ((ByteArray × Nat) × Layer) :=
  let ⟨entries, _, _, ordered⟩ := l
  match entries.back? with
  | some e => some (e, ⟨entries.pop, {}, false, ordered⟩)
  | none => none

def heavier (a b : ByteArray × Nat) : Bool := b.2 ≤ a.2

/-- Order heaviest first, keeping insertion order among equals. -/
def sort (l : Layer) : Layer :=
  if l.ordered then l else
    let entries := (l.entries.toList.mergeSort heavier).toArray
    ⟨entries, if l.indexed then reindex entries else {}, l.indexed, true⟩

/-- Remove an entry of least weight, keeping the index. -/
def popLightest (l : Layer) : Option ((ByteArray × Nat) × Layer) :=
  let ⟨entries, index, indexed, ordered⟩ := l.sort
  match entries.back? with
  | some e => some (e, ⟨entries.pop, index.erase e.1, indexed, ordered⟩)
  | none => none

@[simp] theorem sum_empty (m) : ({} : Layer).sum m = 0 := rfl
theorem all_empty (p) : ({} : Layer).All p := by simp [All]

private theorem sum_modify (m : ByteArray → Nat) (amount : Nat) :
    ∀ (l : List (ByteArray × Nat)) (i : Nat) (h : i < l.length),
      ((l.modify i fun e => (e.1, e.2 + amount)).map fun e => e.2 * m e.1).sum =
        (l.map fun e => e.2 * m e.1).sum + amount * m l[i].1
  | e :: l, 0, _ => by simp [Nat.add_mul]; omega
  | e :: l, i + 1, h => by
    have := sum_modify m amount l i (by simpa using h)
    simp [this, Nat.add_assoc]

private theorem keys_modify (amount : Nat) (p : ByteArray → Prop) :
    ∀ (l : List (ByteArray × Nat)) (i : Nat), (∀ e ∈ l, p e.1) →
      ∀ e ∈ l.modify i fun e => (e.1, e.2 + amount), p e.1
  | [], i, h => by simp
  | x :: l, 0, h => by
    simp at h ⊢
    exact h
  | x :: l, i + 1, h => by
    simp at h ⊢
    exact ⟨h.1, fun a b hab => keys_modify amount p l i (fun e he => h.2 _ _ he) _ hab⟩

theorem add_spec (l : Layer) (key : ByteArray) (amount : Nat) :
    (∀ m, (l.add key amount).sum m = l.sum m + amount * m key) ∧
    (∀ p, l.All p → p key → (l.add key amount).All p) := by
  unfold add
  have push : ∀ (index : Std.HashMap ByteArray Nat) (b c : Bool),
      (∀ m, (⟨l.entries.push (key, amount), index, b, c⟩ : Layer).sum m = l.sum m + amount * m key) ∧
      (∀ p, l.All p → p key → (⟨l.entries.push (key, amount), index, b, c⟩ : Layer).All p) := by
    intro index b c
    constructor
    · intro m; simp [sum, List.sum_append]
    · intro p h hk e he
      simp at he
      rcases he with he | rfl
      · exact h e (by simpa using he)
      · exact hk
  dsimp only
  split
  · split
    · split
      · rename_i i _ h hk
        constructor
        · intro m
          have := sum_modify m amount l.entries.toList i (by simpa using h)
          simp at this hk
          simpa [sum, hk] using this
        · intro p hp _ e he
          simp only [Array.toList_modify] at he
          exact keys_modify amount p _ _ hp e he
      · exact push _ _ _
    · exact push _ _ _
  · exact push _ _ _

private theorem back_split {a : Array (ByteArray × Nat)} {e} (h : a.back? = some e) :
    a.toList = a.pop.toList ++ [e] ∧ a.pop.size + 1 = a.size := by
  obtain ⟨l⟩ := a
  simp at h ⊢
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
  simp

/-- What removing one entry preserves. -/
structure Took (l : Layer) (e : ByteArray × Nat) (rest : Layer) : Prop where
  sum : ∀ m, l.sum m = e.2 * m e.1 + rest.sum m
  size : rest.size + 1 = l.size
  all : ∀ p, l.All p → p e.1 ∧ rest.All p

private theorem took_of_back {entries : Array (ByteArray × Nat)} {e}
    (h : entries.back? = some e) (l : Layer) (hl : l.entries.toList.Perm entries.toList)
    (rest : Layer) (hr : rest.entries = entries.pop) : Took l e rest := by
  obtain ⟨hs, hn⟩ := back_split h
  refine ⟨fun m => ?_, ?_, fun p hp => ?_⟩
  · have := (hl.map fun e => e.2 * m e.1).sum_nat
    rw [hs] at this
    simp [List.sum_append] at this
    simp [sum, hr]; omega
  · have := hl.length_eq; simp at this
    simp [size, hr] at hn ⊢; omega
  · have : ∀ x ∈ entries.toList, p x.1 := fun x hx => hp x (hl.mem_iff.mpr hx)
    rw [hs] at this
    exact ⟨this e (by simp), fun x hx => this x (by
      rw [hr] at hx; exact List.mem_append_left _ hx)⟩

theorem pop_spec {l : Layer} {e rest} (h : l.pop = some (e, rest)) : Took l e rest := by
  unfold pop at h
  dsimp only at h
  split at h
  · rename_i hb
    injection h with h; injection h with h1 h2
    subst h1 h2
    exact took_of_back hb l (.refl _) _ rfl
  · simp at h

theorem sort_perm (l : Layer) : l.entries.toList.Perm l.sort.entries.toList := by
  unfold sort
  split
  · exact .refl _
  · simpa using (List.mergeSort_perm _ _).symm

theorem popLightest_spec {l : Layer} {e rest} (h : l.popLightest = some (e, rest)) :
    Took l e rest := by
  unfold popLightest at h
  dsimp only at h
  split at h
  · rename_i hb
    injection h with h; injection h with h1 h2
    subst h1 h2
    exact took_of_back hb l (sort_perm l) _ rfl
  · simp at h

theorem pop_none {l : Layer} (h : l.pop = none) : l.size = 0 := by
  unfold pop at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hb; simp_all [size]

theorem popLightest_none {l : Layer} (h : l.popLightest = none) : l.size = 0 := by
  unfold popLightest at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hb
    have := (sort_perm l).length_eq
    simp_all [size]

end Layer
end Mtg
