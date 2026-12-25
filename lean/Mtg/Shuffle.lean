import Mtg.Engine

/-! Seeded shuffles. The order of a library depends only on the deck, the seed
and the stream, and matches the Rust and Go adapters bit for bit. -/
namespace Mtg

def gamma : UInt64 := 0x9e3779b97f4a7c15

/-- SplitMix64's output function. -/
def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- A word at or above `2^64 mod bound`, reduced; rejection keeps every remainder
equally likely (`residues_equally_often`). `fuel` bounds the retries for
termination; each fails with probability below `bound / 2^64`. -/
def below (bound : UInt64) : Nat → UInt64 → UInt64 × UInt64
  | fuel, state =>
    let state := state + gamma
    let word := mix state
    match fuel with
    | 0 => (word % bound, state)
    | fuel + 1 => if word ≥ (0 - bound) % bound then (word % bound, state) else below bound fuel state

/-- In-place Fisher-Yates, written on the unshuffled suffix: element `j` of the
suffix comes to the front, and the old front takes its place. -/
def shuffle {α} : List α → List Nat → List α
  | x :: xs, 0 :: choices => x :: shuffle xs choices
  | x :: xs, (j + 1) :: choices => xs.getD j x :: shuffle (xs.set j x) choices
  | l, _ => l
termination_by l => l.length

/-- One uniform choice per position, each below the number of cards left. -/
def choices : Nat → UInt64 → List Nat
  | 0, _ => []
  | n + 1, state =>
    let (j, state) := below (n + 1).toUInt64 64 state
    j.toNat :: choices n state

def cardList (counts : Array Nat) : List Nat :=
  (List.range counts.size).flatMap fun i => List.replicate (count counts i) i

def order (counts : Array Nat) (seed stream : UInt64) : List Nat :=
  let cards := cardList counts
  shuffle cards (choices cards.length (mix (mix (seed + gamma) ^^^ stream)))

/-! ## A shuffle only rearranges -/

private theorem swap_front {α} (x : α) : ∀ (xs : List α) (j : Nat), j < xs.length →
    (xs.getD j x :: xs.set j x).Perm (x :: xs)
  | y :: ys, 0, _ => .swap ..
  | y :: ys, j + 1, h => by
    have ih := swap_front x ys j (by simpa using h)
    show (ys.getD j x :: y :: ys.set j x).Perm (x :: y :: ys)
    exact (List.Perm.swap ..).trans ((ih.cons y).trans (.swap ..))

theorem shuffle_perm {α} (l : List α) (c : List Nat) : (shuffle l c).Perm l := by
  induction l, c using shuffle.induct with
  | case1 x xs cs ih => rw [shuffle]; exact ih.cons x
  | case2 x xs j cs ih =>
    rw [shuffle]
    by_cases h : j < xs.length
    · exact (ih.cons _).trans (swap_front x xs j h)
    · rw [List.set_eq_of_length_le (by omega)] at ih ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact ih.cons _
  | case3 => simp [shuffle]

/-! ## Every arrangement comes from exactly one choice sequence -/

/-- One choice per element, each naming a position in the unshuffled suffix. -/
def Valid : Nat → List Nat → Prop
  | 0, c => c = []
  | n + 1, c => ∃ j rest, c = j :: rest ∧ j < n + 1 ∧ Valid n rest

/-- The suffix left after the first choice. -/
def step {α} (x : α) (xs : List α) : Nat → List α
  | 0 => xs
  | j + 1 => xs.set j x

theorem shuffle_cons {α} (x : α) (xs : List α) (j : Nat) (c : List Nat) :
    shuffle (x :: xs) (j :: c) = (x :: xs).getD j x :: shuffle (step x xs j) c := by
  cases j <;> rw [shuffle] <;> rfl

theorem head_step_perm {α} (x : α) (xs : List α) (j : Nat) (h : j < (x :: xs).length) :
    ((x :: xs).getD j x :: step x xs j).Perm (x :: xs) := by
  cases j with
  | zero => exact .refl _
  | succ j => exact swap_front x xs j (by simpa using h)

theorem step_length {α} (x : α) (xs : List α) (j : Nat) : (step x xs j).length = xs.length := by
  cases j <;> simp [step]

/-- Uniqueness: distinct choices give distinct orders of distinct cards. -/
theorem shuffle_injective {α} : ∀ (n : Nat) (l : List α), l.length = n → l.Nodup →
    ∀ c d, Valid n c → Valid n d → shuffle l c = shuffle l d → c = d
  | 0, _, _, _, c, d, hc, hd, _ => by simp_all [Valid]
  | n + 1, x :: xs, hl, hn, c, d, hc, hd, h => by
    obtain ⟨i, c, rfl, hi, hc⟩ := hc
    obtain ⟨j, d, rfl, hj, hd⟩ := hd
    have len : xs.length = n := by simpa using hl
    rw [shuffle_cons, shuffle_cons, List.cons.injEq] at h
    have ei : i < (x :: xs).length := by simp; omega
    have ej : j < (x :: xs).length := by simp; omega
    have hij : i = j := by
      have h1 := h.1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ei,
        List.getElem?_eq_getElem ej] at h1
      exact hn.getElem_inj.mp h1
    subst hij
    have nd : (step x xs i).Nodup := ((head_step_perm x xs i ei).nodup_iff.mpr hn).of_cons
    rw [shuffle_injective n (step x xs i) (by rw [step_length, len]) nd c d hc hd h.2]

/-- Existence: every arrangement of the cards is reached. -/
theorem shuffle_surjective {α} [DecidableEq α] : ∀ (n : Nat) (l p : List α), l.length = n → p.Perm l →
    ∃ c, Valid n c ∧ shuffle l c = p
  | 0, l, p, hl, hp => by
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨[], rfl, by simp [shuffle, hp.eq_nil]⟩
  | n + 1, x :: xs, p, hl, hp => by
    have len : xs.length = n := by simpa using hl
    cases p with
    | nil => simp at hp
    | cons y p =>
      have hy : y ∈ x :: xs := hp.mem_iff.mp (by simp)
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hy
      have he : (x :: xs).getD j x = y := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact e
      have rest : p.Perm (step x xs j) := by
        have := hp.trans (head_step_perm x xs j hj).symm
        rw [he] at this; exact this.cons_inv
      obtain ⟨c, hc, ec⟩ := shuffle_surjective n (step x xs j) p (by rw [step_length, len]) rest
      exact ⟨j :: c, ⟨j, c, rfl, by simp at hj; omega, hc⟩, by rw [shuffle_cons, he, ec]⟩

/-- Positions are shuffled alike whatever cards are in them, so repeated cards
keep the proportions of distinct ones. -/
theorem shuffle_map {α β} (f : α → β) (l : List α) (c : List Nat) :
    shuffle (l.map f) c = (shuffle l c).map f := by
  induction l, c using shuffle.induct with
  | case1 x xs cs ih => simp [shuffle, ih]
  | case2 x xs j cs ih =>
    have g : (xs.map f).getD j (f x) = f (xs.getD j x) := by
      simp [List.getD_eq_getElem?_getD, Option.getD_map]
    simp only [List.map_cons, shuffle, g, ← List.map_set, ih]
  | case3 l c h1 h2 =>
    cases l with
    | nil => simp [shuffle]
    | cons x xs =>
      cases c with
      | nil => simp [shuffle]
      | cons j c => cases j with
        | zero => exact (h1 x xs c rfl rfl).elim
        | succ j => exact (h2 x xs j c rfl rfl).elim

/-! ## Rejection leaves every remainder equally often -/

private theorem one_block (b r m : Nat) (hr : r < b) :
    ((List.range' m b).filter (· % b = r)).length = 1 := by
  have : ∀ m, ((List.range' (m + 1) b).filter (· % b = r)).length =
      ((List.range' m b).filter (· % b = r)).length := by
    intro m
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
    have a : List.range' m (k + 2) = m :: List.range' (m + 1) (k + 1) := rfl
    have z : List.range' m (k + 2) = List.range' m (k + 1) ++ [m + (k + 1)] := by
      rw [List.range'_1_concat]
    have := congrArg (fun l => (l.filter (· % (k + 1) = r)).length) (a.symm.trans z)
    simp only [List.filter_cons, List.filter_append, List.length_append, Nat.add_mod_right] at this
    split at this <;> simp_all <;> omega
  induction m with
  | zero =>
    have : (List.range' 0 b).filter (· % b = r) = (List.range b).filter (· = r) := by
      rw [← List.range_eq_range']
      exact List.filter_congr fun x hx => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hx)]
    rw [this, List.filter_eq, List.length_replicate]
    have le := List.nodup_iff_count.mp (List.nodup_range (n := b)) r
    have := List.count_pos_iff.mpr (List.mem_range.mpr hr)
    omega
  | succ m ih => rw [this, ih]

/-- Any window of `k * b` consecutive words has each remainder exactly `k` times;
the accepted words are such a window. -/
theorem residues_equally_often (b r m : Nat) (hr : r < b) : ∀ k,
    ((List.range' m (k * b)).filter (· % b = r)).length = k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.add_mul, Nat.one_mul, ← List.range'_append_1, List.filter_append, List.length_append,
      residues_equally_often b r m hr k, one_block b r _ hr]

end Mtg
