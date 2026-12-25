import SeededShuffle.Random

/-! The shuffle: for each position in turn, swap it with one drawn from those not yet fixed.

SAFE-1: every index below carries a proof that it is in range.
SAFE-2: `swapAll` recurses on the number of positions left. -/

namespace SeededShuffle

variable {α β : Type u} {σ : Nat → Type}

/-- Swaps each of the last `n` positions, from `i` on, with the one `draw` picks among it and
those after it. The draws come from outside: `σ n` is a source of them for `n` positions. -/
def swapAll (draw : (m : Nat) → σ (m + 1) → Fin (m + 1) × σ m) :
    (n : Nat) → σ n → (cards : Array α) → (i : Nat) → i + n = cards.size → Array α
  | 0, _, cards, _, _ => cards
  | n + 1, source, cards, i, fits =>
    let (offset, rest) := draw n source
    swapAll draw n rest (cards.swap i (i + offset.val) (by omega) (by omega)) (i + 1)
      (by rw [Array.size_swap]; omega)

/-- A generator with room for `n` more cards' draws. -/
abbrev Fitting (n : Nat) : Type := { _g : Generator // n < 2 ^ 64 }

/-- A generator as a source of draws. The proof that the bounds fit a word costs nothing. -/
def fromGenerator (m : Nat) (source : Fitting (m + 1)) : Fin (m + 1) × Fitting m :=
  let drawn := source.val.below (m + 1) (Nat.succ_pos m) source.property
  (drawn.1, ⟨drawn.2, Nat.lt_of_succ_lt source.property⟩)

/-- The cards, shuffled as `seed` and `stream` say.

SHUFFLE-2: this is a function of the cards, the seed and the stream, and Lean's functions
depend on nothing but their arguments (`check.sh` forbids the ways around that). -/
def shuffle (cards : List α) (seed stream : UInt64) (short : cards.length < 2 ^ 64) : List α :=
  (swapAll fromGenerator cards.length ⟨.start seed stream, short⟩ cards.toArray 0
    (by simp)).toList

/-! ## The cards are kept -/

/-- Spec: SHUFFLE-1, "a shuffle lists exactly the cards it was given".
Why: the loop only swaps; this carries that through every step. -/
private theorem swapAll_perm (draw : (m : Nat) → σ (m + 1) → Fin (m + 1) × σ m)
    (n : Nat) (source : σ n) (cards : Array α) (i : Nat) (fits : i + n = cards.size) :
    (swapAll draw n source cards i fits).Perm cards := by
  induction n generalizing cards i with
  | zero => exact .rfl
  | succ n ih =>
    rw [swapAll]
    exact (ih ..).trans (Array.swap_perm ..)

/-- Spec: SHUFFLE-1, "a shuffle lists exactly the cards it was given, each as often".
Why: a lost or duplicated card would be a different deck. -/
theorem shuffle_perm (cards : List α) (seed stream : UInt64) (short : cards.length < 2 ^ 64) :
    (shuffle cards seed stream short).Perm cards :=
  (swapAll_perm ..).toList

/-! ## Which positions move does not depend on the cards -/

/-- Spec: SHUFFLE-4, "which positions move never depends on which cards they are".
Why: the fact for one swap. -/
private theorem map_swap (f : α → β) (cards : Array α) (i j : Nat) (hi : i < cards.size)
    (hj : j < cards.size) :
    (cards.map f).swap i j (by simpa) (by simpa) = (cards.swap i j hi hj).map f := by
  apply Array.ext
  · simp
  · intro k _ _
    simp only [Array.getElem_swap, Array.getElem_map]
    repeat' split
    all_goals rfl

/-- Spec: SHUFFLE-4.
Why: carries that through the whole loop. -/
private theorem swapAll_map (f : α → β) (draw : (m : Nat) → σ (m + 1) → Fin (m + 1) × σ m)
    (n : Nat) (source : σ n) (cards : Array α) (i : Nat) (fits : i + n = cards.size) :
    swapAll draw n source (cards.map f) i (by simpa)
      = (swapAll draw n source cards i fits).map f := by
  induction n generalizing cards i with
  | zero => rfl
  | succ n ih =>
    simp only [swapAll]
    rw [← ih]
    congr 1
    exact map_swap ..

/-- Spec: SHUFFLE-4, "which positions move depends only on the seed, the stream and the number
of cards".
Why: versions can then agree on games card for card, and renaming cards cannot change which
positions are drawn. -/
theorem shuffle_map (f : α → β) (cards : List α) (seed stream : UInt64)
    (short : cards.length < 2 ^ 64) :
    shuffle (cards.map f) seed stream (by simpa)
      = (shuffle cards seed stream short).map f := by
  -- The two shuffles count their positions by different, equal, lengths.
  have recount : ∀ (n m : Nat) (_ : n = m) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (deck : Array β)
      (fn : 0 + n = deck.size) (fm : 0 + m = deck.size),
      swapAll (σ := Fitting) fromGenerator n ⟨.start seed stream, hn⟩ deck 0 fn
        = swapAll (σ := Fitting) fromGenerator m ⟨.start seed stream, hm⟩ deck 0 fm := by
    intro n m same
    subst same
    intros
    rfl
  unfold shuffle
  rw [recount _ cards.length (List.length_map f) _ short _ _ (by simp)]
  simp only [← List.map_toArray]
  exact (congrArg Array.toList (swapAll_map (σ := Fitting) f fromGenerator cards.length
    ⟨.start seed stream, short⟩ cards.toArray 0 (by simp))).trans Array.toList_map

/-! ## Every ordering comes from exactly one sequence of draws

These definitions serve the statement and its proof, and are not compiled. -/

/-- The draws for `n` cards: the first under `n`, the next under `n - 1`, and so on. -/
inductive Draws : Nat → Type where
  | done : Draws 0
  | draw {n : Nat} (offset : Fin (n + 1)) (rest : Draws n) : Draws (n + 1)

/-- A recorded sequence as a source of draws. -/
noncomputable def fromDraws (m : Nat) : Draws (m + 1) → Fin (m + 1) × Draws m
  | .draw offset rest => (offset, rest)

/-- Spec: chapter 2, "for each i in turn, swap the cards at i and j".
Why: unfolds one step of the loop for the three proofs below. -/
private theorem swapAll_draw {n : Nat} (offset : Fin (n + 1)) (rest : Draws n)
    (cards : Array α) (i : Nat) (fits : i + (n + 1) = cards.size) :
    swapAll fromDraws (n + 1) (.draw offset rest) cards i fits
      = swapAll fromDraws n rest (cards.swap i (i + offset.val) (by omega) (by omega)) (i + 1)
          (by rw [Array.size_swap]; omega) := rfl

/-- Spec: chapter 2, the same loop.
Why: a settled position stays settled, so an ordering reveals each draw in turn. -/
private theorem swapAll_before {n : Nat} (draws : Draws n) (cards : Array α) (i : Nat)
    (fits : i + n = cards.size) (k : Nat) (before : k < i) (inRange : k < cards.size) :
    (swapAll fromDraws n draws cards i fits)[k]? = some cards[k] := by
  induction draws generalizing cards i with
  | done => exact Array.getElem?_eq_getElem inRange
  | draw offset rest ih =>
    rw [swapAll_draw, ih _ _ _ (by omega) (by rw [Array.size_swap]; omega),
      Array.getElem_swap_of_ne (by omega) (by omega)]

/-- Spec: SHUFFLE-3; chapter 2, "each sequence of draws gives a different ordering".
Why: if two sequences gave one ordering, that ordering would be twice as likely. -/
private theorem swapAll_injective {n : Nat} (first second : Draws n) (cards : Array α)
    (distinct : cards.toList.Nodup) (i : Nat) (fits : i + n = cards.size)
    (same : swapAll fromDraws n first cards i fits = swapAll fromDraws n second cards i fits) :
    first = second := by
  induction first generalizing cards i with
  | done => cases second; rfl
  | @draw n offset rest ih =>
    cases second with
    | draw offset' rest' =>
      rw [swapAll_draw, swapAll_draw] at same
      have offsets : offset = offset' := by
        have at_i := congrArg (·[i]?) same
        rw [swapAll_before _ _ _ _ i (by omega) (by rw [Array.size_swap]; omega),
          swapAll_before _ _ _ _ i (by omega) (by rw [Array.size_swap]; omega),
          Array.getElem_swap_left, Array.getElem_swap_left, Option.some_inj] at at_i
        have := (distinct.getElem_inj (i := i + offset.val) (j := i + offset'.val)
          (hi := by simp; omega) (hj := by simp; omega)).mp (by simpa using at_i)
        exact Fin.ext (by omega)
      subst offsets
      have swapped := (Array.swap_perm (xs := cards) (i := i) (j := i + offset.val)
        (by omega) (by omega)).toList.nodup_iff.mpr distinct
      rw [ih rest' _ swapped _ _ same]

/-- Spec: SHUFFLE-3; chapter 2, "all n! orderings come from exactly one sequence".
Why: an ordering no sequence gave would never be dealt. -/
private theorem swapAll_surjective (n : Nat) (cards target : Array α)
    (distinct : target.toList.Nodup) (perm : target.Perm cards) (i : Nat)
    (fits : i + n = cards.size)
    (agree : ∀ k, k < i → ∀ h : k < cards.size,
      cards[k] = target[k]'(by rw [perm.size_eq]; exact h)) :
    ∃ draws : Draws n, swapAll fromDraws n draws cards i fits = target := by
  induction n generalizing cards i with
  | zero =>
    refine ⟨.done, show cards = target from Array.ext perm.size_eq.symm fun k h _ => ?_⟩
    exact agree k (by omega) h
  | succ n ih =>
    have size : target.size = cards.size := perm.size_eq
    have wanted : target[i]'(by omega) ∈ cards := perm.mem_iff.mp (Array.getElem_mem _)
    obtain ⟨j, hj, found⟩ := Array.mem_iff_getElem.mp wanted
    have later : i ≤ j := by
      apply Nat.le_of_not_lt
      intro earlier
      have := (distinct.getElem_inj (i := j) (j := i) (hi := by simp; omega)
        (hj := by simp; omega)).mp
        (by simpa using (agree j earlier hj).symm.trans found)
      omega
    obtain ⟨offset, rfl⟩ : ∃ offset, j = i + offset := ⟨j - i, by omega⟩
    have inRange : offset < n + 1 := by omega
    obtain ⟨rest, result⟩ := ih (cards.swap i (i + offset) (by omega) hj)
      (perm.trans (Array.swap_perm ..).symm) (i + 1) (by rw [Array.size_swap]; omega)
      (by
        intro k before h
        rw [Array.size_swap] at h
        by_cases now : k = i
        · subst now
          rw [Array.getElem_swap_left]
          exact found
        · rw [Array.getElem_swap_of_ne now (by omega)]
          exact agree k (by omega) h)
    exact ⟨.draw ⟨offset, inRange⟩ rest, result⟩

/-- Spec: SHUFFLE-3, "every ordering of positions is equally likely".
Why: joins the two facts above: orderings and draw sequences match one to one. -/
theorem every_ordering_once (n : Nat) (ordering : List Nat) (perm : ordering.Perm (List.range n)) :
    ∃ draws : Draws n,
      (swapAll fromDraws n draws (Array.range n) 0 (by simp)).toList = ordering ∧
      ∀ other : Draws n,
        (swapAll fromDraws n other (Array.range n) 0 (by simp)).toList = ordering →
        other = draws := by
  obtain ⟨draws, result⟩ := swapAll_surjective n (Array.range n) ordering.toArray
    (by simpa using perm.nodup_iff.mpr List.nodup_range)
    (Array.perm_iff_toList_perm.mpr (by simpa using perm)) 0 (by simp) (by omega)
  refine ⟨draws, by rw [result], fun other same => ?_⟩
  apply swapAll_injective other draws (Array.range n)
    (by simpa using List.nodup_range) 0 (by simp)
  rw [result]
  exact Array.toList_inj.mp same

/-- The draws the generator makes for `n` cards. -/
noncomputable def generated : (n : Nat) → Fitting n → Draws n
  | 0, _ => .done
  | n + 1, source => .draw (fromGenerator n source).1 (generated n (fromGenerator n source).2)

/-- Spec: chapter 2, "the swapping takes its draws from outside, apart from the generator".
Why: the generator's draws are one such sequence. -/
private theorem swapAll_generated (n : Nat) (source : Fitting n)
    (cards : Array α) (i : Nat) (fits : i + n = cards.size) :
    swapAll (σ := Fitting) fromGenerator n source cards i fits
      = swapAll fromDraws n (generated n source) cards i fits := by
  induction n generalizing cards i with
  | zero => rfl
  | succ n ih =>
    rw [generated, swapAll_draw, swapAll]
    exact ih ..

/-- Spec: SHUFFLE-3; chapter 2, the same sentence.
Why: the proofs above are about recorded draws. This shows the shipped `shuffle` is that
swapping, so they apply to it. -/
theorem shuffle_eq_swapAll (cards : List α) (seed stream : UInt64)
    (short : cards.length < 2 ^ 64) :
    shuffle cards seed stream short
      = (swapAll fromDraws cards.length (generated cards.length ⟨.start seed stream, short⟩)
          cards.toArray 0 (by simp)).toList := by
  rw [shuffle, swapAll_generated]

end SeededShuffle
