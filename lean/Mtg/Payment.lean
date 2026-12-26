import Mtg.Spec

/-! Facts about paying costs: what the computed tests of `Turn.lean` and `Strategy.lean` mean.
Checked by Lean; nothing here needs review. -/

namespace Mtg

open Spec

/-- Spec: chapter 5, "lands of the same card are interchangeable"; MANA-1.2.
Why: a payment is of a set of lands, so it cannot matter how the lands are listed. -/
theorem Spec.Given.perm {colored : List Color} {lands others : List Card}
    (given : Given colored lands) (same : lands.Perm others) : Given colored others := by
  cases given with
  | none => exact .none _
  | one makes rest split => exact .one makes rest (same.symm.trans split)

/-- Spec: chapter 5, "each colour letter can be given its own land".
Why: spare lands do no harm. -/
theorem Spec.Given.spare {colored : List Color} {lands : List Card} (given : Given colored lands)
    (spare : List Card) : Given colored (lands ++ spare) := by
  induction given with
  | none => exact .none _
  | one makes _ split ih => exact .one makes ih (split.append_right spare)

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: lands that pay two costs apart pay them added together. -/
theorem Spec.Given.join {first second : List Color} {tapped left : List Card}
    (one : Given first tapped) (two : Given second left) :
    Given (first ++ second) (tapped ++ left) := by
  induction one with
  | none spare => exact (two.spare spare).perm List.perm_append_comm
  | one makes _ split ih => exact .one makes ih (split.append_right left)

/-- Spec: chapter 5, "the combined cost".
Why: the other way round: a payment of two costs together holds one of each, with a land of the
first for each of its letters. -/
theorem Spec.Given.split {first second : List Color} {lands : List Card}
    (given : Given (first ++ second) lands) : ∃ own rest, lands.Perm (own ++ rest) ∧
      own.length = first.length ∧ Given first own ∧ Given second rest := by
  induction first generalizing lands with
  | nil => exact ⟨[], lands, .rfl, rfl, .none _, given⟩
  | cons color first ih =>
    cases given with
    | @one _ _ land rest _ makes others same =>
      obtain ⟨own, left, divided, length, mine, theirs⟩ := ih others
      exact ⟨land :: own, left, same.trans (divided.cons land), by simp [length],
        .one makes mine .rfl, theirs⟩

/-- Spec: CARDS-3, "the order colours are written in changes nothing".
Why: nor does the order in which letters are paid change what can be paid. -/
theorem Spec.Given.colors {colored others : List Color} {lands : List Card}
    (same : colored.Perm others) (given : Given colored lands) : Given others lands := by
  induction same generalizing lands with
  | nil => exact given
  | cons color _ ih =>
    cases given with
    | one makes rest split => exact .one makes (ih rest) split
  | swap first second rest =>
    cases given with
    | one one others split =>
      cases others with
      | one two last more =>
        exact .one two (.one one last .rfl)
          (split.trans ((more.cons _).trans (.swap ..)))
  | trans _ _ one two => exact two (one given)

/-- Spec: chapter 5, "paying a cost".
Why: the search `covers` makes finds an assignment exactly when there is one. -/
theorem covers_iff (colored : List Color) (lands : List Card) :
    covers colored lands = true ↔ Given colored lands := by
  induction colored generalizing lands with
  | nil => exact ⟨fun _ => .none _, fun _ => rfl⟩
  | cons color colored ih =>
    simp only [covers, List.any_eq_true, List.mem_eraseDups, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro ⟨land, member, makes, rest⟩
      exact .one makes rest (List.perm_cons_erase member)
    · intro given
      cases given with
      | @one _ _ land rest _ makes others same =>
        have member : land ∈ lands := same.mem_iff.mpr (by simp)
        exact ⟨land, member, makes, others.perm (by simpa using (same.erase land).symm)⟩

/-- Spec: chapter 5, "a cost can be paid with some lands when some set of them pays it".
Why: `payable` asks for the letters and counts the rest, which comes to the same. -/
theorem payable_iff (cost : Cost) (lands : List Card) :
    payable cost lands = true ↔ cost.total ≤ lands.length ∧ Given cost.colored lands := by
  simp [payable, covers_iff]

/-- Spec: chapter 5, the same.
Why: what can be paid does not depend on how lands or letters are listed. -/
theorem payable_perm {first second : Cost} {lands others : List Card}
    (generic : first.generic = second.generic) (colored : first.colored.Perm second.colored)
    (same : lands.Perm others) : payable first lands = payable second others := by
  have total : first.total = second.total := by
    simp [Cost.total, generic, colored.length_eq]
  rw [Bool.eq_iff_iff, payable_iff, payable_iff, total, same.length_eq]
  exact and_congr_right' ⟨fun given => (given.colors colored).perm same,
    fun given => (given.colors colored.symm).perm same.symm⟩

/-- Spec: chapter 5, "every such set is a legal choice"; TURN-6.2.
Why: every set the moves list is a set of the lands, of the size asked. -/
theorem choose_sound (n : Nat) (lands : List Card) :
    ∀ set ∈ choose n lands, set.length = n ∧ ∃ rest, (set ++ rest).Perm lands := by
  fun_induction choose n lands with
  | case1 lands =>
    intro set member
    rw [List.mem_singleton.mp member]
    exact ⟨rfl, lands, .rfl⟩
  | case2 => nofun
  | case3 => nofun
  | case4 n land rest _ with_ without =>
    intro set member
    rcases List.mem_append.mp member with taken | left
    · obtain ⟨others, chosen, rfl⟩ := List.mem_map.mp taken
      obtain ⟨length, spare, perm⟩ := with_ others chosen
      exact ⟨by simp [length], spare, perm.cons land⟩
    · obtain ⟨length, spare, perm⟩ := without set left
      refine ⟨length, spare ++ land :: rest.filter ([land].elem ·), ?_⟩
      rw [← List.append_assoc]
      refine (perm.append_right _).trans (List.perm_middle.trans (.cons land ?_))
      exact List.perm_append_comm.trans (List.filter_append_perm _ rest)

/-- Spec: chapter 5, "every such set is a legal choice, a number of copies of each land card";
TURN-6.2.
Why: no set of the lands is missing from the moves, however it is listed. -/
theorem choose_complete (n : Nat) (lands : List Card) :
    ∀ set rest : List Card, set.length = n → (set ++ rest).Perm lands →
      ∃ listed ∈ choose n lands, listed.Perm set := by
  fun_induction choose n lands with
  | case1 => exact fun set _ length _ => ⟨[], by simp, by simp [List.length_eq_zero_iff.mp length]⟩
  | case2 =>
    intro set rest length perm
    have := perm.length_eq
    simp [length] at this
  | case3 n land others short =>
    intro set rest length perm
    have := perm.length_eq
    simp [length] at this
    omega
  | case4 n land others _ with_ without =>
    intro set spare length perm
    by_cases taken : land ∈ set
    · have split := List.perm_cons_erase taken
      obtain ⟨listed, chosen, same⟩ := with_ (set.erase land) spare
        (by rw [List.length_erase_of_mem taken]; omega)
        (((split.append_right spare).symm.trans perm).cons_inv)
      exact ⟨land :: listed, List.mem_append_left _ (List.mem_map_of_mem chosen),
        (same.cons land).trans split.symm⟩
    · have kept : set.filter (fun other => !([land].elem other)) = set :=
        List.filter_eq_self.mpr fun other member => by
          have : other ≠ land := fun same => taken (same ▸ member)
          simpa using this
      have filtered := perm.filter (fun other => !([land].elem other))
      rw [List.filter_append, kept, List.filter_cons_of_neg (by simp)] at filtered
      obtain ⟨listed, chosen, same⟩ := without set _ length filtered
      exact ⟨listed, List.mem_append_right _ chosen, same⟩

/-- Spec: TURN-6.2, "exactly the sets of untapped lands that pay its cost".
Why: what the listed payments are, which every MANA clause about a cast rests on. -/
theorem mem_payments {cost : Cost} {untapped tapped : List Card}
    (listed : tapped ∈ payments cost untapped) :
    (∃ left, (tapped ++ left).Perm untapped) ∧ Pays cost tapped := by
  obtain ⟨chosen, covered⟩ := List.mem_filter.mp listed
  obtain ⟨length, rest⟩ := choose_sound _ _ _ chosen
  exact ⟨rest, length, (covers_iff _ _).mp covered⟩

/-- Spec: TURN-6.2.
Why: the other direction. -/
theorem payments_complete {cost : Cost} {untapped tapped left : List Card}
    (within : (tapped ++ left).Perm untapped) (pays : Pays cost tapped) :
    ∃ listed ∈ payments cost untapped, listed.Perm tapped := by
  obtain ⟨listed, chosen, same⟩ := choose_complete _ _ _ _ pays.1 within
  exact ⟨listed, List.mem_filter.mpr ⟨chosen, (covers_iff _ _).mpr (pays.2.perm same.symm)⟩,
    same⟩

/-- Spec: MANA-2.1, "the lands a payment does not tap stay untapped".
Why: erasing the tapped lands one by one leaves the rest. -/
theorem erased_perm {tapped left untapped : List Card} (within : (tapped ++ left).Perm untapped) :
    (tapped.foldl List.erase untapped).Perm left := by
  induction tapped generalizing untapped with
  | nil => exact within.symm
  | cons land tapped ih =>
    exact ih (by simpa using within.erase land)

/-- Spec: chapter 5, "for each, tap the first untapped land in card order that makes it and leaves
everything still to be paid payable"; MANA-1.3.
Why: while all that is left to pay can be paid, such a land is always there, so the creature is
paid for and the others still can be. -/
theorem tapFor_pays (others : Cost) (colored : List Color) (generic : Nat) (untapped : List Card)
    (can : payable ⟨generic + others.generic, colored ++ others.colored⟩ untapped = true) :
    ∃ left, (tapFor others colored generic untapped ++ left).Perm untapped ∧
      Pays ⟨generic, colored⟩ (tapFor others colored generic untapped) ∧
      payable others left = true := by
  obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
  simp only [Cost.total, List.length_append] at enough given
  induction colored generalizing untapped with
  | cons color colored ih =>
    have found : (untapped.find? fun land => decide (color ∈ land.makes) &&
        payable ⟨generic + others.generic, colored ++ others.colored⟩
          (untapped.erase land)).isSome := by
      cases given with
      | @one _ _ land rest _ makes remaining same =>
        have member : land ∈ untapped := same.mem_iff.mpr (by simp)
        refine List.find?_isSome.mpr ⟨land, member, ?_⟩
        rw [Bool.and_eq_true, payable_iff]
        refine ⟨decide_eq_true makes, ?_, remaining.perm (by simpa using (same.erase land).symm)⟩
        simp [Cost.total, List.length_erase_of_mem member] at enough ⊢
        omega
    obtain ⟨land, chosen⟩ := Option.isSome_iff_exists.mp found
    have member := List.mem_of_find?_eq_some chosen
    have suits := List.find?_some chosen
    rw [Bool.and_eq_true, payable_iff] at suits
    obtain ⟨makes, smaller, rest⟩ := suits
    simp only [Cost.total, List.length_append] at smaller rest
    obtain ⟨left, within, ⟨length, mine⟩, theirs⟩ := ih _
      (by rw [payable_iff]; exact ⟨by simpa [Cost.total] using smaller, rest⟩) rest smaller
    refine ⟨left, ?_, ?_, theirs⟩
    · rw [tapFor, chosen]
      exact (within.cons land).trans (List.perm_cons_erase member).symm
    · rw [tapFor, chosen]
      simp only [Cost.total] at length
      exact ⟨by simp [Cost.total, length]; omega,
        .one (of_decide_eq_true makes) mine .rfl⟩
  | nil =>
    induction generic generalizing untapped with
    | zero =>
      have nothing : tapFor others [] 0 untapped = [] := by rw [tapFor]
      rw [nothing]
      exact ⟨untapped, .rfl, ⟨rfl, .none _⟩, (payable_iff _ _).mpr
        ⟨by simpa [Cost.total] using enough, given⟩⟩
    | succ generic ih =>
      have found : (untapped.find? fun land =>
          payable ⟨generic + others.generic, others.colored⟩ (untapped.erase land)).isSome := by
        obtain ⟨own, spare, divided, length, mine, _⟩ :=
          Given.split (first := others.colored) (second := []) (by simpa using given)
        have size := divided.length_eq
        simp only [List.length_append, List.length_nil, Nat.zero_add] at size enough
        cases spare with
        | nil => simp at size; omega
        | cons land spare =>
          have member : land ∈ untapped := divided.mem_iff.mpr (by simp)
          have rest : (untapped.erase land).Perm (own ++ spare) := by
            simpa using (divided.trans List.perm_middle).erase land
          refine List.find?_isSome.mpr ⟨land, member, (payable_iff _ _).mpr ⟨?_, ?_⟩⟩
          · simp only [Cost.total, List.length_erase_of_mem member]
            omega
          · exact (mine.spare spare).perm rest.symm
      obtain ⟨land, chosen⟩ := Option.isSome_iff_exists.mp found
      have member := List.mem_of_find?_eq_some chosen
      have suits := List.find?_some chosen
      have parts := (payable_iff _ _).mp suits
      simp only [Cost.total] at parts
      obtain ⟨left, within, ⟨length, _⟩, theirs⟩ := ih _ (by simpa using suits)
        parts.2 (by simpa using parts.1)
      refine ⟨left, ?_, ?_, theirs⟩
      · rw [tapFor, chosen]
        exact (within.cons land).trans (List.perm_cons_erase member).symm
      · rw [tapFor, chosen]
        simp only [Cost.total, List.length_nil, Nat.add_zero] at length
        exact ⟨by simp [Cost.total, length], .none _⟩

end Mtg
