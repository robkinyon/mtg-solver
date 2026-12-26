import Mtg.Spec

/-! Facts about paying costs: what the computed tests of `Turn.lean` and `Strategy.lean` mean.
Checked by Lean; nothing here needs review. -/

namespace Mtg

/-- Each colour letter can be given its own source of `mana` of that colour. -/
inductive Given : List Color → List (List Color) → Prop where
  | none (spare : List (List Color)) : Given [] spare
  | one {color colored source rest mana} : color ∈ source → Given colored rest →
      mana.Perm (source :: rest) → Given (color :: colored) mana

/-- Spec: chapter 5, "lands can pay a cost"; MANA-1.3.
Why: the sources are a collection, so it cannot matter how they are listed. -/
theorem Given.perm {colored : List Color} {lands others : List (List Color)}
    (given : Given colored lands) (same : lands.Perm others) : Given colored others := by
  cases given with
  | none => exact .none _
  | one makes rest split => exact .one makes rest (same.symm.trans split)

/-- Spec: chapter 5, "each colour letter can be given its own land".
Why: spare lands do no harm. -/
theorem Given.spare {colored : List Color} {lands : List (List Color)} (given : Given colored lands)
    (spare : List (List Color)) : Given colored (lands ++ spare) := by
  induction given with
  | none => exact .none _
  | one makes _ split ih => exact .one makes ih (split.append_right spare)

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: lands that pay two costs apart pay them added together. -/
theorem Given.join {first second : List Color} {tapped left : List (List Color)}
    (one : Given first tapped) (two : Given second left) :
    Given (first ++ second) (tapped ++ left) := by
  induction one with
  | none spare => exact (two.spare spare).perm List.perm_append_comm
  | one makes _ split ih => exact .one makes ih (split.append_right left)

/-- Spec: chapter 5, "the combined cost".
Why: the other way round: a payment of two costs together holds one of each, with a land of the
first for each of its letters. -/
theorem Given.split {first second : List Color} {lands : List (List Color)}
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
theorem Given.colors {colored others : List Color} {lands : List (List Color)}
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
theorem covers_iff (colored : List Color) (lands : List (List Color)) :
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
theorem payable_iff (cost : ManaCost) (lands : List (List Color)) :
    payable cost lands = true ↔ cost.total ≤ lands.length ∧ Given cost.colored lands := by
  simp [payable, covers_iff]

/-- Spec: chapter 5, the same.
Why: what can be paid does not depend on how lands or letters are listed. -/
theorem payable_perm {first second : ManaCost} {lands others : List (List Color)}
    (generic : first.generic = second.generic) (colored : first.colored.Perm second.colored)
    (same : lands.Perm others) : payable first lands = payable second others := by
  have total : first.total = second.total := by
    simp [ManaCost.total, generic, colored.length_eq]
  rw [Bool.eq_iff_iff, payable_iff, payable_iff, total, same.length_eq]
  exact and_congr_right' ⟨fun given => (given.colors colored).perm same,
    fun given => (given.colors colored.symm).perm same.symm⟩

/-- Spec: chapter 5, "lands can pay a cost".
Why: a source that can give more colours does no harm, so tapping a land for one colour never
makes anything payable that was not. -/
theorem Given.wider {colored : List Color} {narrow wide : List Color} {others : List (List Color)}
    (within : ∀ color ∈ narrow, color ∈ wide) (given : Given colored (narrow :: others)) :
    Given colored (wide :: others) := by
  suffices any : ∀ mana, Given colored mana → ∀ others, mana.Perm (narrow :: others) →
      Given colored (wide :: others) from any _ given others .rfl
  clear given
  intro mana given
  induction given with
  | none => exact fun _ _ => .none _
  | @one color colored source rest mana makes remaining split ih =>
    intro others same
    have now := split.symm.trans same
    rcases List.mem_cons.mp (now.mem_iff.mp List.mem_cons_self : source ∈ narrow :: others)
      with rfl | later
    · exact .one (within _ makes) remaining (.cons _ now.cons_inv.symm)
    · have taken := List.perm_cons_erase later
      have left : rest.Perm (narrow :: others.erase source) :=
        (now.trans ((taken.cons _).trans (.swap ..))).cons_inv
      exact .one makes (ih _ left) ((taken.cons wide).trans (.swap ..))

/-- Spec: MANA-1.3, "no mana it makes for one leaves a later one unpayable".
Why: the mana in the pool pays the letters it can; what is left needs only the lands. -/
theorem Given.pooled (pool : List Color) {colored others : List Color}
    {lands : List (List Color)}
    (given : Given (pool.foldl List.erase colored ++ others) lands) :
    Given (colored ++ others) (pool.map ([·]) ++ lands) := by
  induction pool generalizing colored with
  | nil => exact given
  | cons color pool ih =>
    have rest := ih (colored := colored.erase color) given
    by_cases present : color ∈ colored
    · exact Given.colors (((List.perm_cons_erase present).append_right others).symm)
        (.one (List.mem_singleton_self color) rest .rfl)
    · rw [List.erase_of_not_mem present] at rest
      exact (rest.spare [[color]]).perm List.perm_append_comm

/-- Spec: chapter 5, "paying a cost".
Why: what is left of the letters after the pool has paid what it can, counted. -/
theorem count_erased (color : Color) (pool colored : List Color) :
    (pool.foldl List.erase colored).count color = colored.count color - pool.count color := by
  induction pool generalizing colored with
  | nil => rfl
  | cons other pool ih =>
    rw [List.foldl_cons, ih, List.count_erase, List.count_cons]
    split <;> omega

/-- Spec: chapter 5, "a mana pool holds each player's unspent mana, by colour".
Why: what has been made of a cost does not depend on how the pool lists it. -/
theorem erased_listing {pool other : List Color} (same : pool.Perm other) (colored : List Color) :
    pool.foldl List.erase colored = other.foldl List.erase colored := by
  induction same generalizing colored with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap => simp only [List.foldl_cons, List.erase_comm]
  | trans _ _ one two => exact (one _).trans (two _)

/-- Spec: chapter 5, "a mana pool holds each player's unspent mana, by colour".
Why: the pool is kept in one order; sorting it loses and adds nothing. -/
theorem sorted_same (colors : List Color) : (Color.sorted colors).Perm colors := by
  refine List.perm_iff_count.mpr fun color => ?_
  cases color <;> simp [Color.sorted, Color.all, List.count_replicate]

/-- Spec: chapter 5, "every such choice is a legal move"; TURN-6.2.
Why: every choice the moves list is of the pool's mana, of the size asked. -/
theorem choose_sound (n : Nat) (pool : List Color) :
    ∀ set ∈ choose n pool, set.length = n ∧ ∃ rest, (set ++ rest).Perm pool := by
  fun_induction choose n pool with
  | case1 pool =>
    intro set member
    rw [List.mem_singleton.mp member]
    exact ⟨rfl, pool, .rfl⟩
  | case2 => nofun
  | case3 => nofun
  | case4 n color rest _ with_ without =>
    intro set member
    rcases List.mem_append.mp member with taken | left
    · obtain ⟨others, chosen, rfl⟩ := List.mem_map.mp taken
      obtain ⟨length, spare, perm⟩ := with_ others chosen
      exact ⟨by simp [length], spare, perm.cons color⟩
    · obtain ⟨length, spare, perm⟩ := without set left
      refine ⟨length, spare ++ color :: rest.filter ([color].elem ·), ?_⟩
      rw [← List.append_assoc]
      refine (perm.append_right _).trans (List.perm_middle.trans (.cons color ?_))
      exact List.perm_append_comm.trans (List.filter_append_perm _ rest)

/-- Spec: chapter 5, "every such choice is a legal move";
TURN-6.2.
Why: no choice of the mana is missing from the moves, however it is listed. -/
theorem choose_complete (n : Nat) (pool : List Color) :
    ∀ set rest : List Color, set.length = n → (set ++ rest).Perm pool →
      ∃ listed ∈ choose n pool, listed.Perm set := by
  fun_induction choose n pool with
  | case1 => exact fun set _ length _ => ⟨[], by simp, by simp [List.length_eq_zero_iff.mp length]⟩
  | case2 =>
    intro set rest length perm
    have := perm.length_eq
    simp [length] at this
  | case3 n color others short =>
    intro set rest length perm
    have := perm.length_eq
    simp [length] at this
    omega
  | case4 n color others _ with_ without =>
    intro set spare length perm
    by_cases taken : color ∈ set
    · have split := List.perm_cons_erase taken
      obtain ⟨listed, chosen, same⟩ := with_ (set.erase color) spare
        (by rw [List.length_erase_of_mem taken]; omega)
        (((split.append_right spare).symm.trans perm).cons_inv)
      exact ⟨color :: listed, List.mem_append_left _ (List.mem_map_of_mem chosen),
        (same.cons color).trans split.symm⟩
    · have kept : set.filter (fun other => !([color].elem other)) = set :=
        List.filter_eq_self.mpr fun other member => by
          have : other ≠ color := fun same => taken (same ▸ member)
          simpa using this
      have filtered := perm.filter (fun other => !([color].elem other))
      rw [List.filter_append, kept, List.filter_cons_of_neg (by simp)] at filtered
      obtain ⟨listed, chosen, same⟩ := without set _ length filtered
      exact ⟨listed, List.mem_append_right _ chosen, same⟩

/-- Spec: TURN-6.2, "exactly when the pool can pay its cost".
Why: what the listed spendings are, which every MANA clause about a cast rests on. -/
theorem mem_spends {cost : ManaCost} {pool spent : List Color} (listed : spent ∈ spends cost pool) :
    Spec.Pays cost pool spent := by
  obtain ⟨chosen, colored⟩ := List.mem_filter.mp listed
  obtain ⟨length, rest⟩ := choose_sound _ _ _ chosen
  refine ⟨rest, length, fun color => ?_⟩
  by_cases member : color ∈ cost.colored
  · exact of_decide_eq_true (List.all_eq_true.mp colored color member)
  · simp [List.count_eq_zero.mpr member]

/-- Spec: TURN-6.2.
Why: the other direction. -/
theorem spends_complete {cost : ManaCost} {pool spent : List Color}
    (pays : Spec.Pays cost pool spent) : ∃ listed ∈ spends cost pool, listed.Perm spent := by
  obtain ⟨⟨left, within⟩, length, colored⟩ := pays
  obtain ⟨listed, chosen, same⟩ := choose_complete _ _ _ _ length within
  refine ⟨listed, List.mem_filter.mpr ⟨chosen, List.all_eq_true.mpr fun color _ => ?_⟩, same⟩
  exact decide_eq_true (same.count_eq color ▸ colored color)

/-- Spec: MANA-2.1, "the mana a cast does not spend stays in the pool".
Why: erasing the mana spent one by one leaves the rest. -/
theorem erased_perm {spent left pool : List Color} (within : (spent ++ left).Perm pool) :
    (spent.foldl List.erase pool).Perm left := by
  induction spent generalizing pool with
  | nil => exact within.symm
  | cons color spent ih =>
    exact ih (by simpa using within.erase color)

/-- Spec: chapter 5, "for each, tap for that mana the first untapped land in card order that makes
it and leaves everything still to be paid payable"; MANA-1.3.
Why: while all that is left to pay can be paid by lands that make mana, such a land is always
there, so a mana is made and the rest still can be. -/
theorem tapFor_finds (others need : ManaCost) (lands : List (Nat × Card))
    (makes : ∀ land ∈ lands, land.2.makes ≠ []) (wanting : 0 < need.total)
    (can : payable ⟨need.generic + others.generic, need.colored ++ others.colored⟩
      (sources lands) = true) :
    ∃ land ∈ lands, ∃ color ∈ land.2.makes, tapFor others need lands = some (land.1, color) ∧
      (∀ first rest, need.colored = first :: rest → color = first) ∧
      payable ⟨(if need.colored = [] then need.generic - 1 else need.generic) + others.generic,
        need.colored.erase color ++ others.colored⟩ (sources (lands.erase land)) = true := by
  obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
  simp only [ManaCost.total, List.length_append] at enough given wanting
  have dropped : ∀ land ∈ lands, (sources lands).Perm (land.2.makes :: sources (lands.erase land)) :=
    fun land member => (List.perm_cons_erase member).map _
  cases colored : need.colored with
  | cons color rest =>
    rw [colored, List.cons_append] at given
    rw [colored, List.length_cons] at enough
    have found : (lands.find? fun land => decide (color ∈ land.2.makes) &&
        payable ⟨need.generic + others.generic, rest ++ others.colored⟩
          (sources (lands.erase land))).isSome := by
      cases given with
      | @one _ _ source spare _ gives remaining same =>
        obtain ⟨land, member, rfl⟩ := List.mem_map.mp (same.mem_iff.mpr (by simp) :
          source ∈ sources lands)
        have left := ((dropped land member).symm.trans same).cons_inv
        refine List.find?_isSome.mpr ⟨land, member, ?_⟩
        rw [Bool.and_eq_true, payable_iff]
        refine ⟨decide_eq_true gives, ?_, remaining.perm left.symm⟩
        have := (dropped land member).length_eq
        simp only [ManaCost.total, List.length_append, List.length_cons] at this ⊢
        omega
    obtain ⟨land, chosen⟩ := Option.isSome_iff_exists.mp found
    have suits := List.find?_some chosen
    rw [Bool.and_eq_true] at suits
    refine ⟨land, List.mem_of_find?_eq_some chosen, color, of_decide_eq_true suits.1, ?_, ?_, ?_⟩
    · simp [tapFor, colored, chosen]
    · exact fun first others same => (List.cons.inj same).1
    · simpa using suits.2
  | nil =>
    rw [colored, List.nil_append] at given
    rw [colored] at enough wanting
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at enough wanting
    have found : (lands.find? fun land =>
        payable ⟨need.generic - 1 + others.generic, others.colored⟩
          (sources (lands.erase land))).isSome := by
      obtain ⟨own, spare, divided, length, mine, _⟩ :=
        Given.split (first := others.colored) (second := []) (by simpa using given)
      have size := divided.length_eq
      simp only [List.length_append] at size
      cases spare with
      | nil => simp at size; omega
      | cons source spare =>
        obtain ⟨land, member, rfl⟩ := List.mem_map.mp (divided.mem_iff.mpr (by simp) :
          source ∈ sources lands)
        have left : (sources (lands.erase land)).Perm (own ++ spare) :=
          (((dropped land member).symm.trans divided).trans List.perm_middle).cons_inv
        refine List.find?_isSome.mpr ⟨land, member, (payable_iff _ _).mpr ⟨?_, ?_⟩⟩
        · have := (dropped land member).length_eq
          simp only [ManaCost.total, List.length_cons] at this ⊢
          omega
        · exact (mine.spare spare).perm left.symm
    obtain ⟨land, chosen⟩ := Option.isSome_iff_exists.mp found
    have member := List.mem_of_find?_eq_some chosen
    have suits := List.find?_some chosen
    cases head : land.2.makes with
    | nil => exact absurd head (makes land member)
    | cons color tail =>
      have nonzero : need.generic ≠ 0 := by omega
      refine ⟨land, member, color, by simp [head], ?_, nofun, by simpa using suits⟩
      simp [tapFor, colored, nonzero, chosen, head]

end Mtg
