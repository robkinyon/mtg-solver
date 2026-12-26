import Mtg.Spec
import Mtg.TurnLemmas

/-! Facts about paying costs: what the computed tests of `Strategy.lean` mean. Checked by Lean;
nothing here needs review. -/

namespace Mtg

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
Why: the pool is kept in one order; sorting it loses and adds nothing. -/
theorem sorted_same (colors : List Color) : (Color.sorted colors).Perm colors := by
  refine List.perm_iff_count.mpr fun color => ?_
  cases color <;> simp [Color.sorted, Color.all, List.count_replicate]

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

/-- Spec: TURN-6.2.
Why: the other direction. -/
theorem spends_complete {cost : ManaCost} {pool spent : List Color}
    (pays : Spec.Pays cost pool spent) : ∃ listed ∈ spends cost pool, listed.Perm spent := by
  obtain ⟨⟨left, within⟩, length, colored⟩ := pays
  obtain ⟨listed, chosen, same⟩ := choose_complete _ _ _ _ length within
  refine ⟨listed, List.mem_filter.mpr ⟨chosen, List.all_eq_true.mpr fun color _ => ?_⟩, same⟩
  exact decide_eq_true (same.count_eq color ▸ colored color)

/-! ## When mana covers a cost -/

/-- The mana holds each colour as often as the cost has letters of it, and enough in all. -/
def Covers (cost : ManaCost) (mana : List Color) : Prop :=
  (∀ color, cost.colored.count color ≤ mana.count color) ∧ cost.total ≤ mana.length

/-- Spec: chapter 6, "a cost is payable when the pool holds enough for it".
Why: enough of each colour is enough in number. -/
theorem length_le_of_counts {letters mana : List Color}
    (each : ∀ color, letters.count color ≤ mana.count color) : letters.length ≤ mana.length := by
  induction letters generalizing mana with
  | nil => exact Nat.zero_le _
  | cons letter letters ih =>
    have held : letter ∈ mana := List.count_pos_iff.mp (by
      have := each letter
      rw [List.count_cons_self] at this
      omega)
    have rest := ih (mana := mana.erase letter) fun color => by
      have := each color
      rw [List.count_cons] at this
      rw [List.count_erase]
      split <;> simp_all <;> omega
    rw [List.length_erase_of_mem held] at rest
    have := List.length_pos_of_mem held
    rw [List.length_cons]
    omega

/-- Spec: chapter 6, "a cost is payable when the pool holds enough for it".
Why: nothing is wanted of a cost exactly when the mana covers it. -/
theorem still_nothing (cost : ManaCost) (mana : List Color) :
    (still cost mana).total = 0 ↔ Covers cost mana := by
  have counted := fun color => count_erased color mana cost.colored
  simp only [still, ManaCost.total, Nat.add_eq_zero_iff, List.length_eq_zero_iff, Covers]
  constructor
  · rintro ⟨generic, erased⟩
    have letters : ∀ color, cost.colored.count color ≤ mana.count color := fun color => by
      have := counted color
      rw [erased, List.count_nil] at this
      omega
    have fits : cost.colored.length ≤ mana.length :=
      length_le_of_counts letters
    rw [erased, List.length_nil] at generic
    exact ⟨letters, by omega⟩
  · rintro ⟨letters, enough⟩
    have erased : mana.foldl List.erase cost.colored = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun color member => by
        have := List.count_pos_iff.mpr member
        rw [counted] at this
        have := letters color
        omega
    rw [erased, List.length_nil]
    exact ⟨by omega, rfl⟩

/-- Spec: chapter 6, "mana in the pool that fits is set aside".
Why: mana may be counted against a cost in two parts. -/
theorem still_still (cost : ManaCost) (first second : List Color) :
    still (still cost first) second = still cost (first ++ second) := by
  have shorter : ∀ (pool colored : List Color),
      (pool.foldl List.erase colored).length ≤ colored.length ∧
        colored.length ≤ (pool.foldl List.erase colored).length + pool.length := by
    intro pool
    induction pool with
    | nil => exact fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons color pool ih =>
      intro colored
      have next := ih (colored.erase color)
      have one : (colored.erase color).length ≤ colored.length ∧
          colored.length ≤ (colored.erase color).length + 1 := by
        rw [List.length_erase]
        split <;> omega
      simp only [List.foldl_cons, List.length_cons]
      omega
  have a := shorter first cost.colored
  have b := shorter second (first.foldl List.erase cost.colored)
  simp only [still, List.foldl_append, List.length_append, ManaCost.mk.injEq, and_true]
  omega

/-- Spec: chapter 6, "one such ability of each of some sources".
Why: what the abilities chosen add, at most one of each source. -/
inductive Drawn : List (List (List Color)) → List Color → Prop where
  | nil : Drawn [] []
  | skip {offer rest mana} : Drawn rest mana → Drawn (offer :: rest) mana
  | take {offer rest mana added} :
      added ∈ offer → Drawn rest mana → Drawn (offer :: rest) (added ++ mana)

/-- Spec: chapter 6, "a cost is payable".
Why: `payable` finds a choice of abilities exactly when there is one. -/
theorem payable_iff (cost : ManaCost) (pool : List Color) (offers : List (List (List Color))) :
    payable cost pool offers = true ↔ ∃ mana, Drawn offers mana ∧ Covers cost (pool ++ mana) := by
  have fold : ∀ (offers : List (List (List Color))) (wanted : List ManaCost) (need : ManaCost),
      need ∈ offers.foldl (fun wanted offer =>
          (wanted.flatMap fun need => need :: offer.map (still need)).eraseDups) wanted ↔
        ∃ was ∈ wanted, ∃ mana, Drawn offers mana ∧ need = still was mana := by
    intro offers
    induction offers with
    | nil =>
      intro wanted need
      have nothing : ∀ was : ManaCost, still was [] = was := fun was => by simp [still]
      constructor
      · exact fun member => ⟨need, member, [], .nil, (nothing _).symm⟩
      · rintro ⟨was, member, mana, drawn, same⟩
        cases drawn
        rw [same, nothing]
        exact member
    | cons offer offers ih =>
      intro wanted need
      rw [List.foldl_cons, ih]
      simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_cons, List.mem_map]
      constructor
      · rintro ⟨next, ⟨was, member, rfl | ⟨added, inside, rfl⟩⟩, mana, drawn, same⟩
        · exact ⟨next, member, mana, .skip drawn, same⟩
        · exact ⟨was, member, added ++ mana, .take inside drawn, same.trans (still_still ..)⟩
      · rintro ⟨was, member, mana, drawn, same⟩
        cases drawn with
        | skip drawn => exact ⟨was, ⟨was, member, .inl rfl⟩, mana, drawn, same⟩
        | @take _ _ mana added inside drawn =>
          exact ⟨still was added, ⟨was, member, .inr ⟨added, inside, rfl⟩⟩, mana, drawn,
            same.trans (still_still ..).symm⟩
  unfold payable
  rw [List.any_eq_true]
  constructor
  · rintro ⟨need, member, none⟩
    obtain ⟨was, start, mana, drawn, same⟩ := (fold _ _ _).mp member
    rw [List.mem_singleton] at start
    rw [same, start, still_still, decide_eq_true_eq] at none
    exact ⟨mana, drawn, (still_nothing _ _).mp none⟩
  · rintro ⟨mana, drawn, covers⟩
    refine ⟨still cost (pool ++ mana),
      (fold _ _ _).mpr ⟨_, List.mem_singleton_self _, mana, drawn, (still_still ..).symm⟩,
      decide_eq_true ((still_nothing _ _).mpr covers)⟩

/-- Spec: chapter 6, "one such ability of each of some sources".
Why: none need be used. -/
theorem Drawn.none : ∀ offers, Drawn offers []
  | [] => .nil
  | _ :: rest => .skip (Drawn.none rest)

/-- Spec: chapter 6, "holding mana".
Why: nothing can always be paid. -/
theorem payable_nothing (pool : List Color) (offers : List (List (List Color))) :
    payable .nothing pool offers = true :=
  (payable_iff _ _ _).mpr ⟨[], .none _, fun _ => Nat.zero_le _, Nat.zero_le _⟩

/-- Spec: chapter 6, "a source".
Why: it cannot matter how the sources are listed. -/
theorem Drawn.perm {offers others : List (List (List Color))} {mana : List Color}
    (drawn : Drawn offers mana) (same : offers.Perm others) :
    ∃ listed, Drawn others listed ∧ listed.Perm mana := by
  induction same generalizing mana with
  | nil => exact ⟨mana, drawn, .rfl⟩
  | cons offer _ ih =>
    cases drawn with
    | skip drawn =>
      obtain ⟨listed, drawn, same⟩ := ih drawn
      exact ⟨listed, .skip drawn, same⟩
    | take inside drawn =>
      obtain ⟨listed, drawn, same⟩ := ih drawn
      exact ⟨_, .take inside drawn, same.append_left _⟩
  | swap first second rest =>
    cases drawn with
    | skip drawn =>
      cases drawn with
      | skip drawn => exact ⟨_, .skip (.skip drawn), .rfl⟩
      | take inside drawn => exact ⟨_, .take inside (.skip drawn), .rfl⟩
    | take inside drawn =>
      cases drawn with
      | skip drawn => exact ⟨_, .skip (.take inside drawn), .rfl⟩
      | take other drawn =>
        refine ⟨_, .take other (.take inside drawn), ?_⟩
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
  | trans _ _ one two =>
    obtain ⟨first, drawn, same⟩ := one drawn
    obtain ⟨second, drawn, again⟩ := two drawn
    exact ⟨second, drawn, again.trans same⟩

/-- Spec: chapter 6, "a cost is payable".
Why: what can be paid does not depend on how sources, pool or letters are listed, and more mana
takes nothing away. -/
theorem Covers.mono {cost less : ManaCost} {mana more : List Color} (covers : Covers cost mana)
    (letters : ∀ color, less.colored.count color ≤ cost.colored.count color)
    (total : less.total ≤ cost.total) (holds : ∀ color, mana.count color ≤ more.count color)
    (length : mana.length ≤ more.length) : Covers less more :=
  ⟨fun color => Nat.le_trans (letters color) (Nat.le_trans (covers.1 color) (holds color)),
    Nat.le_trans total (Nat.le_trans covers.2 length)⟩

/-- Spec: chapter 6, "mana in the pool that fits is set aside".
Why: mana set aside for some letters and generic mana, with mana that covers the rest, covers the
whole cost. -/
theorem Covers.after {generic k : Nat} {letters done others spent mana : List Color}
    (covers : Covers ⟨generic, letters ++ others⟩ mana)
    (covered : ∀ color, done.count color ≤ spent.count color)
    (length : spent.length = done.length + k) :
    Covers ⟨k + generic, done ++ letters ++ others⟩ (spent ++ mana) := by
  refine ⟨fun color => ?_, ?_⟩
  · have := covers.1 color
    have := covered color
    simp only [List.count_append] at *
    omega
  · have := covers.2
    simp only [ManaCost.total, List.length_append] at *
    omega

/-- Spec: chapter 6, "a cost is payable".
Why: the same, for `payable`. -/
theorem payable_mono {cost less : ManaCost} {pool : List Color}
    {offers : List (List (List Color))}
    (letters : ∀ color, less.colored.count color ≤ cost.colored.count color)
    (total : less.total ≤ cost.total) (can : payable cost pool offers = true) :
    payable less pool offers = true := by
  obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
  exact (payable_iff _ _ _).mpr ⟨mana, drawn,
    covers.mono letters total (fun _ => Nat.le_refl _) (Nat.le_refl _)⟩

/-- Spec: chapter 6, "a cost is payable".
Why: whatever can be drawn in one place can be had in another that offers as much. -/
theorem payable_of {cost : ManaCost} {pool more : List Color}
    {offers others : List (List (List Color))}
    (has : ∀ mana, Drawn offers mana → ∃ drawn, Drawn others drawn ∧
      (pool ++ mana).Perm (more ++ drawn))
    (can : payable cost pool offers = true) : payable cost more others = true := by
  obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
  obtain ⟨listed, drawn, same⟩ := has mana drawn
  exact (payable_iff _ _ _).mpr ⟨listed, drawn,
    covers.mono (fun _ => Nat.le_refl _) (Nat.le_refl _) (fun _ => Nat.le_of_eq (same.count_eq _))
      (Nat.le_of_eq same.length_eq)⟩

/-- Spec: chapter 6, "a source".
Why: `payable` does not depend on how the sources are listed. -/
theorem payable_offers {cost : ManaCost} {pool : List Color}
    {offers others : List (List (List Color))} (same : offers.Perm others)
    (can : payable cost pool offers = true) : payable cost pool others = true :=
  payable_of (fun _ drawn =>
    let ⟨listed, drawn, again⟩ := drawn.perm same
    ⟨listed, drawn, again.symm.append_left _⟩) can

/-- Spec: chapter 6, "activate the first ability that adds a fitting mana".
Why: a mana that the sources can give is added by one ability of one of them. -/
theorem Drawn.source {from_ : List Permanent} {mana : List Color}
    (drawn : Drawn (offers from_) mana) {color : Color} (member : color ∈ mana) :
    ∃ source ∈ from_, ∃ added ∈ source.card.yields, color ∈ added ∧
      ∃ rest, Drawn (offers (from_.erase source)) rest ∧ mana.Perm (added ++ rest) := by
  induction from_ generalizing mana with
  | nil =>
    cases drawn
    cases member
  | cons first others ih =>
    have swapped : ∀ source ∈ others,
        (first :: others.erase source).Perm ((first :: others).erase source) := fun source inside =>
      ((((List.perm_cons_erase inside).cons first).trans (.swap ..)).symm.trans
        (List.perm_cons_erase (List.mem_cons_of_mem first inside))).cons_inv
    change Drawn (first.card.yields :: offers others) mana at drawn
    cases drawn with
    | skip drawn =>
      obtain ⟨source, inside, added, has, holds, rest, left, same⟩ := ih drawn member
      obtain ⟨listed, moved, again⟩ :=
        (Drawn.skip (offer := first.card.yields) left).perm
          (show (offers (first :: others.erase source)).Perm
              (offers ((first :: others).erase source)) from (swapped source inside).map _)
      exact ⟨source, List.mem_cons_of_mem _ inside, added, has, holds, listed, moved,
        same.trans (again.symm.append_left _)⟩
    | @take _ _ mana added inside drawn =>
      rcases List.mem_append.mp member with early | late
      · exact ⟨first, List.mem_cons_self, added, inside, early, mana,
          by rw [List.erase_cons_head]; exact drawn, .rfl⟩
      · obtain ⟨source, among, gives, has, holds, rest, left, same⟩ := ih drawn late
        obtain ⟨listed, moved, again⟩ := (Drawn.take inside left).perm
          (show (offers (first :: others.erase source)).Perm
              (offers ((first :: others).erase source)) from (swapped source among).map _)
        refine ⟨source, List.mem_cons_of_mem _ among, gives, has, holds, listed, moved,
          (same.append_left added).trans (.trans ?_ (again.symm.append_left gives))⟩
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _

end Mtg
