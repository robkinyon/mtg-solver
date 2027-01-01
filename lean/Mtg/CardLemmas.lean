import Mtg.Spec

/-! Facts about reading a card file and about card order. Checked by Lean; nothing here needs
review. -/

namespace Mtg

/-- Spec: SAMPLE-1.2.
Why: the command line gives texts, not entries. Parsing reordered texts must give reordered
entries, or fail both ways. -/
theorem mapM_perm {α β : Type} (f : α → Option β) {first second : List α}
    (perm : first.Perm second) : Option.Rel List.Perm (first.mapM f) (second.mapM f) := by
  induction perm with
  | nil => exact .some .nil
  | cons x _ ih =>
    simp only [List.mapM_cons]
    cases f x with
    | none => exact .none
    | some y =>
      revert ih
      generalize List.mapM f _ = left
      generalize List.mapM f _ = right
      intro ih
      cases ih with
      | none => exact .none
      | some same => exact .some (same.cons y)
  | swap x y l =>
    simp only [List.mapM_cons]
    cases f x <;> cases f y <;> cases List.mapM f l <;>
      first | exact .none | exact .some (.swap ..)
  | trans _ _ first_ih second_ih =>
    revert first_ih second_ih
    generalize List.mapM f _ = left
    generalize List.mapM f _ = middle
    generalize List.mapM f _ = right
    intro first_ih second_ih
    cases first_ih with
    | none => exact second_ih
    | some same =>
      cases second_ih with
      | some same' => exact .some (same.trans same')

/-- Spec: chapter 5, "cards are ordered by, in turn".
Why: the order's laws are those of the keys and names, whatever is answered first. -/
theorem Card.le_iff (a b : Card) :
    a.le b = true ↔ a.key < b.key ∨ (a.key = b.key ∧ a.name ≤ b.name) := by
  simp only [Card.le, decide_eq_true_eq]
  refine ⟨fun le => ?_, .inr⟩
  rcases le with rfl | le
  · exact .inr ⟨rfl, Std.le_refl _⟩
  · exact le

/-- Spec: CARDS-2.1, "reordering a card file's rows changes nothing".
Why: card order decides which lands are tapped and how a deck is listed, so it must be a total
order. -/
theorem Card.le_total (a b : Card) : (a.le b || b.le a) = true := by
  simp only [Bool.or_eq_true, Card.le_iff]
  rcases Std.lt_trichotomy a.key b.key with less | same | more
  · exact .inl (.inl less)
  · rcases (Std.le_total : a.name ≤ b.name ∨ b.name ≤ a.name) with first | second
    · exact .inl (.inr ⟨same, first⟩)
    · exact .inr (.inr ⟨same.symm, second⟩)
  · exact .inr (.inl more)

/-- Spec: CARDS-2.1.
Why: sorting gives one result only for a transitive order. -/
theorem Card.le_trans (a b c : Card) (first : a.le b = true) (second : b.le c = true) :
    a.le c = true := by
  simp only [Card.le_iff] at *
  rcases first with less | ⟨same, names⟩ <;> rcases second with less' | ⟨same', names'⟩
  · exact .inl (Std.lt_trans less less')
  · exact .inl (same' ▸ less)
  · exact .inl (same ▸ less')
  · exact .inr ⟨same.trans same', Std.le_trans names names'⟩

/-- Spec: CARDS-2.1, "names, by character code", the last thing card order compares.
Why: two cards of one catalog that tie both ways have one name, so they are one card. -/
theorem Card.le_antisymm_name (a b : Card) (first : a.le b = true) (second : b.le a = true) :
    a.name = b.name := by
  simp only [Card.le_iff] at *
  rcases first with less | ⟨same, names⟩ <;> rcases second with less' | ⟨same', names'⟩
  · exact absurd (Std.lt_trans less less') (Std.lt_irrefl)
  · exact absurd (same' ▸ less) (Std.lt_irrefl)
  · exact absurd (same ▸ less') (Std.lt_irrefl)
  · exact Std.le_antisymm names names'

/-- Spec: CARDS-2.1; CARDS-1, "names are unique".
Why: it turns cards that tie in card order into the same card. -/
theorem same_of_name {cards : List Card} (distinct : (cards.map (·.name)).Nodup)
    {a b : Card} (inA : a ∈ cards) (inB : b ∈ cards) (named : a.name = b.name) : a = b := by
  induction cards with
  | nil => cases inA
  | cons card cards ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inA with rfl | laterA <;>
      rcases List.mem_cons.mp inB with rfl | laterB
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, laterB, named.symm⟩) distinct.1
    · exact absurd (List.mem_map.mpr ⟨a, laterA, named⟩) distinct.1
    · exact ih distinct.2 laterA laterB

/-! ## Orders of costs and abilities -/

/-- Spec: chapter 6, "compared by their cost items and then their effects".
Why: two items that tie in the order are one item. -/
theorem Component.key_injective {a b : Component} (same : a.key = b.key) : a = b := by
  have ranks : ∀ first second : List Color, first.map Color.rank = second.map Color.rank →
      first = second := by
    intro first
    induction first with
    | nil => intro second; cases second <;> simp
    | cons x xs ih =>
      intro second
      cases second with
      | nil => simp
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq]
        rintro ⟨head, tail⟩
        have one : x = y := by cases x <;> cases y <;> first | rfl | cases head
        rw [one, ih ys tail]
        exact ⟨rfl, rfl⟩
  cases a <;> cases b <;> simp [Component.key] at same ⊢
  rename_i x y
  obtain ⟨_, x⟩ := x
  obtain ⟨_, y⟩ := y
  simp only [ManaCost.mk.injEq]
  exact ⟨same.1, ranks x y same.2⟩

/-- Spec: chapter 6, the same.
Why: two effects that tie are one. -/
theorem Effect.key_injective {a b : Effect} (same : a.key = b.key) : a = b := by
  have ranks : ∀ first second : List Color, first.map Color.rank = second.map Color.rank →
      first = second := by
    intro first second equal
    have mana : (Component.mana ⟨0, first⟩).key = (Component.mana ⟨0, second⟩).key := by
      simp only [Component.key, equal]
    injection Component.key_injective mana with whole
    injection whole
  cases a <;> cases b <;> simp only [Effect.key, List.cons.injEq, reduceCtorEq, and_true,
    true_and, Nat.reduceEqDiff, false_and] at same
  · rw [ranks _ _ same]
  · rw [same]
  · rw [same.1, same.2]
  · have flag : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
    have bound : ∀ x y : Option Nat, x.toList = y.toList → x = y := by
      intro x y
      cases x <;> cases y <;> simp
    rw [flag _ _ same.1, flag _ _ same.2.1, bound _ _ same.2.2]
  · rename_i x y
    cases x <;> cases y <;> first | rfl | cases same

/-- Spec: chapter 6, "the order of the items in a cost changes nothing".
Why: sorting gives one result only for a total order with no ties between different things. -/
theorem sorted_same_of_perm {α : Type} {le : α → α → Bool} {first second : List α}
    (total : ∀ a b, (le a b || le b a) = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (antisymm : ∀ a ∈ first, ∀ b ∈ second, le a b = true → le b a = true → a = b)
    (perm : first.Perm second) : first.mergeSort le = second.mergeSort le := by
  apply List.Perm.eq_of_pairwise (le := fun a b => le a b = true) _
    (List.pairwise_mergeSort trans total _) (List.pairwise_mergeSort trans total _)
    (((List.mergeSort_perm ..).trans perm).trans (List.mergeSort_perm ..).symm)
  intro a b inA inB one two
  rw [List.mem_mergeSort] at inA inB
  exact antisymm a inA b inB one two

/-- Spec: chapter 6, "the order of the items in a cost changes nothing".
Why: so a cost is read the same however it is written. -/
theorem Component.sorted_perm {first second : List Component} (perm : first.Perm second) :
    first.mergeSort Component.le = second.mergeSort Component.le := by
  refine sorted_same_of_perm (fun a b => ?_) (fun a b c one two => ?_)
    (fun a _ b _ one two => ?_) perm
  · simp only [Component.le, Bool.or_eq_true, decide_eq_true_eq]
    exact Std.le_total
  · simp only [Component.le, decide_eq_true_eq] at one two ⊢
    exact Std.le_trans one two
  · simp only [Component.le, decide_eq_true_eq] at one two
    exact Component.key_injective (Std.le_antisymm one two)

/-- Spec: chapter 6, "the order of a card's abilities changes nothing".
Why: the same for abilities. -/
theorem Ability.sorted_perm {first second : List Ability} (perm : first.Perm second) :
    first.mergeSort Ability.le = second.mergeSort Ability.le := by
  refine sorted_same_of_perm (fun a b => ?_) (fun a b c one two => ?_)
    (fun a _ b _ one two => ?_) perm
  · simp only [Ability.le, Bool.or_eq_true, decide_eq_true_eq]
    rcases Std.lt_trichotomy (a.cost.map Component.key) (b.cost.map Component.key) with
      less | same | more
    · exact .inl (.inl less)
    · rcases (Std.le_total : a.effects.map Effect.key ≤ b.effects.map Effect.key ∨
        b.effects.map Effect.key ≤ a.effects.map Effect.key) with one | two
      · exact .inl (.inr ⟨same, one⟩)
      · exact .inr (.inr ⟨same.symm, two⟩)
    · exact .inr (.inl more)
  · simp only [Ability.le, decide_eq_true_eq] at one two ⊢
    rcases one with less | ⟨same, effects⟩ <;> rcases two with less' | ⟨same', effects'⟩
    · exact .inl (Std.lt_trans less less')
    · exact .inl (same' ▸ less)
    · exact .inl (same ▸ less')
    · exact .inr ⟨same.trans same', Std.le_trans effects effects'⟩
  · simp only [Ability.le, decide_eq_true_eq] at one two
    have costs : ∀ x y : List Component, x.map Component.key = y.map Component.key → x = y := by
      intro x
      induction x with
      | nil => intro y; cases y <;> simp
      | cons item x ih =>
        intro y
        cases y with
        | nil => simp
        | cons other y =>
          simp only [List.map_cons, List.cons.injEq]
          exact fun same => ⟨Component.key_injective same.1, ih y same.2⟩
    have both : a.cost.map Component.key = b.cost.map Component.key ∧
        a.effects.map Effect.key = b.effects.map Effect.key := by
      rcases one with less | ⟨same, effects⟩ <;> rcases two with less' | ⟨same', effects'⟩
      · exact absurd (Std.lt_trans less less') (Std.lt_irrefl)
      · exact absurd (same' ▸ less) (Std.lt_irrefl)
      · exact absurd (same ▸ less') (Std.lt_irrefl)
      · exact ⟨same, Std.le_antisymm effects effects'⟩
    have effects : ∀ x y : List Effect, x.map Effect.key = y.map Effect.key → x = y := by
      intro x
      induction x with
      | nil => intro y; cases y <;> simp
      | cons effect x ih =>
        intro y
        cases y with
        | nil => simp
        | cons other y =>
          simp only [List.map_cons, List.cons.injEq]
          exact fun same => ⟨Effect.key_injective same.1, ih y same.2⟩
    obtain ⟨cost, effect, _⟩ := a
    obtain ⟨cost', effect', _⟩ := b
    obtain rfl := costs _ _ both.1
    obtain rfl := effects _ _ both.2
    rfl

/-! ## Reading tables written in another order -/

/-- Spec: CARDS-2.1.
Why: lists alike item by item are read alike. -/
theorem Spec.Each.mapM {α β : Type} {alike : α → α → Prop} {f : α → Option β}
    (read : ∀ a b, alike a b → f a = f b) {first second : List α}
    (each : Spec.Each alike first second) : first.mapM f = second.mapM f := by
  induction each with
  | nil => rfl
  | cons one _ ih => rw [List.mapM_cons, List.mapM_cons, read _ _ one, ih]

/-- Spec: CARDS-2.1.
Why: and are as many. -/
theorem Spec.Each.length {α : Type} {alike : α → α → Prop} {first second : List α}
    (each : Spec.Each alike first second) : first.length = second.length := by
  induction each with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- What two tables that differ in order have in common. -/
structure Fields (value : String → Data → Data → Prop)
    (first second : List (String × Data)) : Prop where
  field : ∀ key, Option.Rel (value key) (field? first key) (field? second key)
  length : first.length = second.length
  only : ∀ keys, Mtg.only first keys = Mtg.only second keys

/-- Spec: CARDS-2.1, "reordering any keys changes nothing".
Why: what a table is read as depends on the value of each key, not on where it stands. -/
theorem Spec.Keys.entries {value : String → Data → Data → Prop} (same : ∀ key v, value key v v)
    {first second : Data} (keys : Spec.Keys value first second) (names : List String) :
    Option.Rel (Fields value) (first.entries? names) (second.entries? names) := by
  have refl : ∀ entries : List (String × Data), Fields value entries entries := by
    intro entries
    refine ⟨fun key => ?_, rfl, fun _ => rfl⟩
    cases field? entries key with
    | none => exact .none
    | some v => exact .some (same key v)
  rcases keys with rfl | ⟨entries, others, reordered, rfl, rfl, perm, each⟩
  · cases first.entries? names with
    | none => exact .none
    | some e => exact .some (refl e)
  have named : reordered.map (·.1) = others.map (·.1) := by
    clear perm
    induction each with
    | nil => rfl
    | cons one _ ih => simp [one.1, ih]
  have keyed : (entries.map (·.1)).Perm (others.map (·.1)) := named ▸ perm.map _
  simp only [Data.entries?]
  by_cases good : (entries.map (·.1)).Nodup ∧ ∀ key ∈ entries.map (·.1), key ∈ names
  · have also : (others.map (·.1)).Nodup ∧ ∀ key ∈ others.map (·.1), key ∈ names :=
      ⟨keyed.nodup_iff.mp good.1, fun key member => good.2 key (keyed.mem_iff.mpr member)⟩
    rw [ite_eq_left good, ite_eq_left also]
    have found : ∀ (key : String) (x y : List (String × Data)), x.Perm y → (x.map (·.1)).Nodup →
        field? x key = field? y key := by
      intro key x y permuted
      induction permuted with
      | nil => exact fun _ => rfl
      | cons a _ ih =>
        intro distinct
        rw [List.map_cons, List.nodup_cons] at distinct
        simp only [field?, List.find?_cons]
        split
        · rfl
        · exact ih distinct.2
      | swap a b l =>
        intro distinct
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at distinct
        simp only [field?, List.find?_cons]
        by_cases one : a.1 = key <;> by_cases two : b.1 = key <;> simp [one, two]
        exact absurd (two.trans one.symm) distinct.1.1
      | trans one _ ih ih' =>
        exact fun distinct => (ih distinct).trans (ih' ((one.map _).nodup_iff.mp distinct))
    refine .some ⟨fun key => ?_, perm.length_eq.trans each.length, fun list => ?_⟩
    · rw [found key _ _ perm good.1]
      clear perm keyed named found good also
      induction each with
      | nil => exact .none
      | @cons a b _ _ one _ ih =>
        obtain ⟨name, alike⟩ := one
        simp only [field?, List.find?_cons, ← name]
        by_cases hit : a.1 = key
        · simp only [hit, decide_true, Option.map_some]
          exact .some (hit ▸ alike)
        · simp only [hit, decide_false]
          exact ih
    · have all : ∀ l : List (String × Data),
          Mtg.only l list = (l.map (·.1)).all fun k => decide (k ∈ list) := by
        intro l
        simp [Mtg.only, List.all_map, Function.comp_def]
      rw [all, all]
      exact keyed.all_eq
  · have also : ¬((others.map (·.1)).Nodup ∧ ∀ key ∈ others.map (·.1), key ∈ names) :=
      fun bad => good ⟨keyed.nodup_iff.mpr bad.1,
        fun key member => bad.2 key (keyed.mem_iff.mp member)⟩
    rw [ite_eq_right good, ite_eq_right also]
    exact .none

/-- Spec: CARDS-2.1.
Why: a key whose value may not differ has the same value. -/
theorem Fields.same {value : String → Data → Data → Prop} {first second : List (String × Data)}
    (fields : Fields value first second) {key : String} (plain : value key = Eq) :
    field? first key = field? second key := by
  have related := fields.field key
  rw [plain] at related
  revert related
  generalize field? first key = left
  generalize field? second key = right
  intro related
  cases related with
  | none => rfl
  | some equal => rw [equal]

/-- Spec: CARDS-2.1.
Why: what follows a table is read the same from what it holds in either order. -/
theorem bind_rel {α β : Type} {related : α → α → Prop} {first second : Option α}
    {f g : α → Option β} (both : Option.Rel related first second)
    (same : ∀ a b, related a b → f a = g b) : first.bind f = second.bind g := by
  cases both with
  | none => rfl
  | some pair => exact same _ _ pair

/-- Spec: CARDS-2.1.
Why: an item of a cost is read by its keys alone. -/
theorem Component.ofData?_same {first second : Data} (same : Spec.SameItem first second) :
    Component.ofData? first = Component.ofData? second := by
  refine bind_rel (Spec.Keys.entries (fun _ _ => rfl) same _) fun x y fields => ?_
  simp only [fields.same (key := "mana") rfl, fields.same (key := "tap") rfl,
    fields.same (key := "sacrifice") rfl, fields.length]

/-- Spec: CARDS-2.1.
Why: so is an effect. -/
theorem Effect.ofData?_same {first second : Data} (same : Spec.SameItem first second) :
    Effect.ofData? first = Effect.ofData? second := by
  refine bind_rel (Spec.Keys.entries (fun _ _ => rfl) same _) fun x y fields => ?_
  simp only [fields.same (key := "add_mana") rfl, fields.same (key := "damage") rfl,
    fields.same (key := "pump") rfl, fields.same (key := "grant") rfl, fields.same (key := "destroy") rfl, target?, fieldOr,
    fields.same (key := "target") rfl, fields.same (key := "nonblack") rfl,
    fields.same (key := "nonartifact") rfl, fields.same (key := "max_toughness") rfl, fields.only]

/-- Spec: CARDS-2.1, "effects happen in the order written".
Why: a list of effects whose keys are reordered holds the same effects. -/
theorem effects?_same {first second : Data} (same : Spec.InOrder Spec.SameItem first second) :
    effects? first = effects? second := by
  rcases same with rfl | ⟨items, others, rfl, rfl, each⟩
  · rfl
  have read : items.mapM Effect.ofData? = others.mapM Effect.ofData? := by
    rw [each.mapM fun _ _ same => Effect.ofData?_same same]
  have size : items.length = others.length := by
    clear read
    induction each <;> simp [*]
  simp [effects?, Data.list?, ← List.length_eq_zero_iff, size, read]

/-- Spec: CARDS-2.1.
Why: a list in any order is read as the same things, in some order. -/
theorem AnyOrder.read {α : Type} {alike : Data → Data → Prop} {f : Data → Option α}
    (read : ∀ a b, alike a b → f a = f b) {first second : Data}
    (same : Spec.AnyOrder alike first second) :
    Option.Rel List.Perm (first.list?.bind (·.mapM f)) (second.list?.bind (·.mapM f)) := by
  have refl : ∀ x : Option (List α), Option.Rel List.Perm x x := by
    intro x
    cases x with
    | none => exact .none
    | some l => exact .some .rfl
  rcases same with rfl | ⟨items, others, reordered, rfl, rfl, perm, each⟩
  · exact refl _
  simp only [Data.list?, Option.bind_some]
  rw [← each.mapM read]
  exact mapM_perm f perm

/-- Spec: CARDS-2.1, "a card's abilities, a cost's items or any keys".
Why: an ability is read the same however it is written. -/
theorem Ability.ofData?_same {first second : Data} (same : Spec.SameAbility first second) :
    Ability.ofData? first = Ability.ofData? second := by
  have refl : ∀ (key : String) (v : Data),
      (if key = "cost" then Spec.AnyOrder Spec.SameItem
        else if key = "effect" then Spec.InOrder Spec.SameItem else Eq) v v := by
    intro key v
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    · rfl
  refine bind_rel (Spec.Keys.entries refl same _) fun x y fields => ?_
  have costs : Option.Rel List.Perm
      ((field? x "cost" >>= Data.list?).bind (·.mapM Component.ofData?))
      ((field? y "cost" >>= Data.list?).bind (·.mapM Component.ofData?)) := by
    have related := fields.field "cost"
    simp only [↓reduceIte] at related
    revert related
    generalize field? x "cost" = left
    generalize field? y "cost" = right
    intro related
    cases related with
    | none => exact .none
    | some alike => exact AnyOrder.read (fun _ _ h => Component.ofData?_same h) alike
  have effects : field? x "effect" >>= effects? = field? y "effect" >>= effects? := by
    have related := fields.field "effect"
    simp only [String.reduceEq, ↓reduceIte] at related
    revert related
    generalize field? x "effect" = left
    generalize field? y "effect" = right
    intro related
    cases related with
    | none => rfl
    | some alike => exact effects?_same alike
  have assoc : ∀ (items : Option (List Data)) (rest : List Component → Option Ability),
      (items.bind fun l => (l.mapM Component.ofData?).bind rest)
        = (items.bind (·.mapM Component.ofData?)).bind rest := by
    intro items rest
    cases items <;> rfl
  simp only [Option.bind_eq_bind] at costs effects ⊢
  rw [assoc, assoc]
  refine bind_rel costs fun a b perm => ?_
  rw [effects, perm.length_eq, Component.sorted_perm perm]

/-- Spec: CARDS-2.1.
Why: the same for a card. -/
theorem Card.ofData?_same {first second : Data} (same : Spec.SameCard first second) :
    Card.ofData? first = Card.ofData? second := by
  have refl : ∀ (key : String) (v : Data),
      (if key = "ability" then Spec.AnyOrder Spec.SameAbility
        else if key = "effect" then Spec.InOrder Spec.SameItem else Eq) v v := by
    intro key v
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    · rfl
  refine bind_rel (Spec.Keys.entries refl same _) fun x y fields => ?_
  have plain : ∀ key, key ≠ "ability" → key ≠ "effect" → field? x key = field? y key :=
    fun key one two => fields.same (by simp [one, two])
  have abilities : Option.Rel List.Perm
      ((fieldOr x "ability" (.list [])).list?.bind (·.mapM Ability.ofData?))
      ((fieldOr y "ability" (.list [])).list?.bind (·.mapM Ability.ofData?)) := by
    have related := fields.field "ability"
    simp only [↓reduceIte] at related
    unfold fieldOr
    revert related
    generalize field? x "ability" = left
    generalize field? y "ability" = right
    intro related
    cases related with
    | none => exact .some .nil
    | some alike => exact AnyOrder.read (fun _ _ h => Ability.ofData?_same h) alike
  have effects : field? x "effect" >>= effects? = field? y "effect" >>= effects? := by
    have related := fields.field "effect"
    simp only [String.reduceEq, ↓reduceIte] at related
    revert related
    generalize field? x "effect" = left
    generalize field? y "effect" = right
    intro related
    cases related with
    | none => rfl
    | some alike => exact effects?_same alike
  have assoc : ∀ (items : Option (List Data)) (rest : List Ability → Option Card),
      (items.bind fun l => (l.mapM Ability.ofData?).bind rest)
        = (items.bind (·.mapM Ability.ofData?)).bind rest := by
    intro items rest
    cases items <;> rfl
  have colors : ∀ cost : ManaCost,
      (match field? x "colors" with
        | some written => written.text? >>= colors?
        | none => some (Color.set cost.colored))
      = (match field? y "colors" with
        | some written => written.text? >>= colors?
        | none => some (Color.set cost.colored)) := by
    intro cost
    rw [plain "colors" (by decide) (by decide)]
  simp only [plain "name" (by decide) (by decide), plain "type" (by decide) (by decide),
    plain "mana_cost" (by decide) (by decide), plain "power" (by decide) (by decide),
    plain "supertypes" (by decide) (by decide), plain "discount" (by decide) (by decide),
    plain "keywords" (by decide) (by decide), plain "toughness" (by decide) (by decide), plain "colors" (by decide) (by decide),
    fields.only, Option.bind_eq_bind] at effects ⊢
  simp only [effects, assoc]
  repeat' (first
    | rfl
    | (refine congrArg (Option.bind _) (funext fun _ => ?_))
    | (refine bind_rel abilities fun a b perm => ?_; rw [Ability.sorted_perm perm])
    | split)

/-- Spec: CARDS-3.1, "reordering the colour letters in a line changes nothing".
Why: the letters of a cost end up in one fixed order, so no order of writing them shows. -/
theorem Color.sorted_perm {first second : List Color} (perm : first.Perm second) :
    Color.sorted first = Color.sorted second := by
  simp only [Color.sorted, perm.count_eq]

/-- Spec: CARDS-3.1.
Why: the same letters in another order are the same colours. -/
theorem letters_perm {first second : List Char} (perm : first.Perm second) :
    Option.Rel List.Perm (first.mapM Color.ofLetter?) (second.mapM Color.ofLetter?) :=
  mapM_perm Color.ofLetter? perm

/-- Spec: CARDS-3.1, for a cost.
Why: a cost is a number and then letters, and only the letters are reordered. -/
theorem ManaCost.parse?_perm {number first second : List Char} (digits : ∀ c ∈ number, c.isDigit)
    (letters : ∀ c ∈ first, ¬ c.isDigit) (perm : first.Perm second) :
    ManaCost.parse? (.ofList (number ++ first)) = ManaCost.parse? (.ofList (number ++ second)) := by
  have others : ∀ c ∈ second, ¬ c.isDigit := fun c member => letters c (perm.mem_iff.mpr member)
  have split : ∀ letters : List Char, (∀ c ∈ letters, ¬ c.isDigit) →
      (number ++ letters).takeWhile Char.isDigit = number ∧
        (number ++ letters).dropWhile Char.isDigit = letters := by
    intro letters none
    have take : letters.takeWhile Char.isDigit = [] := by
      cases letters with
      | nil => rfl
      | cons c _ => simp [none c (by simp)]
    have drop : letters.dropWhile Char.isDigit = letters := by
      cases letters with
      | nil => rfl
      | cons c _ => simp [none c (by simp)]
    rw [List.takeWhile_append_of_pos digits, List.dropWhile_append_of_pos digits, take, drop]
    simp
  have empty : (String.ofList (number ++ first) = "")
      ↔ (String.ofList (number ++ second) = "") := by
    simp only [String.ofList_eq_empty_iff, List.append_eq_nil_iff]
    exact and_congr_right' ⟨fun h => (h ▸ perm).nil_eq.symm, fun h => (h ▸ perm).eq_nil⟩
  have read := mapM_perm Color.ofLetter? perm
  simp only [ManaCost.parse?, String.toList_ofList, split first letters, split second others, ne_eq,
    empty]
  revert read
  generalize first.mapM Color.ofLetter? = left
  generalize second.mapM Color.ofLetter? = right
  intro read
  cases read with
  | none => rfl
  | some same => simp [Color.sorted_perm same, same.length_eq]

/-- Spec: CARDS-3.1.
Why: the same for the colours a card has and the mana an ability adds. -/
theorem letters_read {first second : List Char} (perm : first.Perm second) :
    colors? (.ofList first) = colors? (.ofList second) ∧
      mana? (.ofList first) = mana? (.ofList second) := by
  have read := letters_perm perm
  simp only [colors?, mana?, String.toList_ofList]
  revert read
  generalize first.mapM Color.ofLetter? = left
  generalize second.mapM Color.ofLetter? = right
  intro read
  cases read with
  | none => exact ⟨rfl, rfl⟩
  | some same =>
    constructor
    · show some (Color.set _) = some (Color.set _)
      simp [Color.set, same.mem_iff]
    · simp [same.length_eq, Color.sorted_perm same]

end Mtg
