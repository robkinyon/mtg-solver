import Mtg.CardLemmas
import Mtg.Payment

/-! What the proof of MANA-1.3 needs: with mana being made for the first creature chosen, the
strategy goes on to cast it and then the rest. Checked by Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

/-- Spec: MANA-1.3.
Why: Only cards in hand can be chosen. -/
theorem available_mem {card : Card} {seen hand : List Card}
    (h : card ∈ available seen hand) : card ∈ hand ∧ ¬(card.legendary ∧ card ∈ seen) := by
  induction hand generalizing seen with
  | nil => simp [available] at h
  | cons x xs ih =>
    simp only [available] at h
    split at h
    · obtain ⟨held, fresh⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ held, fun p => fresh ⟨p.1, List.mem_cons_of_mem _ p.2⟩⟩
    · rename_i fresh
      rcases List.mem_cons.mp h with rfl | later
      · exact ⟨List.mem_cons_self, fresh⟩
      obtain ⟨held, free⟩ := ih later
      exact ⟨List.mem_cons_of_mem _ held, fun p => free ⟨p.1, List.mem_cons_of_mem _ p.2⟩⟩

/-- Spec: MANA-1.3.
Why: The order of the battlefield does not affect availability. -/
theorem available_perm {a b : List Card} (perm : a.Perm b) (hand : List Card) :
    available a hand = available b hand := by
  induction hand generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [available, perm.mem_iff, ih (perm.cons x)]

/-- Spec: MANA-1.3.
Why: Moving a chosen card to the battlefield consumes one planned copy. -/
theorem available_erase {card : Card} {hand seen : List Card}
    (held : card ∈ available seen hand) :
    available (card :: seen) (hand.erase card) = (available seen hand).erase card := by
  induction hand generalizing seen with
  | nil => simp [available] at held
  | cons x xs ih =>
    by_cases same : x = card
    · subst x
      have fresh := (available_mem held).2
      simp [available, fresh]
    have later : card ∈ available (x :: seen) xs := by
      simp only [available] at held
      split at held
      · exact held
      · exact (List.mem_cons.mp held).resolve_left (Ne.symm same)
    rw [List.erase_cons_tail (by simp [same] : ¬(x == card) = true)]
    simp only [available, List.mem_cons, same, false_or,
      available_perm (List.Perm.swap card x seen) (xs.erase card), ih later]
    split
    · rfl
    · simp [same]

/-- Spec: MANA-1.3.
Why: An entering permanent goes at the end of the battlefield. -/
theorem candidates_enter {v w : View} {card : Card} {n : Nat} (held : card ∈ v.candidates)
    (hand : w.hand = v.hand.erase card)
    (field : w.battlefield = v.battlefield ++ [.entering n card]) :
    w.candidates = v.candidates.erase card := by
  unfold View.candidates
  rw [hand, field, List.map_append, List.map_cons, List.map_nil,
    available_perm (List.perm_append_singleton ..)]
  exact available_erase held

/-! ## The order creatures are chosen in -/

/-- Spec: chapter 5, "highest power first; among equals, lowest total cost first; among those, in
card order"; MANA-1.3.
Why: the creatures are chosen afresh before each cast, which needs one order of them. -/
theorem castsFirst_total (a b : Card) : (castsFirst a b || castsFirst b a) = true := by
  have cards := Card.le_total a b
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cards ⊢
  rcases cards with first | second <;> grind

/-- Spec: chapter 5, the same order.
Why: sorting gives one result only for a transitive order. -/
theorem castsFirst_trans (a b c : Card) (first : castsFirst a b = true)
    (second : castsFirst b c = true) : castsFirst a c = true := by
  have cards := Card.le_trans a b c
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at first second ⊢
  grind

/-- Spec: chapter 5, the same order; CARDS-1, "names are unique".
Why: only one card can come both first and last among equals. -/
theorem castsFirst_antisymm (a b : Card) (first : castsFirst a b = true)
    (second : castsFirst b a = true) : a.name = b.name := by
  have cards := Card.le_antisymm_name a b
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at first second
  grind

/-! ## Choosing what can be paid -/

/-- Spec: chapter 6, "holding mana".
Why: the default strategy holds nothing. -/
theorem ManaCost.add_nothing (cost : ManaCost) : cost.add .nothing = cost := by
  simp [ManaCost.add, ManaCost.nothing]

/-! ## Choosing what can be paid

`can` is whichever test of a cost is being used; the facts hold of any. -/

/-- Spec: chapter 5, "choose each one whose cost, combined with those already chosen, can be
paid".
Why: what is chosen can be paid all together. -/
theorem pick_payable (can : ManaCost → Bool) (before cards : List Card)
    (able : can (combined before) = true) :
    can (combined (before ++ pick can before cards)) = true := by
  induction cards generalizing before with
  | nil => simpa [pick] using able
  | cons card cards ih =>
    rw [pick]
    split
    · next pays => simpa using ih _ pays
    · exact ih _ able

/-- Spec: chapter 5, the same.
Why: everything before the first creature chosen could not be paid for alone. -/
theorem pick_cons {can : ManaCost → Bool} {cards rest : List Card} {card : Card}
    (picked : pick can [] cards = card :: rest) :
    ∃ before after, cards = before ++ card :: after ∧
      (∀ other ∈ before, can (combined [other]) = false) ∧
      can (combined [card]) = true ∧ rest = pick can [card] after := by
  induction cards with
  | nil => cases picked
  | cons first cards ih =>
    rw [pick, List.nil_append] at picked
    split at picked
    · next pays =>
      cases picked
      exact ⟨[], cards, rfl, by simp, pays, rfl⟩
    · next cannot =>
      obtain ⟨before, after, rfl, none, pays, same⟩ := ih picked
      refine ⟨first :: before, after, rfl, fun other member => ?_, pays, same⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact Bool.eq_false_iff.mpr cannot
      · exact none other later

/-- Spec: MANA-1.3, "no mana it makes for one leaves a later one unpayable".
Why: once mana is made or a creature paid for there is less to choose from, but if all that was
chosen can still be paid, the choice comes out the same. `paid` is what has been cast. -/
theorem pick_same {more less : ManaCost → Bool} (paid : List Card)
    (weaker : ∀ cards, less (combined cards) = true → more (combined (paid ++ cards)) = true)
    (first : ∀ front back, less (combined (front ++ back)) = true → less (combined front) = true)
    (cards before : List Card)
    (able : less (combined (before ++ pick more (paid ++ before) cards)) = true) :
    pick less before cards = pick more (paid ++ before) cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons card cards ih =>
    rw [pick] at able
    rw [pick, pick]
    by_cases whole : more (combined (paid ++ before ++ [card])) = true
    · rw [ite_eq_left whole] at able ⊢
      rw [List.append_assoc] at able ⊢
      have all : less (combined ((before ++ [card])
          ++ pick more (paid ++ (before ++ [card])) cards)) = true := by simpa using able
      rw [ite_eq_left (first _ _ all)]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at able ⊢
      rw [ite_eq_right fun could => whole (List.append_assoc .. ▸ weaker _ could)]
      exact ih _ able

/-! ## What counts -/

/-- Spec: chapter 6, "playable".
Why: cards picked from a list can be picked from it however it is listed. -/
theorem sublist_listed {chosen cards other : List Card} (sub : chosen.Sublist cards)
    (same : cards.Perm other) :
    ∃ listed : List Card, listed.Perm chosen ∧ listed.Sublist other := by
  induction same generalizing chosen with
  | nil => exact ⟨chosen, .rfl, sub⟩
  | cons card _ ih =>
    rcases List.sublist_cons_iff.mp sub with without | ⟨rest, rfl, within⟩
    · obtain ⟨listed, same, within⟩ := ih without
      exact ⟨listed, same, within.cons _⟩
    · obtain ⟨listed, same, within⟩ := ih within
      exact ⟨card :: listed, same.cons _, within.cons_cons _⟩
  | swap first second rest =>
    rcases List.sublist_cons_iff.mp sub with without | ⟨others, rfl, within⟩
    · rcases List.sublist_cons_iff.mp without with neither | ⟨others, rfl, within⟩
      · exact ⟨chosen, .rfl, (neither.cons _).cons _⟩
      · exact ⟨first :: others, .rfl, (within.cons _).cons_cons _⟩
    · rcases List.sublist_cons_iff.mp within with neither | ⟨more, rfl, within⟩
      · exact ⟨second :: others, .rfl, (neither.cons_cons _).cons _⟩
      · exact ⟨first :: second :: more, .swap .., (‹more.Sublist rest›.cons_cons _).cons_cons _⟩
  | trans _ _ one two =>
    obtain ⟨first, same, within⟩ := one sub
    obtain ⟨second, again, within⟩ := two within
    exact ⟨second, again.trans same, within⟩

/-- Spec: chapter 6, "playable".
Why: the sets looked at are those of so many cards, kept in order. -/
theorem mem_picks {n : Nat} {cards chosen : List Card} :
    chosen ∈ picks n cards ↔ chosen.Sublist cards ∧ chosen.length = n := by
  induction cards generalizing n chosen with
  | nil =>
    cases n with
    | zero => simp [picks]
    | succ n =>
      simp only [picks, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
      rintro rfl
      simp
  | cons card rest ih =>
    cases n with
    | zero =>
      simp only [picks, List.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun none => ⟨none ▸ List.nil_sublist _, none⟩, And.right⟩
    | succ n =>
      simp only [picks, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
      constructor
      · rintro (⟨others, ⟨sub, length⟩, rfl⟩ | ⟨sub, length⟩)
        · exact ⟨.inr ⟨others, rfl, sub⟩, by simp [length]⟩
        · exact ⟨.inl sub, length⟩
      · rintro ⟨sub | ⟨others, rfl, sub⟩, length⟩
        · exact .inr ⟨sub, length⟩
        · exact .inl ⟨others, ⟨sub, by simpa using length⟩, rfl⟩

/-- Spec: chapter 6, "playable".
Why: the sets looked at. -/
theorem mem_landSets {view : View} {lands : List Card} :
    lands ∈ landSets view ↔
      lands.Sublist (playable view) ∧ lands.length ≤ view.allowance - view.landsPlayed := by
  simp only [landSets, List.mem_flatMap, List.mem_range, mem_picks]
  constructor
  · rintro ⟨n, small, sub, rfl⟩
    exact ⟨sub, by omega⟩
  · rintro ⟨sub, few⟩
    have := sub.length_le
    exact ⟨_, by omega, sub, rfl⟩

/-- Spec: chapter 6, "a spell or ability counts".
Why: what counting means, whatever the order the lands are listed in. -/
theorem counts_iff (view : View) (from_ : List Permanent) (cost : ManaCost) :
    counts view from_ cost = true ↔
      ∃ lands : List Card, (∃ listed : List Card, listed.Perm lands ∧ listed.Sublist (playable view)) ∧
        lands.length ≤ view.allowance - view.landsPlayed ∧
        payable cost view.pool (offers from_ ++ lands.map Card.yields) = true := by
  simp only [counts, List.any_eq_true, mem_landSets, payableWith]
  constructor
  · rintro ⟨lands, ⟨sub, few⟩, can⟩
    exact ⟨lands, ⟨lands, .rfl, sub⟩, few, can⟩
  · rintro ⟨lands, ⟨listed, same, sub⟩, few, can⟩
    exact ⟨listed, ⟨sub, same.length_eq ▸ few⟩,
      payable_offers ((same.symm.map _).append_left _) can⟩

/-- Spec: chapter 6, "a spell or ability counts".
Why: what needs no land counts. -/
theorem counts_now {view : View} {from_ : List Permanent} {cost : ManaCost}
    (can : payable cost view.pool (offers from_) = true) : counts view from_ cost = true :=
  (counts_iff ..).mpr ⟨[], ⟨[], .rfl, List.nil_sublist _⟩, Nat.zero_le _, by simpa using can⟩

/-- Spec: chapter 6, "as few as will pay".
Why: with nothing to be paid but from what is there, no land is played; otherwise the plan for a
cost that counts begins with a land in hand. -/
theorem lands_planned {view : View} {from_ : List Permanent} {cost : ManaCost}
    (others : List Card) (can : counts view from_ cost = true) :
    (payable cost view.pool (offers from_) = true ∧
        landsFor view from_ others cost = some []) ∨
      (payable cost view.pool (offers from_) ≠ true ∧ ∃ land rest,
        landsFor view from_ others cost = some (land :: rest) ∧
          (land :: rest).Sublist (playable view) ∧
          (land :: rest).length ≤ view.allowance - view.landsPlayed ∧
          payableWith view from_ (land :: rest) cost = true) := by
  have bare : payableWith view from_ [] cost = payable cost view.pool (offers from_) := by
    simp [payableWith]
  -- The plan is one of the sets that pay, as small as the first of them.
  have planned : ∀ fewest more, (landSets view).filter (payableWith view from_ · cost)
        = fewest :: more →
      ∃ lands, landsFor view from_ others cost = some lands ∧
        lands ∈ fewest :: more ∧ lands.length = fewest.length := by
    intro fewest more paying
    unfold landsFor
    simp only [paying, List.head?_cons, Option.bind_some]
    have among : fewest ∈ (fewest :: more).filter (·.length = fewest.length) :=
      List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true rfl⟩
    generalize order : (fun first second : List Card => decide
      (others.countP (fun other => payableWith view from_ second other.cost)
        ≤ others.countP fun other => payableWith view from_ first other.cost)) = le
    cases sorted : ((fewest :: more).filter (·.length = fewest.length)).mergeSort le with
    | nil =>
      have := List.mem_mergeSort (le := le).mpr among
      rw [sorted] at this
      cases this
    | cons lands rest =>
      have member : lands ∈ ((fewest :: more).filter (·.length = fewest.length)).mergeSort le :=
        sorted ▸ List.mem_cons_self
      obtain ⟨inside, length⟩ := List.mem_filter.mp (List.mem_mergeSort.mp member)
      exact ⟨lands, rfl, inside, of_decide_eq_true length⟩
  obtain ⟨some_, listed, pays⟩ := List.any_eq_true.mp can
  cases paying : (landSets view).filter (payableWith view from_ · cost) with
  | nil => exact absurd pays (List.filter_eq_nil_iff.mp paying _ listed)
  | cons fewest more =>
    obtain ⟨lands, plan, inside, length⟩ := planned _ _ paying
    rw [← paying] at inside
    obtain ⟨looked, able⟩ := List.mem_filter.mp inside
    by_cases now : payable cost view.pool (offers from_) = true
    · refine .inl ⟨now, ?_⟩
      have starts : ∃ others, landSets view = [] :: others := by
        refine ⟨(landSets view).tail, ?_⟩
        simp [landSets, List.range_succ_eq_map, picks]
      obtain ⟨rest, starts⟩ := starts
      rw [starts, List.filter_cons_of_pos (p := fun lands => payableWith view from_ lands cost)
        (bare.trans now)] at paying
      obtain ⟨rfl, _⟩ := List.cons.inj paying
      rw [plan, List.length_eq_zero_iff.mp length]
    · refine .inr ⟨now, ?_⟩
      cases lands with
      | nil => exact absurd (bare.symm.trans able) now
      | cons land rest =>
        obtain ⟨sub, few⟩ := mem_landSets.mp looked
        exact ⟨land, rest, plan, sub, few, able⟩

/-- Spec: chapter 5, "go through the creature cards held"; MANA-1.3.
Why: casting a creature takes it from the order of those looked at and leaves the others in
place. -/
theorem sorted_erase {hand : List Card} {card : Card} {looks : Card → Bool} (held : card ∈ hand)
    (seen : looks card = true) (unique : ∀ a ∈ hand, ∀ b ∈ hand, a.name = b.name → a = b) :
    ((hand.erase card).filter looks).mergeSort castsFirst
      = ((hand.filter looks).mergeSort castsFirst).erase card := by
  have split := (List.perm_cons_erase held).filter looks
  rw [List.filter_cons_of_pos seen] at split
  have same : (((hand.erase card).filter looks).mergeSort castsFirst).Perm
      (((hand.filter looks).mergeSort castsFirst).erase card) := by
    refine (List.mergeSort_perm ..).trans ?_
    simpa using (((List.mergeSort_perm ..).trans split).erase card).symm
  refine List.Perm.eq_of_pairwise (le := fun a b => castsFirst a b = true) ?_
    (List.pairwise_mergeSort castsFirst_trans castsFirst_total _)
    ((List.pairwise_mergeSort castsFirst_trans castsFirst_total _).sublist List.erase_sublist)
    same
  intro a b inA inB one two
  refine unique a ?_ b ?_ (castsFirst_antisymm a b one two)
  · exact List.mem_of_mem_erase (List.mem_filter.mp (List.mem_mergeSort.mp inA)).1
  · exact (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_erase inB))).1

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: what counts for several creatures counts for the first of them. -/
theorem counts_prefix {view : View} {from_ : List Permanent} {front back : List Card}
    (can : counts view from_ (combined (front ++ back)) = true) :
    counts view from_ (combined front) = true := by
  obtain ⟨lands, among, few, able⟩ := (counts_iff ..).mp can
  refine (counts_iff ..).mpr ⟨lands, among, few, payable_mono (fun color => ?_) ?_ able⟩
  · simp only [combined, List.flatMap_append, List.count_append]
    omega
  · simp only [combined, ManaCost.total, List.map_append, List.sum_append_nat,
      List.flatMap_append, List.length_append]
    omega

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: it does not matter in which order the cards are added up. -/
theorem counts_listed {view : View} {from_ : List Permanent} {first second : List Card}
    (same : first.Perm second) (can : counts view from_ (combined first) = true) :
    counts view from_ (combined second) = true := by
  obtain ⟨lands, among, few, able⟩ := (counts_iff ..).mp can
  refine (counts_iff ..).mpr ⟨lands, among, few, payable_mono (fun color => ?_) ?_ able⟩
  · exact Nat.le_of_eq ((same.symm.flatMap_right _).count_eq _)
  · exact Nat.le_of_eq (by
      simp only [combined, ManaCost.total, (same.map _).sum_nat,
        (same.flatMap_right _).length_eq])

/-! ## The strategy in a second main -/

/-- Spec: KEY-1.10.
Why: only the cards on a battlefield decide whether a legend is shared. -/
theorem Player.conflicted_same {first second : Player}
    (same : first.battlefield.map (·.card) = second.battlefield.map (·.card)) :
    first.conflicted = second.conflicted := by
  simp only [Player.conflicted, same]

/-- Spec: KEY-1.10.
Why: the strategy brings in no legend already there. -/
theorem Player.conflicted_enter {player : Player} {card : Card} {number : Nat}
    (clean : player.conflicted = false)
    (fresh : ¬(card.legendary ∧ card ∈ player.battlefield.map (·.card))) :
    ({ player with
      battlefield := player.battlefield ++ [.entering number card] } : Player).conflicted
      = false := by
  simp only [Player.conflicted, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    not_and, List.map_append, List.map_cons, List.map_nil, Permanent.entering] at clean ⊢
  intro other member legendary
  rw [List.count_append, List.count_singleton]
  by_cases same : card = other
  · subst same
    have absent := List.count_eq_zero.mpr fun inside => fresh ⟨legendary, inside⟩
    simp [absent]
  · have inside : other ∈ player.battlefield.map (·.card) := by
      rcases List.mem_append.mp member with inside | last
      · exact inside
      · exact absurd (List.mem_singleton.mp last).symm same
    have := clean other inside legendary
    simp only [beq_iff_eq, same, ↓reduceIte]
    omega

/-- What `Spec.CreaturesNext` says, the pool aside: it stays so while mana is being made. -/
structure Ready (state : State) : Prop where
  phase : state.phase = .secondMain
  own : state.acting = state.active
  priority : ∃ passed, state.stage = .priority passed
  stack : state.stack = []
  alive : state.a.life ≠ 0 ∧ state.b.life ≠ 0
  settled : Spec.Settled state
  single : ∀ side, (state.player side).conflicted = false
  names : ∀ first ∈ (state.player state.acting).hand,
    ∀ second ∈ (state.player state.acting).hand, first.name = second.name → first = second
  distinct : ((state.player state.acting).battlefield.map (·.number)).Nodup
  numbered : ∀ permanent ∈ (state.player state.acting).battlefield,
    permanent.number < state.number
  sturdy : ∀ card ∈ (state.player state.acting).hand, card.isCreature = true →
    card.toughness ≠ 0
  inert : ∀ card ∈ (state.player state.acting).hand, card.spellMana = []
  harmless : ∀ card ∈ (state.player state.acting).hand
      ++ (state.player state.acting).battlefield.map (·.card),
    ∀ effects, (effects = card.effects ∨ ∃ ability ∈ card.abilities, effects = ability.effects) →
      0 < damageTotal effects → damageTotal effects < (state.player state.acting.other).life

/-- Spec: chapter 6, "the strategy".
Why: holding nothing, every move keeps what is held payable. -/
theorem keeps_nothing (view : View) (move : Move) : keeps .nothing view move = true := by
  have free := payable_nothing
  unfold keeps
  split <;> (try split) <;> simp [free]

/-- Spec: chapter 6, "the strategy".
Why: the choice is a legal move that does what is wanted, when there is one. -/
theorem choice_wanted {own : List Card} {state : State}
    (some : ∃ move ∈ state.moves,
      (aim own .nothing state.view state.moves).is move = true) :
    Spec.played own state ∈ state.moves ∧
      (aim own .nothing state.view state.moves).is (Spec.played own state) = true := by
  have both : (fun move => (aim own .nothing state.view state.moves).is move
        && keeps .nothing state.view move)
      = (aim own .nothing state.view state.moves).is := by
    funext move
    rw [keeps_nothing, Bool.and_true]
  obtain ⟨move, next⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr some)
  have choice : Spec.played own state = move := by
    show (strategy own .nothing state.view state.moves _).val = move
    unfold strategy
    dsimp only
    split
    · rename_i found
      rw [both, next] at found
      exact (Option.some.inj found).symm
    · rename_i found
      rw [both, next] at found
      cases found
  rw [choice]
  exact ⟨List.mem_of_find?_eq_some next, List.find?_some next⟩

/-- Spec: chapter 6, "1. Finish", "2. Answer", "3. Clear blocker".
Why: in such a second main nothing comes before the land. -/
theorem Ready.urgent {state : State} (ready : Ready state) : urgent state.view = [] := by
  have opponent : state.view.theirLife = (state.player state.acting.other).life := rfl
  have alive : state.view.theirLife ≠ 0 := by
    rw [opponent]
    cases state.acting
    · exact ready.alive.2
    · exact ready.alive.1
  have harmless : ∀ card : Card, card ∈ state.view.hand
        ++ state.view.battlefield.map (·.card) → ∀ effects,
      (effects = card.effects ∨ ∃ ability ∈ card.abilities, effects = ability.effects) →
      ¬state.view.theirLife ≤ damageTotal effects := by
    intro card member effects has lethal
    have := ready.harmless card member effects has (by omega)
    rw [← opponent] at this
    omega
  have finish : finishes state.view = [] := by
    unfold finishes
    simp only
    rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.flatMap_eq_nil_iff]
    constructor
    · intro card member
      have held : card ∈ state.view.hand := by
        simp only [instants, List.mem_mergeSort, List.mem_filter] at member
        exact member.1
      rw [ite_eq_right (harmless card (List.mem_append_left _ held) _ (.inl rfl))]
      rfl
    · rintro ⟨permanent, ability⟩ member
      simp only [abilitiesOf, List.mem_flatMap, List.mem_map, inCardOrder,
        List.mem_mergeSort, Prod.mk.injEq] at member
      obtain ⟨owner, on, used, has, rfl, rfl⟩ := member
      rw [ite_eq_right (harmless owner.card
        (List.mem_append_right _ (List.mem_map_of_mem on)) _ (.inr ⟨used, has, rfl⟩))]
      rfl
  have calm : threatened state.view = false := by
    have stack : state.view.stack = [] := ready.stack
    have own : state.view.active = state.view.side := ready.own.symm
    simp [threatened, stack, own]
  have nothing : clearing state.view = false := by
    have phase : state.view.phase = .secondMain := ready.phase
    simp [clearing, phase]
  simp [Mtg.urgent, finish, calm, nothing]

/-- Spec: chapter 6, "7. Creatures".
Why: with creatures to cast, what is wanted is the next step towards the first of them: a land,
a mana, or the cast. -/
theorem Ready.aim {own : List Card} {state : State} {card : Card} {rest : List Card}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest) :
    aim own .nothing state.view state.moves
      = creatureAim .nothing state.view card rest := by
  obtain ⟨passed, now⟩ := ready.priority
  have stage : state.view.stage = .priority passed := now
  have idle : waiting state.view = false := by
    unfold waiting
    rw [show state.view.stack = [] from ready.stack]
  have phase : state.view.phase = .secondMain := ready.phase
  have early : pumps state.view = [] := by simp [pumps, phase]
  have unready : readying .nothing state.view = none := by simp [readying, phase]
  have quiet : manaSpells .nothing state.view = [] := by
    have own : state.view.active = state.view.side := ready.own.symm
    have stack : state.view.stack = [] := ready.stack
    unfold manaSpells
    rw [ite_eq_left (by simp [phase, own, stack])]
    rw [List.flatMap_eq_nil_iff]
    intro spell member
    simp only [instants, List.mem_filter, List.mem_mergeSort] at member
    simp [ready.inert spell member.1.1] at member
  simp [Mtg.aim, stage, priorityAim, idle, ready.urgent, attempt, unready, early, quiet, first]

/-- Spec: chapter 6, "7. Creatures".
Why: in such a second main the creatures are those picked from the creature cards held. -/
theorem Ready.chosen_eq {state : State} (ready : Ready state) :
    chosen .nothing state.view
      = pick (counts state.view (sources state.view.battlefield)) []
        ((creatureCards state.view).mergeSort castsFirst) := by
  have phase : state.view.phase = .secondMain := ready.phase
  have own : state.view.active = state.view.side := ready.own.symm
  have stack : state.view.stack = [] := ready.stack
  unfold chosen
  rw [ite_eq_left (by simp [phase, own, stack])]
  simp only [ManaCost.add_nothing]
  split
  · rename_i none
    rw [none, pick]
  · rfl

/-- Spec: chapter 6, "state-based actions".
Why: with nobody dead or dying, giving priority changes only who has it. -/
theorem State.grant_quiet {state : State} (alive : state.a.life ≠ 0 ∧ state.b.life ≠ 0)
    (settled : Spec.Settled state) (single : ∀ side, (state.player side).conflicted = false)
    (side : Side) (passed : Bool) :
    state.grant side passed = .next { state with acting := side, stage := .priority passed } := by
  have swept : ∀ player : Player, (∀ p ∈ player.battlefield, p.dies = false) →
      player.sweep = player := by
    intro player all
    have kept : player.battlefield.filter (!·.dies) = player.battlefield :=
      List.filter_eq_self.mpr fun p member => by simp [all p member]
    have none : player.battlefield.filter Permanent.dies = [] :=
      List.filter_eq_nil_iff.mpr fun p member => by simp [all p member]
    simp [Player.sweep, kept, none]
  have a := swept state.a fun p member => settled p (List.mem_append_left _ member)
  have b := swept state.b fun p member => settled p (List.mem_append_right _ member)
  have both : state.both Player.sweep = state := by simp [State.both, a, b]
  have none : state.chooser = none :=
    List.find?_eq_none.mpr fun side _ => by simp [single side]
  unfold State.grant
  rw [ite_eq_right alive.1, ite_eq_right alive.2]
  simp [both, none]

/-! ## Making one mana -/

/-- Spec: chapter 6, "a move names a permanent by its number".
Why: with no two alike, the number finds the permanent meant. -/
theorem lookup_of_mem {battlefield : List Permanent}
    (distinct : (battlefield.map (·.number)).Nodup) {permanent : Permanent}
    (member : permanent ∈ battlefield) :
    lookup battlefield permanent.number = some permanent := by
  induction battlefield with
  | nil => cases member
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with rfl | later
    · simp [lookup]
    · have differs : first.number ≠ permanent.number := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      have := ih distinct.2 later
      simp only [lookup, List.find?_cons, differs, decide_false] at this ⊢
      exact this

/-- Spec: chapter 6, "a mana ability has no target".
Why: so there is one way to aim it. -/
theorem aims_mana (state : State) {effects : List Effect} (mana : manaOnly effects = true) :
    state.aims effects = [none] := by
  have silent : effects.filter Effect.targeted = [] := by
    simpa [manaOnly, List.filter_eq_nil_iff] using mana
  simp only [State.aims, silent]

/-! ## Making mana -/

/-- Spec: chapter 6, "mana in the pool that fits is set aside".
Why: a letter paid from the pool leaves the rest payable from the rest. -/
theorem payable_taken {generic : Nat} {letter : Color} {letters pool : List Color}
    {offers : List (List (List Color))} (held : letter ∈ pool)
    (can : payable ⟨generic, letter :: letters⟩ pool offers = true) :
    payable ⟨generic, letters⟩ (pool.erase letter) offers = true := by
  obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
  refine (payable_iff _ _ _).mpr ⟨mana, drawn, fun color => ?_, ?_⟩
  · have := covers.1 color
    rw [← List.erase_append_left _ held, List.count_erase]
    rw [List.count_cons] at this
    split <;> simp_all <;> omega
  · have := covers.2
    rw [← List.erase_append_left _ held, List.length_erase_of_mem (List.mem_append_left _ held)]
    simp only [ManaCost.total, List.length_cons] at this ⊢
    omega

/-- Spec: chapter 6, "activate the first ability that adds a fitting mana and leaves everything
still to be paid payable".
Why: while some source can, one is found. -/
theorem makeMana_finds {fits : List Color → Bool} {need : ManaCost} {pool : List Color}
    {from_ : List Permanent}
    (can : ∃ source ∈ from_, ∃ added ∈ source.card.yields, fits added = true ∧
      payable need (pool ++ added) (offers (from_.erase source)) = true) :
    ∃ source ∈ from_, ∃ ability ∈ source.card.abilities, ∃ added,
      ability.tapped? = some added ∧
      makeMana fits need pool from_ = some (source.number, ability) ∧
      payable need (pool ++ added) (offers (from_.erase source)) = true := by
  unfold makeMana
  generalize found : from_.findSome? _ = result
  cases result with
  | none =>
    obtain ⟨source, among, added, gives, suits, able⟩ := can
    obtain ⟨ability, has, taps⟩ := List.mem_filterMap.mp gives
    have := List.findSome?_eq_none_iff.mp found source among
    rw [Option.map_eq_none_iff, List.find?_eq_none] at this
    have := this ability has
    simp [taps, suits, able] at this
  | some made =>
    obtain ⟨source, among, gives⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨ability, chosen, rfl⟩ := Option.map_eq_some_iff.mp gives
    have suits := List.find?_some chosen
    cases taps : ability.tapped? with
    | none => simp [taps] at suits
    | some added =>
      simp only [taps, Bool.and_eq_true] at suits
      exact ⟨source, among, ability, List.mem_of_find?_eq_some chosen, added, taps, rfl,
        suits.2⟩

/-- Spec: chapter 6, "when none fits, activate the first ability that adds a fitting mana".
Why: when no mana of the pool can be set aside for generic mana, a source has some to add. -/
theorem generic_source (others : ManaCost) (from_ : List Permanent) (pool : List Color)
    (generic : Nat)
    (none : Color.all.find? (fun color => decide (color ∈ pool) &&
      payable ⟨generic + others.generic, others.colored⟩ (pool.erase color) (offers from_))
        = Option.none)
    (can : payable ⟨generic + 1 + others.generic, others.colored⟩ pool (offers from_) = true) :
    ∃ source ∈ from_, ∃ added ∈ source.card.yields, (!added.isEmpty) = true ∧
      payable ⟨generic + 1 + others.generic, others.colored⟩ (pool ++ added)
        (offers (from_.erase source)) = true := by
  obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
  -- Every mana of the pool is wanted by the others' letters.
  have wanted : ∀ color, pool.count color ≤ others.colored.count color := by
    intro color
    refine Nat.le_of_not_lt fun spare => ?_
    have held : color ∈ pool := List.count_pos_iff.mp (by omega)
    have listed : color ∈ Color.all := by cases color <;> simp [Color.all]
    refine List.find?_eq_none.mp none color listed ?_
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨held, (payable_iff _ _ _).mpr ⟨mana, drawn, fun other => ?_, ?_⟩⟩
    · have := covers.1 other
      simp only at this ⊢
      rw [List.count_append] at this ⊢
      rw [List.count_erase]
      split
      · rename_i same
        rw [beq_iff_eq] at same
        subst same
        omega
      · omega
    · have := covers.2
      have := List.length_pos_of_mem held
      simp only [ManaCost.total, List.length_append] at *
      rw [List.length_erase_of_mem held]
      omega
  have short := length_le_of_counts wanted
  cases mana with
  | nil =>
    have := covers.2
    simp only [ManaCost.total, List.append_nil] at this
    omega
  | cons color mana =>
    obtain ⟨source, among, added, gives, holds, rest, left, same⟩ :=
      drawn.source (color := color) List.mem_cons_self
    refine ⟨source, among, added, gives, by
      cases added with
      | nil => cases holds
      | cons => rfl, (payable_iff _ _ _).mpr ⟨rest, left, ?_⟩⟩
    have again : (pool ++ color :: mana).Perm (pool ++ added ++ rest) := by
      rw [List.append_assoc]
      exact same.append_left _
    exact covers.mono (fun _ => Nat.le_refl _) (Nat.le_refl _)
      (fun color => Nat.le_of_eq (again.count_eq _)) (Nat.le_of_eq again.length_eq)

/-! ## Casting -/

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: with its mana in the pool the first creature chosen is cast, it resolves, and the rest are
still chosen. -/
theorem casts_creature {own : List Card} {state : State} {card : Card} {rest : List Card}
    {paid left : List Color}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (wanted : aim own .nothing state.view state.moves = .perform (.spell card none) paid)
    (pays : Spec.Pays card.cost (state.player state.acting).pool paid)
    (split : (paid ++ left).Perm (state.player state.acting).pool)
    (can : payable (combined rest) left
      (offers (sources (state.player state.acting).battlefield)) = true) :
    ∃ spent put passed next,
      Spec.played own state = .cast card spent none ∧
      state.apply (.cast card spent none) = .next put ∧ Spec.played own put = .pass ∧
      put.apply .pass = .next passed ∧ passed.apply .pass = .next next ∧ Ready next ∧
      chosen .nothing next.view = rest ∧
      payable (combined rest) (next.player next.acting).pool
        (offers (sources (next.player next.acting).battlefield)) = true := by
  have picked : pick (counts state.view (sources state.view.battlefield)) []
      ((creatureCards state.view).mergeSort castsFirst) = card :: rest :=
    ready.chosen_eq.symm.trans first
  have eligible : card ∈ state.view.candidates ∧ card.isCreature = true := by
    obtain ⟨before, after, sorted, _⟩ := pick_cons picked
    have member : card ∈ (creatureCards state.view).mergeSort castsFirst := by
      simp [sorted]
    exact List.mem_filter.mp (List.mem_mergeSort.mp member)
  have held : card ∈ (state.player state.acting).hand ∧ card.isCreature = true :=
    ⟨(available_mem eligible.1).1, eligible.2⟩
  have notLand : card.isLand = false := by
    have creature := held.2
    unfold Card.isCreature at creature
    unfold Card.isLand
    cases kind : card.kind <;> simp [kind] at creature ⊢
  obtain ⟨listed, among, alike⟩ := spends_complete pays
  obtain ⟨passed0, stage⟩ := ready.priority
  have sorcery : (decide (state.acting = state.active) && state.phase.isMain &&
      state.stack.isEmpty) = true := by
    simp [ready.own, ready.phase, ready.stack, Phase.isMain]
  have legal : .cast card listed none ∈ state.moves := by
    unfold State.moves
    rw [stage]
    refine State.mem_priorityMoves.mpr (.inr (.inl ⟨card, held.1, notLand, ?_⟩))
    unfold State.casts
    simp only [held.2, sorcery, ↓reduceIte]
    exact List.mem_map.mpr ⟨listed, among, rfl⟩
  have next : ∀ move, (aim own .nothing state.view state.moves).is move = true →
      ∃ spent, move = .cast card spent none ∧ Color.sorted spent = Color.sorted paid := by
    intro move suits
    rw [wanted] at suits
    cases move <;> simp [Aim.is] at suits
    obtain ⟨rfl, rfl, same⟩ := suits
    exact ⟨_, rfl, same⟩
  have sorted : Color.sorted listed = Color.sorted paid := by
    simp only [Color.sorted, alike.count_eq]
  have chosen_move := choice_wanted (own := own) (state := state)
    ⟨_, legal, by rw [wanted]; simp [Aim.is, sorted]⟩
  obtain ⟨spent, choice, spentSorted⟩ := next _ chosen_move.2
  have member : .cast card spent none ∈ state.moves := choice ▸ chosen_move.1
  obtain ⟨_, _, _, casting⟩ := State.cast_mem member
  obtain ⟨_, _, same, spending, _⟩ := State.casts_shape casting
  cases same
  obtain ⟨⟨left', within⟩, _⟩ := mem_spends_sound spending
  have spentPaid : spent.Perm paid :=
    (sorted_same spent).symm.trans (spentSorted ▸ sorted_same paid)
  generalize pooled : spent.foldl List.erase (state.player state.acting).pool = remaining
  have remains : remaining.Perm left := by
    rw [← pooled]
    exact (erased_perm within).trans ((List.perm_append_left_iff paid).mp
      (((spentPaid.symm.append_right _).trans within).trans split.symm))
  -- The cast, the two passes and the creature arriving.
  let me : Player := { state.player state.acting with
    hand := (state.player state.acting).hand.erase card, pool := remaining }
  let cast : State := state.update state.acting fun _ => me
  let put : State := { cast with
    stack := [.spell state.acting card none], stage := .priority false }
  let passed : State := { put with acting := state.acting.other, stage := .priority true }
  let arrived : Player := { me with
    battlefield := (state.player state.acting).battlefield ++ [.entering state.number card] }
  let entered : State := state.update state.acting fun _ => arrived
  let done : State := { entered with
    number := state.number + 1, acting := state.active, stage := .priority false }
  have old : ∀ p ∈ (state.player state.acting).battlefield, p.dies = false := fun p inside =>
    ready.settled p (by
      cases side : state.acting <;> rw [side] at inside
      · exact List.mem_append_left _ inside
      · exact List.mem_append_right _ inside)
  have quiet : ∀ changed : Player, (∀ p ∈ changed.battlefield, p.dies = false) →
      changed.life = (state.player state.acting).life → changed.conflicted = false →
      let after := state.update state.acting fun _ => changed
      Spec.Settled after ∧ (after.a.life ≠ 0 ∧ after.b.life ≠ 0) ∧
        ∀ side, (after.player side).conflicted = false := by
    intro changed fine life clean after
    have alive := ready.alive
    refine ⟨fun permanent inside => ?_, ?_, fun side => ?_⟩
    · simp only [after, Spec.permanents, List.mem_append] at inside
      cases side : state.acting <;> rw [side] at inside <;>
        simp only [State.update] at inside <;> rcases inside with inside | inside
      · exact fine _ inside
      · exact ready.settled _ (List.mem_append_right _ inside)
      · exact ready.settled _ (List.mem_append_left _ inside)
      · exact fine _ inside
    · cases side : state.acting <;> rw [side] at life <;>
        simp only [after, side, State.update, State.player] at life ⊢
      · exact ⟨life ▸ alive.1, alive.2⟩
      · exact ⟨alive.1, life ▸ alive.2⟩
    · have mine := ready.single
      cases acting : state.acting <;> cases side <;> simp only [after, acting, State.update,
        State.player] <;> first | exact clean | exact mine .a | exact mine .b
  have stillCast := quiet me old rfl (ready.single state.acting)
  have fresh : (Permanent.entering state.number card).dies = false := by
    have sturdy := ready.sturdy card held.1 held.2
    simp [Permanent.dies, Permanent.entering, Permanent.toughness, sturdy]
  have new : ∀ p ∈ arrived.battlefield, p.dies = false := by
    intro p inside
    rcases List.mem_append.mp inside with early | late
    · exact old p early
    · rw [List.mem_singleton] at late
      exact late ▸ fresh
  have unique : ¬(card.legendary ∧ card ∈ (state.player state.acting).battlefield.map (·.card)) :=
    (available_mem eligible.1).2
  have stillArrived := quiet arrived new rfl
    (Player.conflicted_enter (ready.single state.acting) unique)
  have shape : cast.turn = state.turn ∧ cast.phase = state.phase ∧
      cast.active = state.active ∧ cast.acting = state.acting ∧ cast.stack = state.stack ∧
      cast.number = state.number ∧ cast.player state.acting = me ∧
      cast.player state.acting.other = state.player state.acting.other := by
    simp only [cast]
    cases side : state.acting <;> simp [State.update, State.player, Side.other, side]
  obtain ⟨_, castPhase, castActive, castActing, castStack, castNumber, castMine, castTheirs⟩ := shape
  have applied : state.apply (.cast card spent none) = .next put := by
    have replaced : (state.update state.acting fun player => { player with
          hand := player.hand.erase card
          pool := spent.foldl List.erase player.pool }) = cast := by
      simp only [cast, me, ← pooled]
      cases side : state.acting <;> rfl
    simp only [State.apply]
    rw [replaced, ready.stack]
    rw [State.grant_quiet (state := { cast with stack := [.spell state.acting card none] })
      stillCast.2.1 stillCast.1 stillCast.2.2]
    exact congrArg (fun side => Outcome.next { cast with
      stack := [.spell state.acting card none], acting := side, stage := .priority false })
      castActing.symm
  have putActing : put.acting = state.acting := castActing
  have idle : Spec.played own put = .pass := by
    have waits : waiting put.view = true := by
      unfold waiting
      show (match [Object.spell state.acting card none] with
        | .spell controller .. :: _ | .ability controller .. :: _ =>
          decide (controller = put.view.side)
        | [] => false) = true
      exact decide_eq_true putActing.symm
    have wants : aim own .nothing put.view put.moves = .make .pass := by
      have stage : put.view.stage = .priority false := rfl
      simp [aim, stage, priorityAim, waits]
    have pass : .pass ∈ put.moves := by
      show .pass ∈ put.priorityMoves
      exact State.mem_priorityMoves.mpr (.inr (.inr (.inr rfl)))
    have chosen := choice_wanted (own := own) (state := put)
      ⟨_, pass, by rw [wants]; exact decide_eq_true rfl⟩
    rw [wants] at chosen
    exact of_decide_eq_true chosen.2
  have first_pass : put.apply .pass = .next passed := by
    show put.grant put.acting.other true = _
    rw [State.grant_quiet (state := put) stillCast.2.1 stillCast.1 stillCast.2.2, putActing]
  have resolved : ({ passed with stack := [] } : State).resolve (.spell state.acting card none)
      = { entered with
          number := state.number + 1, stack := [], acting := state.acting.other,
          stage := .priority true } := by
    unfold State.resolve
    simp only [held.2, ↓reduceIte, entered, arrived, passed, put, cast, ← ready.stack]
    have unique := unique
    cases side : state.acting <;> simp only [State.player, side] at unique <;>
      simp [State.update, ready.stack, side, me, State.player, Player.enter, unique, -List.mem_map]
  have second_pass : passed.apply .pass = .next done := by
    show (({ passed with stack := [] } : State).resolve (.spell state.acting card none)).grant
      passed.active false = _
    rw [resolved, show passed.active = state.active from castActive,
      State.grant_quiet (state := { entered with
        number := state.number + 1, stack := [], acting := state.acting.other,
        stage := .priority true }) stillArrived.2.1 stillArrived.1 stillArrived.2.2]
    have stack : entered.stack = [] := by
      simp only [entered]
      cases side : state.acting <;> exact ready.stack
    simp only [done, ← stack]
  have shape' : done.phase = state.phase ∧ done.active = state.active ∧
      done.stack = state.stack ∧ done.number = state.number + 1 ∧ done.acting = state.active ∧
      done.player done.acting = arrived ∧
      done.player done.acting.other = state.player state.acting.other := by
    have own : state.active = state.acting := ready.own.symm
    cases side : state.acting <;> rw [side] at own <;>
      simp [done, entered, State.update, State.player, Side.other, side, own]
  obtain ⟨donePhase, doneActive, doneStack, doneNumber, doneActing, mine, theirs⟩ := shape'
  have ready' : Ready done := by
    refine ⟨donePhase.trans ready.phase, doneActing.trans doneActive.symm, ⟨false, rfl⟩,
      doneStack.trans ready.stack, stillArrived.2.1, stillArrived.1, stillArrived.2.2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mine]
      exact fun a inA b inB =>
        ready.names a (List.mem_of_mem_erase inA) b (List.mem_of_mem_erase inB)
    · rw [mine]
      show (((state.player state.acting).battlefield
        ++ [Permanent.entering state.number card]).map (·.number)).Nodup
      rw [List.map_append, List.nodup_append]
      refine ⟨ready.distinct, List.pairwise_singleton _ _, fun a inA b inB same => ?_⟩
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp inA
      have : b = state.number := by simpa [Permanent.entering] using inB
      have := ready.numbered p inside
      omega
    · rw [mine, doneNumber]
      intro permanent inside
      rcases List.mem_append.mp inside with early | late
      · exact Nat.lt_succ_of_lt (ready.numbered _ early)
      · rw [List.mem_singleton] at late
        exact late ▸ Nat.lt_succ_self _
    · rw [mine]
      exact fun other inside => ready.sturdy other (List.mem_of_mem_erase inside)
    · rw [mine]
      exact fun other inside => ready.inert other (List.mem_of_mem_erase inside)
    · rw [mine, theirs]
      intro other inside
      refine ready.harmless other ?_
      rcases List.mem_append.mp inside with early | late
      · exact List.mem_append_left _ (List.mem_of_mem_erase early)
      simp only [arrived, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton, Permanent.entering] at late
      rcases late with board | rfl
      · exact List.mem_append_right _ board
      · exact List.mem_append_left _ held.1
  have views : done.view.battlefield = arrived.battlefield ∧ done.view.pool = remaining ∧
      done.view.hand = (state.player state.acting).hand.erase card :=
    ⟨(congrArg Player.battlefield mine :), (congrArg Player.pool mine :),
      (congrArg Player.hand mine :)⟩
  have options : done.view.candidates = state.view.candidates.erase card :=
    candidates_enter (n := state.number) eligible.1 views.2.2 views.1
  -- The sources are as they were: the creature that has joined them is not yet one.
  have same_sources : sources arrived.battlefield
      = sources (state.player state.acting).battlefield := by
    show sources ((state.player state.acting).battlefield
      ++ [.entering state.number card]) = _
    simp [sources, List.filter_append, Permanent.entering, Permanent.canTap, held.2]
  have affords : payable (combined rest) done.view.pool
      (offers (sources done.view.battlefield)) = true := by
    rw [views.1, views.2.1, same_sources]
    exact payable_of (fun mana drawn => ⟨mana, drawn, remains.symm.append_right _⟩) can
  have same : chosen .nothing done.view = rest := by
    obtain ⟨before, after, order, none, _, kept⟩ := pick_cons picked
    -- What counts once the creature is paid for counted with it before.
    have weaker : ∀ cards, counts done.view (sources done.view.battlefield) (combined cards) = true →
        counts state.view (sources state.view.battlefield) (combined ([card] ++ cards)) = true := by
      intro cards could
      obtain ⟨lands, ⟨listed, alike, sub⟩, few, able⟩ := (counts_iff ..).mp could
      have lands_same : playable done.view = playable state.view := by
        have shown : done.view.side = state.view.side ∧ done.view.active = state.view.active ∧
            done.view.phase = state.view.phase ∧ done.view.stack = state.view.stack :=
          ⟨doneActing.trans ready.own.symm, doneActive, donePhase, doneStack⟩
        have kept : (done.view.candidates.filter fun card => card.isLand && !card.yields.isEmpty)
            = state.view.candidates.filter fun card => card.isLand && !card.yields.isEmpty := by
          rw [options, ← List.erase_filter, List.erase_of_not_mem]
          simp [notLand]
        unfold playable
        rw [shown.1, shown.2.1, shown.2.2.1, shown.2.2.2, kept]
      have played : done.view.allowance - done.view.landsPlayed
          = state.view.allowance - state.view.landsPlayed := by
        show (done.player done.acting).allowance - (done.player done.acting).landsPlayed = _
        rw [mine]
        rfl
      refine (counts_iff ..).mpr ⟨lands, ⟨listed, alike, lands_same ▸ sub⟩, played ▸ few, ?_⟩
      rw [views.1, views.2.1, same_sources] at able
      obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp able
      refine (payable_iff _ _ _).mpr ⟨mana, drawn, ?_⟩
      have whole : ((state.player state.acting).pool ++ mana).Perm
          (paid ++ (remaining ++ mana)) := by
        rw [← List.append_assoc]
        exact (split.symm.trans (remains.symm.append_left _)).append_right _
      have joined := Covers.after (letters := []) covers (spent := paid)
        (done := card.cost.colored) (k := card.cost.generic) pays.2.2
        (by rw [pays.2.1]; simp only [ManaCost.total]; omega)
      rw [List.append_nil] at joined
      have cost : combined ([card] ++ cards) = ⟨card.cost.generic + (combined cards).generic,
          card.cost.colored ++ (combined cards).colored⟩ := by
        simp [combined]
      rw [cost]
      exact joined.mono (fun _ => Nat.le_refl _) (Nat.le_refl _)
        (fun color => Nat.le_of_eq (whole.count_eq color).symm) (Nat.le_of_eq whole.length_eq.symm)
    have prefixes : ∀ front back, counts done.view (sources done.view.battlefield)
          (combined (front ++ back)) = true →
        counts done.view (sources done.view.battlefield) (combined front) = true :=
      fun _ _ => counts_prefix
    have absent : card ∉ before := fun member => by
      have paid_for : counts state.view (sources state.view.battlefield)
          (combined [card]) = true := (pick_cons picked).elim fun _ found =>
        found.elim fun _ facts => facts.2.2.1
      rw [none card member] at paid_for
      cases paid_for
    have still_not : ∀ other ∈ before, counts done.view (sources done.view.battlefield)
        (combined [other]) = false := fun other member => Bool.eq_false_iff.mpr fun could => by
      have := counts_prefix (front := [other]) (back := [card])
        (counts_listed (second := [other] ++ [card]) List.perm_append_comm (weaker _ could))
      rw [none other member] at this
      cases this
    have skipped : ∀ skip : List Card,
        (∀ other ∈ skip, counts done.view (sources done.view.battlefield)
          (combined [other]) = false) →
        pick (counts done.view (sources done.view.battlefield)) [] (skip ++ after)
          = pick (counts done.view (sources done.view.battlefield)) [] after := by
      intro skip
      induction skip with
      | nil => exact fun _ => rfl
      | cons other skip ih =>
        intro no
        rw [List.cons_append, pick, List.nil_append,
          ite_eq_right (by simp [no other (by simp)])]
        exact ih fun x member => no x (List.mem_cons_of_mem _ member)
    have names : ∀ a ∈ state.view.candidates, ∀ b ∈ state.view.candidates, a.name = b.name → a = b :=
      fun a ha b hb => ready.names a (available_mem ha).1 b (available_mem hb).1
    rw [ready'.chosen_eq, creatureCards, options, sorted_erase eligible.1 eligible.2 names,
      show state.view.candidates.filter Card.isCreature = creatureCards state.view from rfl, order,
      List.erase_append_right _ absent, List.erase_cons_head, skipped before still_not, kept]
    refine pick_same [card] weaker prefixes after [] ?_
    rw [List.nil_append, List.append_nil, ← kept]
    exact counts_now affords
  refine ⟨spent, put, passed, done, choice, applied, idle, first_pass, second_pass, ready',
    same, ?_⟩
  rw [show (done.player done.acting).pool = done.view.pool from rfl,
    show (done.player done.acting).battlefield = done.view.battlefield from rfl]
  exact affords

/-- Spec: chapter 6, "take each colour letter of the cost and then its generic mana"; MANA-1.3.
Why: while a cost and what else is chosen are payable, the next thing done is an ability that
leaves them so, or paying with mana that leaves the rest payable. `done` are the letters and `k`
the generic mana for which mana is already set aside. -/
theorem setAside_spec (others cost : ManaCost) (from_ : List Permanent) (use : Use)
    (pool0 letters : List Color) (generic : Nat) (pool spent done : List Color) (k : Nat)
    (split : (spent ++ pool).Perm pool0) (lettered : (done ++ letters).Perm cost.colored)
    (covered : ∀ color, done.count color ≤ spent.count color)
    (length : spent.length = done.length + k) (sum : k + generic = cost.generic)
    (can : payable ⟨generic + others.generic, letters ++ others.colored⟩ pool
      (offers from_) = true) :
    (∃ source ∈ from_, ∃ ability ∈ source.card.abilities, ∃ added,
        ability.tapped? = some added ∧
        setAside others from_ use letters generic pool spent
          = .make (.activate source.number ability [] none) ∧
        payable (cost.add others) (pool0 ++ added) (offers (from_.erase source)) = true) ∨
      (∃ paid left, setAside others from_ use letters generic pool spent = .perform use paid ∧
        Spec.Pays cost pool0 paid ∧ (paid ++ left).Perm pool0 ∧
        payable others left (offers from_) = true) := by
  -- What an ability leaves payable, with what was set aside, is the whole cost.
  have whole : ∀ (letters : List Color) (generic k : Nat) (pool spent done added : List Color)
      (rest : List Permanent), (spent ++ pool).Perm pool0 → (done ++ letters).Perm cost.colored →
      (∀ color, done.count color ≤ spent.count color) → spent.length = done.length + k →
      k + generic = cost.generic →
      payable ⟨generic + others.generic, letters ++ others.colored⟩ (pool ++ added)
        (offers rest) = true →
      payable (cost.add others) (pool0 ++ added) (offers rest) = true := by
    intro letters generic k pool spent done added rest split lettered covered length sum can
    obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
    refine (payable_iff _ _ _).mpr ⟨mana, drawn, ?_⟩
    have joined := covers.after covered length
    have same : (pool0 ++ added ++ mana).Perm (spent ++ (pool ++ added ++ mana)) := by
      simp only [← List.append_assoc]
      exact (split.symm.append_right _).append_right _
    refine joined.mono (fun color => ?_) ?_ (fun color => Nat.le_of_eq (same.count_eq _).symm)
      (Nat.le_of_eq same.length_eq.symm)
    · have := lettered.count_eq color
      simp only [ManaCost.add, List.count_append] at this ⊢
      omega
    · have := lettered.length_eq
      simp only [ManaCost.add, ManaCost.total, List.length_append] at this ⊢
      omega
  fun_induction setAside others from_ use letters generic pool spent generalizing done k with
  | case1 letter letters generic pool spent held ih =>
    refine ih (letter :: done) k ((List.perm_middle.symm.trans
      ((List.perm_cons_erase held).symm.append_left _)).trans split)
      (List.perm_middle.symm.trans lettered) (fun color => ?_) (by simp [length]; omega) sum
      (payable_taken held can)
    have := covered color
    rw [List.count_cons, List.count_cons]
    omega
  | case2 letter letters generic pool spent absent number ability found =>
    obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
    have wanted : letter ∈ mana := by
      have := covers.1 letter
      simp only [List.cons_append, List.count_cons_self, List.count_append,
        List.count_eq_zero.mpr absent] at this
      exact List.count_pos_iff.mp (by omega)
    obtain ⟨source, among, added, gives, holds, rest, left, same⟩ := drawn.source wanted
    obtain ⟨source', among', ability', has, added', taps, made, able⟩ := makeMana_finds
      (fits := (decide <| letter ∈ ·)) (need := ⟨generic + others.generic,
        letter :: letters ++ others.colored⟩) (pool := pool) (from_ := from_)
      ⟨source, among, added, gives, decide_eq_true holds, (payable_iff _ _ _).mpr ⟨rest, left, by
        have again : (pool ++ mana).Perm (pool ++ added ++ rest) := by
          rw [List.append_assoc]
          exact same.append_left _
        exact covers.mono (fun _ => Nat.le_refl _) (Nat.le_refl _)
          (fun color => Nat.le_of_eq (again.count_eq _)) (Nat.le_of_eq again.length_eq)⟩⟩
    rw [made] at found
    cases found
    exact .inl ⟨source', among', _, has, added', taps, rfl,
      whole _ _ _ _ _ _ _ _ split lettered covered length sum able⟩
  | case3 letter letters generic pool spent absent found =>
    obtain ⟨mana, drawn, covers⟩ := (payable_iff _ _ _).mp can
    have wanted : letter ∈ mana := by
      have := covers.1 letter
      simp only [List.cons_append, List.count_cons_self, List.count_append,
        List.count_eq_zero.mpr absent] at this
      exact List.count_pos_iff.mp (by omega)
    obtain ⟨source, among, added, gives, holds, rest, left, same⟩ := drawn.source wanted
    obtain ⟨_, _, _, _, _, _, made, _⟩ := makeMana_finds
      (fits := (decide <| letter ∈ ·)) (need := ⟨generic + others.generic,
        letter :: letters ++ others.colored⟩) (pool := pool) (from_ := from_)
      ⟨source, among, added, gives, decide_eq_true holds, (payable_iff _ _ _).mpr ⟨rest, left, by
        have again : (pool ++ mana).Perm (pool ++ added ++ rest) := by
          rw [List.append_assoc]
          exact same.append_left _
        exact covers.mono (fun _ => Nat.le_refl _) (Nat.le_refl _)
          (fun color => Nat.le_of_eq (again.count_eq _)) (Nat.le_of_eq again.length_eq)⟩⟩
    rw [made] at found
    cases found
  | case4 generic pool spent color found ih =>
    have suits := List.find?_some found
    rw [Bool.and_eq_true, decide_eq_true_eq] at suits
    refine ih done (k + 1) ((List.perm_middle.symm.trans
      ((List.perm_cons_erase suits.1).symm.append_left _)).trans split) lettered
      (fun other => Nat.le_trans (covered other) ((List.sublist_cons_self color spent).count_le other))
      (by simp [length]; omega) (by omega) suits.2
  | case5 generic pool spent none number ability found =>
    obtain ⟨source, among, added, gives, holds, able⟩ := generic_source others from_ pool generic
      none can
    obtain ⟨source', among', ability', has, added', taps, made, able'⟩ :=
      makeMana_finds (fits := (!·.isEmpty)) ⟨source, among, added, gives, holds, able⟩
    rw [made] at found
    cases found
    exact .inl ⟨source', among', _, has, added', taps, rfl,
      whole _ _ _ _ _ _ _ _ split lettered covered length sum able'⟩
  | case6 generic pool spent none found =>
    obtain ⟨source, among, added, gives, holds, able⟩ := generic_source others from_ pool generic
      none can
    obtain ⟨_, _, _, _, _, _, made, _⟩ :=
      makeMana_finds (fits := (!·.isEmpty)) ⟨source, among, added, gives, holds, able⟩
    rw [made] at found
    cases found
  | case7 pool spent =>
    rw [List.append_nil] at lettered
    refine .inr ⟨spent, pool, rfl, ⟨⟨pool, split⟩, ?_, fun color => ?_⟩, split, ?_⟩
    · rw [length, lettered.length_eq]
      simp only [ManaCost.total]
      omega
    · rw [← lettered.count_eq]
      exact covered color
    · simpa using can

/-! ## One creature -/

/-- Spec: chapter 6, "a source".
Why: tapping one source takes it, and nothing else, out of them. -/
theorem sources_tap (before after : List Permanent) (source : Permanent)
    (among : source ∈ sources (before ++ source :: after)) :
    (sources (before ++ source :: after)).Perm
      (source :: sources (before ++ { source with tapped := true } :: after)) := by
  have suits := (List.mem_filter.mp (List.mem_mergeSort.mp among)).2
  refine (List.mergeSort_perm ..).trans (.trans ?_ ((List.mergeSort_perm ..).symm.cons source))
  have tapped : (({ source with tapped := true } : Permanent).canTap) = false := by
    simp [Permanent.canTap]
  simp only [List.filter_append, List.filter_cons, suits, tapped, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  exact List.perm_middle

/-- Spec: MANA-1.3, one mana ability used for a creature's cost.
Why: what is chosen stays chosen and payable, with one source fewer. -/
theorem makes_mana {own : List Card} {state : State} {card : Card} {rest : List Card}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    {source : Permanent}
    (among : source ∈ sources (state.player state.acting).battlefield)
    {ability : Ability} (has : ability ∈ source.card.abilities) {added : List Color}
    (taps : ability.tapped? = some added)
    (wanted : aim own .nothing state.view state.moves
      = .make (.activate source.number ability [] none))
    (can : payable (combined (card :: rest)) ((state.player state.acting).pool ++ added)
      (offers ((sources (state.player state.acting).battlefield).erase source)) = true) :
    ∃ next,
      Spec.played own state = .activate source.number ability [] none ∧
      state.apply (.activate source.number ability [] none) = .next next ∧ Ready next ∧
      chosen .nothing next.view = card :: rest ∧
      (sources (next.player next.acting).battlefield).length
        < (sources (state.player state.acting).battlefield).length ∧
      payable (combined (card :: rest)) (next.player next.acting).pool
        (offers (sources (next.player next.acting).battlefield)) = true := by
  have shaped : ability.cost = [.tap] ∧ ability.isMana = true ∧
      ability.effects.flatMap Effect.adds = added := by
    unfold Ability.tapped? at taps
    split at taps
    · rename_i both
      exact ⟨both.1, both.2, Option.some.inj taps⟩
    · cases taps
  have suits := List.mem_filter.mp (List.mem_mergeSort.mp among)
  have facts := suits.2
  simp only [Bool.and_eq_true] at facts
  have can_tap : source.canTap = true := facts.1
  have found := lookup_of_mem ready.distinct suits.1
  obtain ⟨before, behind, split, at_, _⟩ := lookup_split found
  have paid : pay ability.cost (some source) (state.player state.acting).pool
      = [⟨some { source with tapped := true }, (state.player state.acting).pool, []⟩] := by
    simp [shaped.1, pay, payFrom, Component.pay, can_tap, Option.filter]
  have legal : .activate source.number ability [] none ∈ state.moves := by
    obtain ⟨passed, now⟩ := ready.priority
    unfold State.moves
    rw [now]
    refine State.mem_priorityMoves.mpr (.inr (.inr (.inl ⟨source.number,
      List.mem_map_of_mem suits.1, ?_⟩)))
    unfold State.uses
    simp only [found]
    refine List.mem_flatMap.mpr ⟨_, has, List.mem_flatMap.mpr ⟨_, paid ▸ List.mem_singleton_self _,
      ?_⟩⟩
    rw [aims_mana state shaped.2.1]
    exact List.mem_map.mpr ⟨none, List.mem_singleton_self _, rfl⟩
  have choice : Spec.played own state = .activate source.number ability [] none := by
    have chosen := choice_wanted (own := own) (state := state)
      ⟨_, legal, by rw [wanted]; exact decide_eq_true rfl⟩
    rw [wanted] at chosen
    exact of_decide_eq_true chosen.2
  -- What the use leaves.
  let tapped : Permanent := { source with tapped := true }
  let me : Player := { state.player state.acting with
    battlefield := before ++ tapped :: behind
    pool := Color.sorted (added ++ (state.player state.acting).pool)
    graveyard := (state.player state.acting).graveyard ++ [] }
  let used : State := state.update state.acting fun _ => me
  let next : State := { used with stage := .priority false }
  have shape : next.phase = state.phase ∧
      next.active = state.active ∧ next.acting = state.acting ∧ next.stack = state.stack ∧
      next.number = state.number ∧ next.player next.acting = me ∧
      next.player state.acting.other = state.player state.acting.other := by
    simp only [next, used]
    cases side : state.acting <;> simp [State.update, State.player, Side.other, side]
  obtain ⟨phased, activated, acting, stacked, numbered, mine, theirs⟩ := shape
  have settled : Spec.Settled used := by
    intro permanent member
    have old : ∀ p ∈ (state.player state.acting).battlefield, p.dies = false := fun p inside =>
      ready.settled p (by
        cases side : state.acting <;> rw [side] at inside
        · exact List.mem_append_left _ inside
        · exact List.mem_append_right _ inside)
    have new : ∀ p ∈ before ++ tapped :: behind, p.dies = false := by
      intro p inside
      rcases List.mem_append.mp inside with early | late
      · exact old p (split ▸ List.mem_append_left _ early)
      rcases List.mem_cons.mp late with rfl | later
      · exact old source suits.1
      · exact old p (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ later))
    simp only [used, Spec.permanents, List.mem_append] at member
    cases side : state.acting <;> rw [side] at member <;>
      simp only [State.update] at member <;> rcases member with inside | inside
    · exact new _ inside
    · exact ready.settled _ (List.mem_append_right _ inside)
    · exact ready.settled _ (List.mem_append_left _ inside)
    · exact new _ inside
  have alive : used.a.life ≠ 0 ∧ used.b.life ≠ 0 := by
    have := ready.alive
    cases side : state.acting <;> simp only [used, side, State.update, me, State.player] <;>
      exact this
  have single : ∀ side, (used.player side).conflicted = false := by
    intro side
    have mine : me.conflicted = false := by
      refine (Player.conflicted_same ?_).trans (ready.single state.acting)
      show (before ++ tapped :: behind).map (·.card) = _
      rw [split]
      simp [tapped]
    have others := ready.single
    cases acting : state.acting <;> cases side <;> simp only [used, acting, State.update,
      State.player] <;> first | exact mine | exact others .a | exact others .b
  have applied : state.apply (.activate source.number ability [] none) = .next next := by
    have use : useAbility (state.player state.acting).battlefield
          (state.player state.acting).pool source.number ability []
        = some ⟨before ++ tapped :: behind, [], Color.sorted
            (added ++ (state.player state.acting).pool)⟩ := by
      have set : (state.player state.acting).battlefield.set
            (place (state.player state.acting).battlefield source.number) tapped
          = before ++ tapped :: behind := by
        rw [at_, split, List.set_append_right _ _ (Nat.le_refl _)]
        simp
      simp only [useAbility, found, paid, shaped.2.1, shaped.2.2, Option.bind_eq_bind, Option.bind_some,
        List.find?_cons, decide_true]
      rw [ite_eq_left trivial, ← set]
      rfl
    have replaced : (state.update state.acting fun player => { player with
          battlefield := before ++ tapped :: behind
          graveyard := player.graveyard ++ []
          pool := Color.sorted (added ++ (state.player state.acting).pool) }) = used := by
      simp only [used, me]
      cases side : state.acting <;> rfl
    simp only [State.apply, found, use, shaped.2.1, ↓reduceIte]
    rw [replaced, State.grant_quiet alive settled single]
    have : used.acting = state.acting := by
      simp only [used]
      cases side : state.acting <;> simp [State.update, side]
    show Outcome.next { used with acting := state.acting, stage := .priority false } = _
    rw [← this]
  have numbers : (before ++ tapped :: behind).map (·.number)
      = (state.player state.acting).battlefield.map (·.number) := by
    rw [split]
    simp [tapped]
  have cards : (before ++ tapped :: behind).map (·.card)
      = (state.player state.acting).battlefield.map (·.card) := by
    rw [split]
    simp [tapped]
  have ready' : Ready next := by
    refine ⟨phased.trans ready.phase, by rw [acting, activated]; exact ready.own,
      ⟨false, rfl⟩, stacked.trans ready.stack, alive, settled, single, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mine]
      exact ready.names
    · rw [mine]
      exact numbers ▸ ready.distinct
    · rw [mine, numbered]
      intro permanent member
      have : permanent.number ∈ (before ++ tapped :: behind).map (·.number) :=
        List.mem_map_of_mem member
      rw [numbers] at this
      obtain ⟨old, inside, same⟩ := List.mem_map.mp this
      exact same ▸ ready.numbered old inside
    · rw [mine]
      exact ready.sturdy
    · rw [mine]
      exact ready.inert
    · rw [mine, acting, theirs]
      show ∀ card ∈ (state.player state.acting).hand
        ++ (before ++ tapped :: behind).map (·.card), _
      rw [cards]
      exact ready.harmless
  have pooled : me.pool.Perm ((state.player state.acting).pool ++ added) :=
    (sorted_same _).trans List.perm_append_comm
  have less : (sources (state.player state.acting).battlefield).Perm
      (source :: sources me.battlefield) := by
    show (sources (state.player state.acting).battlefield).Perm
      (source :: sources (before ++ tapped :: behind))
    rw [split]
    exact sources_tap before behind source (split ▸ among)
  have remain : ((sources (state.player state.acting).battlefield).erase source).Perm
      (sources me.battlefield) := by
    have := less.erase source
    rwa [List.erase_cons_head] at this
  have views : next.view.battlefield = me.battlefield ∧ next.view.pool = me.pool ∧
      next.view.hand = state.view.hand :=
    ⟨(congrArg Player.battlefield mine :), (congrArg Player.pool mine :),
      (congrArg Player.hand mine :)⟩
  have affords : payable (combined (card :: rest)) next.view.pool
      (offers (sources next.view.battlefield)) = true := by
    rw [views.1, views.2.1]
    exact payable_of (fun mana drawn =>
      let ⟨listed, moved, again⟩ := drawn.perm (remain.map (·.card.yields))
      ⟨listed, moved, (pooled.symm.append_right _).trans (again.symm.append_left _)⟩) can
  have same : chosen .nothing next.view = card :: rest := by
    have picked : pick (counts state.view (sources state.view.battlefield)) []
        ((creatureCards state.view).mergeSort castsFirst) = card :: rest :=
      ready.chosen_eq.symm.trans first
    have options : next.view.candidates = state.view.candidates := by
      unfold View.candidates
      rw [views.1, views.2.2]
      exact congrArg (fun xs => available xs state.view.hand) cards
    have creatures : creatureCards next.view = creatureCards state.view := by
      rw [creatureCards, options]; rfl
    have lands_same : playable next.view = playable state.view := by
      have shown : next.view.side = state.view.side ∧ next.view.active = state.view.active ∧
          next.view.phase = state.view.phase ∧ next.view.stack = state.view.stack :=
        ⟨acting, activated, phased, stacked⟩
      unfold playable
      rw [shown.1, shown.2.1, shown.2.2.1, shown.2.2.2, options]
    have played : next.view.allowance - next.view.landsPlayed
        = state.view.allowance - state.view.landsPlayed := by
      show (next.player next.acting).allowance - (next.player next.acting).landsPlayed = _
      rw [mine]
      rfl
    have weaker : ∀ cards, counts next.view (sources next.view.battlefield) (combined cards)
          = true →
        counts state.view (sources state.view.battlefield) (combined ([] ++ cards)) = true := by
      intro cards could
      obtain ⟨lands, ⟨listed, alike, sub⟩, few, able⟩ := (counts_iff ..).mp could
      refine (counts_iff ..).mpr ⟨lands, ⟨listed, alike, lands_same ▸ sub⟩, played ▸ few, ?_⟩
      rw [views.1, views.2.1] at able
      refine payable_of (fun mana drawn => ?_) able
      have offered : (source.card.yields :: (offers (sources me.battlefield)
          ++ lands.map Card.yields)).Perm
          (offers (sources state.view.battlefield) ++ lands.map Card.yields) :=
        ((less.map (·.card.yields)).symm.append_right _)
      have gives : added ∈ source.card.yields := List.mem_filterMap.mpr ⟨_, has, taps⟩
      obtain ⟨other, moved, again⟩ := (Drawn.take gives drawn).perm offered
      refine ⟨other, moved, ?_⟩
      exact (pooled.append_right _).trans
        ((List.append_assoc ..).symm ▸ again.symm.append_left _)
    rw [ready'.chosen_eq, creatures]
    refine (pick_same [] weaker (fun _ _ => counts_prefix) _ [] ?_).trans picked
    rw [show pick (counts state.view (sources state.view.battlefield)) ([] ++ [])
      ((creatureCards state.view).mergeSort castsFirst) = card :: rest from picked]
    exact counts_now affords
  refine ⟨next, choice, applied, ready', same, ?_, ?_⟩
  · rw [mine, less.length_eq]
    exact Nat.lt_succ_self _
  · rw [show (next.player next.acting).pool = next.view.pool from rfl,
      show (next.player next.acting).battlefield = next.view.battlefield from rfl]
    exact affords

/-- Spec: chapter 6, "take each colour letter of the cost and then its generic mana"; MANA-1.3.
Why: with the lands played, mana is made until the creature is cast, and the rest follow. -/
theorem makes_and_casts {own : List Card} {card : Card} {rest : List Card}
    (onward : ∀ state, Ready state → chosen .nothing state.view = rest →
      payable (combined rest) (state.player state.acting).pool
        (offers (sources (state.player state.acting).battlefield)) = true →
      Spec.Casts own state rest)
    (state : State) (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (can : payable (combined (card :: rest)) (state.player state.acting).pool
      (offers (sources (state.player state.acting).battlefield)) = true) :
    Spec.Casts own state (card :: rest) := by
  generalize size : (sources (state.player state.acting).battlefield).length = count
  induction count using Nat.strongRecOn generalizing state with
  | ind count ih =>
    -- No land is wanted, so the next thing is mana for the creature, or the cast.
    have now : payable ((combined (card :: rest)).add .nothing) state.view.pool
        (offers (sources state.view.battlefield)) = true := by
      rwa [ManaCost.add_nothing]
    have unplanned : ∀ others, landsFor state.view (sources state.view.battlefield) others
        ((combined (card :: rest)).add .nothing) = some [] := by
      intro others
      rcases lands_planned others (counts_now now) with ⟨_, none⟩ | ⟨cannot, _⟩
      · exact none
      · exact absurd now cannot
    have wanted : aim own .nothing state.view state.moves
        = setAside (combined rest) (sources (state.player state.acting).battlefield)
          (.spell card none) (Color.sorted card.cost.colored) card.cost.generic
          (state.player state.acting).pool [] := by
      rw [ready.aim first]
      unfold creatureAim
      simp only [unplanned]
      simp only [Option.getD_some, toward, ManaCost.add_nothing]
      rfl
    have able : payable ⟨card.cost.generic + (combined rest).generic,
        Color.sorted card.cost.colored ++ (combined rest).colored⟩
        (state.player state.acting).pool
        (offers (sources (state.player state.acting).battlefield)) = true := by
      have cost : combined (card :: rest) = ⟨card.cost.generic + (combined rest).generic,
          card.cost.colored ++ (combined rest).colored⟩ := by
        simp [combined]
      rw [cost] at can
      refine payable_mono (fun color => ?_) ?_ can
      · simp only [List.count_append, (sorted_same _).count_eq, Nat.le_refl]
      · simp only [ManaCost.total, List.length_append, (sorted_same _).length_eq, Nat.le_refl]
    rcases setAside_spec (combined rest) card.cost _ (.spell card none)
        (state.player state.acting).pool _ _ _ [] [] 0 .rfl (sorted_same _)
        (fun _ => Nat.le_refl _) rfl (Nat.zero_add _) able with
      ⟨source, among, ability, has, added, taps, made, still⟩ |
      ⟨paid, left, made, pays, split, still⟩
    · have whole : combined (card :: rest) = card.cost.add (combined rest) := by
        simp [combined, ManaCost.add]
      obtain ⟨next, choice, applied, ready', same, fewer, affords⟩ := makes_mana (own := own)
        ready first among has taps (wanted.trans made) (whole ▸ still)
      exact .make choice applied (ih _ (size ▸ fewer) next ready' same affords rfl)
    · obtain ⟨spent, put, passed, after, choice, applied, idle, one, two, ready', next, affords⟩ :=
        casts_creature (own := own) ready first (wanted.trans made) pays split still
      exact .cast choice applied idle one two (onward _ ready' next affords)

/-! ## The lands of the creatures chosen -/

/-- Spec: chapter 6, "playable".
Why: a land played is a source like the others, and no longer one of the lands to play. -/
theorem sources_land (battlefield : List Permanent) (number : Nat) {card : Card}
    (land : card.isCreature = false) (gives : card.yields.isEmpty = false) :
    (sources (battlefield ++ [.entering number card])).Perm
      (.entering number card :: sources battlefield) := by
  refine (List.mergeSort_perm ..).trans (.trans ?_ ((List.mergeSort_perm ..).symm.cons _))
  have suits : ((Permanent.entering number card).canTap
      && !(Permanent.entering number card).card.yields.isEmpty) = true := by
    simp [Permanent.canTap, Permanent.entering, land, gives]
  simp only [List.filter_append, List.filter_cons_of_pos (p := fun permanent : Permanent =>
    permanent.canTap && !permanent.card.yields.isEmpty) suits, List.filter_nil]
  exact List.perm_append_singleton ..

/-- Spec: chapter 6, "they are played one move at a time, and then the spell is cast"; MANA-1.3.
Why: the lands the chosen creatures need are played first, and the same creatures stay chosen. -/
theorem lands_first {own : List Card} {card : Card} {rest : List Card} {state : State}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (drained : (state.player state.acting).pool = [])
    (can : counts state.view (sources state.view.battlefield)
      (combined (card :: rest)) = true) :
    ∃ next, (∀ later, Spec.Casts own next later → Spec.Casts own state later) ∧ Ready next ∧
      chosen .nothing next.view = card :: rest ∧
      payable (combined (card :: rest)) (next.player next.acting).pool
        (offers (sources (next.player next.acting).battlefield)) = true := by
  generalize size : (state.player state.acting).hand.length = count
  induction count using Nat.strongRecOn generalizing state with
  | ind count ih =>
    have whole : counts state.view (sources state.view.battlefield)
        ((combined (card :: rest)).add .nothing) = true := by
      rwa [ManaCost.add_nothing]
    rcases lands_planned ((card :: rest).foldl List.erase (spellCards state.view)) whole with
      ⟨now, _⟩ | ⟨_, land, more, plan, sub, few, able⟩
    · rw [ManaCost.add_nothing] at now
      exact ⟨state, fun _ casts => casts, ready, first, now⟩
    have among : land ∈ playable state.view := sub.subset List.mem_cons_self
    have shown : state.view.active = state.view.side ∧ state.view.phase.isMain = true ∧
        state.view.stack.isEmpty = true := by
      refine ⟨ready.own.symm, ?_, ?_⟩
      · rw [show state.view.phase = .secondMain from ready.phase]
        rfl
      · rw [show state.view.stack = [] from ready.stack]
        rfl
    have inHand : land ∈ state.view.candidates ∧ land.isLand = true ∧
        land.yields.isEmpty = false := by
      unfold playable at among
      rw [ite_eq_left shown, List.mem_mergeSort, List.mem_filter, Bool.and_eq_true,
        Bool.not_eq_true'] at among
      exact ⟨among.1, among.2⟩
    obtain ⟨eligible, isLand, gives⟩ := inHand
    have held : land ∈ (state.player state.acting).hand := (available_mem eligible).1
    have notCreature : land.isCreature = false := by
      unfold Card.isLand at isLand
      unfold Card.isCreature
      cases kind : land.kind <;> simp [kind] at isLand ⊢
    have room : (state.player state.acting).landsPlayed < (state.player state.acting).allowance := by
      have : state.view.allowance - state.view.landsPlayed
          = (state.player state.acting).allowance - (state.player state.acting).landsPlayed := rfl
      rw [List.length_cons] at few
      omega
    have legal : .land land ∈ state.moves := by
      obtain ⟨passed, now⟩ := ready.priority
      unfold State.moves
      rw [now]
      exact State.mem_priorityMoves.mpr
        (.inl ⟨land, rfl, ready.own, by rw [ready.phase]; rfl, ready.stack, room, held, isLand⟩)
    have wanted : aim own .nothing state.view state.moves = .make (.land land) := by
      rw [ready.aim first]
      unfold creatureAim
      simp only [plan, Option.getD_some, toward]
    have choice : Spec.played own state = .land land := by
      have chosen := choice_wanted (own := own) (state := state)
        ⟨_, legal, by rw [wanted]; exact decide_eq_true rfl⟩
      rw [wanted] at chosen
      exact of_decide_eq_true chosen.2
    have unique : ¬(land.legendary ∧ land ∈ (state.player state.acting).battlefield.map (·.card)) :=
      (available_mem eligible).2
    let me : Player := { state.player state.acting with
      hand := (state.player state.acting).hand.erase land
      battlefield := (state.player state.acting).battlefield ++ [.entering state.number land]
      landsPlayed := (state.player state.acting).landsPlayed + 1 }
    let next : State := { state.update state.acting fun _ => me with
      number := state.number + 1, stage := .priority false }
    have shape : next.phase = state.phase ∧ next.active = state.active ∧
        next.acting = state.acting ∧ next.stack = state.stack ∧
        next.number = state.number + 1 ∧ next.player next.acting = me ∧
        next.player next.acting.other = state.player state.acting.other := by
      cases side : state.acting <;> simp [next, State.update, State.player, Side.other, side]
    obtain ⟨phase, active, acting, stack, number, mine, theirs⟩ := shape
    have quiet : Spec.Settled next ∧ next.a.life ≠ 0 ∧ next.b.life ≠ 0 := by
      have fine : ∀ p ∈ me.battlefield, p.dies = false := by
        intro p inside
        rcases List.mem_append.mp inside with early | late
        · refine ready.settled p ?_
          cases side : state.acting <;> rw [side] at early
          · exact List.mem_append_left _ early
          · exact List.mem_append_right _ early
        · rw [List.mem_singleton] at late
          simp [late, Permanent.dies, Permanent.entering, notCreature]
      refine ⟨fun permanent inside => ?_, ?_⟩
      · simp only [next, Spec.permanents, List.mem_append] at inside
        cases side : state.acting <;> rw [side] at inside <;>
          simp only [State.update] at inside <;> rcases inside with inside | inside
        · exact fine _ inside
        · exact ready.settled _ (List.mem_append_right _ inside)
        · exact ready.settled _ (List.mem_append_left _ inside)
        · exact fine _ inside
      · have alive := ready.alive
        cases side : state.acting <;>
          simp only [next, me, side, State.update, State.player] <;> exact alive
    have single : ∀ side, (next.player side).conflicted = false := by
      intro side
      have entered : me.conflicted = false :=
        Player.conflicted_enter (ready.single state.acting) unique
      have others := ready.single
      cases acting : state.acting <;> cases side <;> simp only [next, acting, State.update,
        State.player] <;> first | exact entered | exact others .a | exact others .b
    have applied : state.apply (.land land) = .next next := by
      have alive : (state.update state.acting fun _ => me).a.life ≠ 0 ∧
          (state.update state.acting fun _ => me).b.life ≠ 0 := quiet.2
      have settled : Spec.Settled (state.update state.acting fun _ => me) := quiet.1
      have replaced : (state.update state.acting fun player => { player.enter state.number land with
            hand := player.hand.erase land
            landsPlayed := player.landsPlayed + 1 })
          = state.update state.acting fun _ => me := by
        have unique := unique
        cases side : state.acting <;> simp only [State.player, side] at unique <;>
          simp [State.update, State.player, Player.enter, me, side, unique, -List.mem_map]
      have same : (state.update state.acting fun _ => me).acting = state.acting := acting
      simp only [State.apply]
      rw [replaced,
        State.grant_quiet (state := { state.update state.acting fun _ => me with
          number := state.number + 1 }) alive settled
          (fun side => by
            have := single side
            cases side <;> exact this)]
      exact congrArg (fun side => Outcome.next { state.update state.acting (fun _ => me) with
        number := state.number + 1, acting := side, stage := .priority false }) same.symm
    have ready' : Ready next := by
      refine ⟨phase.trans ready.phase, acting.trans (ready.own.trans active.symm), ⟨false, rfl⟩,
        stack.trans ready.stack, quiet.2, quiet.1, single, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [mine]
        exact fun a inA b inB =>
          ready.names a (List.mem_of_mem_erase inA) b (List.mem_of_mem_erase inB)
      · rw [mine]
        show (((state.player state.acting).battlefield
          ++ [Permanent.entering state.number land]).map (·.number)).Nodup
        rw [List.map_append, List.nodup_append]
        refine ⟨ready.distinct, List.pairwise_singleton _ _, fun a inA b inB same => ?_⟩
        obtain ⟨p, inside, rfl⟩ := List.mem_map.mp inA
        have : b = state.number := by simpa [Permanent.entering] using inB
        have := ready.numbered p inside
        omega
      · rw [mine, number]
        intro permanent inside
        rcases List.mem_append.mp inside with early | late
        · exact Nat.lt_succ_of_lt (ready.numbered _ early)
        · rw [List.mem_singleton] at late
          exact late ▸ Nat.lt_succ_self _
      · rw [mine]
        exact fun other inside => ready.sturdy other (List.mem_of_mem_erase inside)
      · rw [mine]
        exact fun other inside => ready.inert other (List.mem_of_mem_erase inside)
      · rw [mine, theirs]
        intro other inside
        refine ready.harmless other ?_
        rcases List.mem_append.mp inside with early | late
        · exact List.mem_append_left _ (List.mem_of_mem_erase early)
        simp only [me, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton, Permanent.entering] at late
        rcases late with board | rfl
        · exact List.mem_append_right _ board
        · exact List.mem_append_left _ held
    have views : next.view.battlefield = me.battlefield ∧
        next.view.pool = (state.player state.acting).pool ∧ next.view.hand = me.hand :=
      ⟨(congrArg Player.battlefield mine :), (congrArg Player.pool mine :),
        (congrArg Player.hand mine :)⟩
    have options : next.view.candidates = state.view.candidates.erase land :=
      candidates_enter (n := state.number) eligible views.2.2 views.1
    have listed : (playable state.view).Perm (land :: playable next.view) := by
      have shownNext : next.view.active = next.view.side ∧ next.view.phase.isMain = true ∧
          next.view.stack.isEmpty = true := by
        have same : next.view.active = state.view.active ∧ next.view.side = state.view.side ∧
            next.view.phase = state.view.phase ∧ next.view.stack = state.view.stack :=
          ⟨active, acting, phase, stack⟩
        rw [same.1, same.2.1, same.2.2.1, same.2.2.2]
        exact shown
      unfold playable
      rw [ite_eq_left shown, ite_eq_left shownNext, options]
      refine (List.mergeSort_perm ..).trans (.trans ?_ ((List.mergeSort_perm ..).symm.cons land))
      have split := (List.perm_cons_erase eligible).filter
        fun card => card.isLand && !card.yields.isEmpty
      rwa [List.filter_cons_of_pos (by simp [isLand, gives])] at split
    have played : next.view.allowance - next.view.landsPlayed + 1
        = state.view.allowance - state.view.landsPlayed := by
      show (next.player next.acting).allowance - (next.player next.acting).landsPlayed + 1
        = (state.player state.acting).allowance - (state.player state.acting).landsPlayed
      rw [mine]
      simp only [me]
      omega
    have offered : ∀ lands : List Card, (offers (sources state.view.battlefield)
          ++ (land :: lands).map Card.yields).Perm
        (offers (sources next.view.battlefield) ++ lands.map Card.yields) := by
      intro lands
      have joined : (offers (sources next.view.battlefield)).Perm
          (land.yields :: offers (sources state.view.battlefield)) := by
        rw [views.1]
        exact (sources_land _ state.number notCreature gives).map _
      exact List.perm_middle.trans (joined.symm.append_right _)
    have still : counts next.view (sources next.view.battlefield) (combined (card :: rest))
        = true := by
      obtain ⟨found, alike, within⟩ := sublist_listed sub listed
      have less := within.erase land
      rw [List.erase_cons_head] at less
      have rearranged : (found.erase land).Perm more := by
        have := alike.erase land
        rwa [List.erase_cons_head] at this
      refine (counts_iff ..).mpr ⟨more, ⟨_, rearranged, less⟩, by
        rw [List.length_cons] at few
        omega, ?_⟩
      rw [ManaCost.add_nothing] at able
      rw [views.2.1]
      exact payable_offers (offered more) able
    have weaker : ∀ cards, counts next.view (sources next.view.battlefield) (combined cards)
          = true →
        counts state.view (sources state.view.battlefield) (combined ([] ++ cards)) = true := by
      intro cards could
      obtain ⟨lands, ⟨found, alike, within⟩, fits, able⟩ := (counts_iff ..).mp could
      obtain ⟨all, again, inside⟩ := sublist_listed (within.cons_cons land) listed.symm
      refine (counts_iff ..).mpr ⟨land :: lands, ⟨all, again.trans (alike.cons _), inside⟩, by
        rw [List.length_cons]
        omega, ?_⟩
      rw [views.2.1] at able
      exact payable_offers (offered lands).symm able
    have same : chosen .nothing next.view = card :: rest := by
      have picked : pick (counts state.view (sources state.view.battlefield)) []
          ((creatureCards state.view).mergeSort castsFirst) = card :: rest :=
        ready.chosen_eq.symm.trans first
      have creatures : creatureCards next.view = creatureCards state.view := by
        unfold creatureCards
        rw [options, ← List.erase_filter, List.erase_of_not_mem]
        simp [notCreature]
      rw [ready'.chosen_eq, creatures]
      refine (pick_same [] weaker (fun _ _ => counts_prefix) _ [] ?_).trans picked
      rw [show pick (counts state.view (sources state.view.battlefield)) ([] ++ [])
        ((creatureCards state.view).mergeSort castsFirst) = card :: rest from picked]
      exact still
    obtain ⟨last, onward, ready'', same', affords⟩ :=
      ih (next.player next.acting).hand.length
        (by
          rw [mine, ← size]
          show ((state.player state.acting).hand.erase land).length
            < (state.player state.acting).hand.length
          have := List.length_pos_of_mem held
          rw [List.length_erase_of_mem held]
          omega)
        ready' same (by rw [mine]; exact drained) still rfl
    exact ⟨last, fun later casts => .land drained choice applied (onward later casts), ready'',
      same', affords⟩

end Mtg
