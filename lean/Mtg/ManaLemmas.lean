import Mtg.CardLemmas
import Mtg.Payment

/-! What the proof of MANA-1.3 needs: with mana being made for the first creature chosen, the
strategy goes on to cast it and then the rest. Checked by Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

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

/-- Spec: chapter 5, "choose each one whose cost, combined with those already chosen, can be
paid".
Why: what is chosen can be paid all together. -/
theorem pick_payable (mana : List (List Color)) (before cards : List Card)
    (can : payable (combined before) mana = true) :
    payable (combined (before ++ pick mana .nothing before cards)) mana = true := by
  induction cards generalizing before with
  | nil => simpa [pick] using can
  | cons card cards ih =>
    rw [pick, ManaCost.add_nothing]
    split
    · next pays => simpa using ih _ pays
    · exact ih _ can

/-- Spec: chapter 5, the same.
Why: everything before the first creature chosen could not be paid for alone. -/
theorem pick_cons {mana : List (List Color)} {cards rest : List Card} {card : Card}
    (picked : pick mana .nothing [] cards = card :: rest) :
    ∃ before after, cards = before ++ card :: after ∧
      (∀ other ∈ before, payable (combined [other]) mana = false) ∧
      payable (combined [card]) mana = true ∧ rest = pick mana .nothing [card] after := by
  induction cards with
  | nil => cases picked
  | cons first cards ih =>
    rw [pick, ManaCost.add_nothing, List.nil_append] at picked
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

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: what pays for several creatures pays for the first of them. -/
theorem payable_prefix {first second : List Card} {mana : List (List Color)}
    (can : payable (combined (first ++ second)) mana = true) :
    payable (combined first) mana = true := by
  obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
  have colors : (combined (first ++ second)).colored
      = (combined first).colored ++ (combined second).colored := List.flatMap_append
  rw [colors] at given
  obtain ⟨own, spare, divided, _, mine, _⟩ := given.split
  refine (payable_iff _ _).mpr ⟨?_, (mine.spare spare).perm divided.symm⟩
  simp only [combined, ManaCost.total, List.map_append, List.sum_append_nat,
    List.flatMap_append, List.length_append] at enough ⊢
  omega

/-- Spec: chapter 5, "lands can pay a cost"; MANA-1.3.
Why: more sources, a land or mana in the pool, take away nothing that could be paid. -/
theorem payable_more {cost : ManaCost} {lands more spare : List (List Color)}
    (same : more.Perm (lands ++ spare)) (can : payable cost lands = true) :
    payable cost more = true := by
  obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
  refine (payable_iff _ _).mpr ⟨?_, (given.spare spare).perm same.symm⟩
  rw [same.length_eq, List.length_append]
  omega

/-- Spec: MANA-1.3, "no mana it makes for one leaves a later one unpayable".
Why: once a land is tapped for a colour there is less to choose from, but if all that was chosen
can still be paid, the choice comes out the same. -/
theorem pick_same {more less : List (List Color)}
    (weaker : ∀ cost, payable cost less = true → payable cost more = true)
    (cards before : List Card)
    (can : payable (combined (before ++ pick more .nothing before cards)) less = true) :
    pick less .nothing before cards = pick more .nothing before cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons card cards ih =>
    rw [pick, ManaCost.add_nothing] at can
    rw [pick, pick, ManaCost.add_nothing]
    by_cases whole : payable (combined (before ++ [card])) more = true
    · rw [ite_eq_left whole] at can ⊢
      have all : payable (combined ((before ++ [card])
          ++ pick more .nothing (before ++ [card]) cards)) less = true := by simpa using can
      rw [ite_eq_left (payable_prefix all)]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at can ⊢
      rw [ite_eq_right (mt (weaker _) whole)]
      exact ih _ can

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: once a creature is paid for, choosing again from what is left gives the rest of the same
choice. -/
theorem pick_after {card : Card} {mana spent left : List (List Color)}
    (within : (spent ++ left).Perm mana) (length : spent.length = card.cost.total)
    (paid : Given card.cost.colored spent) (cards before : List Card)
    (can : payable (combined (before ++ pick mana .nothing (card :: before) cards)) left = true) :
    pick mana .nothing (card :: before) cards = pick left .nothing before cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons other cards ih =>
    have added : payable (combined (before ++ [other])) left = true →
        payable (combined (card :: before ++ [other])) mana = true := by
      intro rest
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp rest
      have size := within.length_eq
      rw [List.length_append, length] at size
      refine (payable_iff _ _).mpr ⟨?_, (paid.join given).perm within⟩
      simp only [combined, ManaCost.total, List.cons_append, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.length_append] at enough size ⊢
      omega
    rw [pick, ManaCost.add_nothing] at can
    rw [pick, pick, ManaCost.add_nothing, ManaCost.add_nothing]
    by_cases whole : payable (combined (card :: before ++ [other])) mana = true
    · rw [ite_eq_left whole] at can ⊢
      have all : payable (combined ((before ++ [other])
          ++ pick mana .nothing (card :: (before ++ [other])) cards)) left = true := by
        simpa using can
      rw [ite_eq_left (payable_prefix all)]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at can ⊢
      rw [ite_eq_right (mt added whole)]
      exact ih _ can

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

/-! ## The strategy in a second main -/

/-- What `Spec.CreaturesNext` says, the pool aside: it stays so while mana is being made. -/
structure Ready (state : State) : Prop where
  phase : state.phase = .secondMain
  own : state.acting = state.active
  priority : ∃ passed, state.stage = .priority passed
  stack : state.stack = []
  alive : state.a.life ≠ 0 ∧ state.b.life ≠ 0
  settled : Spec.Settled state
  names : ∀ first ∈ (state.player state.acting).hand,
    ∀ second ∈ (state.player state.acting).hand, first.name = second.name → first = second
  distinct : ((state.player state.acting).battlefield.map (·.number)).Nodup
  numbered : ∀ permanent ∈ (state.player state.acting).battlefield,
    permanent.number < state.number
  sturdy : ∀ card ∈ (state.player state.acting).hand, card.isCreature = true →
    card.toughness ≠ 0
  harmless : ∀ card ∈ (state.player state.acting).hand
      ++ (state.player state.acting).battlefield.map (·.card),
    ∀ amount, (card.effect = some (.damage amount) ∨
      ∃ ability ∈ card.abilities, ability.effect = .damage amount) →
        amount < (state.player state.acting.other).life

/-- Spec: chapter 6, "the strategy".
Why: holding nothing, every move keeps what is held payable. -/
theorem keeps_nothing (view : View) (move : Move) : keeps .nothing view move = true := by
  have free : ∀ mana, payable .nothing mana = true := by
    intro mana
    simp [payable, ManaCost.nothing, ManaCost.total, covers]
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
  have harmless : ∀ card : Card, card ∈ state.view.hand
        ++ state.view.battlefield.map (·.card) → ∀ amount,
      (card.effect = some (.damage amount) ∨
        ∃ ability ∈ card.abilities, ability.effect = .damage amount) →
      ¬state.view.theirLife ≤ amount := by
    intro card member amount has
    have := ready.harmless card member amount has
    rw [opponent]
    omega
  have finish : finishes state.view = [] := by
    unfold finishes
    simp only
    rw [List.append_eq_nil_iff, List.map_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, List.filter_eq_nil_iff]
    constructor
    · intro card member kills
      have held : card ∈ state.view.hand := by
        simp only [instants, List.mem_mergeSort, List.mem_filter] at member
        exact member.1
      split at kills
      · rename_i amount effect
        exact harmless card (List.mem_append_left _ held) amount (.inl effect)
          (of_decide_eq_true kills)
      · cases kills
    · rintro ⟨permanent, ability⟩ member kills
      simp only [abilitiesOf, List.mem_flatMap, List.mem_map, inCardOrder,
        List.mem_mergeSort, Prod.mk.injEq] at member
      obtain ⟨owner, on, used, has, rfl, rfl⟩ := member
      split at kills
      · rename_i amount effect
        exact harmless owner.card
          (List.mem_append_right _ (List.mem_map_of_mem on)) amount
          (.inr ⟨used, has, Option.some.inj effect⟩) (of_decide_eq_true kills)
      · cases kills
  have calm : threatened state.view = false := by
    have stack : state.view.stack = [] := ready.stack
    have own : state.view.active = state.view.side := ready.own.symm
    simp [threatened, stack, own]
  have nothing : clearing state.view = false := by
    have phase : state.view.phase = .secondMain := ready.phase
    simp [clearing, phase]
  simp [Mtg.urgent, finish, calm, nothing]

/-- Spec: chapter 6, "4. Land".
Why: in such a second main a land play that is to be made is the one made. -/
theorem Ready.plays {own : List Card} {state : State} (ready : Ready state) {move : Move}
    (land : landMove own state.view state.moves = some move) :
    (state.player state.acting).pool = [] ∧ Spec.played own state = move ∧
      ∃ card, move = .land card ∧ .land card ∈ state.moves ∧
        (Move.land card).playsSource = true := by
  have among : (state.player state.acting).pool = [] ∧ move ∈ state.moves ∧
      move.playsSource = true := by
    unfold landMove at land
    split at land
    · rename_i may
      rw [Bool.and_eq_true, List.isEmpty_iff] at may
      exact ⟨may.1, List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_head? land))⟩
    · cases land
  have wanted : aim own .nothing state.view state.moves = .make move := by
    obtain ⟨passed, now⟩ := ready.priority
    have stage : state.view.stage = .priority passed := now
    have idle : waiting state.view = false := by
      unfold waiting
      rw [show state.view.stack = [] from ready.stack]
    simp [aim, stage, priorityAim, idle, ready.urgent, land]
  have chosen := choice_wanted (own := own) (state := state)
    ⟨move, among.2.1, by rw [wanted]; exact decide_eq_true rfl⟩
  rw [wanted] at chosen
  refine ⟨among.1, of_decide_eq_true chosen.2, ?_⟩
  cases move with
  | land card => exact ⟨card, rfl, among.2⟩
  | _ => cases among.2.2

/-- Spec: chapter 6, "4. Land".
Why: with no land play made, there is none to make. -/
theorem Ready.no_land {own : List Card} {state : State} (ready : Ready state)
    (noLand : ∀ card, Spec.played own state ≠ .land card) :
    landMove own state.view state.moves = none := by
  cases land : landMove own state.view state.moves with
  | none => rfl
  | some move =>
    obtain ⟨_, same, card, rfl, _⟩ := ready.plays land
    exact absurd same (noLand card)

/-- Spec: chapter 6, "4. Land" to "6. Creatures".
Why: with creatures to cast and no land to play, what is wanted is the next mana for the first of
them, or the cast. -/
theorem Ready.aim {own : List Card} {state : State} {card : Card} {rest : List Card}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none) :
    aim own .nothing state.view state.moves
      = toward (combined rest) state.view (.spell card none) := by
  obtain ⟨passed, now⟩ := ready.priority
  have stage : state.view.stage = .priority passed := now
  have idle : waiting state.view = false := by
    unfold waiting
    rw [show state.view.stack = [] from ready.stack]
  have early : pumps state.view = [] := by
    have phase : state.view.phase = .secondMain := ready.phase
    simp [pumps, phase]
  simp [Mtg.aim, stage, priorityAim, idle, ready.urgent, noLand, early, first,
    ManaCost.add_nothing]

/-- Spec: chapter 6, "6. Creatures".
Why: in such a second main the creatures are those picked from the creature cards held. -/
theorem Ready.chosen_eq {state : State} (ready : Ready state) :
    chosen .nothing state.view
      = pick (available state.view.battlefield state.view.pool) .nothing []
        ((creatureCards state.view).mergeSort castsFirst) := by
  have phase : state.view.phase = .secondMain := ready.phase
  have own : state.view.active = state.view.side := ready.own.symm
  have stack : state.view.stack = [] := ready.stack
  unfold chosen
  rw [ite_eq_left (by simp [phase, own, stack])]
  split
  · rename_i none
    rw [none, pick]
  · rfl

/-- Spec: chapter 6, "state-based actions".
Why: with nobody dead or dying, giving priority changes only who has it. -/
theorem State.grant_quiet {state : State} (alive : state.a.life ≠ 0 ∧ state.b.life ≠ 0)
    (settled : Spec.Settled state) (side : Side) (passed : Bool) :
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
  unfold State.grant
  rw [ite_eq_right alive.1, ite_eq_right alive.2]
  simp [State.both, a, b]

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

/-- Spec: chapter 5, "tap an untapped land"; MANA-1.3.
Why: tapping one land takes it, and nothing else, out of the untapped ones. -/
theorem untappedLands_tap (before after : List Permanent) (land : Permanent)
    (untapped : land ∈ untappedLands (before ++ land :: after)) :
    (untappedLands (before ++ land :: after)).Perm
      (land :: untappedLands (before ++ { land with tapped := true } :: after)) := by
  have suits := (List.mem_filter.mp (List.mem_mergeSort.mp untapped)).2
  refine (List.mergeSort_perm ..).trans (.trans ?_ ((List.mergeSort_perm ..).symm.cons land))
  simp only [List.filter_append, List.filter_cons, suits, Bool.not_true, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  exact List.perm_middle

/-- Spec: MANA-1.3, one mana of a creature's cost.
Why: with mana still wanted, the strategy taps a land for it, and leaves the same creatures
chosen, one mana nearer. -/
theorem makes_mana {own : List Card} {state : State} {card : Card} {rest : List Card}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none)
    (part : (state.player state.acting).pool.length
      + (still card.cost (state.player state.acting).pool).total = card.cost.total)
    (wanting : 0 < (still card.cost (state.player state.acting).pool).total)
    (can : payable
      ⟨(still card.cost (state.player state.acting).pool).generic + (combined rest).generic,
        (still card.cost (state.player state.acting).pool).colored ++ (combined rest).colored⟩
      (sources (untappedLands (state.player state.acting).battlefield)) = true) :
    ∃ number ability next,
      Spec.played own state = .activate number ability [] none ∧
      state.apply (.activate number ability [] none) = .next next ∧ Ready next ∧
      chosen .nothing next.view = card :: rest ∧
      (next.player next.acting).hand = (state.player state.acting).hand ∧
      (next.player next.acting).landsPlayed = (state.player state.acting).landsPlayed ∧
      (next.player next.acting).allowance = (state.player state.acting).allowance ∧
      (next.player next.acting).pool.length
        = (state.player state.acting).pool.length + 1 ∧
      (still card.cost (next.player next.acting).pool).total + 1
        = (still card.cost (state.player state.acting).pool).total ∧
      payable
        ⟨(still card.cost (next.player next.acting).pool).generic + (combined rest).generic,
          (still card.cost (next.player next.acting).pool).colored ++ (combined rest).colored⟩
        (sources (untappedLands (next.player next.acting).battlefield)) = true := by
  have viewed : state.view.battlefield = (state.player state.acting).battlefield := rfl
  have pooled_view : state.view.pool = (state.player state.acting).pool := rfl
  obtain ⟨land, among, color, gives, taps, head, after⟩ := tapFor_finds (combined rest)
    (still card.cost (state.player state.acting).pool)
    (untappedLands (state.player state.acting).battlefield)
    (fun land member => by
      have := (List.mem_filter.mp (List.mem_mergeSort.mp member)).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at this
      exact this.1.2) wanting can
  have suits := List.mem_filter.mp (List.mem_mergeSort.mp among)
  have facts := suits.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at facts
  obtain ⟨⟨isLand, _⟩, untapped⟩ := facts
  have found := lookup_of_mem ready.distinct suits.1
  obtain ⟨before, behind, split, at_, _⟩ := lookup_split found
  have notCreature : land.card.isCreature = false := by
    unfold Card.isLand at isLand
    unfold Card.isCreature
    cases kind : land.card.kind <;> simp [kind] at isLand ⊢
  have can_tap : land.canTap = true := by
    simp [Permanent.canTap, untapped, notCreature]
  have has : tapAbility color ∈ land.card.abilities := by
    simpa [Card.taps] using (List.mem_filter.mp gives).2
  have paid : pay (tapAbility color).cost (some land) (state.player state.acting).pool
      = [⟨some { land with tapped := true }, (state.player state.acting).pool, []⟩] := by
    simp [tapAbility, pay, payFrom, Component.pay, can_tap, Option.filter]
  have legal : .activate land.number (tapAbility color) [] none ∈ state.moves := by
    obtain ⟨passed, now⟩ := ready.priority
    unfold State.moves
    rw [now]
    refine State.mem_priorityMoves.mpr (.inr (.inr (.inl ⟨land.number,
      List.mem_map_of_mem suits.1, ?_⟩)))
    unfold State.uses
    simp only [found]
    refine List.mem_flatMap.mpr ⟨_, has, List.mem_flatMap.mpr ⟨_, paid ▸ List.mem_singleton_self _,
      ?_⟩⟩
    exact List.mem_singleton_self _
  have wanted : aim own .nothing state.view state.moves
      = .make (.activate land.number (tapAbility color) [] none) := by
    rw [ready.aim first noLand]
    unfold toward
    rw [show (Use.spell card none).cost = card.cost from rfl,
      show (Use.spell card none).lands state.view
        = untappedLands (state.player state.acting).battlefield from rfl, pooled_view, taps]
  have choice : Spec.played own state = .activate land.number (tapAbility color) [] none := by
    have chosen := choice_wanted (own := own) (state := state)
      ⟨_, legal, by rw [wanted]; exact decide_eq_true rfl⟩
    rw [wanted] at chosen
    exact of_decide_eq_true chosen.2
  -- What the use leaves.
  let tapped : Permanent := { land with tapped := true }
  let me : Player := { state.player state.acting with
    battlefield := before ++ tapped :: behind
    pool := Color.sorted ([color] ++ (state.player state.acting).pool)
    graveyard := (state.player state.acting).graveyard ++ [] }
  let used : State := state.update state.acting fun _ => me
  let next : State := { used with stage := .priority false }
  have shape : next.turn = state.turn ∧ next.phase = state.phase ∧
      next.active = state.active ∧ next.acting = state.acting ∧ next.stack = state.stack ∧
      next.number = state.number ∧ next.player next.acting = me ∧
      next.player state.acting.other = state.player state.acting.other := by
    simp only [next, used]
    cases side : state.acting <;> simp [State.update, State.player, Side.other, side]
  obtain ⟨_, phased, activated, acting, stacked, numbered, mine, theirs⟩ := shape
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
      · exact old land suits.1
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
  have applied : state.apply (.activate land.number (tapAbility color) [] none) = .next next := by
    have use : useAbility (state.player state.acting).battlefield
          (state.player state.acting).pool land.number (tapAbility color) []
        = some ⟨before ++ tapped :: behind, [], Color.sorted
            ([color] ++ (state.player state.acting).pool)⟩ := by
      have set : (state.player state.acting).battlefield.set
            (place (state.player state.acting).battlefield land.number) tapped
          = before ++ tapped :: behind := by
        rw [at_, split, List.set_append_right _ _ (Nat.le_refl _)]
        simp
      simp only [useAbility, found, paid, Option.bind_eq_bind, Option.bind_some,
        List.find?_cons, decide_true]
      show some (Used.mk _ _ _) = _
      rw [← set]
      rfl
    have replaced : (state.update state.acting fun player => { player with
          battlefield := before ++ tapped :: behind
          graveyard := player.graveyard ++ []
          pool := Color.sorted ([color] ++ (state.player state.acting).pool) }) = used := by
      simp only [used, me]
      cases side : state.acting <;> rfl
    simp only [State.apply, found, use]
    rw [replaced, State.grant_quiet alive settled]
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
      ⟨false, rfl⟩, stacked.trans ready.stack, alive, settled, ?_, ?_, ?_, ?_, ?_⟩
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
    · rw [mine, acting, theirs]
      show ∀ card ∈ (state.player state.acting).hand
        ++ (before ++ tapped :: behind).map (·.card), _
      rw [cards]
      exact ready.harmless
  have pooled : me.pool.Perm (color :: (state.player state.acting).pool) := sorted_same _
  have less : (untappedLands (state.player state.acting).battlefield).Perm
      (land :: untappedLands me.battlefield) := by
    show (untappedLands (state.player state.acting).battlefield).Perm
      (land :: untappedLands (before ++ tapped :: behind))
    rw [split]
    exact untappedLands_tap before behind land (split ▸ among)
  -- What is still wanted, once the mana is in the pool.
  have colored : (still card.cost me.pool).colored
      = (still card.cost (state.player state.acting).pool).colored.erase color := by
    show me.pool.foldl List.erase card.cost.colored
      = ((state.player state.acting).pool.foldl List.erase card.cost.colored).erase color
    rw [erased_listing
        (pooled.trans (List.perm_append_singleton color (state.player state.acting).pool).symm),
      List.foldl_append]
    rfl
  have length : me.pool.length = (state.player state.acting).pool.length + 1 := pooled.length_eq
  have generic : (still card.cost me.pool).generic
      = if (still card.cost (state.player state.acting).pool).colored = []
        then (still card.cost (state.player state.acting).pool).generic - 1
        else (still card.cost (state.player state.acting).pool).generic := by
    have now : (still card.cost me.pool).generic
        = card.cost.generic - (((state.player state.acting).pool.length + 1)
          - (card.cost.colored.length
            - ((still card.cost (state.player state.acting).pool).colored.erase color).length)) := by
      rw [← colored, ← length]
      rfl
    have was : (still card.cost (state.player state.acting).pool).generic
        = card.cost.generic - ((state.player state.acting).pool.length - (card.cost.colored.length
          - (still card.cost (state.player state.acting).pool).colored.length)) := rfl
    have shorter : (still card.cost (state.player state.acting).pool).colored.length
        ≤ card.cost.colored.length := by
      have : ∀ pool colored : List Color,
          (pool.foldl List.erase colored).length ≤ colored.length := by
        intro pool
        induction pool with
        | nil => exact fun _ => Nat.le_refl _
        | cons other pool ih => exact fun _ => Nat.le_trans (ih _) List.length_erase_le
      exact this _ _
    rw [now]
    cases letters : (still card.cost (state.player state.acting).pool).colored with
    | nil =>
      rw [letters] at was
      simp only [ite_true, List.erase_nil, List.length_nil, Nat.sub_zero] at was ⊢
      have := part
      simp only [ManaCost.total, letters, List.length_nil] at this wanting
      omega
    | cons letter others =>
      have := head letter others letters
      subst this
      rw [letters] at was shorter
      simp only [reduceCtorEq, ite_false, List.erase_cons_head, List.length_cons] at was shorter ⊢
      have := part
      simp only [ManaCost.total, letters, List.length_cons] at this
      omega
  have one : (still card.cost me.pool).total + 1
      = (still card.cost (state.player state.acting).pool).total := by
    simp only [ManaCost.total, generic, colored]
    cases letters : (still card.cost (state.player state.acting).pool).colored with
    | nil =>
      simp only [ite_true, List.erase_nil, List.length_nil, ManaCost.total, letters] at wanting ⊢
      omega
    | cons letter others =>
      have := head letter others letters
      subst this
      simp only [reduceCtorEq, ite_false, List.erase_cons_head, List.length_cons]
      omega
  have now : payable ⟨(still card.cost me.pool).generic + (combined rest).generic,
      (still card.cost me.pool).colored ++ (combined rest).colored⟩
      (sources (untappedLands me.battlefield)) = true := by
    rw [generic, colored]
    have erased : (sources ((untappedLands (state.player state.acting).battlefield).erase
        land)).Perm (sources (untappedLands me.battlefield)) := by
      have := less.erase land
      rw [List.erase_cons_head] at this
      exact this.map _
    exact (payable_perm rfl .rfl erased) ▸ after
  have same : chosen .nothing next.view = card :: rest := by
    have views : next.view.battlefield = me.battlefield ∧ next.view.pool = me.pool ∧
        next.view.hand = state.view.hand := by
      refine ⟨?_, ?_, ?_⟩
      · exact (congrArg Player.battlefield mine :)
      · exact (congrArg Player.pool mine :)
      · exact (congrArg Player.hand mine :)
    have picked : pick (available state.view.battlefield state.view.pool) .nothing []
        ((creatureCards state.view).mergeSort castsFirst) = card :: rest :=
      ready.chosen_eq.symm.trans first
    have cards : creatureCards next.view = creatureCards state.view := by
      unfold creatureCards
      rw [views.2.2]
    rw [ready'.chosen_eq, views.1, views.2.1, cards]
    have weaker : ∀ cost, payable cost (available me.battlefield me.pool) = true →
        payable cost (available state.view.battlefield state.view.pool) = true := by
      intro cost could
      have narrow : (available me.battlefield me.pool).Perm
          ([color] :: ((state.player state.acting).pool.map ([·])
            ++ sources (untappedLands me.battlefield))) :=
        (pooled.map _).append_right _
      have wide : (available state.view.battlefield state.view.pool).Perm
          (land.card.taps :: ((state.player state.acting).pool.map ([·])
            ++ sources (untappedLands me.battlefield))) :=
        ((less.map _).append_left _).trans List.perm_middle
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp could
      refine (payable_iff _ _).mpr ⟨?_, ((given.perm narrow).wider (wide := land.card.taps)
        (fun c member => List.mem_singleton.mp member ▸ gives)).perm wide.symm⟩
      rw [wide.length_eq]
      rw [narrow.length_eq] at enough
      exact enough
    refine (pick_same weaker _ [] ?_).trans picked
    rw [picked, List.nil_append]
    obtain ⟨enough, given⟩ := (payable_iff _ _).mp now
    refine (payable_iff _ _).mpr ⟨?_, ?_⟩
    · have size : (combined (card :: rest)).total = card.cost.total + (combined rest).total := by
        simp only [combined, ManaCost.total, List.map_cons, List.sum_cons, List.flatMap_cons,
          List.length_append]
        omega
      rw [size, show (available me.battlefield me.pool).length
          = me.pool.length + (sources (untappedLands me.battlefield)).length by
        simp [available], length]
      simp only [ManaCost.total, List.length_append] at enough one part ⊢
      omega
    · exact Given.pooled (colored := card.cost.colored) (others := (combined rest).colored) _ given
  refine ⟨land.number, tapAbility color, next, choice, applied, ready', same, ?_⟩
  rw [mine]
  exact ⟨rfl, rfl, rfl, length, one, now⟩

/-! ## Casting -/

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: with its mana made the first creature chosen is cast, it resolves, and the rest are still
chosen. -/
theorem casts_creature {own : List Card} {state : State} {card : Card} {rest : List Card}
    (ready : Ready state) (first : chosen .nothing state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none)
    (part : (state.player state.acting).pool.length = card.cost.total)
    (made : still card.cost (state.player state.acting).pool = ⟨0, []⟩)
    (can : payable (combined rest)
      (sources (untappedLands (state.player state.acting).battlefield)) = true) :
    ∃ spent put passed next,
      Spec.played own state = .cast card spent none ∧
      state.apply (.cast card spent none) = .next put ∧ Spec.played own put = .pass ∧
      put.apply .pass = .next passed ∧ passed.apply .pass = .next next ∧ Ready next ∧
      chosen .nothing next.view = rest ∧ (next.player next.acting).pool = [] ∧
      (next.player next.acting).hand = (state.player state.acting).hand.erase card ∧
      (next.player next.acting).battlefield
        = (state.player state.acting).battlefield ++ [.entering state.number card] ∧
      (next.player next.acting).landsPlayed = (state.player state.acting).landsPlayed ∧
      (next.player next.acting).allowance = (state.player state.acting).allowance := by
  have picked : pick (available state.view.battlefield state.view.pool) .nothing []
      ((creatureCards state.view).mergeSort castsFirst) = card :: rest :=
    ready.chosen_eq.symm.trans first
  have held : card ∈ (state.player state.acting).hand ∧ card.isCreature = true := by
    obtain ⟨before, after, sorted, _⟩ := pick_cons picked
    have member : card ∈ (creatureCards state.view).mergeSort castsFirst := by
      simp [sorted]
    exact List.mem_filter.mp (List.mem_mergeSort.mp member)
  have notLand : card.isLand = false := by
    have creature := held.2
    unfold Card.isCreature at creature
    unfold Card.isLand
    cases kind : card.kind <;> simp [kind] at creature ⊢
  have letters : ∀ color, card.cost.colored.count color
      ≤ (state.player state.acting).pool.count color := by
    intro color
    have none : (state.player state.acting).pool.foldl List.erase card.cost.colored = [] :=
      congrArg ManaCost.colored made
    have := count_erased color (state.player state.acting).pool card.cost.colored
    rw [none, List.count_nil] at this
    omega
  obtain ⟨listed, among, _⟩ := spends_complete (cost := card.cost)
    (pool := (state.player state.acting).pool) (spent := (state.player state.acting).pool)
    ⟨⟨[], by simp⟩, part, letters⟩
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
    refine List.mem_map.mpr ⟨⟨none, listed.foldl List.erase (state.player state.acting).pool,
      listed⟩, ?_, rfl⟩
    simp only [pay, Card.castCost, payFrom, Component.pay, List.mem_flatMap, List.mem_map,
      List.mem_singleton]
    exact ⟨_, ⟨listed, among, rfl⟩, by simp⟩
  have wanted : aim own .nothing state.view state.moves = .perform (.spell card none) := by
    rw [ready.aim first noLand]
    unfold toward
    rw [show (Use.spell card none).cost = card.cost from rfl,
      show state.view.pool = (state.player state.acting).pool from rfl, made]
    rfl
  have next : ∀ move, (aim own .nothing state.view state.moves).is move = true →
      ∃ spent, move = .cast card spent none := by
    intro move suits
    rw [wanted] at suits
    cases move <;> simp [Aim.is] at suits
    obtain ⟨rfl, rfl⟩ := suits
    exact ⟨_, rfl⟩
  have chosen_move := choice_wanted (own := own) (state := state)
    ⟨_, legal, by rw [wanted]; simp [Aim.is]⟩
  obtain ⟨spent, choice⟩ := next _ chosen_move.2
  have member : .cast card spent none ∈ state.moves := choice ▸ chosen_move.1
  obtain ⟨_, _, _, casting⟩ := State.cast_mem member
  obtain ⟨_, _, same, spending, _⟩ := State.casts_shape casting
  cases same
  obtain ⟨⟨left, within⟩, size, _⟩ := mem_spends_sound spending
  have empty : left = [] := by
    have := within.length_eq
    rw [List.length_append, size, part] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst empty
  have drained : spent.foldl List.erase (state.player state.acting).pool = [] :=
    (erased_perm within).eq_nil
  -- The cast, the two passes and the creature arriving.
  let me : Player := { state.player state.acting with
    hand := (state.player state.acting).hand.erase card, pool := [] }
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
      changed.life = (state.player state.acting).life →
      let after := state.update state.acting fun _ => changed
      Spec.Settled after ∧ after.a.life ≠ 0 ∧ after.b.life ≠ 0 := by
    intro changed fine life after
    have alive := ready.alive
    refine ⟨fun permanent inside => ?_, ?_⟩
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
  have stillCast := quiet me old rfl
  have fresh : (Permanent.entering state.number card).dies = false := by
    have sturdy := ready.sturdy card held.1 held.2
    simp [Permanent.dies, Permanent.entering, Permanent.toughness, sturdy]
  have new : ∀ p ∈ arrived.battlefield, p.dies = false := by
    intro p inside
    rcases List.mem_append.mp inside with early | late
    · exact old p early
    · rw [List.mem_singleton] at late
      exact late ▸ fresh
  have stillArrived := quiet arrived new rfl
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
      simp only [cast, me, ← drained]
      cases side : state.acting <;> rfl
    simp only [State.apply]
    rw [replaced, ready.stack]
    rw [State.grant_quiet (state := { cast with stack := [.spell state.acting card none] })
      stillCast.2 stillCast.1]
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
    rw [State.grant_quiet (state := put) stillCast.2 stillCast.1, putActing]
  have resolved : ({ passed with stack := [] } : State).resolve (.spell state.acting card none)
      = { entered with
          number := state.number + 1, stack := [], acting := state.acting.other,
          stage := .priority true } := by
    unfold State.resolve
    simp only [held.2, ↓reduceIte, entered, arrived, passed, put, cast, ← ready.stack]
    cases side : state.acting <;> simp [State.update, ready.stack, side, me, State.player]
  have second_pass : passed.apply .pass = .next done := by
    show (({ passed with stack := [] } : State).resolve (.spell state.acting card none)).grant
      passed.active false = _
    rw [resolved, show passed.active = state.active from castActive,
      State.grant_quiet (state := { entered with
        number := state.number + 1, stack := [], acting := state.acting.other,
        stage := .priority true }) stillArrived.2 stillArrived.1]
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
      doneStack.trans ready.stack, stillArrived.2, stillArrived.1, ?_, ?_, ?_, ?_, ?_⟩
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
  have views : done.view.battlefield = arrived.battlefield ∧ done.view.pool = [] ∧
      done.view.hand = (state.player state.acting).hand.erase card :=
    ⟨congrArg Player.battlefield mine, congrArg Player.pool mine, congrArg Player.hand mine⟩
  -- The lands are as they were: a creature has joined them.
  have lands : untappedLands arrived.battlefield
      = untappedLands (state.player state.acting).battlefield := by
    show untappedLands ((state.player state.acting).battlefield
      ++ [.entering state.number card]) = _
    simp [untappedLands, List.filter_append, Permanent.entering, notLand]
  have same : chosen .nothing done.view = rest := by
    obtain ⟨before, after, sorted, none, _, kept⟩ := pick_cons picked
    have before_view : available state.view.battlefield state.view.pool
        = (state.player state.acting).pool.map ([·])
          ++ sources (untappedLands (state.player state.acting).battlefield) := rfl
    have weaker : ∀ cost, payable cost
          (sources (untappedLands (state.player state.acting).battlefield)) = true →
        payable cost (available state.view.battlefield state.view.pool) = true := by
      intro cost could
      rw [before_view]
      exact payable_more List.perm_append_comm could
    have absent : card ∉ before := fun member => by
      have paid : payable (combined [card])
          (available state.view.battlefield state.view.pool) = true := by
        have all := pick_payable (available state.view.battlefield state.view.pool) []
          (cards := (creatureCards state.view).mergeSort castsFirst)
          (by simp [payable, combined, ManaCost.total, covers])
        rw [picked, List.nil_append] at all
        exact payable_prefix (first := [card]) all
      rw [none card member] at paid
      cases paid
    have still_not : ∀ other ∈ before, payable (combined [other])
        (sources (untappedLands (state.player state.acting).battlefield)) = false :=
      fun other member => Bool.eq_false_iff.mpr fun could => by
        have := weaker _ could
        rw [none other member] at this
        cases this
    have skipped : ∀ skip : List Card,
        (∀ other ∈ skip, payable (combined [other])
          (sources (untappedLands (state.player state.acting).battlefield)) = false) →
        pick (sources (untappedLands (state.player state.acting).battlefield)) .nothing []
            (skip ++ after)
          = pick (sources (untappedLands (state.player state.acting).battlefield)) .nothing []
            after := by
      intro skip
      induction skip with
      | nil => exact fun _ => rfl
      | cons other skip ih =>
        intro no
        rw [List.cons_append, pick, ManaCost.add_nothing, List.nil_append,
          ite_eq_right (by simp [no other (by simp)])]
        exact ih fun x member => no x (List.mem_cons_of_mem _ member)
    have cards : creatureCards done.view
        = ((state.player state.acting).hand.erase card).filter Card.isCreature := by
      unfold creatureCards
      rw [views.2.2]
    rw [ready'.chosen_eq, views.1, views.2.1, cards, available, lands, List.map_nil,
      List.nil_append, sorted_erase held.1 held.2 ready.names,
      show (state.player state.acting).hand.filter Card.isCreature
        = creatureCards state.view from rfl, sorted,
      List.erase_append_right _ absent, List.erase_cons_head, skipped before still_not, kept]
    refine (pick_after (spent := (state.player state.acting).pool.map ([·])) .rfl
      (by simpa using part) ?_ after []
      (by rw [List.nil_append, ← before_view, ← kept]; exact can)).symm
    have none_left : (state.player state.acting).pool.foldl List.erase card.cost.colored = [] :=
      congrArg ManaCost.colored made
    have := Given.pooled (state.player state.acting).pool (colored := card.cost.colored)
      (others := []) (lands := []) (by rw [none_left]; exact .none _)
    simpa using this
  refine ⟨spent, put, passed, done, choice, applied, idle, first_pass, second_pass, ready',
    same, ?_⟩
  rw [mine]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## A land between two creatures -/

/-- Spec: chapter 6, "6. Creatures"; MANA-1.3.
Why: when everything held can be paid together, everything is chosen. -/
theorem pick_all {mana : List (List Color)} (cards before : List Card)
    (can : payable (combined (before ++ cards)) mana = true) :
    pick mana .nothing before cards = cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons card cards ih =>
    have all : payable (combined ((before ++ [card]) ++ cards)) mana = true := by simpa using can
    rw [pick, ManaCost.add_nothing, ite_eq_left (payable_prefix all), ih _ all]

/-- No land that could be played would be. -/
def Dry (state : State) : Prop :=
  ∀ card ∈ (state.player state.acting).hand, card.isLand = true →
    (Move.land card).playsSource = true →
      (state.player state.acting).allowance ≤ (state.player state.acting).landsPlayed

/-- Spec: MANA-1.3.
Why: a land played later cannot change what is chosen: either every creature held is chosen
already, or there is no land to play. -/
def Steady (state : State) : Prop :=
  chosen .nothing state.view = (creatureCards state.view).mergeSort castsFirst ∨ Dry state

/-- Spec: MANA-1.3, "starting from an empty pool".
Why: when no land is played at the start, the choice is one a later land leaves alone. -/
theorem Ready.steady {own : List Card} {state : State} (ready : Ready state)
    (noLand : landMove own state.view state.moves = none)
    (drained : (state.player state.acting).pool = []) : Steady state := by
  by_cases want : wanted own state.view = true
  · refine .inr fun card held isLand source => Nat.le_of_not_lt fun more => ?_
    have legal : .land card ∈ state.moves := by
      obtain ⟨passed, now⟩ := ready.priority
      unfold State.moves
      rw [now]
      exact State.mem_priorityMoves.mpr
        (.inl ⟨card, rfl, ready.own, by rw [ready.phase]; rfl, ready.stack, more, held, isLand⟩)
    unfold landMove at noLand
    rw [ite_eq_left (by rw [show state.view.pool = [] from drained, want]; rfl),
      List.head?_eq_none_iff] at noLand
    have among : Move.land card ∈ (state.moves.filter Move.playsSource).mergeSort
        (betterLand (creatureCards state.view) (sources (untappedLands state.view.battlefield))) :=
      List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨legal, source⟩)
    rw [noLand] at among
    cases among
  · refine .inl ?_
    have phase : state.view.phase = .secondMain := ready.phase
    have together : payable (combined (creatureCards state.view))
        (sources (untappedLands state.view.battlefield)) = true := by
      simp [wanted, phase, Phase.isMain] at want
      exact want.2
    have sorted := (List.mergeSort_perm (creatureCards state.view) castsFirst).symm
    have available : available state.view.battlefield state.view.pool
        = sources (untappedLands state.view.battlefield) := by
      rw [show state.view.pool = [] from drained]
      rfl
    rw [ready.chosen_eq, available]
    refine pick_all _ [] ?_
    rw [List.nil_append, ← payable_perm (first := combined (creatureCards state.view))
      (second := combined ((creatureCards state.view).mergeSort castsFirst))
      (sorted.map _).sum_nat (sorted.flatMap_right _) .rfl]
    exact together

/-- Spec: chapter 6, "4. Land"; MANA-1.3.
Why: whatever lands the strategy plays before going on, the same creatures are chosen, the pool is
as it was, and what could be paid still can. -/
theorem lands_first {own : List Card} {need : ManaCost} {cards : List Card} {state : State}
    (ready : Ready state) (first : chosen .nothing state.view = cards) (steady : Steady state)
    (can : payable need (sources (untappedLands (state.player state.acting).battlefield)) = true) :
    ∃ next, (∀ later, Spec.Casts own next later → Spec.Casts own state later) ∧ Ready next ∧
      chosen .nothing next.view = cards ∧ landMove own next.view next.moves = none ∧
      (next.player next.acting).pool = (state.player state.acting).pool ∧ Steady next ∧
      payable need (sources (untappedLands (next.player next.acting).battlefield)) = true := by
  generalize size : (state.player state.acting).hand.length = count
  induction count using Nat.strongRecOn generalizing state with
  | ind count ih =>
    cases land : landMove own state.view state.moves with
    | none => exact ⟨state, fun _ casts => casts, ready, first, land, rfl, steady, can⟩
    | some move =>
      obtain ⟨empty, choice, card, rfl, legal, source⟩ := ready.plays land
      obtain ⟨_, _, _, _, more, held, isLand⟩ := State.land_mem legal
      have all : chosen .nothing state.view = (creatureCards state.view).mergeSort castsFirst :=
        steady.resolve_right fun dry => Nat.not_lt.mpr (dry card held isLand source) more
      have notCreature : card.isCreature = false := by
        unfold Card.isLand at isLand
        unfold Card.isCreature
        cases kind : card.kind <;> simp [kind] at isLand ⊢
      let me : Player := { state.player state.acting with
        hand := (state.player state.acting).hand.erase card
        battlefield := (state.player state.acting).battlefield ++ [.entering state.number card]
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
      have applied : state.apply (.land card) = .next next := by
        have alive : (state.update state.acting fun _ => me).a.life ≠ 0 ∧
            (state.update state.acting fun _ => me).b.life ≠ 0 := quiet.2
        have settled : Spec.Settled (state.update state.acting fun _ => me) := quiet.1
        have replaced : (state.update state.acting fun player => { player with
              hand := player.hand.erase card
              battlefield := player.battlefield ++ [.entering state.number card]
              landsPlayed := player.landsPlayed + 1 })
            = state.update state.acting fun _ => me := by
          simp only [me]
          cases side : state.acting <;> rfl
        have same : (state.update state.acting fun _ => me).acting = state.acting := acting
        simp only [State.apply]
        rw [replaced,
          State.grant_quiet (state := { state.update state.acting fun _ => me with
            number := state.number + 1 }) alive settled]
        exact congrArg (fun side => Outcome.next { state.update state.acting (fun _ => me) with
          number := state.number + 1, acting := side, stage := .priority false }) same.symm
      have ready' : Ready next := by
        refine ⟨phase.trans ready.phase, acting.trans (ready.own.trans active.symm), ⟨false, rfl⟩,
          stack.trans ready.stack, quiet.2, quiet.1, ?_, ?_, ?_, ?_, ?_⟩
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
        · rw [mine, number]
          intro permanent inside
          rcases List.mem_append.mp inside with early | late
          · exact Nat.lt_succ_of_lt (ready.numbered _ early)
          · rw [List.mem_singleton] at late
            exact late ▸ Nat.lt_succ_self _
        · rw [mine]
          exact fun other inside => ready.sturdy other (List.mem_of_mem_erase inside)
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
      have wider : ∃ spare, (untappedLands me.battlefield).Perm
          (untappedLands (state.player state.acting).battlefield ++ spare) := by
        refine ⟨[Permanent.entering state.number card].filter fun permanent =>
          permanent.card.isLand && !permanent.card.taps.isEmpty && !permanent.tapped,
          (List.mergeSort_perm ..).trans ?_⟩
        simp only [me, List.filter_append]
        exact (List.mergeSort_perm ..).symm.append_right _
      obtain ⟨spare, wider⟩ := wider
      have monotone : ∀ cost, payable cost
            (sources (untappedLands (state.player state.acting).battlefield)) = true →
          payable cost (sources (untappedLands me.battlefield)) = true := fun cost could =>
        payable_more (spare := sources spare) (by simpa [sources] using wider.map _) could
      have creatures : creatureCards next.view = creatureCards state.view := by
        unfold creatureCards
        rw [views.2.2]
        show ((state.player state.acting).hand.erase card).filter Card.isCreature
          = (state.player state.acting).hand.filter Card.isCreature
        rw [← List.erase_filter, List.erase_of_not_mem]
        simp [notCreature]
      have still_all : chosen .nothing next.view
          = (creatureCards next.view).mergeSort castsFirst := by
        have before : payable (combined ((creatureCards state.view).mergeSort castsFirst))
            (available state.view.battlefield state.view.pool) = true := by
          have := pick_payable (available state.view.battlefield state.view.pool) []
            (cards := (creatureCards state.view).mergeSort castsFirst)
            (by simp [payable, combined, ManaCost.total, covers])
          rwa [← ready.chosen_eq, all, List.nil_append] at this
        rw [ready'.chosen_eq, creatures, views.1, views.2.1]
        refine pick_all _ [] (payable_more (spare := sources spare) ?_ before)
        have := (wider.map (·.card.taps)).append_left
          ((state.player state.acting).pool.map ([·]))
        rw [List.map_append, ← List.append_assoc] at this
        exact this
      obtain ⟨last, onward, ready'', same, none, pool, steady', can'⟩ :=
        ih (next.player next.acting).hand.length
          (by
            rw [mine, ← size]
            show ((state.player state.acting).hand.erase card).length
              < (state.player state.acting).hand.length
            have := List.length_pos_of_mem held
            rw [List.length_erase_of_mem held]
            omega)
          ready' (still_all.trans (creatures ▸ all.symm.trans first)) (.inl still_all)
          (by rw [mine]; exact monotone _ can) rfl
      exact ⟨last, fun later casts => .land empty choice applied (onward later casts), ready'', same,
        none, pool.trans (by rw [mine]), steady', can'⟩

end Mtg
