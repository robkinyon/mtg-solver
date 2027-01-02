import Mtg.Spec
import Mtg.TurnLemmas

/-! Facts about what a move keeps and what it changes, and what stays true from the deal on.
Checked by Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

/-! ## Players -/

/-- The cards of one player that are not on the stack. -/
noncomputable def Player.cards (player : Player) : List Card :=
  player.library.cards ++ player.hand ++ player.graveyard ++ player.battlefield.map (·.card)

/-- Spec: DECK-3.1.
Why: the arriving card is accounted for. -/
theorem Player.enter_cards (p : Player) (n : Nat) (card : Card) :
    (p.enter n card).cards.Perm (card :: p.cards) := by
  simp only [Player.cards, Player.enter, List.map_append, List.map_cons, List.map_nil,
    Permanent.entering, ← List.append_assoc]
  exact List.perm_append_singleton _ _

/-- The cards of one side that are on the stack. -/
noncomputable def stackCards (stack : List Object) (side : Side) : List Card :=
  stack.filterMap fun
    | .spell controller card _ => if controller = side then some card else none
    | .ability .. => none

/-- Spec: chapter 6, "a permanent is named by its number".
Why: numbers that are the same are among themselves. -/
theorem _root_.List.Sublist.of_eq {α : Type} {first second : List α} (same : first = second) :
    first.Sublist second := same ▸ .refl _

/-- Only battlefield, graveyard and life may change. No card is gained or lost. -/
structure Kept (before after : Player) : Prop where
  pool : after.pool = before.pool
  hand : after.hand = before.hand
  library : after.library = before.library
  allowance : after.allowance = before.allowance
  landsPlayed : after.landsPlayed = before.landsPlayed
  cards : after.cards.Perm before.cards
  numbers : (after.battlefield.map (·.number)).Sublist (before.battlefield.map (·.number))

/-- Spec: DECK-3.1.
Why: a change that changes nothing keeps everything. -/
theorem Kept.refl (player : Player) : Kept player player :=
  ⟨rfl, rfl, rfl, rfl, rfl, .rfl, .refl _⟩

/-- Spec: DECK-3.1.
Why: two changes that keep keep. -/
theorem Kept.trans {first second third : Player} (one : Kept first second)
    (two : Kept second third) : Kept first third :=
  ⟨two.pool.trans one.pool, two.hand.trans one.hand, two.library.trans one.library,
    two.allowance.trans one.allowance, two.landsPlayed.trans one.landsPlayed,
    two.cards.trans one.cards, two.numbers.trans one.numbers⟩

/-- Spec: DECK-3.1.
Why: a change to permanents that leaves their cards leaves the player's. -/
theorem Kept.permanents (player : Player) (change : Permanent → Permanent)
    (same : ∀ permanent, (change permanent).card = permanent.card)
    (named : ∀ permanent, (change permanent).number = permanent.number) :
    Kept player { player with battlefield := player.battlefield.map change } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, .of_eq ?_, .of_eq ?_⟩
  · simp only [Player.cards, List.map_map, Function.comp_def, same]
  · simp only [List.map_map, Function.comp_def, named]

/-- Spec: DECK-3.1, "library, hand, spells on the stack, permanents and graveyard".
Why: state-based actions move cards from the battlefield to the graveyard. -/
theorem Kept.sweep (player : Player) : Kept player player.sweep := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, List.filter_sublist.map _⟩
  simp only [Player.cards, Player.sweep, List.append_assoc]
  refine .append_left _ (.append_left _ (.append_left _ ?_))
  rw [← List.map_append]
  exact (List.filter_append_perm Permanent.dies player.battlefield).map _

/-- Spec: DECK-3.1.
Why: so does the legend rule. -/
theorem Kept.keep (player : Player) (number : Nat) : Kept player (player.keep number) := by
  unfold Player.keep
  split
  · exact .refl _
  rename_i kept found
  obtain ⟨front, back, split, at_, _⟩ := lookup_split found
  have taken : player.battlefield.take (place player.battlefield number) = front := by
    rw [at_, split, List.take_left]
  have dropped : player.battlefield.drop (place player.battlefield number + 1) = back := by
    rw [at_, split, List.drop_append]
    simp [List.drop_of_length_le]
  simp only [taken, dropped]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [Player.cards, List.append_assoc]
    refine .append_left _ (.append_left _ (.append_left _ ?_))
    rw [← List.map_append]
    refine .map _ ?_
    rw [split]
    have one := List.filter_append_perm (fun p : Permanent => decide (p.card ≠ kept.card)) front
    have two := List.filter_append_perm (fun p : Permanent => decide (p.card ≠ kept.card)) back
    generalize (fun p : Permanent => decide (p.card ≠ kept.card)) = other at one two ⊢
    refine .trans ?_ (one.append (two.cons kept))
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons]
    omega
  · rw [split]
    exact ((List.filter_sublist).append (List.filter_sublist.cons_cons _)).map _

/-- Spec: KEY-1.10.
Why: taking cards off a battlefield makes no legend shared. -/
theorem Player.conflicted_sublist {first second : Player}
    (fewer : (first.battlefield.map (·.card)).Sublist (second.battlefield.map (·.card)))
    (clean : second.conflicted = false) : first.conflicted = false := by
  simp only [Player.conflicted, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    not_and] at clean ⊢
  intro card member legendary many
  exact clean card (fewer.subset member) legendary (Nat.lt_of_lt_of_le many (fewer.count_le card))

/-- Spec: KEY-1.10.
Why: using an ability brings no card in. -/
theorem useAbility_cards {battlefield : List Permanent} {pool : List Color} {number : Nat}
    {ability : Ability} {spent : List Color} {used : Used}
    (done : useAbility battlefield pool number ability spent = some used) :
    (used.battlefield.map (·.card)).Sublist (battlefield.map (·.card)) := by
  obtain ⟨front, permanent, back, paid, split, _, among, _, _, cases⟩ := useAbility_some done
  rw [split]
  rcases cases with ⟨_, changed, _⟩ | ⟨now, source, changed, _⟩
  · rw [changed]
    exact ((List.sublist_cons_self ..).append_left _).map _
  · have same : now.card = permanent.card := by
      obtain ⟨_, _, _, _, _, _, _, shape⟩ := payFrom_parts _ _ _ among
      rw [source] at shape
      split at shape
      · cases shape
      · split at shape <;> (cases shape; rfl)
    rw [changed]
    exact .of_eq (by simp [same])

/-- Spec: DECK-3.1.
Why: destroying and sacrificing do the same for one permanent. -/
theorem cards_bury (player : Player) {number : Nat} {permanent : Permanent}
    (found : lookup player.battlefield number = some permanent) :
    (player.library.cards ++ player.hand ++ (player.graveyard ++ [permanent.card])
      ++ (player.battlefield.eraseIdx (place player.battlefield number)).map (·.card)).Perm
      player.cards := by
  obtain ⟨before, after, split, at_, _⟩ := lookup_split found
  have erased : player.battlefield.eraseIdx (place player.battlefield number)
      = before ++ after := by
    rw [at_, split, List.eraseIdx_append_of_length_le (Nat.le_refl _)]
    simp
  rw [erased]
  simp only [Player.cards, List.append_assoc]
  refine .append_left _ (.append_left _ (.append_left _ ?_))
  conv => rhs; rw [split]
  simp only [List.map_append, List.map_cons, List.singleton_append]
  exact List.perm_middle.symm

/-- Spec: DECK-3.1.
Why: the same, for a destroy effect. -/
theorem Kept.bury (player : Player) (number : Nat) : Kept player (player.bury number) := by
  unfold Player.bury
  split
  · exact .refl _
  · rename_i permanent found
    exact ⟨rfl, rfl, rfl, rfl, rfl, cards_bury player found,
      (List.eraseIdx_sublist ..).map _⟩

/-! ## The state -/

/-- Spec: chapter 6, "two players".
Why: what changing one side does to each. -/
theorem State.update_player (state : State) (side other : Side) (change : Player → Player) :
    (state.update side change).player other
      = if other = side then change (state.player side) else state.player other := by
  cases side <;> cases other <;> rfl

/-- Spec: chapter 6, the same.
Why: changing a player changes nothing else. -/
theorem State.update_rest (state : State) (side : Side) (change : Player → Player) :
    let after := state.update side change
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.active = state.active ∧
      after.acting = state.acting ∧ after.stage = state.stage ∧ after.stack = state.stack ∧
      after.blocks = state.blocks ∧ after.assigned = state.assigned ∧
      after.attackers = state.attackers ∧ after.number = state.number := by
  cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Spec: KEY-1.10.
Why: with nobody to choose, neither player has two legends of a name. -/
theorem State.unconflicted {state : State} (none : state.chooser = none) (side : Side) :
    (state.player side).conflicted = false := by
  unfold State.chooser at none
  rw [List.find?_eq_none] at none
  have both : side = state.active ∨ side = state.active.other := by
    cases side <;> cases state.active <;> simp [Side.other]
  refine Bool.eq_false_iff.mpr (none side ?_)
  rcases both with h | h <;> simp [h]

/-- Spec: chapter 6, "state-based actions: each time a player would receive priority".
Why: everything giving priority does. -/
theorem State.grant_next {state next : State} {side : Side} {passed : Bool}
    (moved : state.grant side passed = .next next) :
    next.turn = state.turn ∧ next.phase = state.phase ∧ next.active = state.active ∧
      ((next.acting = side ∧ next.stage = .priority passed ∧
          ∀ s, (next.player s).conflicted = false) ∨ next.stage = .keeping side) ∧
      next.stack = state.stack ∧
      next.blocks = state.blocks ∧ next.assigned = state.assigned ∧
      next.attackers = state.attackers ∧ next.number = state.number ∧
      ∀ s, next.player s = (state.player s).sweep := by
  obtain ⟨_, _, rfl, shape, _⟩ := State.granted moved
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun s => by cases s <;> rfl⟩
  rcases shape with ⟨rfl, rfl, none⟩ | rfl
  · exact .inl ⟨rfl, rfl, fun s => State.unconflicted none s⟩
  · exact .inr rfl

/-- Spec: KEY-1.10.
Why: with no legend shared, priority goes where it was meant to. -/
theorem State.grant_priority {state next : State} {side : Side} {passed : Bool}
    (moved : state.grant side passed = .next next)
    (none : (state.both Player.sweep).chooser = none) :
    next.acting = side ∧ next.stage = .priority passed := by
  obtain ⟨_, _, rfl, shape, _⟩ := State.granted moved
  unfold State.grant at moved
  split at moved
  · cases moved
  split at moved
  · cases moved
  simp only [none, Outcome.next.injEq] at moved
  exact ⟨congrArg State.acting moved.symm, congrArg State.stage moved.symm⟩

/-- Spec: COMBAT-3.1.
Why: after state-based actions no creature is due to die. -/
theorem State.grant_settled {state next : State} {side : Side} {passed : Bool}
    (moved : state.grant side passed = .next next) : Spec.Settled next := by
  obtain ⟨_, _, rfl, _⟩ := State.granted moved
  intro permanent member
  have alive : ∀ player : Player, permanent ∈ player.sweep.battlefield → permanent.dies = false :=
    fun player inside => by simpa using (List.mem_filter.mp inside).2
  rcases List.mem_append.mp member with inside | inside
  · exact alive _ inside
  · exact alive _ inside

/-- Spec: chapter 6, "combat damage".
Why: dealing it marks damage and changes life, and nothing else. -/
theorem State.deal_next (state : State) :
    state.deal.turn = state.turn ∧ state.deal.phase = state.phase ∧
      state.deal.active = state.active ∧ state.deal.stack = state.stack ∧
      state.deal.blocks = state.blocks ∧ state.deal.assigned = [] ∧
      state.deal.attackers = state.attackers ∧ ∀ s, Kept (state.player s) (state.deal.player s) := by
  have shape : ∀ side, state.active = side →
      state.deal = { (state.update side
          (·.struck state.phase state.toAttacker (lifelinkGain state.attackerHits) 0)).update
            side.other (·.struck state.phase state.toBlocker (lifelinkGain state.blockerHits)
              (state.playerHits.map Prod.snd).sum) with assigned := [] } := by
    rintro side rfl
    rfl
  have rest : state.deal.turn = state.turn ∧ state.deal.phase = state.phase ∧
      state.deal.active = state.active ∧ state.deal.stack = state.stack ∧
      state.deal.blocks = state.blocks ∧ state.deal.assigned = [] ∧
      state.deal.attackers = state.attackers := by
    rw [shape _ rfl]
    cases side : state.active <;> exact ⟨rfl, rfl, side, rfl, rfl, rfl, rfl⟩
  refine ⟨rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, fun s => ?_⟩
  have struck : ∀ player : Player, ∀ damage gain loss, Kept player (player.struck state.phase damage gain loss) := by
    intro player damage gain loss
    have one := Kept.permanents player (fun p => p.mark state.phase (damage p)) (fun _ => rfl) (fun _ => rfl)
    exact ⟨one.pool, one.hand, one.library, one.allowance, one.landsPlayed,
      one.cards, one.numbers⟩
  have outside : ∀ s, state.deal.player s = ((state.update state.active
        (·.struck state.phase state.toAttacker (lifelinkGain state.attackerHits) 0)).update
          state.active.other (·.struck state.phase state.toBlocker (lifelinkGain state.blockerHits)
            (state.playerHits.map Prod.snd).sum)).player s := by
    intro s
    rw [shape _ rfl]
    cases s <;> rfl
  rw [outside, State.update_player, State.update_player, State.update_player]
  have differ : ∀ side : Side, side.other ≠ side := fun side => by cases side <;> nofun
  by_cases defends : s = state.active.other
  · subst defends
    rw [ite_eq_left rfl, ite_eq_right (differ _)]
    exact struck _ _ _ _
  · rw [ite_eq_right defends]
    by_cases attacks : s = state.active
    · subst attacks
      rw [ite_eq_left rfl]
      exact struck _ _ _ _
    · rw [ite_eq_right attacks]
      exact .refl _

/-! ## The end of a step -/

/-- What the end of a step or phase does. -/
structure Advanced (state next : State) : Prop where
  stack : next.stack = state.stack
  unpassed : next.stage ≠ .priority true
  turn : (next.turn = state.turn ∧ next.active = state.active ∧
        next.phase = Spec.following state ∧ state.phase ≠ .cleanup) ∨
      (next.turn = state.turn + 1 ∧ next.active = state.active.other ∧
        (next.acting = next.active ∨ next.stage = .keeping next.active) ∧
        next.phase = .upkeep ∧ (state.phase = .ending ∨ state.phase = .cleanup))
  pool : ∀ s, (next.player s).pool = []
  allowance : ∀ s, (next.player s).allowance = (state.player s).allowance
  landsPlayed : next.turn = state.turn →
    ∀ s, (next.player s).landsPlayed = (state.player s).landsPlayed
  cards : ∀ s, (next.player s).cards.Perm (state.player s).cards
  library : ¬(state.phase = .upkeep ∧ next.phase = .draw ∧ 1 < state.turn) →
    ∀ s, (next.player s).library = (state.player s).library
  drawn : state.phase = .upkeep → next.phase = .draw → 1 < state.turn →
    ∃ card, (state.player state.active).library.cards
        = card :: (next.player state.active).library.cards ∧
      (next.player state.active).hand = card :: (state.player state.active).hand
  hand : state.phase = .cleanup → ∀ s, (next.player s).hand = (state.player s).hand
  numbers : ∀ s, ((next.player s).battlefield.map (·.number)).Sublist
    ((state.player s).battlefield.map (·.number))

/-- Spec: chapter 6, "cleanup".
Why: what ending a turn does, from the end phase or after discards. -/
theorem State.finishTurn_advanced {state before next : State}
    (moved : state.finishTurn = .next next) (turn : state.turn = before.turn)
    (active : state.active = before.active) (stack : state.stack = before.stack)
    (from_ : before.phase = .ending ∨ before.phase = .cleanup)
    (kept : ∀ s, Kept { before.player s with pool := [] } { state.player s with pool := [] }) :
    Advanced before next := by
  unfold State.finishTurn at moved
  obtain ⟨turned, phased, activated, shape, stacked, _, _, _, _, players⟩ :=
    State.grant_next moved
  have each : ∀ s, (next.player s).pool = [] ∧ (next.player s).hand = (before.player s).hand ∧
      (next.player s).library = (before.player s).library ∧
      (next.player s).allowance = (before.player s).allowance ∧
      (next.player s).cards.Perm (before.player s).cards ∧
      ((next.player s).battlefield.map (·.number)).Sublist
        ((before.player s).battlefield.map (·.number)) := by
    intro s
    have healed : Kept (state.player s) (state.player s).heal :=
      Kept.permanents _ _ (fun _ => rfl) fun _ => rfl
    have entered : ∃ player : Player, next.player s = ({ player with pool := [] } : Player).sweep ∧
        player.hand = (state.player s).hand ∧ player.library = (state.player s).library ∧
        player.allowance = (state.player s).allowance ∧
        player.cards.Perm (state.player s).cards ∧
        (player.battlefield.map (·.number)).Sublist
          ((state.player s).battlefield.map (·.number)) := by
      rw [players]
      by_cases other : s = state.active.other
      · refine ⟨(state.player s).heal.untap, ?_, healed.hand, healed.library, healed.allowance,
          ?_, ?_⟩
        · subst other
          cases side : state.active <;>
            simp [State.enter, State.both, State.update, State.player, Side.other, side]
        · refine .trans (.of_eq ?_) healed.cards
          simp [Player.cards, Player.untap, Function.comp_def]
        · refine .trans (.of_eq ?_) healed.numbers
          simp [Player.untap, Function.comp_def]
      · refine ⟨(state.player s).heal, ?_, healed.hand, healed.library, healed.allowance,
          healed.cards, healed.numbers⟩
        revert other
        cases side : state.active <;> cases s <;>
          simp [State.enter, State.both, State.update, State.player, Side.other, side]
    obtain ⟨player, eq, hand, library, allowance, cards, numbers⟩ := entered
    have swept := Kept.sweep { player with pool := [] }
    have was := kept s
    rw [eq]
    refine ⟨swept.pool, ?_, ?_, ?_, ?_, ?_⟩
    · exact swept.hand.trans (hand.trans was.hand)
    · exact swept.library.trans (library.trans was.library)
    · exact swept.allowance.trans (allowance.trans was.allowance)
    · exact swept.cards.trans (cards.trans was.cards)
    · exact swept.numbers.trans (numbers.trans was.numbers)
  have number : next.turn = before.turn + 1 := by rw [turned, ← turn]; rfl
  have upkeep : next.phase = .upkeep := phased
  have whose : next.active = before.active.other := by rw [activated, ← active]; rfl
  refine ⟨?_, (by rcases shape with ⟨_, staged, _⟩ | staged <;> rw [staged] <;> nofun), .inr ⟨number, whose, ?_, upkeep, from_⟩,
    fun s => (each s).1, fun s => (each s).2.2.2.1,
    fun same => by omega, fun s => (each s).2.2.2.2.1, fun _ s => (each s).2.2.1,
    fun _ draw => (by rw [upkeep] at draw; cases draw), fun _ s => (each s).2.1,
    fun s => (each s).2.2.2.2.2⟩
  · rw [stacked, ← stack]
    cases side : state.active <;> rfl
  · rcases shape with ⟨acting, _⟩ | staged
    · exact .inl (by rw [acting, activated]; rfl)
    · exact .inr (by rw [staged, activated]; rfl)

/-- Spec: chapter 6, "turns".
Why: a step entered with no card drawn and no turn ended, waiting for the next move. -/
theorem State.entered_advanced {state after : State} (turn : after.turn = state.turn)
    (active : after.active = state.active) (phase : after.phase = Spec.following state)
    (stack : after.stack = state.stack) (unpassed : after.stage ≠ .priority true)
    (early : state.phase = .upkeep → state.turn ≤ 1) (during : state.phase ≠ .cleanup)
    (kept : ∀ s, Kept { state.player s with pool := [] } (after.player s)) :
    Advanced state after :=
  ⟨stack, unpassed, .inl ⟨turn, active, phase, during⟩, fun s => (kept s).pool,
    fun s => (kept s).allowance, fun _ s => (kept s).landsPlayed,
    fun s => (kept s).cards, fun _ s => (kept s).library,
    fun upkeep _ later => absurd (early upkeep) (Nat.not_le.mpr later), fun _ s => (kept s).hand,
    fun s => (kept s).numbers⟩

/-- Spec: chapter 6, the same.
Why: the same when priority is given, after state-based actions. -/
theorem State.granted_advanced {state before next : State} {side : Side}
    (moved : before.grant side false = .next next) (turn : before.turn = state.turn)
    (active : before.active = state.active) (phase : before.phase = Spec.following state)
    (stack : before.stack = state.stack) (early : state.phase = .upkeep → state.turn ≤ 1)
    (during : state.phase ≠ .cleanup)
    (kept : ∀ s, Kept { state.player s with pool := [] } (before.player s)) :
    Advanced state next := by
  obtain ⟨turned, phased, activated, shape, stacked, _, _, _, _, players⟩ :=
    State.grant_next moved
  refine State.entered_advanced (turned.trans turn) (activated.trans active)
    (phased.trans phase) (stacked.trans stack) (by rcases shape with ⟨_, staged, _⟩ | staged <;> rw [staged] <;> nofun) early during fun s => ?_
  rw [players]
  exact (kept s).trans (.sweep _)

/-- Spec: chapter 6, "every mana pool empties at the end of every step and phase".
Why: entering a step keeps everything but the pools. -/
theorem State.enter_player (state : State) (phase : Phase) (side : Side) :
    (state.enter phase).player side = { state.player side with pool := [] } := by
  cases side <;> rfl

/-- Spec: chapter 6, "turns".
Why: every way a step or phase ends, once. -/
theorem State.advance_advanced {state next : State} (moved : state.advance = .next next) :
    Advanced state next := by
  have entered : ∀ (phase : Phase) (s : Side),
      Kept { state.player s with pool := [] } ((state.enter phase).player s) := fun phase s => by
    rw [State.enter_player]
    exact .refl _
  by_cases cleanup : state.phase = .cleanup
  · unfold State.advance at moved
    rw [ite_eq_left cleanup] at moved
    exact State.finishTurn_advanced moved rfl rfl rfl (.inr cleanup) fun _ => .refl _
  have during := cleanup
  have granted : ∀ (phase : Phase) (side : Side),
      (state.enter phase).grant side false = .next next → phase = Spec.following state →
      (state.phase = .upkeep → state.turn ≤ 1) → Advanced state next :=
    fun phase side done follows early =>
      State.granted_advanced done rfl rfl follows rfl early during (entered phase)
  have awaited : ∀ (phase : Phase) (side : Side) (stage : Stage),
      (state.enter phase).await side stage = .next next → phase = Spec.following state →
      stage ≠ .priority true → state.phase ≠ .upkeep → Advanced state next := by
    intro phase side stage done follows unpassed other
    cases done
    exact State.entered_advanced rfl rfl follows rfl unpassed (fun upkeep => absurd upkeep other)
      during (entered phase)
  have damageStep : ∀ early, state.begin (.damage early) = .next next →
      Phase.damage early = Spec.following state → state.phase ≠ .upkeep → Advanced state next := by
    intro early step follows later
    simp only [State.begin] at step
    split at step
    · have dealt := State.deal_next (state.enter (.damage early))
      refine State.granted_advanced step dealt.1 dealt.2.2.1 (dealt.2.1.trans follows)
        dealt.2.2.2.1 (fun h => absurd h later) during fun s => ?_
      exact (entered (.damage early) s).trans (dealt.2.2.2.2.2.2.2 s)
    · exact awaited (.damage early) _ _ step follows nofun later
  have declared : (state.attackers.isEmpty = true) ↔ state.attackers = [] :=
    List.isEmpty_iff
  unfold State.advance at moved
  rw [ite_eq_right cleanup] at moved
  unfold State.following at moved
  cases now : state.phase <;> rw [now] at moved <;> simp only at moved
  case cleanup => exact absurd now cleanup
  case untap =>
    exact granted .upkeep _ moved (by simp [Spec.following, now]) (by simp [now])
  case upkeep =>
    simp only [State.begin] at moved
    split at moved
    · rename_i early
      exact granted .draw _ moved (by simp [Spec.following, now]) (fun _ => early)
    rename_i later
    split at moved
    · cases moved
    rename_i drawn done
    have same : (state.enter .draw).player (state.enter .draw).active
        = { state.player state.active with pool := [] } := State.enter_player ..
    rw [same] at done
    cases cards : (state.player state.active).library.cards with
    | nil =>
      rw [Player.draw_nil { state.player state.active with pool := [] } cards] at done
      cases done
    | cons card rest =>
      rw [Player.draw_cons { state.player state.active with pool := [] } card rest cards] at done
      cases done
      obtain ⟨turned, phased, activated, shape, stacked, _, _, _, _, players⟩ :=
        State.grant_next moved
      have updated := State.update_rest (state.enter .draw) (state.enter .draw).active
        fun _ => { state.player state.active with
          pool := [], library := .ofList rest, hand := card :: (state.player state.active).hand }
      have each : ∀ s, (next.player s) = (if s = state.active then
          { state.player state.active with
            pool := [], library := .ofList rest, hand := card :: (state.player state.active).hand }
          else { state.player s with pool := [] }).sweep := by
        intro s
        rw [players, State.update_player, State.enter_player]
        rfl
      have turn : next.turn = state.turn := turned.trans updated.1
      have phase : next.phase = .draw := phased.trans updated.2.1
      have swept : ∀ s, next.player s = (next.player s) := fun _ => rfl
      have kept : ∀ s, (next.player s).pool = [] ∧
          (next.player s).allowance = (state.player s).allowance ∧
          (next.player s).landsPlayed = (state.player s).landsPlayed ∧
          (next.player s).cards.Perm (state.player s).cards ∧
          ((next.player s).battlefield.map (·.number)).Sublist
            ((state.player s).battlefield.map (·.number)) := by
        intro s
        rw [each]
        split
        · rename_i mine
          subst mine
          have sweeping := Kept.sweep { state.player state.active with
            pool := [], library := .ofList rest,
            hand := card :: (state.player state.active).hand }
          refine ⟨sweeping.pool, sweeping.allowance, sweeping.landsPlayed,
            sweeping.cards.trans ?_, sweeping.numbers⟩
          simp only [Player.cards, Library.ofList, cards, List.append_assoc, List.cons_append]
          exact List.perm_middle
        · have sweeping := Kept.sweep { state.player s with pool := [] }
          exact ⟨sweeping.pool, sweeping.allowance, sweeping.landsPlayed,
            sweeping.cards, sweeping.numbers⟩
      refine ⟨stacked.trans updated.2.2.2.2.2.1, (by rcases shape with ⟨_, staged, _⟩ | staged <;> rw [staged] <;> nofun),
        .inl ⟨turn, activated.trans updated.2.2.1, by rw [phase]; simp [Spec.following, now],
          during⟩,
        fun s => (kept s).1, fun s => (kept s).2.1,
        fun _ s => (kept s).2.2.1, fun s => (kept s).2.2.2.1,
        fun none => absurd ⟨now, phase, Nat.lt_of_not_le later⟩ none, fun _ _ _ => ?_,
        fun cleanup => (by rw [now] at cleanup; cases cleanup),
        fun s => (kept s).2.2.2.2⟩
      refine ⟨card, ?_, ?_⟩
      · rw [each, ite_eq_left rfl]
        exact cards
      · rw [each, ite_eq_left rfl]
        rfl
  case draw =>
    exact granted .firstMain _ moved (by simp [Spec.following, now]) (by simp [now])
  case firstMain =>
    exact granted .beginCombat _ moved (by simp [Spec.following, now]) (by simp [now])
  case beginCombat =>
    exact awaited .attackers _ _ moved (by simp [Spec.following, now]) nofun (by simp [now])
  case attackers =>
    split at moved
    · rename_i none
      exact granted .endCombat _ moved (by simp [Spec.following, now, declared.mp none])
        (by simp [now])
    · rename_i some
      exact awaited .blockers _ _ moved
        (by simp [Spec.following, now, mt declared.mpr some]) nofun (by simp [now])
  case blockers =>
    split at moved
    · rename_i none
      exact granted .endCombat _ moved (by simp [Spec.following, now, declared.mp none])
        (by simp [now])
    rename_i some
    exact damageStep state.hasEarly moved (by simp [Spec.following, now, mt declared.mpr some])
      (by simp [now])
  case damage early =>
    cases early
    · exact granted .endCombat _ moved (by simp [Spec.following, now]) (by simp [now])
    · exact damageStep false moved (by simp [Spec.following, now]) (by simp [now])
  case endCombat =>
    refine State.granted_advanced moved rfl rfl (by simp [Spec.following, now, State.enter,
      State.both]) rfl (by simp [now]) during fun s => ?_
    cases s <;> exact .refl _
  case secondMain =>
    exact granted .ending _ moved (by simp [Spec.following, now]) (by simp [now])
  case ending =>
    simp only [State.begin] at moved
    split at moved
    · exact awaited .cleanup _ _ moved (by simp [Spec.following, now]) nofun (by simp [now])
    · refine State.finishTurn_advanced moved rfl rfl rfl (.inl now) fun s => ?_
      rw [State.enter_player]
      exact .refl _

/-! ## Moves within a step -/

/-- How many lands the move puts down. -/
noncomputable def Move.landed : Move → Nat
  | .land _ => 1
  | _ => 0

/-- What a move that does not leave the step keeps. That no card is gained or lost is so of a
move that is `legal`. -/
structure Within (state next : State) (landed : Nat) (legal : Prop) : Prop where
  turn : next.turn = state.turn
  phase : next.phase = state.phase
  active : next.active = state.active
  library : ∀ s, (next.player s).library = (state.player s).library
  allowance : ∀ s, (next.player s).allowance = (state.player s).allowance
  landsPlayed : ∀ s, (next.player s).landsPlayed
    = (state.player s).landsPlayed + if s = state.acting then landed else 0
  hand : ∀ s, (next.player s).hand.Sublist (state.player s).hand
  held : legal → ∀ s, (Spec.held next s).Perm (Spec.held state s)

/-- Spec: DECK-3.1.
Why: what a side holds is what its player has and what it has on the stack. -/
theorem held_eq (state : State) (side : Side) :
    Spec.held state side = (state.player side).cards ++ stackCards state.stack side := rfl

/-- Spec: chapter 6, "legal moves".
Why: a move that only marks the battlefields, or only changes what the game remembers, keeps
everything counted here. -/
theorem Within.of_kept {state next : State} (turn : next.turn = state.turn)
    (phase : next.phase = state.phase) (active : next.active = state.active)
    (stack : next.stack = state.stack)
    (kept : ∀ s, Kept (state.player s) (next.player s)) {legal : Prop} :
    Within state next 0 legal := by
  refine ⟨turn, phase, active, fun s => (kept s).library,
    fun s => (kept s).allowance, fun s => by simp [(kept s).landsPlayed],
    fun s => (kept s).hand ▸ .refl _, fun _ s => ?_⟩
  rw [held_eq, held_eq, stack]
  exact (kept s).cards.append_right _

/-- Spec: chapter 6, "state-based actions".
Why: giving priority afterwards keeps what the move kept. -/
theorem Within.granted {state before next : State} {landed : Nat} {legal : Prop} {side : Side}
    {passed : Bool} (within : Within state before landed legal)
    (moved : before.grant side passed = .next next) : Within state next landed legal := by
  obtain ⟨turn, phase, active, _, stack, _, _, _, _, players⟩ := State.grant_next moved
  have swept : ∀ s, Kept (before.player s) (next.player s) := fun s => by
    rw [players]
    exact .sweep _
  exact ⟨turn.trans within.turn, phase.trans within.phase, active.trans within.active,
    fun s => (swept s).library.trans (within.library s),
    fun s => (swept s).allowance.trans (within.allowance s),
    fun s => (swept s).landsPlayed.trans (within.landsPlayed s),
    fun s => (swept s).hand ▸ within.hand s,
    fun legal s => by
      refine .trans ?_ (within.held legal s)
      rw [held_eq, held_eq, stack]
      exact (swept s).cards.append_right _⟩

/-- Spec: chapter 6, "an effect".
Why: a grant changes traits but preserves the identity of every permanent. -/
theorem State.affect_kept (state : State) (traits : List Keyword) (effect : Effect) (target : Target) :
    let after := state.affect traits effect target
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.active = state.active ∧
      after.stack = state.stack ∧ ∀ s, Kept (state.player s) (after.player s) := by
  have both : ∀ change : Player → Player, (∀ player, Kept player (change player)) →
      let after := state.both change
      after.turn = state.turn ∧ after.phase = state.phase ∧ after.active = state.active ∧
        after.stack = state.stack ∧ ∀ s, Kept (state.player s) (after.player s) :=
    fun change kept => ⟨rfl, rfl, rfl, rfl, fun s => by cases s <;> exact kept _⟩
  have changed : ∀ (number : Nat) (change : Permanent → Permanent),
      (∀ permanent, (change permanent).card = permanent.card) →
      (∀ permanent, (change permanent).number = permanent.number) →
      ∀ player : Player, Kept player (player.change number change) := by
    intro number change same named player
    refine Kept.permanents player _ (fun permanent => ?_) fun permanent => ?_
    · split
      · exact same _
      · rfl
    · split
      · exact named _
      · rfl
  intro after
  unfold after State.affect
  split
  · rename_i amount side
    obtain ⟨turn, phase, active, _, _, stack, _⟩ := State.update_rest state side
      fun player => { player with life := player.life - amount }
    refine ⟨turn, phase, active, stack, fun s => ?_⟩
    rw [State.update_player]
    split
    · rename_i same
      subst same
      exact ⟨rfl, rfl, rfl, rfl, rfl, .rfl, .refl _⟩
    · exact .refl _
  · exact both _ (changed _ _ (fun _ => rfl) fun _ => rfl)
  · exact both _ (changed _ _ (fun _ => rfl) fun _ => rfl)
  · rename_i trait number
    refine ⟨rfl, rfl, rfl, rfl, fun side => ?_⟩
    cases side <;> exact changed number (fun p => { p with granted := trait :: p.granted })
      (fun _ => rfl) (fun _ => rfl) _
  · split
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => .refl _⟩
    · exact both _ fun player => Kept.bury player _
  · exact ⟨rfl, rfl, rfl, rfl, fun _ => .refl _⟩

/-- Spec: chapter 6, "a spell or ability whose target is no longer legal does nothing".
Why: resolving effects keeps the same but for the mana it adds. -/
theorem State.attempt_kept (state : State) (controller : Side) (traits : List Keyword)
    (effects : List Effect) (target : Option Target) :
    let after := state.attempt controller traits effects target
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.active = state.active ∧
      after.stack = state.stack ∧
      ∀ s, Kept (state.player s) { after.player s with pool := (state.player s).pool } := by
  refine State.attempt_induct (fun after =>
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.active = state.active ∧
      after.stack = state.stack ∧
      ∀ s, Kept (state.player s) { after.player s with pool := (state.player s).pool })
    controller traits ?_ state effects target ?_ ⟨rfl, rfl, rfl, rfl, fun _ => .refl _⟩
  · intro s effect target _ ⟨turn, phase, active, stack, was⟩
    obtain ⟨turn', phase', active', stack', kept⟩ :=
      State.affect_kept (s.linked controller traits effect) traits effect target
    have linked : ∀ side, Kept (s.player side)
        ((s.linked controller traits effect).player side) := by
      intro side
      cases controller <;> cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl, .rfl, .refl _⟩
    refine ⟨turn'.trans (by cases controller <;> exact turn),
      phase'.trans (by cases controller <;> exact phase),
      active'.trans (by cases controller <;> exact active),
      stack'.trans (by cases controller <;> exact stack), fun side => ?_⟩
    have step := (linked side).trans (kept side)
    exact (was side).trans
      ⟨rfl, step.hand, step.library, step.allowance, step.landsPlayed, step.cards, step.numbers⟩
  · intro s colors _ ⟨turn, phase, active, stack, was⟩
    refine ⟨by cases controller <;> exact turn, by cases controller <;> exact phase,
      by cases controller <;> exact active, by cases controller <;> exact stack, fun side => ?_⟩
    have := was side
    cases controller <;> cases side <;> exact this

/-- Spec: chapter 6, "resolve".
Why: resolving the object on top keeps everything counted here; its card goes from the stack to
the battlefield or the graveyard. -/
theorem State.resolve_within {state : State} {top : Object} {rest : List Object}
    (stack : state.stack = top :: rest) {legal : Prop} :
    Within state (({ state with stack := rest } : State).resolve top) 0 legal := by
  have under : ({ state with stack := rest } : State).stack = rest := rfl
  have same : ∀ s, ({ state with stack := rest } : State).player s = state.player s :=
    fun s => by cases s <;> rfl
  -- A card that leaves the stack goes to one player.
  have moved : ∀ (from_ : State) (controller : Side) (card : Card) (target : Option Target)
      (change : Player → Player), top = .spell controller card target → from_.stack = rest →
      (∀ s, Kept (state.player s) { from_.player s with pool := (state.player s).pool }) →
      (∀ player : Player, (change player).library = player.library ∧
        (change player).hand = player.hand ∧
        (change player).allowance = player.allowance ∧
        (change player).landsPlayed = player.landsPlayed ∧
        (change player).cards.Perm (card :: player.cards)) →
      from_.turn = state.turn → from_.phase = state.phase → from_.active = state.active →
      Within state (from_.update controller change) 0 legal := by
    intro from_ controller card target change spell stacked kept adds turn phase active
    obtain ⟨turned, phased, activated, _, _, stacked', _⟩ :=
      State.update_rest from_ controller change
    have each : ∀ s, ((from_.update controller change).player s).library
          = (state.player s).library ∧
        ((from_.update controller change).player s).hand = (state.player s).hand ∧
        ((from_.update controller change).player s).allowance = (state.player s).allowance ∧
        ((from_.update controller change).player s).landsPlayed = (state.player s).landsPlayed ∧
        ((from_.update controller change).player s).cards.Perm
          (if controller = s then card :: (state.player s).cards else (state.player s).cards) := by
      intro s
      rw [State.update_player]
      by_cases mine : s = controller
      · subst mine
        rw [ite_eq_left rfl, ite_eq_left rfl]
        obtain ⟨library, hand, allowance, lands, cards⟩ := adds (from_.player s)
        have was := kept s
        exact ⟨library.trans was.library, hand.trans was.hand,
          allowance.trans was.allowance, lands.trans was.landsPlayed,
          cards.trans (was.cards.cons _)⟩
      · rw [ite_eq_right mine, ite_eq_right (Ne.symm mine)]
        have was := kept s
        exact ⟨was.library, was.hand, was.allowance, was.landsPlayed, was.cards⟩
    refine ⟨turned.trans turn, phased.trans phase, activated.trans active, fun s => (each s).1,
      fun s => (each s).2.2.1,
      fun s => by simp [(each s).2.2.2.1], fun s => (each s).2.1 ▸ .refl _, fun _ s => ?_⟩
    have cards := (each s).2.2.2.2
    rw [held_eq, held_eq, stacked', stacked, stack, spell]
    refine (cards.append_right _).trans ?_
    by_cases mine : controller = s
    · simp only [mine, ↓reduceIte, stackCards, List.filterMap_cons, List.cons_append]
      exact List.perm_middle.symm
    · simp only [mine, ↓reduceIte, stackCards, List.filterMap_cons]
      exact .rfl
  -- An ability leaves the stack and no card moves with it.
  have gone : ∀ (after : State) (controller : Side) (source : Nat × List Keyword)
      (effects : List Effect) (target : Option Target),
      top = .ability controller source effects target → after.stack = rest →
      (∀ s, Kept (state.player s) { after.player s with pool := (state.player s).pool }) →
      after.turn = state.turn →
      after.phase = state.phase → after.active = state.active → Within state after 0 legal := by
    intro after controller source effects target ability stacked kept turn phase active
    refine ⟨turn, phase, active, fun s => (kept s).library,
      fun s => (kept s).allowance, fun s => by simpa using (kept s).landsPlayed,
      fun s => (kept s).hand ▸ .refl _, fun _ s => ?_⟩
    rw [held_eq, held_eq, stacked, stack, ability]
    exact (kept s).cards.append_right _
  cases top with
  | ability controller source effects target =>
    obtain ⟨turn, phase, active, stacked, kept⟩ :=
      State.attempt_kept { state with stack := rest } controller (({ state with stack := rest } : State).sourceTraits source) effects
        target
    exact gone _ controller source effects target rfl (stacked.trans under)
      (fun s => same s ▸ kept s) turn phase active
  | spell controller card target =>
    unfold State.resolve
    simp only
    split
    · have entered := moved { state with stack := rest } controller card target
        (fun player => player.enter state.number card) rfl under (fun s => same s ▸ .refl _)
        (fun player => ⟨rfl, rfl, rfl, rfl, player.enter_cards _ _⟩) rfl rfl rfl
      exact ⟨entered.turn, entered.phase, entered.active,
        fun s => by
          have this := entered.library s
          cases controller <;> cases s <;> exact this,
        fun s => by
          have this := entered.allowance s
          cases controller <;> cases s <;> exact this,
        fun s => by
          have this := entered.landsPlayed s
          cases controller <;> cases s <;> exact this,
        fun s => by
          have this := entered.hand s
          cases controller <;> cases s <;> exact this,
        fun legal s => by
          have this := entered.held legal s
          cases controller <;> cases s <;> exact this⟩
    · obtain ⟨turn, phase, active, stacked, kept⟩ :=
        State.attempt_kept { state with stack := rest } controller card.keywords
          card.effects target
      refine moved _ controller card target _ rfl stacked (fun s => same s ▸ kept s)
        (fun player => ⟨rfl, rfl, rfl, rfl, ?_⟩) turn phase active
      simp only [Player.cards, ← List.append_assoc]
      refine ((List.perm_append_singleton _ _).append_right _).trans ?_
      exact .rfl

/-- What a move does: it stays in the step, or ends it, from the state it was made in or, for
the last discard, from that state with the card discarded. -/
def Step (state next : State) (move : Move) : Prop :=
  Within state next move.landed (move ∈ state.moves) ∨
    ∃ before, before.advance = .next next ∧
      ((before = state ∧ (move = .pass ∨ move = .done)) ∨
        ((∃ card, move = .discard card) ∧ Within state before 0 (move ∈ state.moves) ∧
          before.stack = state.stack ∧
          Spec.following before = Spec.following state))

/-- Spec: chapter 6, "moves".
Why: every move, once: what it keeps, and where a step can end. -/
theorem State.apply_step {state next : State} {move : Move}
    (moved : state.apply move = .next next) : Step state next move := by
  have marked : ∀ (side : Side) (number : Nat) (change : Permanent → Permanent),
      (∀ permanent, (change permanent).card = permanent.card) →
      (∀ permanent, (change permanent).number = permanent.number) →
      ∀ s, Kept (state.player s) ((state.update side (·.change number change)).player s) := by
    intro side number change same named s
    rw [State.update_player]
    split
    · rename_i mine
      subst mine
      refine Kept.permanents _ _ (fun permanent => ?_) fun permanent => ?_
      · split
        · exact same _
        · rfl
      · split
        · exact named _
        · rfl
    · exact .refl _
  have stays : ∀ {legal : Prop}, Within state state 0 legal :=
    .of_kept rfl rfl rfl rfl fun _ => .refl _
  have dealt : ∀ {before : State} {side : Side} {passed : Bool} {legal : Prop},
      Within state before 0 legal →
      before.deal.grant side passed = .next next → Within state next 0 legal := by
    intro before side passed legal within done
    obtain ⟨turn, phase, active, stack, _, _, _, kept⟩ := State.deal_next before
    have marking : Within state before.deal 0 legal := by
      refine ⟨turn.trans within.turn, phase.trans within.phase, active.trans within.active,
        fun s => (kept s).library.trans (within.library s),
        fun s => (kept s).allowance.trans (within.allowance s),
        fun s => (kept s).landsPlayed.trans (within.landsPlayed s),
        fun s => (kept s).hand ▸ within.hand s, fun legal s => ?_⟩
      refine .trans ?_ (within.held legal s)
      rw [held_eq, held_eq, stack]
      exact (kept s).cards.append_right _
    exact marking.granted done
  cases move with
  | land card =>
    refine .inl (Within.granted ?_ moved)
    obtain ⟨turn, phase, active, _, _, stack, _⟩ := State.update_rest state state.acting
      fun player => { player.enter state.number card with
        hand := player.hand.erase card
        landsPlayed := player.landsPlayed + 1 }
    have each : ∀ s, ∀ after : State, (∀ s, after.player s = (state.update state.acting
          fun player => { player.enter state.number card with
            hand := player.hand.erase card
            landsPlayed := player.landsPlayed + 1 }).player s) → after.stack = state.stack →
        (after.player s).library = (state.player s).library ∧
        (after.player s).allowance = (state.player s).allowance ∧
        (after.player s).landsPlayed
          = (state.player s).landsPlayed + (if s = state.acting then 1 else 0) ∧
        (after.player s).hand.Sublist (state.player s).hand ∧
        (.land card ∈ state.moves → (Spec.held after s).Perm (Spec.held state s)) := by
      intro s after players stacked
      rw [held_eq, held_eq, stacked, players, State.update_player]
      by_cases mine : s = state.acting
      · subst mine
        simp only [↓reduceIte]
        refine ⟨by trivial, by trivial, by trivial, List.erase_sublist,
          fun legal => .append_right _ ?_⟩
        obtain ⟨_, _, _, _, _, held, _⟩ := State.land_mem legal
        have back := (List.perm_cons_erase held).symm
        have added := Player.enter_cards
          { state.player state.acting with hand := (state.player state.acting).hand.erase card }
          state.number card
        refine added.trans ?_
        simp only [Player.cards]
        simp only [List.append_assoc]
        refine .trans ?_ (.append_left _ (.append_right _ back))
        simp only [List.cons_append]
        exact List.perm_middle.symm
      · simp only [mine, ↓reduceIte]
        exact ⟨by trivial, by trivial, by trivial, .refl _, fun _ => .rfl⟩
    have all := fun s => each s
      { state.update state.acting (fun player => { player.enter state.number card with
          hand := player.hand.erase card
          landsPlayed := player.landsPlayed + 1 }) with number := state.number + 1 }
      (fun s => by cases s <;> rfl) stack
    exact ⟨turn, phase, active, fun s => (all s).1,
      fun s => (all s).2.1, fun s => (all s).2.2.1, fun s => (all s).2.2.2.1,
      fun legal s => (all s).2.2.2.2 legal⟩
  | cast card spent target =>
    refine .inl (Within.granted ?_ moved)
    obtain ⟨turn, phase, active, _⟩ := State.update_rest state state.acting
      fun player => { player with
        hand := player.hand.erase card
        pool := spent.foldl List.erase player.pool }
    have each : ∀ s, ∀ after : State, (∀ s, after.player s = (state.update state.acting
          fun player => { player with
            hand := player.hand.erase card
            pool := spent.foldl List.erase player.pool }).player s) →
        after.stack = .spell state.acting card target :: state.stack →
        (after.player s).library = (state.player s).library ∧
        (after.player s).allowance = (state.player s).allowance ∧
        (after.player s).landsPlayed = (state.player s).landsPlayed ∧
        (after.player s).hand.Sublist (state.player s).hand ∧
        (.cast card spent target ∈ state.moves →
          (Spec.held after s).Perm (Spec.held state s)) := by
      intro s after players stacked
      rw [held_eq, held_eq, stacked, players, State.update_player]
      by_cases mine : s = state.acting
      · subst mine
        simp only [↓reduceIte]
        refine ⟨by trivial, by trivial, by trivial, List.erase_sublist,
          fun legal => ?_⟩
        obtain ⟨_, held, _, _⟩ := State.cast_mem legal
        have back := (List.perm_cons_erase held).symm
        simp only [Player.cards, stackCards, List.filterMap_cons, ↓reduceIte, List.append_assoc]
        refine .append_left _ (.trans ?_ (.append_right _ back))
        rw [List.cons_append]
        refine .trans (.append_left _ ?_) List.perm_middle
        refine (List.Perm.append_left _ List.perm_middle).trans ?_
        exact List.perm_middle
      · have other : ¬state.acting = s := Ne.symm mine
        simp only [mine, ↓reduceIte, stackCards, List.filterMap_cons, other]
        exact ⟨by trivial, by trivial, by trivial, .refl _, fun _ => .rfl⟩
    have all := fun s => each s
      { state.update state.acting (fun player => { player with
          hand := player.hand.erase card
          pool := spent.foldl List.erase player.pool }) with
        stack := .spell state.acting card target :: state.stack }
      (fun s => by cases s <;> rfl) rfl
    exact ⟨turn, phase, active, fun s => (all s).1,
      fun s => (all s).2.1, fun s => by simp [Move.landed, (all s).2.2.1],
      fun s => (all s).2.2.2.1, fun legal s => (all s).2.2.2.2 legal⟩
  | activate number ability spent target =>
    simp only [State.apply] at moved
    split at moved
    case h_2 =>
      cases moved
      exact .inl stays
    rename_i permanent used found done
    refine .inl (Within.granted ?_ moved)
    obtain ⟨before, permanent', after, paid, split, found', among, _, _, cases⟩ :=
      useAbility_some done
    rw [found] at found'
    cases found'
    have card_same : ∀ now, paid.source = some now → now.card = permanent.card := by
      intro now source
      obtain ⟨_, _, _, _, _, _, _, shape⟩ := payFrom_parts _ _ _ among
      rw [source] at shape
      split at shape
      · cases shape
      · split at shape <;> (cases shape; rfl)
    let change : Player → Player := fun player => { player with
      battlefield := used.battlefield
      graveyard := player.graveyard ++ used.buried
      pool := used.pool }
    have changed : ∀ s, Kept { state.player s with pool := [] }
        { (state.update state.acting change).player s with pool := [] } := by
      intro s
      rw [State.update_player]
      split
      · rename_i mine
        subst mine
        have numbers : (used.battlefield.map (·.number)).Sublist
            ((state.player state.acting).battlefield.map (·.number)) := by
          rw [split]
          rcases cases with ⟨_, battlefield, _⟩ | ⟨now, source, battlefield, _⟩
          · rw [battlefield]
            exact ((List.sublist_cons_self ..).append_left _).map _
          · have named : now.number = permanent.number := by
              obtain ⟨_, _, _, _, _, _, _, shape⟩ := payFrom_parts _ _ _ among
              rw [source] at shape
              split at shape
              · cases shape
              · split at shape <;> (cases shape; rfl)
            rw [battlefield]
            exact .of_eq (by simp [named])
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, numbers⟩
        simp only [Player.cards, change, List.append_assoc]
        refine .append_left _ (.append_left _ (.append_left _ ?_))
        rw [split]
        rcases cases with ⟨_, battlefield, buried⟩ | ⟨now, source, battlefield, buried⟩
        · rw [battlefield, buried]
          simp only [List.map_append, List.map_cons, List.singleton_append]
          exact List.perm_middle.symm
        · rw [battlefield, buried]
          simp [card_same now source]
      · exact .refl _
    have each : ∀ after : State, (∀ s, after.player s
          = (state.update state.acting change).player s) →
        (∀ s, stackCards after.stack s = stackCards state.stack s) →
        after.turn = state.turn → after.phase = state.phase → after.active = state.active →
        Within state after 0
          (.activate number ability spent target ∈ state.moves) := by
      intro after players stacked turn phase active
      have kept : ∀ s, Kept { state.player s with pool := [] }
          { after.player s with pool := [] } := fun s => players s ▸ changed s
      refine ⟨turn, phase, active, fun s => (kept s).library,
        fun s => (kept s).allowance, fun s => by
          have := (kept s).landsPlayed
          simpa using this,
        fun s => (show _ = _ from (kept s).hand) ▸ .refl _, fun _ s => ?_⟩
      rw [held_eq, held_eq, stacked]
      exact (kept s).cards.append_right _
    obtain ⟨turn, phase, active, _, _, stacked, _⟩ := State.update_rest state state.acting change
    cases mana : ability.isMana <;> simp only [Bool.false_eq_true, ↓reduceIte]
    case true =>
      exact each _ (fun _ => rfl) (fun _ => by rw [show (state.update state.acting change).stack
        = state.stack from stacked]) turn phase active
    case false =>
      refine each _ (fun s => by cases s <;> rfl) (fun s => ?_) turn phase active
      show stackCards (_ :: (state.update state.acting change).stack) s = _
      rw [stacked]
      rfl
  | pass =>
    simp only [State.apply, State.pass] at moved
    split at moved
    · exact .inl (stays.granted moved)
    · split at moved
      · rename_i top rest stacked
        exact .inl ((State.resolve_within stacked).granted moved)
      · exact .inr ⟨state, moved, .inl ⟨rfl, .inl rfl⟩⟩
    · cases moved
      exact .inl stays
  | attack number =>
    cases moved
    have kept := marked state.acting number Permanent.onAttack (fun _ => rfl) fun _ => rfl
    obtain ⟨turn, phase, active, _, _, stack, _⟩ :=
      State.update_rest state state.acting (·.change number Permanent.onAttack)
    have numbered : ∀ after : State, after.turn = state.turn → after.phase = state.phase →
        after.active = state.active → after.stack = state.stack →
        after.a = (state.update state.acting
          (·.change number Permanent.onAttack)).a →
        after.b = (state.update state.acting
          (·.change number Permanent.onAttack)).b →
        Step state after (.attack number) := by
      intro after turn phase active stack a b
      refine .inl (.of_kept turn phase active stack fun s => ?_)
      have : after.player s = (state.update state.acting
          (·.change number Permanent.onAttack)).player s := by
        cases s
        · exact a
        · exact b
      exact this ▸ kept s
    exact numbered _ turn phase active stack rfl rfl
  | block blocker attacker =>
    cases moved
    have declared : ∀ after : State, after.turn = state.turn → after.phase = state.phase →
        after.active = state.active → after.stack = state.stack → after.a = state.a →
        after.b = state.b → Step state after (.block blocker attacker) := by
      intro after turn phase active stack a b
      refine .inl (.of_kept turn phase active stack fun s => ?_)
      cases s
      · show Kept state.a after.a
        rw [a]
        exact .refl _
      · show Kept state.b after.b
        rw [b]
        exact .refl _
    exact declared _ rfl rfl rfl rfl rfl rfl
  | done =>
    simp only [State.apply] at moved
    cases now : state.stage <;> rw [now] at moved <;> simp only at moved
    case attacking => exact .inl (stays.granted moved)
    case blocking => exact .inl (stays.granted moved)
    case dividing => exact .inl (dealt stays moved)
    case discarding => exact .inr ⟨state, moved, .inl ⟨rfl, .inr rfl⟩⟩
    case keeping => exact .inr ⟨state, moved, .inl ⟨rfl, .inr rfl⟩⟩
    case priority =>
      cases moved
      exact .inl stays
  | keep number =>
    simp only [State.apply] at moved
    split at moved
    · refine .inl (Within.granted ?_ moved)
      obtain ⟨turn, phase, active, _, _, stack, _⟩ :=
        State.update_rest state state.acting (·.keep number)
      refine .of_kept turn phase active stack fun s => ?_
      rw [State.update_player]
      split
      · subst s
        exact .keep ..
      · exact .refl _
    · cases moved
      exact .inl stays
  | assign blocker =>
    simp only [State.apply] at moved
    have declared : ∀ (after : State) (legal : Prop), after.turn = state.turn →
        after.phase = state.phase → after.active = state.active → after.stack = state.stack →
        after.a = state.a → after.b = state.b → Within state after 0 legal := by
      intro after legal turn phase active stack a b
      refine .of_kept turn phase active stack fun s => ?_
      cases s
      · show Kept state.a after.a
        rw [a]
        exact .refl _
      · show Kept state.b after.b
        rw [b]
        exact .refl _
    have within : ∀ {legal : Prop},
        Within state { state with assigned := blocker :: state.assigned } 0 legal :=
      fun {legal} => declared _ legal rfl rfl rfl rfl rfl rfl
    split at moved
    · exact .inl (dealt within moved)
    · cases moved
      exact .inl within
  | discard card =>
    let change : Player → Player := fun player =>
      { player with hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }
    obtain ⟨turn, phase, active, _, _, stack, _, _, _, _⟩ :=
      State.update_rest state state.acting change
    have within : Within state (state.update state.acting change) 0
        (.discard card ∈ state.moves) := by
      have each : ∀ s, ((state.update state.acting change).player s).library
            = (state.player s).library ∧
          ((state.update state.acting change).player s).allowance = (state.player s).allowance ∧
          ((state.update state.acting change).player s).landsPlayed
            = (state.player s).landsPlayed ∧
          ((state.update state.acting change).player s).hand.Sublist (state.player s).hand ∧
          (.discard card ∈ state.moves →
            ((state.update state.acting change).player s).cards.Perm (state.player s).cards) := by
        intro s
        rw [State.update_player]
        split
        · rename_i mine
          subst mine
          refine ⟨rfl, rfl, rfl, List.erase_sublist, fun legal => ?_⟩
          obtain ⟨_, held⟩ := State.discard_mem legal
          simp only [Player.cards, change, List.append_assoc]
          refine .append_left _ ?_
          have back := (List.perm_cons_erase held).symm
          refine .trans ?_ (.append_right _ back)
          rw [List.cons_append]
          refine (List.Perm.append_left _ ?_).trans List.perm_middle
          exact List.perm_middle
        · exact ⟨rfl, rfl, rfl, .refl _, fun _ => .rfl⟩
      refine ⟨turn, phase, active, fun s => (each s).1,
        fun s => (each s).2.1, fun s => by simp [(each s).2.2.1],
        fun s => (each s).2.2.2.1, fun legal s => ?_⟩
      rw [held_eq, held_eq, stack]
      exact ((each s).2.2.2.2 legal).append_right _
    simp only [State.apply] at moved
    split at moved
    · cases moved
      exact .inl within
    · refine .inr ⟨_, moved, .inr ⟨⟨card, rfl⟩, within, stack, ?_⟩⟩
      cases side : state.acting <;> cases activeSide : state.active <;>
        simp [Spec.following, State.hasEarly, State.attacking, State.update, State.player,
          side, activeSide, Side.other]

end Mtg
