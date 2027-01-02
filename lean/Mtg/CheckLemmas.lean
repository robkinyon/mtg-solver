import Mtg.EventLemmas
import Mtg.TurnLemmas

/-! Replay refuses none of the events a move reports (LOG-1). Checked by Lean; nothing here needs
review. -/

namespace Mtg

open TurnGame

/-- Spec: events.md, "disagrees with the state".
Why: changing a player leaves who moves. -/
theorem State.update_acting (state : State) (side : Side) (change : Player → Player) :
    (state.update side change).acting = state.acting := by cases side <;> rfl

/-! ## Checking in pieces -/

/-- What is remembered after all of the events. -/
noncomputable def State.recall (state : State) (memory : Memory) : List Event → Memory
  | [] => memory
  | event :: rest =>
    match state.record event with
    | some (.next after) => after.recall (memory.note state event) rest
    | _ => {}

/-- Every event fits, and this is remembered after them. -/
def State.Checked (state : State) (memory : Memory) (events : List Event) (after : Memory) : Prop :=
  state.check memory events = true ∧ state.recall memory events = after

/-- Spec: events.md, "disagrees with the state".
Why: no events, nothing to refuse. -/
theorem State.checked_nil (state : State) (memory : Memory) : state.Checked memory [] memory :=
  ⟨rfl, rfl⟩

/-- Spec: events.md, the same.
Why: one event that leads on, then the rest. -/
theorem State.checked_cons {state mid : State} {memory after : Memory} {event : Event}
    {rest : List Event} (fits : state.fits memory event = true)
    (done : state.record event = some (.next mid))
    (later : mid.Checked (memory.note state event) rest after) :
    state.Checked memory (event :: rest) after := by
  constructor
  · simp [State.check, fits, done, later.1]
  · simp [State.recall, done, later.2]

/-- Spec: events.md, `lose`.
Why: the event that ends the game. -/
theorem State.checked_lost {state : State} {memory : Memory} {event : Event} {winner : Side}
    (fits : state.fits memory event = true) (done : state.record event = some (.won winner)) :
    state.Checked memory [event] {} := by
  constructor
  · simp [State.check, fits, done]
  · simp [State.recall, done]

/-- Spec: events.md, the same.
Why: a piece that leads on, then the rest. -/
theorem State.checked_append {state mid : State} {memory between after : Memory}
    {first rest : List Event} (done : state.replay first = some (.next mid))
    (one : state.Checked memory first between) (two : mid.Checked between rest after) :
    state.Checked memory (first ++ rest) after := by
  induction first generalizing state memory with
  | nil =>
    cases done
    obtain ⟨_, rfl⟩ := one
    exact two
  | cons event first ih =>
    rw [State.replay] at done
    split at done
    · rename_i next recorded
      have head : state.fits memory event = true ∧
          next.Checked (memory.note state event) first between := by
        have checked := one.1
        have recalled := one.2
        simp only [State.check, recorded, Bool.and_eq_true] at checked
        simp only [State.recall, recorded] at recalled
        exact ⟨checked.1, checked.2, recalled⟩
      exact State.checked_cons head.1 recorded (ih done head.2)
    · split at done <;> cases done
    · cases done

/-- Spec: events.md, the same.
Why: where a list leads, its first part leads on. -/
theorem State.replay_prefix {state result : State} {first rest : List Event}
    (done : state.replay (first ++ rest) = some (.next result)) :
    ∃ mid, state.replay first = some (.next mid) ∧ mid.replay rest = some (.next result) := by
  induction first generalizing state with
  | nil => exact ⟨state, rfl, done⟩
  | cons event first ih =>
    rw [List.cons_append, State.replay] at done
    split at done
    · rename_i next recorded
      obtain ⟨mid, one, two⟩ := ih done
      exact ⟨mid, by rw [State.replay_cons _ recorded, one], two⟩
    · split at done <;> cases done
    · cases done

/-- Spec: events.md, the same.
Why: events that fit in every state and leave the memory as it is. -/
theorem State.checked_steady {state mid : State} {memory : Memory} {events : List Event}
    (steady : ∀ event ∈ events, ∀ at_ : State,
      at_.fits memory event = true ∧ memory.note at_ event = memory)
    (done : state.replay events = some (.next mid)) : state.Checked memory events memory := by
  induction events generalizing state with
  | nil => exact state.checked_nil memory
  | cons event rest ih =>
    rw [State.replay] at done
    split at done
    · rename_i next recorded
      have head := steady event (List.mem_cons_self ..) state
      refine State.checked_cons head.1 recorded ?_
      rw [head.2]
      exact ih (fun e inside => steady e (List.mem_cons_of_mem _ inside)) done
    · split at done <;> cases done
    · cases done

/-- The events that name no player or card to disagree with, and are not remembered. -/
noncomputable def Event.free : Event → Bool
  | .tap _ | .damage .. | .combatDamage
  | .pump .. | .grant .. | .destroy .. | .illegalTarget | .attack _ | .block .. | .assign _
  | .endCombat | .die .. | .cleanup => true
  | _ => false

/-- Spec: events.md, the same.
Why: such an event fits anywhere. -/
theorem Event.free_steady {event : Event} (free : event.free = true) (memory : Memory)
    (state : State) : state.fits memory event = true ∧ memory.note state event = memory := by
  cases event <;> first | exact ⟨rfl, rfl⟩ | cases free

/-- Spec: events.md, the same.
Why: a list of such events. -/
theorem State.checked_free {state mid : State} {memory : Memory} {events : List Event}
    (free : ∀ event ∈ events, event.free = true)
    (done : state.replay events = some (.next mid)) : state.Checked memory events memory :=
  State.checked_steady (fun event inside at_ => Event.free_steady (free event inside) memory at_)
    done

/-! ## Priority and steps -/

/-- Spec: KEY-1.10.
Why: dropping the dead makes no legend shared, so nobody has one to choose. -/
theorem State.nobody_chooses {state : State}
    (single : ∀ side, (state.player side).conflicted = false) :
    (state.both Player.sweep).chooser = none := by
  unfold State.chooser
  rw [List.find?_eq_none]
  intro side _
  have same : (state.both Player.sweep).player side = (state.player side).sweep := by
    cases side <;> rfl
  rw [same, Player.conflicted_sublist (first := (state.player side).sweep)
    (List.Sublist.map _ List.filter_sublist) (single side)]
  exact Bool.false_ne_true

/-- Spec: events.md, "Priority".
Why: saying who moves ends what was remembered. A pass gives it to the other player, who has no
legend to choose first. -/
theorem State.checked_grant {state : State} (tidy : Tidy state) (memory : Memory) (side : Side)
    (passed : Bool)
    (holds : side = if passed && (state.both Player.sweep).chooser.isNone then state.acting.other
      else state.holder memory) :
    state.Checked memory (state.grantEvents side passed) {} := by
  unfold State.grantEvents
  split
  · rename_i none
    exact State.checked_lost (by simp [State.fits, State.player, none]) rfl
  split
  · rename_i none
    exact State.checked_lost (by simp [State.fits, State.player, none]) rfl
  have dies : ∀ (player : Player) (owner : Side), ∀ event ∈ player.deaths owner,
      event.free = true := by
    intro player owner event inside
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
    rfl
  have first := State.replay_deaths tidy .a
  have middle := tidy.replay first
  have second := State.replay_deaths middle .b
  have same : (state.update .a Player.sweep).player .b = state.player .b := rfl
  rw [same] at second
  rw [show state.a = state.player .a from rfl, show state.b = state.player .b from rfl,
    List.append_assoc]
  refine State.checked_append first (State.checked_free (dies _ _) first)
    (State.checked_append second (State.checked_free (dies _ _) second) ?_)
  have swept : (state.update .a Player.sweep).update .b Player.sweep = state.both Player.sweep := rfl
  have kept : (state.both Player.sweep).holder memory = state.holder memory := rfl
  have acting : (state.both Player.sweep).acting = state.acting := rfl
  rw [swept]
  cases chosen : (state.both Player.sweep).chooser with
  | some owner =>
    rw [chosen] at holds
    simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at holds
    refine State.checked_cons ?_ rfl (State.checked_nil _ _)
    simp [State.fits, chosen, kept, holds]
  | none =>
    rw [chosen] at holds
    simp only [Option.isNone_none, Bool.and_true] at holds
    refine State.checked_cons ?_ rfl (State.checked_nil _ _)
    simp only [State.fits, kept, acting, decide_eq_true_eq]
    exact holds

/-- Spec: chapter 5, "the pools empty".
Why: a change of step or phase; only a pool with mana is said to empty. -/
theorem State.checked_enter (state : State) (memory : Memory) (phase : Phase) :
    state.Checked memory (state.enterEvents phase) { memory with stepped := true } := by
  unfold State.enterEvents
  cases first : state.a.pool.isEmpty <;> cases second : state.b.pool.isEmpty <;>
    simp [State.Checked, State.check, State.recall, State.record, State.fits, Memory.note,
      State.player, State.update, first, second]

/-- Spec: events.md, "Entering cleanup".
Why: the end of a turn. -/
theorem State.checked_finishTurn {state : State} (tidy : Tidy state) (memory : Memory) :
    state.Checked memory state.finishTurnEvents {} := by
  let next : State :=
    { (state.both Player.heal).update state.active.other Player.untap with
      turn := state.turn + 1, active := state.active.other, grants := [] }
  have begun : state.replay [.cleanup, .turn (state.turn + 1) state.active.other,
      .untap state.active.other] = some (.next next) := by
    have healed : state.record .cleanup
        = some (.next { state.both Player.heal with grants := [] }) := rfl
    rw [State.replay_cons _ healed, State.replay_cons _ rfl, State.replay_one rfl]
    refine congrArg some (congrArg Outcome.next ?_)
    simp only [next]
    cases state.active <;> rfl
  have first : state.Checked memory [.cleanup, .turn (state.turn + 1) state.active.other,
      .untap state.active.other] memory := by
    refine State.checked_cons rfl rfl (State.checked_cons ?_ rfl
      (State.checked_cons ?_ rfl (State.checked_nil _ _)))
    · simp [State.fits, State.both]
    · simp [State.fits]
  have entered := State.replay_enter next .upkeep
  have tidied := (tidy.replay begun).replay entered
  unfold State.finishTurnEvents
  simp only
  rw [List.append_assoc]
  exact State.checked_append begun first
    (State.checked_append entered (State.checked_enter next memory .upkeep)
      (State.checked_grant tidied _ _ _ rfl))

/-! ## Combat damage -/

/-- Spec: events.md, `damage`.
Why: damage names no one to disagree with. -/
theorem dealt_free {source : Source} {to : Target} {amount : Nat} {keywords : List Keyword}
    {event : Event} (inside : event ∈ dealt source to amount keywords) : event.free = true := by
  unfold dealt at inside
  split at inside
  · cases inside
  · cases List.mem_singleton.mp inside
    rfl

/-- Spec: events.md, `gain`.
Why: a gain of combat damage comes from that player's creature with lifelink. -/
theorem State.lifelinked {state : State} {side : Side}
    (some_ : lifelinkGain (if side = state.active then state.attackerHits else state.blockerHits)
      ≠ 0) : state.lifelinking side = true := by
  obtain ⟨hit, member, linked⟩ : ∃ hit ∈ (if side = state.active then state.attackerHits
      else state.blockerHits), Keyword.lifelink ∈ hit.1.keywords := by
    unfold lifelinkGain at some_
    generalize (if side = state.active then state.attackerHits else state.blockerHits) = hits
      at some_ ⊢
    cases held : hits.filter fun hit => decide (.lifelink ∈ hit.1.keywords) with
    | nil => rw [held] at some_; exact absurd rfl some_
    | cons hit rest =>
      have among := List.mem_filter.mp (held ▸ List.mem_cons_self (a := hit) (l := rest))
      exact ⟨hit, among.1, by simpa using among.2⟩
  unfold State.lifelinking
  rw [List.any_eq_true]
  have attacks : ∀ p ∈ state.attacking, Keyword.lifelink ∈ p.keywords →
      ∃ x ∈ (state.player state.active).battlefield,
        (decide (.lifelink ∈ x.keywords) &&
          if state.active = state.active then decide (x.number ∈ state.attackers)
          else state.blocks.any (·.1 = x.number)) = true := by
    intro p attacking has
    have among := List.mem_filter.mp attacking
    simp only [Bool.and_eq_true, decide_eq_true_eq] at among
    exact ⟨p, among.1, by simp [has, among.2.2]⟩
  split at member
  · rename_i mine
    subst mine
    rcases List.mem_append.mp member with over | blocked
    · obtain ⟨p, attacking, rfl⟩ := List.mem_map.mp over
      exact attacks p attacking linked
    · obtain ⟨blocker, _, among⟩ := List.mem_flatMap.mp blocked
      obtain ⟨attacker, attacking, made⟩ := List.mem_filterMap.mp among
      dsimp only at made
      split at made
      · cases made
        exact attacks attacker attacking linked
      · cases made
  · rename_i theirs
    have other : side = state.active.other := by
      revert theirs; cases side <;> cases state.active <;> simp [Side.other]
    subst other
    obtain ⟨attacker, _, among⟩ := List.mem_flatMap.mp member
    unfold State.toAttacker at among
    split at among
    · obtain ⟨p, blocking, same⟩ := List.mem_map.mp among
      cases same
      have held := List.mem_filter.mp blocking
      simp only [Bool.and_eq_true, decide_eq_true_eq] at held
      refine ⟨p, held.1, ?_⟩
      rw [ite_eq_right theirs]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      exact ⟨linked, _, held.2.2, rfl⟩
    · cases among

/-- Spec: events.md, "Combat damage".
Why: each gain is its player's, and damage names no one to disagree with. -/
theorem State.checked_deal {state : State} (tidy : Tidy state) (memory : Memory)
    (quiet : memory.resolving = none) : state.Checked memory state.dealEvents memory := by
  let cleared : Player → Player := fun player =>
    { player with battlefield := player.battlefield.map fun (permanent : Permanent) =>
        { permanent with struckEarly := permanent.note state.phase, touched := false } }
  let begun : State := { state.both cleared with assigned := [] }
  let amount : Side → Nat := fun side =>
    lifelinkGain (if side = state.active then state.attackerHits else state.blockerHits)
  have first : state.replay [.combatDamage] = some (.next begun) := State.replay_one rfl
  have second := State.replay_gain begun .a (amount .a)
  let between := begun.update .a fun player => { player with life := player.life + amount .a }
  have third := State.replay_gain between .b (amount .b)
  have unchanged : ∀ (now : State), now.active = state.active → now.blocks = state.blocks →
      now.attackers = state.attackers →
      (∀ side, (now.player side).battlefield = (begun.player side).battlefield) →
      ∀ side, now.lifelinking side = state.lifelinking side := by
    intro now active blocks attackers field side
    have was : (begun.player side).battlefield = (cleared (state.player side)).battlefield := by
      cases side <;> rfl
    unfold State.lifelinking
    rw [field, was, active, blocks, attackers]
    simp only [cleared, List.any_map]
    rfl
  have gains : ∀ (now : State) (side : Side), now.lifelinking side = state.lifelinking side →
      now.Checked memory (gained side (amount side)) memory := by
    intro now side same
    unfold gained
    split
    · exact now.checked_nil _
    · rename_i some_
      refine State.checked_cons ?_ rfl (State.checked_nil _ _)
      simp only [State.fits, quiet, same]
      exact State.lifelinked some_
  have damaged : ∀ event ∈ state.damageEvents, event.free = true := by
    intro event inside
    obtain ⟨_, _, _, _, rfl, _⟩ := State.damage_only state event inside
    rfl
  have whole := State.replay_deal tidy
  have shape : state.dealEvents = [.combatDamage] ++ (gained .a (amount .a)
      ++ (gained .b (amount .b) ++ state.damageEvents)) := by
    unfold State.dealEvents State.damageEvents
    simp only [amount, List.append_assoc]
  rw [shape] at whole ⊢
  rw [State.replay_append _ first, State.replay_append _ second,
    State.replay_append _ third] at whole
  exact State.checked_append first
    (State.checked_cons rfl rfl (State.checked_nil _ _))
    (State.checked_append second (gains begun .a (unchanged begun rfl rfl rfl (fun _ => rfl) .a))
      (State.checked_append third (gains between .b (unchanged between rfl rfl rfl
        (fun side => by cases side <;> rfl) .b))
        (State.checked_free damaged whole)))

/-- Spec: events.md, "combat damage and priority".
Why: a deal and the priority after it. -/
theorem State.checked_strike {state : State} (tidy : Tidy state) (memory : Memory)
    (quiet : memory.resolving = none) (holds : state.holder memory = state.active) :
    state.Checked memory state.strikeEvents {} := by
  have dealing := State.replay_deal tidy
  have kept : state.deal.holder memory = state.holder memory := by
    have stage : state.deal.stage = state.stage ∧ state.deal.acting = state.acting := by
      unfold State.deal
      cases state.active <;> exact ⟨rfl, rfl⟩
    unfold State.holder
    rw [stage.1, stage.2, (State.deal_next state).2.2.1]
  exact State.checked_append dealing (State.checked_deal tidy memory quiet)
    (State.checked_grant (tidy.replay dealing) _ _ _ (by
      rw [kept, holds]
      rfl))

/-! ## Steps -/

/-- Spec: events.md, "Second pass, stack empty".
Why: what a step or phase begins with. -/
theorem State.checked_begin {state : State} (tidy : Tidy state) (memory : Memory)
    (quiet : memory.resolving = none) (phase : Phase) :
    state.Checked memory (state.beginEvents phase) {} := by
  have entering := State.replay_enter state phase
  have entered := tidy.replay entering
  unfold State.beginEvents
  dsimp only
  refine State.checked_append entering (State.checked_enter state memory phase) ?_
  generalize state.enter phase = now at entered ⊢
  have waits : ∀ (side : Side) (stage : Stage),
      now.fits { memory with stepped := true } (.await side stage) = true →
      now.Checked { memory with stepped := true } [.await side stage] {} := fun _ _ fits =>
    State.checked_cons fits rfl (State.checked_nil _ _)
  cases phase with
  | draw =>
    dsimp only
    split
    · exact State.checked_grant entered _ _ _ rfl
    split
    · rename_i card rest drawn cards drew
      have step : now.record (.draw now.active card)
          = some (.next (now.update now.active fun _ => drawn)) := by
        simp only [State.record, cards, ↓reduceIte, drew, Option.map_some]
      refine State.checked_cons (by simp [State.fits]) step ?_
      exact State.checked_grant (entered.record step) _ _ _
        (State.update_rest now now.active fun _ => drawn).2.2.1.symm
    · rename_i none
      refine State.checked_lost ?_ rfl
      have empty : (now.player now.active).library.cards = [] := by
        cases cards : (now.player now.active).library.cards with
        | nil => rfl
        | cons card rest =>
          cases drew : (now.player now.active).draw with
          | some drawn => exact absurd drew (none card rest drawn cards)
          | none =>
            unfold Player.draw at drew
            split at drew
            · rename_i held
              rw [held] at cards
              cases cards
            · cases drew
      simp [State.fits, empty]
  | attackers => exact waits _ _ (by simp [State.fits])
  | blockers => exact waits _ _ (by simp [State.fits])
  | damage early =>
    dsimp only
    split
    · exact State.checked_strike entered _ quiet rfl
    · exact waits _ _ (by simp [State.fits])
  | secondMain =>
    dsimp only
    refine State.checked_cons rfl (show now.record .endCombat
      = some (.next { now with attackers := [], blocks := [], assigned := [] }) from rfl) ?_
    exact State.checked_grant (entered.record (event := .endCombat) rfl) _ _ _ rfl
  | cleanup =>
    dsimp only
    split
    · exact waits _ _ (by simp [State.fits])
    · exact State.checked_finishTurn entered _
  | _ => exact State.checked_grant entered _ _ _ rfl

/-- Spec: events.md, the same.
Why: the end of a step or phase. -/
theorem State.checked_advance {state : State} (tidy : Tidy state) (memory : Memory)
    (quiet : memory.resolving = none) : state.Checked memory state.advanceEvents {} := by
  unfold State.advanceEvents
  split
  · exact State.checked_finishTurn tidy _
  · exact State.checked_begin tidy _ quiet _

/-! ## Resolving -/

/-- Spec: events.md, "Effects".
Why: an effect's events are free, or mana or life for the controller. -/
theorem State.effect_events {controller : Side} {source : Source} {traits : List Keyword}
    {target : Option Target} {effects : List Effect} {state : State} {event : Event}
    (inside : event ∈ state.effectEvents controller source traits target effects) :
    event.free = true ∨ (∃ colors, event = .mana controller colors)
      ∨ ∃ amount, event = .gain controller amount := by
  induction effects generalizing state with
  | nil => cases inside
  | cons effect rest ih =>
    rw [State.effectEvents] at inside
    rcases List.mem_append.mp inside with here | later
    · unfold State.actEvents at here
      split at here
      · exact .inr (.inl ⟨_, List.mem_singleton.mp here⟩)
      split at here
      · split at here
        · unfold State.affectEvents at here
          split at here
          · rcases List.mem_append.mp here with gain | hit
            · unfold gained at gain
              exact .inr (.inr ⟨_, List.mem_singleton.mp (List.mem_ite_nil_left.mp gain).2⟩)
            · exact .inl (dealt_free hit)
          all_goals refine .inl ?_
          · cases List.mem_singleton.mp here
            rfl
          · cases List.mem_singleton.mp here
            rfl
          · dsimp only at here
            rcases List.mem_append.mp here with owned | owned <;>
              · obtain ⟨_, _, one⟩ := List.mem_flatMap.mp owned
                split at one
                · cases one
                · cases List.mem_singleton.mp one
                  rfl
          · cases here
        · cases here
      · cases here
    · exact ih later

/-- Spec: events.md, "Second pass, stack not empty".
Why: what an object reports agrees with the object resolving. -/
theorem State.resolve_steady (state : State) (object : Object) :
    ∀ event ∈ state.resolveEvents object, ∀ at_ : State,
      at_.fits { resolving := some object } event = true ∧
        Memory.note { resolving := some object } at_ event = { resolving := some object } := by
  intro event inside at_
  have tried : ∀ (source : Source) (traits : List Keyword) (effects : List Effect)
      (target : Option Target),
      event ∈ state.attemptEvents object.controller source traits effects target →
      at_.fits { resolving := some object } event = true ∧
        Memory.note { resolving := some object } at_ event = { resolving := some object } := by
    intro source traits effects target among
    unfold State.attemptEvents at among
    split at among
    · rcases State.effect_events among with free | ⟨colors, rfl⟩ | ⟨amount, rfl⟩
      · exact Event.free_steady free _ _
      · exact ⟨by cases object <;> simp [State.fits, Object.controller], rfl⟩
      · exact ⟨by cases object <;> simp [State.fits, Object.controller], rfl⟩
    · cases List.mem_singleton.mp among
      exact ⟨rfl, rfl⟩
  cases object with
  | spell controller card target =>
    unfold State.resolveEvents at inside
    dsimp only at inside
    split at inside
    · cases List.mem_singleton.mp inside
      exact ⟨by simp [State.fits, Memory.spell], rfl⟩
    · rcases List.mem_append.mp inside with among | last
      · exact tried _ _ _ _ among
      · cases List.mem_singleton.mp last
        exact ⟨by simp [State.fits, Memory.spell], rfl⟩
  | ability controller source effects target => exact tried _ _ _ _ inside

/-- Spec: chapter 7, "resolving".
Why: resolving changes neither who is to receive priority nor whose turn it is. -/
theorem State.resolve_stage (state : State) (object : Object) :
    (state.resolve object).stage = state.stage ∧ (state.resolve object).active = state.active := by
  have tried : ∀ (controller : Side) (traits : List Keyword) (effects : List Effect)
      (target : Option Target),
      (state.attempt controller traits effects target).stage = state.stage ∧
        (state.attempt controller traits effects target).active = state.active := by
    intro controller traits effects target
    refine State.attempt_induct (fun after => after.stage = state.stage ∧
      after.active = state.active) controller traits ?_ state effects target
      (fun s colors _ holds => by cases controller <;> exact holds) ⟨rfl, rfl⟩
    intro s effect target _ holds
    have linked : (s.linked controller traits effect).stage = state.stage ∧
        (s.linked controller traits effect).active = state.active := by
      cases controller <;> exact holds
    generalize s.linked controller traits effect = now at linked ⊢
    unfold State.affect
    split
    · rename_i side _
      cases side <;> exact linked
    · exact linked
    · exact linked
    · exact linked
    · split <;> exact linked
    · exact linked
  cases object with
  | spell controller card target =>
    unfold State.resolve
    dsimp only
    split
    · cases controller <;> exact ⟨rfl, rfl⟩
    · have done := tried controller card.keywords card.effects target
      cases controller <;> exact done
  | ability controller source effects target => exact tried _ _ _ _

/-- Spec: events.md, "First pass" and "Second pass".
Why: passing. -/
theorem State.checked_pass {state : State} (tidy : Tidy state)
    (single : (∃ passed, state.stage = .priority passed) →
      ∀ side, (state.player side).conflicted = false) :
    state.Checked {} state.passEvents {} := by
  unfold State.passEvents
  cases stage : state.stage with
  | attacking | blocking | dividing | discarding | keeping => exact state.checked_nil _
  | priority passed =>
    cases passed with
    | false =>
      have nobody := State.nobody_chooses (single ⟨_, stage⟩)
      exact State.checked_grant tidy _ _ _ (by rw [nobody]; rfl)
    | true =>
    dsimp only
    cases stack : state.stack with
    | nil => exact State.checked_advance tidy _ rfl
    | cons top rest =>
      have popped : state.record .resolve
          = some (.next { state with stage := .priority true, stack := rest }) := by
        simp [State.record, stack, ← stage]
      have resolved := State.replay_resolve (tidy.record popped) top
      have noted : Memory.note {} state .resolve = { resolving := some top } := by
        simp [Memory.note, stack]
      have kept := State.resolve_stage { state with stage := .priority true, stack := rest } top
      dsimp only
      rw [List.cons_append]
      refine State.checked_cons rfl popped ?_
      rw [noted]
      refine State.checked_append resolved
        (State.checked_steady (State.resolve_steady _ top) resolved)
        (State.checked_grant ((tidy.record popped).replay resolved) _ _ _ ?_)
      unfold State.holder
      rw [kept.1, kept.2]
      rfl

/-! ## Moves -/

/-- Spec: events.md, "`mana` for a mana ability".
Why: its controller is the player moving. -/
theorem State.checked_manas (side : Side) (effects : List Effect) (state : State)
    (memory : Memory) (none : memory.resolving = none) (moving : state.acting = side) :
    state.Checked memory (effects.map fun effect => .mana side effect.adds) memory := by
  induction effects generalizing state with
  | nil => exact state.checked_nil _
  | cons effect rest ih =>
    refine State.checked_cons (by simp [State.fits, none, moving]) rfl ?_
    exact ih _ ((State.update_acting ..).trans moving)

/-- Spec: events.md, "Activate".
Why: the source and ability named are there, or were just sacrificed. -/
theorem State.checked_paying {state : State} (tidy : Tidy state) (number : Nat) (ability : Ability)
    (spent : List Color) (target : Option Target) {permanent : Permanent} {after : Used}
    (found : lookup (state.player state.acting).battlefield number = some permanent)
    (used : useAbility (state.player state.acting).battlefield
      (state.player state.acting).pool number ability spent = some after)
    (held : ability ∈ permanent.card.abilities)
    (replayed : state.replay (state.activateEvents number permanent ability spent target)
      = some (.next (state.used permanent ability target after))) :
    ∃ memory, state.Checked {} (state.activateEvents number permanent ability spent target)
      memory ∧ memory.resolving = none ∧ memory.stepped = false := by
  have spending : ∀ (now : State), now.acting = state.acting → ∀ (memory : Memory),
      now.Checked memory
        (if ability.cost.any Component.isMana then [.spend state.acting spent] else []) memory ∧
      ∀ mid, now.replay
          (if ability.cost.any Component.isMana then [.spend state.acting spent] else [])
        = some (.next mid) → mid.acting = state.acting := by
    intro now same memory
    split
    · refine ⟨State.checked_cons (by simp [State.fits, same]) rfl (State.checked_nil _ _), ?_⟩
      intro mid done
      rw [State.replay_one rfl] at done
      cases done
      exact (State.update_acting ..).trans same
    · refine ⟨now.checked_nil _, fun mid done => ?_⟩
      cases done
      exact same
  have tapping : ∀ (now : State) (memory : Memory),
      now.Checked memory (if .tap ∈ ability.cost then [.tap number] else []) memory ∧
      ∀ mid, now.replay (if .tap ∈ ability.cost then [.tap number] else []) = some (.next mid) →
        mid.acting = now.acting := by
    intro now memory
    split
    · refine ⟨State.checked_cons rfl rfl (State.checked_nil _ _), fun mid done => ?_⟩
      rw [State.replay_one rfl] at done
      cases done
      rfl
    · refine ⟨now.checked_nil _, fun mid done => ?_⟩
      cases done
      rfl
  let sacrificed : Memory :=
    if .sacrifice ∈ ability.cost then
      { sacrificed := some (state.acting, number, permanent.card) }
    else {}
  have sacrificing : ∀ (now : State),
      (∀ mid, now.replay (if .sacrifice ∈ ability.cost then
          [.sacrifice state.acting number permanent.card] else []) = some (.next mid) →
        now.Checked {} (if .sacrifice ∈ ability.cost then
          [.sacrifice state.acting number permanent.card] else []) sacrificed ∧
        mid.acting = now.acting) := by
    intro now mid done
    simp only [sacrificed]
    split at done
    · rename_i has
      simp only [has, ↓reduceIte]
      rw [State.replay] at done
      split at done
      · rename_i next recorded
        cases done
        refine ⟨State.checked_cons rfl recorded (State.checked_nil _ _), ?_⟩
        simp only [State.record, State.leaves] at recorded
        split at recorded
        · cases recorded
          cases state.acting <;> rfl
        · cases recorded
      · split at done <;> cases done
      · cases done
    · rename_i has
      simp only [has, ↓reduceIte]
      cases done
      exact ⟨now.checked_nil _, rfl⟩
  have quiet : sacrificed.resolving = none := by
    simp only [sacrificed]
    split <;> rfl
  have unstepped : sacrificed.stepped = false := by
    simp only [sacrificed]
    split <;> rfl
  unfold State.activateEvents at replayed ⊢
  obtain ⟨three, paid, rest⟩ := State.replay_prefix replayed
  rw [List.append_assoc] at paid ⊢
  rw [List.append_assoc]
  obtain ⟨one, spentDone, others⟩ := State.replay_prefix paid
  have oneActing := (spending state rfl {}).2 one spentDone
  obtain ⟨two, tappedDone, sacrificeDone⟩ :
      ∃ two, one.replay (if .tap ∈ ability.cost then [.tap number] else []) = some (.next two) ∧
        two.replay (if .sacrifice ∈ ability.cost then
          [.sacrifice state.acting number permanent.card] else []) = some (.next three) := by
    by_cases has : Component.sacrifice ∈ ability.cost
    · simp only [has, ↓reduceIte] at others ⊢
      exact State.replay_prefix others
    · simp only [has, ↓reduceIte, List.append_nil] at others ⊢
      exact ⟨three, others, rfl⟩
  have twoActing := ((tapping one {}).2 two tappedDone).trans oneActing
  have sacrifice := sacrificing two three sacrificeDone
  have threeActing := sacrifice.2.trans twoActing
  have front : state.Checked {} (((if ability.cost.any Component.isMana then
        [.spend state.acting spent] else [])
      ++ (if .tap ∈ ability.cost then [.tap number] else []))
      ++ (if .sacrifice ∈ ability.cost then
        [.sacrifice state.acting number permanent.card] else [])) sacrificed := by
    rw [List.append_assoc]
    exact State.checked_append spentDone (spending state rfl {}).1
      (State.checked_append tappedDone (tapping one {}).1 sacrifice.1)
  have whole : state.replay ((if ability.cost.any Component.isMana then
        [.spend state.acting spent] else [])
      ++ ((if .tap ∈ ability.cost then [.tap number] else [])
      ++ (if .sacrifice ∈ ability.cost then
        [.sacrifice state.acting number permanent.card] else []))) = some (.next three) := paid
  have glue : ∀ (tail : List Event) (memory : Memory),
      three.Checked sacrificed tail memory →
      state.Checked {} ((if ability.cost.any Component.isMana then
          [.spend state.acting spent] else [])
        ++ ((if .tap ∈ ability.cost then [.tap number] else [])
        ++ ((if .sacrifice ∈ ability.cost then
          [.sacrifice state.acting number permanent.card] else []) ++ tail))) memory := by
    intro tail memory checked
    have joined := State.checked_append whole (by simpa only [List.append_assoc] using front)
      checked
    simpa only [List.append_assoc] using joined
  cases kind : ability.isMana with
  | true =>
    rw [kind] at rest
    simp only [↓reduceIte] at rest ⊢
    exact ⟨sacrificed, glue _ _ (State.checked_manas _ _ _ _ quiet threeActing), quiet, unstepped⟩
  | false =>
    rw [kind] at rest
    simp only [Bool.false_eq_true, ↓reduceIte] at rest ⊢
    refine ⟨_, glue _ _ (State.checked_cons ?_
      (show three.record (.activate state.acting number permanent.card ability target)
        = some (.next (state.used permanent ability target after)) from ?_)
      (State.checked_nil _ _)), quiet, unstepped⟩
    · simp only [State.fits, threeActing, decide_true, Bool.true_and, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨?_, held⟩
      by_cases has : Component.sacrifice ∈ ability.cost
      · exact .inr (by simp [sacrificed, has])
      refine .inl ?_
      have board : (three.player state.acting).battlefield = after.battlefield := by
        rw [State.replay] at rest
        split at rest
        · rename_i next recorded
          cases rest
          simp only [State.record, Option.some.injEq, Outcome.next.injEq] at recorded
          have players : ∀ side, three.player side
              = (state.used permanent ability target after).player side := by
            intro side
            rw [← recorded]
            cases side <;> rfl
          rw [players]
          simp only [State.used, kind, Bool.false_eq_true, ↓reduceIte]
          cases acting : state.acting <;> simp [State.player, State.update, acting]
        · split at rest <;> cases rest
        · cases rest
      rw [board]
      obtain ⟨before, same, later, paid, split, again, among, taken, pooled, shape⟩ :=
        useAbility_some used
      rw [found] at again
      cases again
      have source := (payFrom_parts _ _ _ among).choose_spec.2.2.2.2.2.2
      change paid.source = _ at source
      rcases shape with ⟨none, _, _⟩ | ⟨now, some_, kept, _⟩
      · rw [source, ite_eq_right has] at none
        split at none <;> cases none
      · have same : now.card = permanent.card ∧ now.number = permanent.number := by
          rw [source, ite_eq_right has] at some_
          split at some_ <;> cases some_ <;> exact ⟨rfl, rfl⟩
        have named : permanent.number = number := by
          unfold lookup at found
          have := List.find?_some found
          exact of_decide_eq_true this
        have numbers : ((before ++ now :: later).map (·.number)).Nodup := by
          have distinct := tidy.side state.acting
          rw [split] at distinct
          simpa [same.2] using distinct
        have there : lookup (before ++ now :: later) number = some now := by
          rw [← named, ← same.2]
          exact lookup_of_mem numbers (by simp)
        rw [kept, there]
        simp [same.1]
    · rw [State.replay] at rest
      split at rest
      · rename_i next recorded
        cases rest
        exact recorded
      · split at rest <;> cases rest
      · cases rest

/-- Spec: events.md, LOG-1.1, "disagrees with the state".
Why: nothing a legal move reports is refused. -/
theorem State.checked_events {state : State} (tidy : Tidy state)
    (single : (∃ passed, state.stage = .priority passed) →
      ∀ side, (state.player side).conflicted = false) {move : Move}
    (legal : move ∈ state.moves) : state.Checked {} (state.events move) {} := by
  have offered := State.offered legal
  have replayed := State.replay_events tidy legal
  have hand : ∀ (card : Card) (change : Player → Player),
      card ∈ (state.player state.acting).hand →
      state.fromHand state.acting card change
        = some (state.update state.acting fun player =>
            change { player with hand := player.hand.erase card }) :=
    fun card change held => ite_eq_left held
  have moved : ∀ (passed : Bool), state.stage = .priority passed → ∀ (now : State)
      (memory : Memory), now.stage = state.stage → now.acting = state.acting →
      memory.resolving = none → memory.stepped = false → state.acting = now.holder memory := by
    intro passed stage now memory staged acting quiet unstepped
    simp [State.holder, staged, acting, stage, quiet, unstepped]
  cases move with
  | land card =>
    have step : state.record (.land state.acting card state.number)
        = some (.next { state.update state.acting (fun player =>
            { player.enter state.number card with
              hand := player.hand.erase card
              landsPlayed := player.landsPlayed + 1 }) with number := state.number + 1 }) := by
      simp only [State.record, ↓reduceIte, hand card _ offered, Option.map_some]
      rfl
    unfold State.events
    dsimp only
    obtain ⟨⟨passed, stage⟩, _⟩ := State.land_mem legal
    have rest := State.update_rest state state.acting fun player =>
      { player.enter state.number card with
        hand := player.hand.erase card
        landsPlayed := player.landsPlayed + 1 }
    exact State.checked_cons (by simp [State.fits]) step
      (State.checked_grant (tidy.record step) _ _ _
        (moved passed stage _ {} rest.2.2.2.2.1 rest.2.2.2.1 rfl rfl))
  | cast card spent target =>
    let held : State := { state.update state.acting (fun player =>
      { player with hand := player.hand.erase card }) with
      stack := .spell state.acting card target :: state.stack }
    have first : state.record (.cast state.acting card target) = some (.next held) := by
      simp only [State.record, hand card _ offered, Option.map_some, held, id]
      cases state.acting <;> rfl
    have second : held.record (.spend state.acting spent)
        = some (.next { state.update state.acting (fun player =>
            { player with
              hand := player.hand.erase card
              pool := spent.foldl List.erase player.pool }) with
          stack := .spell state.acting card target :: state.stack }) := by
      simp only [State.record, held]
      cases state.acting <;> rfl
    have same : held.acting = state.acting := State.update_acting ..
    unfold State.events
    dsimp only
    refine State.checked_cons (by simp [State.fits]) first
      (State.checked_cons (by simp [State.fits, same]) second ?_)
    obtain ⟨⟨passed, stage⟩, _⟩ := State.cast_mem legal
    have rest := State.update_rest state state.acting fun player =>
      { player with
        hand := player.hand.erase card
        pool := spent.foldl List.erase player.pool }
    exact State.checked_grant ((tidy.record first).record second) _ _ _
      (moved passed stage _ {} rest.2.2.2.2.1 rest.2.2.2.1 rfl rfl)
  | activate number ability spent target =>
    obtain ⟨p, there, held⟩ := offered
    unfold State.events
    dsimp only
    rw [there]
    cases used : useAbility (state.player state.acting).battlefield
        (state.player state.acting).pool number ability spent with
    | none => exact state.checked_nil _
    | some after =>
      dsimp only
      have paying := State.replay_paying tidy number ability spent target there used
      obtain ⟨memory, checked, quiet, unstepped⟩ :=
        State.checked_paying tidy number ability spent target there used held paying
      obtain ⟨⟨passed, stage⟩, _⟩ := State.activate_mem legal
      have same : (state.used p ability target after).stage = state.stage ∧
          (state.used p ability target after).acting = state.acting := by
        unfold State.used
        dsimp only
        split <;> cases acting : state.acting <;> simp [State.update, acting]
      exact State.checked_append paying checked
        (State.checked_grant (tidy.replay paying) _ _ _
          (moved passed stage _ memory same.1 same.2 quiet unstepped))
  | pass => exact State.checked_pass tidy single
  | attack number =>
    refine State.checked_free (fun event inside => ?_) replayed
    unfold State.events at inside
    dsimp only at inside
    rcases List.mem_append.mp inside with tap | last
    · split at tap
      · cases tap
      · cases List.mem_singleton.mp tap
        rfl
    · cases List.mem_singleton.mp last
      rfl
  | block blocker attacker =>
    exact State.checked_cons rfl rfl (State.checked_nil _ _)
  | done =>
    unfold State.events
    cases stage : state.stage with
    | priority => exact state.checked_nil _
    | attacking | blocking =>
      exact State.checked_grant tidy _ _ _ (by simp [State.holder, stage])
    | dividing => exact State.checked_strike tidy _ rfl (by simp [State.holder, stage])
    | discarding | keeping => exact State.checked_advance tidy _ rfl
  | assign blocker =>
    have step : state.record (.assign blocker)
        = some (.next { state with assigned := blocker :: state.assigned }) := rfl
    unfold State.events
    dsimp only
    refine State.checked_cons rfl step ?_
    split
    · exact State.checked_strike (tidy.record step) _ rfl
        (by simp [State.holder, (State.assign_mem legal).1])
    · exact State.checked_nil _ _
  | discard card =>
    have step : state.record (.discard state.acting card)
        = some (.next (state.update state.acting fun player =>
            { player with
              hand := player.hand.erase card
              graveyard := player.graveyard ++ [card] })) := by
      simp only [State.record, hand card _ offered, Option.map_some]
    unfold State.events
    dsimp only
    refine State.checked_cons (by simp [State.fits]) step ?_
    split
    · exact State.checked_nil _ _
    · exact State.checked_advance (tidy.record step) _ rfl
  | keep number =>
    unfold State.events
    cases stage : state.stage with
    | priority | attacking | blocking | dividing | discarding => exact state.checked_nil _
    | keeping side =>
      have kept := State.replay_keep tidy number
      have rest := State.update_rest state state.acting (·.keep number)
      refine State.checked_append kept (State.checked_free (fun event inside => ?_) kept)
        (State.checked_grant (tidy.replay kept) _ _ _
          (by simp [State.holder, rest.2.2.2.2.1, stage]))
      unfold State.keepEvents at inside
      dsimp only at inside
      split at inside
      · cases inside
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
        rfl

end Mtg
