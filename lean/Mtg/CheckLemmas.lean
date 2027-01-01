import Mtg.EventLemmas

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
  | .step _ | .turn .. | .empty _ | .tap _ | .gain .. | .damage .. | .combatDamage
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

/-- Spec: events.md, "Priority".
Why: saying who moves ends what was remembered. -/
theorem State.checked_grant {state : State} (tidy : Tidy state) (memory : Memory) (side : Side)
    (passed : Bool) : state.Checked memory (state.grantEvents side passed) {} := by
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
  split <;> exact State.checked_cons rfl rfl (State.checked_nil _ _)

/-- Spec: chapter 5, "the pools empty".
Why: a change of step or phase. -/
theorem State.checked_enter (state : State) (memory : Memory) (phase : Phase) :
    state.Checked memory (state.enterEvents phase) memory := by
  refine State.checked_free (fun event inside => ?_) (State.replay_enter state phase)
  simp only [State.enterEvents, List.mem_append, List.mem_singleton] at inside
  rcases inside with (a | b) | rfl
  · split at a
    · cases a
    · cases List.mem_singleton.mp a
      rfl
  · split at b
    · cases b
    · cases List.mem_singleton.mp b
      rfl
  · rfl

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
    refine State.checked_cons rfl rfl (State.checked_cons rfl rfl
      (State.checked_cons ?_ rfl (State.checked_nil _ _)))
    simp [State.fits]
  have entered := State.replay_enter next .upkeep
  have tidied := (tidy.replay begun).replay entered
  unfold State.finishTurnEvents
  simp only
  rw [List.append_assoc]
  exact State.checked_append begun first
    (State.checked_append entered (State.checked_enter next memory .upkeep)
      (State.checked_grant tidied _ _ _))

/-! ## Combat damage -/

/-- Spec: events.md, `gain`.
Why: a gain names no one it could disagree with. -/
theorem gained_free {side : Side} {amount : Nat} {event : Event}
    (inside : event ∈ gained side amount) : event.free = true := by
  unfold gained at inside
  split at inside
  · cases inside
  · cases List.mem_singleton.mp inside
    rfl

/-- Spec: events.md, `damage`.
Why: nor does damage. -/
theorem dealt_free {source : Source} {to : Target} {amount : Nat} {keywords : List Keyword}
    {event : Event} (inside : event ∈ dealt source to amount keywords) : event.free = true := by
  unfold dealt at inside
  split at inside
  · cases inside
  · cases List.mem_singleton.mp inside
    rfl

/-- Spec: events.md, "Combat damage".
Why: a deal's events name no one to disagree with. -/
theorem State.deal_free (state : State) : ∀ event ∈ state.dealEvents, event.free = true := by
  intro event inside
  unfold State.dealEvents at inside
  simp only [List.mem_append, List.mem_singleton] at inside
  rcases inside with (((rfl | a) | b) | attacking) | blocking
  · rfl
  · exact gained_free a
  · exact gained_free b
  · obtain ⟨attacker, _, among⟩ := List.mem_flatMap.mp attacking
    unfold State.attackerEvents at among
    rcases List.mem_append.mp among with blockers | over
    · obtain ⟨_, _, hits⟩ := List.mem_flatMap.mp blockers
      obtain ⟨_, _, reported⟩ := List.mem_flatMap.mp hits
      split at reported
      · exact dealt_free reported
      · cases reported
    · exact dealt_free over
  · obtain ⟨_, _, among⟩ := List.mem_flatMap.mp blocking
    unfold State.blockerEvents at among
    obtain ⟨_, _, hits⟩ := List.mem_flatMap.mp among
    obtain ⟨_, _, reported⟩ := List.mem_flatMap.mp hits
    split at reported
    · exact dealt_free reported
    · cases reported

/-- Spec: events.md, "combat damage and priority".
Why: a deal and the priority after it. -/
theorem State.checked_strike {state : State} (tidy : Tidy state) (memory : Memory) :
    state.Checked memory state.strikeEvents {} := by
  have dealing := State.replay_deal tidy
  exact State.checked_append dealing (State.checked_free state.deal_free dealing)
    (State.checked_grant (tidy.replay dealing) _ _ _)

/-! ## Steps -/

/-- Spec: events.md, "Second pass, stack empty".
Why: what a step or phase begins with. -/
theorem State.checked_begin {state : State} (tidy : Tidy state) (memory : Memory)
    (phase : Phase) : state.Checked memory (state.beginEvents phase) {} := by
  have entering := State.replay_enter state phase
  have entered := tidy.replay entering
  unfold State.beginEvents
  dsimp only
  refine State.checked_append entering (State.checked_enter state memory phase) ?_
  generalize state.enter phase = now at entered ⊢
  have waits : ∀ (side : Side) (stage : Stage),
      now.Checked memory [.await side stage] {} := fun _ _ =>
    State.checked_cons rfl rfl (State.checked_nil _ _)
  cases phase with
  | draw =>
    dsimp only
    split
    · exact State.checked_grant entered _ _ _
    split
    · rename_i card rest drawn cards drew
      have step : now.record (.draw now.active card)
          = some (.next (now.update now.active fun _ => drawn)) := by
        simp only [State.record, cards, ↓reduceIte, drew, Option.map_some]
      refine State.checked_cons (by simp [State.fits]) step ?_
      exact State.checked_grant (entered.record step) _ _ _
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
  | attackers => exact waits _ _
  | blockers => exact waits _ _
  | damage early =>
    dsimp only
    split
    · exact State.checked_strike entered _
    · exact waits _ _
  | secondMain =>
    dsimp only
    refine State.checked_cons rfl (show now.record .endCombat
      = some (.next { now with attackers := [], blocks := [], assigned := [] }) from rfl) ?_
    exact State.checked_grant (entered.record (event := .endCombat) rfl) _ _ _
  | cleanup =>
    dsimp only
    split
    · exact waits _ _
    · exact State.checked_finishTurn entered _
  | _ => exact State.checked_grant entered _ _ _

/-- Spec: events.md, the same.
Why: the end of a step or phase. -/
theorem State.checked_advance {state : State} (tidy : Tidy state) (memory : Memory) :
    state.Checked memory state.advanceEvents {} := by
  unfold State.advanceEvents
  split
  · exact State.checked_finishTurn tidy _
  · exact State.checked_begin tidy _ _

/-! ## Resolving -/

/-- Spec: events.md, "Effects".
Why: an effect's events are free, or mana for the controller. -/
theorem State.effect_events {controller : Side} {source : Source} {traits : List Keyword}
    {target : Option Target} {effects : List Effect} {state : State} {event : Event}
    (inside : event ∈ state.effectEvents controller source traits target effects) :
    event.free = true ∨ ∃ colors, event = .mana controller colors := by
  induction effects generalizing state with
  | nil => cases inside
  | cons effect rest ih =>
    rw [State.effectEvents] at inside
    rcases List.mem_append.mp inside with here | later
    · unfold State.actEvents at here
      split at here
      · exact .inr ⟨_, List.mem_singleton.mp here⟩
      split at here
      · split at here
        · refine .inl ?_
          unfold State.affectEvents at here
          split at here
          · rcases List.mem_append.mp here with gain | hit
            · exact gained_free gain
            · exact dealt_free hit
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
    · rcases State.effect_events among with free | ⟨colors, rfl⟩
      · exact Event.free_steady free _ _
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

/-- Spec: events.md, "First pass" and "Second pass".
Why: passing. -/
theorem State.checked_pass {state : State} (tidy : Tidy state) :
    state.Checked {} state.passEvents {} := by
  unfold State.passEvents
  cases stage : state.stage with
  | attacking | blocking | dividing | discarding | keeping => exact state.checked_nil _
  | priority passed =>
    cases passed with
    | false => exact State.checked_grant tidy _ _ _
    | true =>
    dsimp only
    cases stack : state.stack with
    | nil => exact State.checked_advance tidy _
    | cons top rest =>
      have popped : state.record .resolve
          = some (.next { state with stage := .priority true, stack := rest }) := by
        simp [State.record, stack, ← stage]
      have resolved := State.replay_resolve (tidy.record popped) top
      have noted : Memory.note {} state .resolve = { resolving := some top } := by
        simp [Memory.note, stack]
      dsimp only
      rw [List.cons_append]
      refine State.checked_cons rfl popped ?_
      rw [noted]
      exact State.checked_append resolved
        (State.checked_steady (State.resolve_steady _ top) resolved)
        (State.checked_grant ((tidy.record popped).replay resolved) _ _ _)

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
      memory := by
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
    exact ⟨sacrificed, glue _ _ (State.checked_manas _ _ _ _ quiet threeActing)⟩
  | false =>
    rw [kind] at rest
    simp only [Bool.false_eq_true, ↓reduceIte] at rest ⊢
    refine ⟨_, glue _ _ (State.checked_cons ?_
      (show three.record (.activate state.acting number permanent.card ability target)
        = some (.next (state.used permanent ability target after)) from ?_)
      (State.checked_nil _ _))⟩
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
theorem State.checked_events {state : State} (tidy : Tidy state) {move : Move}
    (legal : move ∈ state.moves) : state.Checked {} (state.events move) {} := by
  have offered := State.offered legal
  have replayed := State.replay_events tidy legal
  have hand : ∀ (card : Card) (change : Player → Player),
      card ∈ (state.player state.acting).hand →
      state.fromHand state.acting card change
        = some (state.update state.acting fun player =>
            change { player with hand := player.hand.erase card }) :=
    fun card change held => ite_eq_left held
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
    exact State.checked_cons (by simp [State.fits]) step
      (State.checked_grant (tidy.record step) _ _ _)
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
    exact State.checked_grant ((tidy.record first).record second) _ _ _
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
      obtain ⟨memory, checked⟩ :=
        State.checked_paying tidy number ability spent target there used held paying
      exact State.checked_append paying checked
        (State.checked_grant (tidy.replay paying) _ _ _)
  | pass => exact State.checked_pass tidy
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
    cases state.stage with
    | priority => exact state.checked_nil _
    | attacking | blocking => exact State.checked_grant tidy _ _ _
    | dividing => exact State.checked_strike tidy _
    | discarding | keeping => exact State.checked_advance tidy _
  | assign blocker =>
    have step : state.record (.assign blocker)
        = some (.next { state with assigned := blocker :: state.assigned }) := rfl
    unfold State.events
    dsimp only
    refine State.checked_cons rfl step ?_
    split
    · exact State.checked_strike (tidy.record step) _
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
    · exact State.checked_advance (tidy.record step) _
  | keep number =>
    unfold State.events
    cases state.stage with
    | priority | attacking | blocking | dividing | discarding => exact state.checked_nil _
    | keeping side =>
      have kept := State.replay_keep tidy number
      refine State.checked_append kept (State.checked_free (fun event inside => ?_) kept)
        (State.checked_grant (tidy.replay kept) _ _ _)
      unfold State.keepEvents at inside
      dsimp only at inside
      split at inside
      · cases inside
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
        rfl

end Mtg
