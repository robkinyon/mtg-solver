import Mtg.StepLemmas

/-! What stays true from the deal on. Checked by Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

/-- What holds of every state reached from the deal. -/
structure Inv (state : State) : Prop where
  settled : Spec.Settled state
  untap : state.phase ≠ .untap
  cleanup : state.phase = .cleanup ↔ state.stage = .discarding
  blocking : state.stage = .blocking → state.acting = state.active.other
  single : (∃ passed, state.stage = .priority passed) →
    ∀ side, (state.player side).conflicted = false

/-- Spec: chapter 6, "state-based actions: each time a player would receive priority".
Why: given priority outside untap and cleanup, all of it holds. -/
theorem Inv.granted {before next : State} {side : Side} {passed : Bool}
    (moved : before.grant side passed = .next next) (untap : before.phase ≠ .untap)
    (cleanup : before.phase ≠ .cleanup) : Inv next := by
  obtain ⟨_, phased, _, shape, _⟩ := State.grant_next moved
  refine ⟨State.grant_settled moved, phased ▸ untap, ?_, fun blocking => ?_, fun priority => ?_⟩
  · rw [phased]
    rcases shape with ⟨_, staged, _⟩ | staged <;> rw [staged] <;>
      exact ⟨fun now => absurd now cleanup, nofun⟩
  · rcases shape with ⟨_, staged, _⟩ | staged <;> rw [staged] at blocking <;> cases blocking
  · rcases shape with ⟨_, _, single⟩ | staged
    · exact single
    · obtain ⟨_, now⟩ := priority
      rw [staged] at now
      cases now

/-- Spec: chapter 6, "turns".
Why: every way a step or phase ends keeps it. -/
theorem Inv.advanced {state next : State} (settled : Spec.Settled state)
    (moved : state.advance = .next next) : Inv next := by
  have finished : state.finishTurn = .next next → Inv next := fun done =>
    Inv.granted done (show Phase.upkeep ≠ .untap by decide)
      (show Phase.upkeep ≠ .cleanup by decide)
  have granted : ∀ (before : State) (side : Side), before.phase ≠ .untap →
      before.phase ≠ .cleanup → before.grant side false = .next next → Inv next :=
    fun _ _ untap cleanup done => Inv.granted done untap cleanup
  have awaited : ∀ (phase : Phase) (side : Side) (stage : Stage),
      (state.enter phase).await side stage = .next next → phase ≠ .untap →
      (phase = .cleanup ↔ stage = .discarding) → (stage = .blocking → side = state.active.other) →
      (∀ passed, stage ≠ .priority passed) → Inv next := by
    intro phase side stage done untap cleanup blocking declaring
    cases done
    exact ⟨settled, untap, cleanup, blocking, fun ⟨passed, now⟩ => absurd now (declaring passed)⟩
  have damageStep : ∀ early, state.begin (.damage early) = .next next → Inv next := by
    intro early step
    simp only [State.begin] at step
    split at step
    · have phase := (State.deal_next (state.enter (.damage early))).2.1
      exact Inv.granted step (by rw [phase]; exact (show Phase.damage early ≠ .untap by nofun))
        (by rw [phase]; exact (show Phase.damage early ≠ .cleanup by nofun))
    · exact awaited (.damage early) _ _ step nofun ⟨nofun, nofun⟩ nofun nofun
  unfold State.advance at moved
  split at moved
  · exact finished moved
  rename_i other
  unfold State.following at moved
  cases now : state.phase <;> rw [now] at moved <;> simp only at moved
  case cleanup => exact absurd now other
  case untap =>
    exact granted (state.enter .upkeep) _ (show Phase.upkeep ≠ .untap by decide)
      (show Phase.upkeep ≠ .cleanup by decide) moved
  case upkeep =>
    simp only [State.begin] at moved
    split at moved
    · exact granted (state.enter .draw) _ (show Phase.draw ≠ .untap by decide)
        (show Phase.draw ≠ .cleanup by decide) moved
    split at moved
    · cases moved
    rename_i drawn _
    obtain ⟨_, phased, _⟩ := State.update_rest (state.enter .draw) (state.enter .draw).active
      fun _ => drawn
    exact Inv.granted moved (by rw [phased]; exact (show Phase.draw ≠ .untap by decide))
      (by rw [phased]; exact (show Phase.draw ≠ .cleanup by decide))
  case draw =>
    exact granted (state.enter .firstMain) _ (show Phase.firstMain ≠ .untap by decide)
      (show Phase.firstMain ≠ .cleanup by decide) moved
  case firstMain =>
    exact granted (state.enter .beginCombat) _ (show Phase.beginCombat ≠ .untap by decide)
      (show Phase.beginCombat ≠ .cleanup by decide) moved
  case beginCombat => exact awaited .attackers _ _ moved (by decide) ⟨nofun, nofun⟩ nofun nofun
  case attackers =>
    split at moved
    · exact granted (state.enter .endCombat) _ (show Phase.endCombat ≠ .untap by decide)
        (show Phase.endCombat ≠ .cleanup by decide) moved
    · exact awaited .blockers _ _ moved (by decide) ⟨nofun, nofun⟩ (fun _ => rfl) nofun
  case blockers =>
    split at moved
    · exact granted (state.enter .endCombat) _ (show Phase.endCombat ≠ .untap by decide)
        (show Phase.endCombat ≠ .cleanup by decide) moved
    exact damageStep state.hasEarly moved
  case damage early =>
    split at moved
    · exact damageStep false moved
    · exact granted (state.enter .endCombat) _ (show Phase.endCombat ≠ .untap by decide)
        (show Phase.endCombat ≠ .cleanup by decide) moved
  case endCombat =>
    exact Inv.granted moved (show Phase.secondMain ≠ .untap by decide)
      (show Phase.secondMain ≠ .cleanup by decide)
  case secondMain =>
    exact granted (state.enter .ending) _ (show Phase.ending ≠ .untap by decide)
      (show Phase.ending ≠ .cleanup by decide) moved
  case ending =>
    simp only [State.begin] at moved
    split at moved
    · exact awaited .cleanup _ _ moved (by decide) ⟨fun _ => rfl, fun _ => rfl⟩ nofun nofun
    · exact Inv.granted moved (show Phase.upkeep ≠ .untap by decide)
        (show Phase.upkeep ≠ .cleanup by decide)

/-- Spec: chapter 6, "legal moves".
Why: every legal move keeps it. -/
theorem Inv.move {state next : State} {move : Move} (inv : Inv state)
    (legal : move ∈ state.moves) (moved : state.apply move = .next next) : Inv next := by
  -- With priority, or a declaration, the phase is neither untap nor cleanup.
  have open_ : state.stage ≠ .discarding → state.phase ≠ .cleanup :=
    fun stage cleanup => stage (inv.cleanup.mp cleanup)
  have priority : (∃ passed, state.stage = .priority passed) → state.phase ≠ .cleanup := by
    rintro ⟨passed, now⟩
    exact open_ (by rw [now]; nofun)
  have granted : ∀ (before : State) (side : Side) (passed : Bool), before.phase = state.phase →
      state.phase ≠ .cleanup → before.grant side passed = .next next → Inv next :=
    fun before _ _ same cleanup done =>
      Inv.granted done (same ▸ inv.untap) (same ▸ cleanup)
  have dealt : ∀ (before : State) (side : Side) (passed : Bool), before.phase = state.phase →
      state.phase ≠ .cleanup → before.deal.grant side passed = .next next → Inv next :=
    fun before side passed same cleanup done =>
      granted before.deal side passed ((State.deal_next before).2.1.trans same) cleanup done
  cases move with
  | land card =>
    obtain ⟨now, _⟩ := State.land_mem legal
    refine granted _ _ _ ?_ (priority now) moved
    cases state.acting <;> rfl
  | cast card spent target =>
    obtain ⟨now, _⟩ := State.cast_mem legal
    refine granted _ _ _ ?_ (priority now) moved
    cases state.acting <;> rfl
  | activate number ability spent target =>
    obtain ⟨now, _⟩ := State.activate_mem legal
    simp only [State.apply] at moved
    split at moved
    · rename_i permanent used _ _
      refine granted _ _ _ ?_ (priority now) moved
      cases ability.isMana <;> cases state.acting <;> rfl
    · cases moved
      exact inv
  | pass =>
    obtain ⟨⟨passed, now⟩, _⟩ := State.priority_of_mem legal (.inr (.inr (.inr rfl)))
    have cleanup := priority ⟨passed, now⟩
    simp only [State.apply, State.pass, now] at moved
    cases passed with
    | false => exact granted _ _ _ rfl cleanup moved
    | true =>
      simp only at moved
      split at moved
      · rename_i top rest stacked
        exact granted _ _ _
          (State.resolve_within (state := { state with stage := .priority true }) stacked
            (legal := True)).phase
          cleanup moved
      · exact Inv.advanced inv.settled moved
  | attack number =>
    obtain ⟨now, _⟩ := State.attack_mem legal
    cases moved
    obtain ⟨_, phase, active, acting, stage, _⟩ :=
      State.update_rest state state.acting (·.change number Permanent.onAttack)
    have settled : Spec.Settled
        (state.update state.acting (·.change number Permanent.onAttack)) := by
      intro permanent member
      have changed : ∀ s, permanent ∈ ((state.update state.acting
            (·.change number Permanent.onAttack)).player s).battlefield →
          ∃ old ∈ (state.player s).battlefield, permanent.dies = old.dies := by
        intro s inside
        rw [State.update_player] at inside
        split at inside
        · rename_i mine
          obtain ⟨old, has, same⟩ := List.mem_map.mp inside
          refine ⟨old, mine ▸ has, ?_⟩
          rw [← same]
          split <;> rfl
        · exact ⟨permanent, inside, rfl⟩
      rcases List.mem_append.mp member with inside | inside
      · obtain ⟨old, has, same⟩ := changed .a inside
        exact same.trans (inv.settled old (List.mem_append_left _ has))
      · obtain ⟨old, has, same⟩ := changed .b inside
        exact same.trans (inv.settled old (List.mem_append_right _ has))
    refine ⟨settled, ?_, ?_, ?_, ?_⟩
    · exact fun untap => inv.untap (phase.symm.trans untap)
    · show (state.update _ _).phase = .cleanup ↔ (state.update _ _).stage = .discarding
      rw [phase, stage]
      exact inv.cleanup
    · show (state.update _ _).stage = .blocking → (state.update _ _).acting
        = (state.update _ _).active.other
      rw [stage, acting, active]
      exact inv.blocking
    · rintro ⟨_, later⟩
      rw [stage, now] at later
      cases later
  | block blocker attacker =>
    obtain ⟨now, _⟩ := State.block_mem legal
    cases moved
    refine ⟨inv.settled, inv.untap, inv.cleanup, inv.blocking, fun ⟨_, later⟩ => ?_⟩
    change state.stage = _ at later
    rw [now] at later
    cases later
  | done =>
    simp only [State.apply] at moved
    cases now : state.stage <;> rw [now] at moved <;> simp only at moved
    case attacking => exact granted _ _ _ rfl (open_ (by rw [now]; nofun)) moved
    case blocking => exact granted _ _ _ rfl (open_ (by rw [now]; nofun)) moved
    case dividing => exact dealt _ _ _ rfl (open_ (by rw [now]; nofun)) moved
    case discarding => exact Inv.advanced inv.settled moved
    case keeping => exact Inv.advanced inv.settled moved
    case priority =>
      cases moved
      exact inv
  | keep number =>
    obtain ⟨⟨_, now⟩, _⟩ := State.keep_mem legal
    simp only [State.apply, now] at moved
    refine granted _ _ _ ?_ (open_ (by rw [now]; nofun)) moved
    exact (State.update_rest state _ _).2.1
  | assign blocker =>
    obtain ⟨now, _⟩ := State.assign_mem legal
    have cleanup := open_ (by rw [now]; nofun)
    simp only [State.apply] at moved
    split at moved
    · exact dealt { state with assigned := blocker :: state.assigned } _ _ rfl cleanup moved
    · cases moved
      refine ⟨inv.settled, inv.untap, inv.cleanup, inv.blocking, fun ⟨_, later⟩ => ?_⟩
      change state.stage = _ at later
      rw [now] at later
      cases later
  | discard card =>
    have discarding := (State.discard_mem legal).1
    simp only [State.apply] at moved
    obtain ⟨_, phase, active, acting, stage, _⟩ := State.update_rest state state.acting
      fun player => { player with
        hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }
    have settled : Spec.Settled (state.update state.acting fun player => { player with
        hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }) := by
      intro permanent member
      refine inv.settled permanent ?_
      revert member
      cases state.acting <;> exact id
    split at moved
    · cases moved
      refine ⟨settled, fun untap => inv.untap (phase.symm.trans untap), ?_, ?_, ?_⟩
      · rw [phase, stage]
        exact inv.cleanup
      · rw [stage, acting, active]
        exact inv.blocking
      · rintro ⟨_, later⟩
        rw [stage, discarding] at later
        cases later
    · exact Inv.advanced settled moved

/-- Spec: chapter 6, "the deal".
Why: it holds at the start. -/
theorem Inv.start (first : Side) (mine theirs : List Card) :
    Inv (State.start first mine theirs) := by
  refine ⟨fun permanent member => ?_, show Phase.upkeep ≠ .untap by decide, ?_, nofun, ?_⟩
  · cases first <;> cases member
  · exact ⟨nofun, nofun⟩
  · intro _ side
    cases first <;> cases side <;> rfl

/-- Spec: COMBAT-3.1, "reached from the deal".
Why: so it holds of every state reached. -/
theorem Inv.reached {first : Side} {mine theirs : List Card} {state : State}
    (reached : Spec.Reachable (State.start first mine theirs) state) : Inv state := by
  induction reached with
  | start => exact .start ..
  | move _ legal moved ih => exact ih.move legal moved

end Mtg
