import Mtg.Events
import Mtg.TurnLemmas
import Mtg.Spec
import Mtg.Game
import Mtg.CardLemmas
import Mtg.Payment
import Mtg.ManaLemmas
import Mtg.StepLemmas

/-! Replaying a move's events gives what making the move gives (LOG-1). Checked by Lean; nothing
here needs review. -/

namespace Mtg

open TurnGame

/-! ## Replaying in pieces -/

/-- Spec: events.md, "applying the events of a game, in order".
Why: one event that leads on, then the rest. -/
theorem State.replay_cons {state mid : State} {event : Event} (rest : List Event)
    (done : state.record event = some (.next mid)) :
    state.replay (event :: rest) = mid.replay rest := by
  simp [State.replay, done]

/-- Spec: events.md, the same.
Why: a piece that leads on, then the rest. -/
theorem State.replay_append {state mid : State} {first : List Event} (rest : List Event)
    (done : state.replay first = some (.next mid)) :
    state.replay (first ++ rest) = mid.replay rest := by
  induction first generalizing state with
  | nil =>
    cases done
    rfl
  | cons event first ih =>
    rw [State.replay] at done
    rw [List.cons_append, State.replay]
    split at done
    · rename_i after recorded
      exact ih done
    · split at done <;> cases done
    · cases done

/-! ## What replaying keeps true -/

/-- What is true of the numbers and pools of every state reached from the deal, and what replaying
needs: no two permanents share a number, none has one not yet given out, and a pool is in order. -/
structure Tidy (state : State) : Prop where
  distinct : ((Spec.permanents state).map (·.number)).Nodup
  numbered : ∀ permanent ∈ Spec.permanents state, permanent.number < state.number
  sortedA : Color.sorted state.a.pool = state.a.pool
  sortedB : Color.sorted state.b.pool = state.b.pool

/-- Spec: chapter 5, "a mana pool holds each player's unspent mana, by colour".
Why: a pool in order is listed colour by colour. -/
theorem Color.sorted_pairwise (colors : List Color) :
    (Color.sorted colors).Pairwise (fun x y => x.rank ≤ y.rank) := by
  rw [Color.sorted, List.pairwise_flatMap]
  refine ⟨fun _ _ => List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ?_⟩
  have order : Color.all.Pairwise (fun x y => x.rank ≤ y.rank) := by decide
  refine order.imp fun less x hx y hy => ?_
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact less

/-- Spec: chapter 5, the same.
Why: taking mana from a pool leaves it in order. -/
theorem Color.sorted_erased {pool : List Color} (sorted : Color.sorted pool = pool)
    (color : Color) : Color.sorted (pool.erase color) = pool.erase color := by
  have ordered : (pool.erase color).Pairwise (fun x y => x.rank ≤ y.rank) :=
    (sorted ▸ Color.sorted_pairwise pool).sublist List.erase_sublist
  refine (sorted_same _).eq_of_pairwise (le := fun x y => x.rank ≤ y.rank) ?_
    (Color.sorted_pairwise _) ordered
  intro x y _ _ one two
  have same := Nat.le_antisymm one two
  cases x <;> cases y <;> first | rfl | cases same

/-- Spec: chapter 5, "paying takes mana from the pool".
Why: paying leaves the pool in order. -/
theorem Color.sorted_spent {pool : List Color} (sorted : Color.sorted pool = pool)
    (spent : List Color) :
    Color.sorted (spent.foldl List.erase pool) = spent.foldl List.erase pool := by
  induction spent generalizing pool with
  | nil => exact sorted
  | cons color spent ih => exact ih (Color.sorted_erased sorted color)

/-- Spec: events.md.
Why: what a change to one player must keep for the state to stay tidy. -/
theorem Tidy.update {state : State} (tidy : Tidy state) (side : Side) (change : Player → Player)
    (numbers : ((change (state.player side)).battlefield.map (·.number)).Sublist
      ((state.player side).battlefield.map (·.number)))
    (pool : Color.sorted (change (state.player side)).pool = (change (state.player side)).pool) :
    Tidy (state.update side change) := by
  have all : ((Spec.permanents (state.update side change)).map (·.number)).Sublist
      ((Spec.permanents state).map (·.number)) := by
    simp only [Spec.permanents, List.map_append]
    cases side
    · exact numbers.append (List.Sublist.refl _)
    · exact (List.Sublist.refl _).append numbers
  have counter : (state.update side change).number = state.number := by cases side <;> rfl
  refine ⟨tidy.distinct.sublist all, fun p member => ?_, ?_, ?_⟩
  · obtain ⟨q, inside, same⟩ := List.mem_map.mp (all.subset (List.mem_map_of_mem member))
    rw [counter, ← same]
    exact tidy.numbered q inside
  · cases side
    · exact pool
    · exact tidy.sortedA
  · cases side
    · exact tidy.sortedB
    · exact pool

/-- Spec: events.md.
Why: the same for a change to both players. -/
theorem Tidy.both {state : State} (tidy : Tidy state) (change : Player → Player)
    (numbers : ∀ player : Player, (change player).battlefield.map (·.number)
      = player.battlefield.map (·.number))
    (pool : ∀ player : Player, (change player).pool = player.pool) : Tidy (state.both change) := by
  have sorted : ∀ side, Color.sorted (change (state.player side)).pool
      = (change (state.player side)).pool := by
    intro side
    rw [pool]
    cases side
    · exact tidy.sortedA
    · exact tidy.sortedB
  have same : ∀ player : Player, ((change player).battlefield.map (·.number)).Sublist
      (player.battlefield.map (·.number)) := fun player => by
    rw [numbers]
    exact .refl _
  exact (tidy.update .a change (same _) (sorted .a)).update .b change (same _) (sorted .b)

/-- Spec: events.md.
Why: the same for a change to the permanents with one number. -/
theorem Tidy.alter {state : State} (tidy : Tidy state) (number : Nat)
    (change : Permanent → Permanent) (same : ∀ p, (change p).number = p.number) :
    Tidy (state.alter number change) := by
  refine tidy.both _ (fun player => ?_) (fun _ => rfl)
  simp only [Player.change, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp]
  split
  · exact same p
  · rfl

/-- Spec: events.md.
Why: a permanent that enters takes the next number. -/
theorem Tidy.entered {state : State} (tidy : Tidy state) (side : Side)
    (change : Player → Player) (card : Card)
    (board : (change (state.player side)).battlefield
      = (state.player side).battlefield ++ [.entering state.number card])
    (pool : (change (state.player side)).pool = (state.player side).pool) :
    Tidy { state.update side change with number := state.number + 1 } := by
  have perm : (Spec.permanents (state.update side change)).Perm
      (Permanent.entering state.number card :: Spec.permanents state) := by
    cases side <;> simp only [State.player] at board <;>
      simp only [Spec.permanents, State.update, board]
    · rw [List.append_assoc]
      exact List.perm_middle
    · rw [← List.append_assoc]
      exact List.perm_append_singleton _ _
  refine ⟨?_, fun p member => ?_, ?_, ?_⟩
  · refine (perm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨fun used => ?_, tidy.distinct⟩)
    obtain ⟨q, inside, same⟩ := List.mem_map.mp used
    exact Nat.lt_irrefl _ (same ▸ tidy.numbered q inside)
  · show p.number < state.number + 1
    rcases List.mem_cons.mp (perm.subset member) with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (tidy.numbered p old)
  · cases side
    · simp only [State.player] at pool
      show Color.sorted (change state.a).pool = (change state.a).pool
      rw [pool]
      exact tidy.sortedA
    · exact tidy.sortedA
  · cases side
    · exact tidy.sortedB
    · simp only [State.player] at pool
      show Color.sorted (change state.b).pool = (change state.b).pool
      rw [pool]
      exact tidy.sortedB

/-- Spec: events.md.
Why: no event breaks it. -/
theorem Tidy.record {state next : State} (tidy : Tidy state) {event : Event}
    (done : state.record event = some (.next next)) : Tidy next := by
  have sorted : ∀ side, Color.sorted (state.player side).pool = (state.player side).pool := by
    intro side
    cases side
    · exact tidy.sortedA
    · exact tidy.sortedB
  have kept : ∀ (side : Side) (change : Player → Player),
      (change (state.player side)).battlefield = (state.player side).battlefield →
      (change (state.player side)).pool = (state.player side).pool →
      Tidy (state.update side change) := fun side change board pool =>
    tidy.update side change (board ▸ List.Sublist.refl _) (pool ▸ sorted side)
  have left : ∀ (side : Side) (number : Nat) (card : Card) (after : State),
      state.leaves side number card = some after → Tidy after := by
    intro side number card after gone
    unfold State.leaves at gone
    split at gone
    · cases gone
      refine tidy.update side _ ?_ ?_
      · unfold Player.bury
        split
        · exact .refl _
        · exact (List.eraseIdx_sublist _ _).map _
      · unfold Player.bury
        split <;> exact sorted side
    · cases gone
  have taken : ∀ (side : Side) (card : Card) (change : Player → Player) (after : State),
      state.fromHand side card change = some after →
      after = state.update side fun player => change { player with hand := player.hand.erase card } := by
    intro side card change after gone
    unfold State.fromHand at gone
    split at gone
    · exact (Option.some.inj gone).symm
    · cases gone
  cases event with
  | resolve =>
    simp only [State.record] at done
    split at done
    · cases done
    · cases done
      exact ⟨tidy.distinct, tidy.numbered, tidy.sortedA, tidy.sortedB⟩
  | priority | await | step | turn | attack | block | assign | endCombat | activate
  | illegalTarget =>
    simp only [State.record, Option.some.injEq, Outcome.next.injEq] at done
    subst done
    exact ⟨tidy.distinct, tidy.numbered, tidy.sortedA, tidy.sortedB⟩
  | untap side =>
    cases done
    exact tidy.update side _ (by simp [Player.untap, Function.comp_def]) (sorted side)
  | empty side =>
    cases done
    exact tidy.update side _ (.refl _) rfl
  | draw side card =>
    simp only [State.record] at done
    split at done
    · split at done
      · obtain ⟨drawn, got, same⟩ := Option.map_eq_some_iff.mp done
        cases same
        have shape : drawn.battlefield = (state.player side).battlefield ∧
            drawn.pool = (state.player side).pool := by
          unfold Player.draw at got
          split at got
          · cases got
          · cases got
            exact ⟨rfl, rfl⟩
        exact kept side (fun _ => drawn) shape.1 shape.2
      · cases done
    · cases done
  | land side card permanent =>
    simp only [State.record] at done
    split at done
    · rename_i fresh
      obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
      cases same
      rw [taken _ _ _ _ gone, fresh]
      exact tidy.entered side _ card rfl rfl
    · cases done
  | cast side card target =>
    simp only [State.record] at done
    obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
    cases same
    rw [taken _ _ _ _ gone]
    have := kept side (fun player => { player with hand := player.hand.erase card }) rfl rfl
    exact ⟨this.distinct, this.numbered, this.sortedA, this.sortedB⟩
  | spend side mana =>
    cases done
    exact tidy.update side _ (.refl _) (Color.sorted_spent (sorted side) mana)
  | tap number =>
    cases done
    exact tidy.alter _ _ fun _ => rfl
  | mana side mana =>
    cases done
    exact tidy.update side _ (.refl _) (Color.sorted_perm (sorted_same _))
  | sacrifice side number card =>
    obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
    cases same
    exact left _ _ _ _ gone
  | destroy side number card =>
    obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
    cases same
    exact left _ _ _ _ gone
  | die side number card rule =>
    obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
    cases same
    exact left _ _ _ _ gone
  | enter side card permanent =>
    simp only [State.record] at done
    split at done
    · rename_i fresh
      cases done
      rw [fresh]
      exact tidy.entered side _ card rfl rfl
    · cases done
  | damage source to amount deathtouch =>
    cases to with
    | player side =>
      cases done
      exact kept side _ rfl rfl
    | permanent number =>
      cases done
      exact tidy.alter _ _ fun _ => rfl
  | gain side amount =>
    cases done
    exact kept side _ rfl rfl
  | combatDamage =>
    cases done
    have := tidy.both (fun player => { player with battlefield := player.battlefield.map fun p =>
        { p with struckEarly := p.note state.phase, touched := false } })
      (fun _ => by simp [Function.comp_def]) (fun _ => rfl)
    exact ⟨this.distinct, this.numbered, this.sortedA, this.sortedB⟩
  | pump number power toughness =>
    cases done
    exact tidy.alter _ _ fun _ => rfl
  | grant number trait =>
    cases done
    have := tidy.alter number (fun p => { p with granted := trait :: p.granted }) fun _ => rfl
    exact ⟨this.distinct, this.numbered, this.sortedA, this.sortedB⟩
  | graveyard side card =>
    cases done
    exact kept side _ rfl rfl
  | discard side card =>
    obtain ⟨after, gone, same⟩ := Option.map_eq_some_iff.mp done
    cases same
    rw [taken _ _ _ _ gone]
    exact kept side _ rfl rfl
  | cleanup =>
    cases done
    have := tidy.both Player.heal (fun _ => by simp [Player.heal, Function.comp_def])
      (fun _ => rfl)
    exact ⟨this.distinct, this.numbered, this.sortedA, this.sortedB⟩
  | lose side rule => cases done

/-- Spec: events.md.
Why: nor does any run of them. -/
theorem Tidy.replay {state next : State} (tidy : Tidy state) {events : List Event}
    (done : state.replay events = some (.next next)) : Tidy next := by
  induction events generalizing state with
  | nil =>
    simp only [State.replay, Option.some.injEq, Outcome.next.injEq] at done
    exact done ▸ tidy
  | cons event events ih =>
    rw [State.replay] at done
    split at done
    · rename_i after recorded
      exact ih (tidy.record recorded) done
    · split at done <;> cases done
    · cases done

/-! ## Small facts about states and lists -/

/-- Change each player their own way. -/
noncomputable def State.both2 (state : State) (first second : Player → Player) : State :=
  { state with a := first state.a, b := second state.b }

/-- Spec: events.md.
Why: a change that changes nothing. -/
theorem State.update_id {state : State} {side : Side} {change : Player → Player}
    (same : change (state.player side) = state.player side) : state.update side change = state := by
  cases side <;> simp only [State.player] at same <;> simp [State.update, same]

/-- Spec: events.md.
Why: two changes that do the same to this player. -/
theorem State.update_congr {state : State} {side : Side} {first second : Player → Player}
    (same : first (state.player side) = second (state.player side)) :
    state.update side first = state.update side second := by
  cases side <;> simp only [State.player] at same <;> simp [State.update, same]

/-- Spec: events.md.
Why: two changes to one player in turn. -/
theorem State.update_update (state : State) (side : Side) (first second : Player → Player) :
    (state.update side first).update side second
      = state.update side (fun player => second (first player)) := by
  cases side <;> rfl

/-- Spec: events.md.
Why: a replay that ends the piece before the rest. -/
theorem State.replay_one {state after : State} {event : Event}
    (done : state.record event = some (.next after)) : state.replay [event] = some (.next after) :=
  State.replay_cons [] done

/-- Spec: events.md.
Why: a permanent's number is on one side only, once. -/
theorem Tidy.side {state : State} (tidy : Tidy state) (side : Side) :
    ((state.player side).battlefield.map (·.number)).Nodup := by
  have both := tidy.distinct
  simp only [Spec.permanents, List.map_append, List.nodup_append] at both
  cases side
  · exact both.1
  · exact both.2.1

/-- Spec: events.md, the same.
Why: the other side does not have it. -/
theorem Tidy.apart {state : State} (tidy : Tidy state) (side : Side) {mine theirs : Permanent}
    (first : mine ∈ (state.player side).battlefield)
    (second : theirs ∈ (state.player side.other).battlefield) : mine.number ≠ theirs.number := by
  have both := tidy.distinct
  simp only [Spec.permanents, List.map_append, List.nodup_append] at both
  cases side
  · exact both.2.2 _ (List.mem_map_of_mem first) _ (List.mem_map_of_mem second)
  · exact (both.2.2 _ (List.mem_map_of_mem second) _ (List.mem_map_of_mem first)).symm

/-- Spec: events.md.
Why: among things with distinct keys, only one is picked out. -/
theorem flatMap_pick {α β : Type} (key : α → Nat) (give : α → List β) {all : List α}
    (distinct : (all.map key).Nodup) {one : α} (member : one ∈ all) :
    (all.flatMap fun other => if key other = key one then give other else []) = give one := by
  induction all with
  | nil => cases member
  | cons first rest ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with rfl | later
    · have none : (rest.flatMap fun other => if key other = key one then give other else []) = [] := by
        refine List.flatMap_eq_nil_iff.mpr fun other inside => ?_
        refine ite_eq_right fun same => distinct.1 ?_
        rw [← same]
        exact List.mem_map_of_mem inside
      simp [none]
    · have differs : key first ≠ key one := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      simp [differs, ih distinct.2 later]

/-- Spec: events.md.
Why: lists that give the same for each thing give the same. -/
theorem flatMap_same {α β : Type} {all : List α} {first second : α → List β}
    (same : ∀ one ∈ all, first one = second one) : all.flatMap first = all.flatMap second := by
  induction all with
  | nil => rfl
  | cons one rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, same one (List.mem_cons_self ..),
      ih fun other inside => same other (List.mem_cons_of_mem _ inside)]

/-- Spec: events.md.
Why: a list of what there is, as a flattening. -/
theorem filterMap_flatMap {α β : Type} (give : α → Option β) (all : List α) :
    all.filterMap give = all.flatMap fun one => (give one).toList := by
  induction all with
  | nil => rfl
  | cons one rest ih =>
    cases given : give one <;> simp [given, ih]

/-- Spec: events.md.
Why: the same for a filtered list. -/
theorem filter_flatMap {α β : Type} (keeps : α → Bool) (give : α → List β) (all : List α) :
    (all.filter keeps).flatMap give
      = all.flatMap fun one => if keeps one then give one else [] := by
  induction all with
  | nil => rfl
  | cons one rest ih =>
    cases kept : keeps one <;> simp [kept, ih]

/-! ## Leaving the battlefield -/

/-- Spec: chapter 6, "moved to its owner's graveyard".
Why: where a permanent with its own number is, burying it takes it from there. -/
theorem Player.bury_split {player : Player} {before after : List Permanent} {gone : Permanent}
    (split : player.battlefield = before ++ gone :: after)
    (distinct : (player.battlefield.map (·.number)).Nodup) :
    player.bury gone.number =
      { player with battlefield := before ++ after, graveyard := player.graveyard ++ [gone.card] } := by
  have found := lookup_of_mem distinct (permanent := gone) (by rw [split]; simp)
  have early : ∀ p ∈ before, p.number ≠ gone.number := fun p inside same => by
    rw [split, List.map_append, List.nodup_append] at distinct
    exact distinct.2.2 _ (List.mem_map_of_mem inside) _ (by simp) same
  have at_ : place player.battlefield gone.number = before.length := by
    rw [place, split, List.findIdx_append, List.findIdx_eq_length.mpr (fun p inside => by
      simp [early p inside])]
    simp [List.findIdx_cons]
  unfold Player.bury
  simp only [found, at_]
  rw [split, List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Spec: events.md, `die`.
Why: removing several, one event each, in the order they entered. -/
theorem State.replay_removals (side : Side) (event : Permanent → Event)
    (does : ∀ (state : State) (p : Permanent),
      state.record (event p) = (state.leaves side p.number p.card).map .next)
    (gone : Permanent → Bool) (rest kept : List Permanent) (state : State)
    (split : (state.player side).battlefield = kept ++ rest)
    (distinct : ((kept ++ rest).map (·.number)).Nodup) :
    state.replay ((rest.filter gone).map event) = some (.next (state.update side fun player =>
      { player with
        battlefield := kept ++ rest.filter (!gone ·)
        graveyard := player.graveyard ++ (rest.filter gone).map (·.card) })) := by
  induction rest generalizing kept state with
  | nil =>
    rw [State.update_id (by simp [← split])]
    rfl
  | cons first rest ih =>
    cases goes : gone first
    · rw [List.filter_cons_of_neg (by simp [goes])]
      rw [ih (kept ++ [first]) state (by simpa using split) (by simpa using distinct)]
      simp [goes]
    · rw [List.filter_cons_of_pos goes]
      have here : ((state.player side).battlefield.map (·.number)).Nodup := split ▸ distinct
      have found := lookup_of_mem here (permanent := first) (by rw [split]; simp)
      have step : state.record (event first)
          = some (.next (state.update side (·.bury first.number))) := by
        rw [does, State.leaves, found]
        simp
      rw [List.map_cons, State.replay_cons _ step]
      have buried := Player.bury_split split here
      have now : ((state.update side (·.bury first.number)).player side).battlefield
          = kept ++ rest := by
        rw [State.update_player, ite_eq_left rfl, buried]
      rw [ih kept _ now (distinct.sublist
        (((List.sublist_cons_self first rest).append_left kept).map _))]
      rw [State.update_update]
      refine congrArg some (congrArg Outcome.next (State.update_congr ?_))
      simp only [buried, List.filter_cons, goes, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.append_assoc, List.singleton_append]

/-! ## Priority and steps -/

/-- Spec: chapter 6, "state-based actions".
Why: a player's creatures that die, as events, sweep that player. -/
theorem State.replay_deaths {state : State} (tidy : Tidy state) (side : Side) :
    state.replay ((state.player side).deaths side)
      = some (.next (state.update side Player.sweep)) := by
  rw [Player.deaths, State.replay_removals side (fun p => .die side p.number p.card p.death)
    (fun _ _ => rfl) Permanent.dies _ [] state rfl (tidy.side side)]
  exact congrArg some (congrArg Outcome.next (State.update_congr rfl))

/-- Spec: events.md, "Priority".
Why: giving priority. -/
theorem State.replay_grant {state : State} (tidy : Tidy state) (side : Side) (passed : Bool) :
    state.replay (state.grantEvents side passed) = some (state.grant side passed) := by
  unfold State.grantEvents State.grant
  split
  · rfl
  split
  · rfl
  have first := State.replay_deaths tidy .a
  have middle := tidy.replay first
  have second := State.replay_deaths middle .b
  have same : (state.update .a Player.sweep).player .b = state.player .b := rfl
  rw [same] at second
  have swept : (state.update .a Player.sweep).update .b Player.sweep
      = state.both Player.sweep := rfl
  rw [swept] at second
  rw [show state.a = state.player .a from rfl, show state.b = state.player .b from rfl,
    List.append_assoc, State.replay_append _ first, State.replay_append _ second]
  dsimp only
  cases (state.both Player.sweep).chooser <;> rfl

/-- Spec: chapter 5, "the pools empty".
Why: a change of step or phase. -/
theorem State.replay_enter (state : State) (phase : Phase) :
    state.replay (state.enterEvents phase) = some (.next (state.enter phase)) := by
  have drain : ∀ (before : State) (side : Side),
      before.replay (if (before.player side).pool.isEmpty then [] else [.empty side])
        = some (.next (before.update side ({ · with pool := [] }))) := by
    intro before side
    split
    · rename_i none
      rw [List.isEmpty_iff] at none
      rw [State.update_id (by rw [← none])]
      rfl
    · exact State.replay_one rfl
  have first := drain state .a
  have second := drain (state.update .a ({ · with pool := [] })) .b
  rw [State.enterEvents, List.append_assoc]
  show state.replay ((if (state.player .a).pool.isEmpty then [] else [.empty .a]) ++ _) = _
  rw [State.replay_append _ first]
  show (state.update .a ({ · with pool := [] })).replay
    ((if ((state.update .a ({ · with pool := [] })).player .b).pool.isEmpty then []
      else [.empty .b]) ++ [.step phase]) = _
  rw [State.replay_append _ second]
  rfl

/-- Spec: events.md, "Entering cleanup".
Why: the end of a turn. -/
theorem State.replay_finishTurn {state : State} (tidy : Tidy state) :
    state.replay state.finishTurnEvents = some state.finishTurn := by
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
  have entered := State.replay_enter next .upkeep
  have tidied := (tidy.replay begun).replay entered
  unfold State.finishTurnEvents State.finishTurn
  simp only
  rw [List.append_assoc, State.replay_append _ begun, State.replay_append _ entered]
  exact State.replay_grant tidied _ _

/-! ## Combat damage -/

/-- The damage one event does to one thing. -/
noncomputable def Event.into (to : Target) : Event → List (Nat × Bool)
  | .damage _ at_ amount deathtouch => if at_ = to then [(amount, deathtouch)] else []
  | _ => []

/-- What damage of this amount from a source with these keywords lands. -/
noncomputable def lands (amount : Nat) (keywords : List Keyword) : List (Nat × Bool) :=
  if amount = 0 then [] else [(amount, decide (.deathtouch ∈ keywords))]

/-- A player after the damage of these events. -/
noncomputable def Player.wound (player : Player) (side : Side) (events : List Event) : Player :=
  { player with
    life := player.life - ((events.flatMap (Event.into (.player side))).map Prod.fst).sum
    battlefield := player.battlefield.map fun p =>
      { p with
        damage := p.damage + ((events.flatMap (Event.into (.permanent p.number))).map Prod.fst).sum
        touched := p.touched || (events.flatMap (Event.into (.permanent p.number))).any Prod.snd } }

/-- Spec: events.md, `damage`.
Why: damage events together add up. -/
theorem State.replay_damage (events : List Event) (state : State)
    (only : ∀ event ∈ events, ∃ source to amount deathtouch,
      event = .damage source to amount deathtouch ∧ 0 < amount) :
    state.replay events
      = some (.next (state.both2 (·.wound .a events) (·.wound .b events))) := by
  induction events generalizing state with
  | nil => simp [State.replay, State.both2, Player.wound]
  | cons event events ih =>
    obtain ⟨source, to, amount, deathtouch, rfl, positive⟩ := only event (List.mem_cons_self ..)
    have rest := fun e member => only e (List.mem_cons_of_mem _ member)
    cases to with
    | player side =>
      rw [State.replay_cons _ (show state.record _ = some (.next (state.update side
        fun player => { player with life := player.life - amount })) from rfl), ih _ rest]
      refine congrArg some (congrArg Outcome.next ?_)
      cases side <;>
        simp [State.both2, State.update, Player.wound, Event.into, Nat.sub_sub]
    | permanent number =>
      rw [State.replay_cons _ (show state.record _ = some (.next (state.alter number
        fun p => { p with
          damage := p.damage + amount
          touched := p.touched || decide (0 < amount) && deathtouch })) from rfl), ih _ rest]
      refine congrArg some (congrArg Outcome.next ?_)
      have wounds : ∀ (player : Player) (side : Side),
          (player.change number fun p => { p with
              damage := p.damage + amount
              touched := p.touched || decide (0 < amount) && deathtouch }).wound side events
            = player.wound side (.damage source (.permanent number) amount deathtouch :: events) := by
        intro player side
        simp only [Player.wound, Player.change, List.map_map, List.flatMap_cons, Event.into,
          reduceCtorEq, ↓reduceIte, List.nil_append, Player.mk.injEq, true_and, and_true]
        refine List.map_congr_left fun p _ => ?_
        by_cases same : p.number = number
        · subst same
          simp [positive, Nat.add_assoc, Bool.or_assoc]
        · have other : number ≠ p.number := Ne.symm same
          simp [same, other]
      simp only [State.both2, State.alter, State.both, wounds]

/-- What lands of several strikes. -/
noncomputable def landed (hits : Strikes) : List (Nat × Bool) := hits.flatMap fun hit => lands hit.2 hit.1.keywords

/-- Spec: events.md, "No damage of 0".
Why: what lands adds up to what was struck. -/
theorem landed_sum (hits : Strikes) :
    ((landed hits).map Prod.fst).sum = (hits.map Prod.snd).sum := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    rw [show landed (hit :: hits) = lands hit.2 hit.1.keywords ++ landed hits from rfl,
      List.map_append, List.sum_append_nat, ih, List.map_cons, List.sum_cons, lands]
    split <;> simp [*]

/-- Spec: chapter 6, "deathtouch".
Why: and touches as the strikes do. -/
theorem landed_any (hits : Strikes) :
    (landed hits).any Prod.snd
      = hits.any (fun hit => decide (0 < hit.2 ∧ .deathtouch ∈ hit.1.keywords)) := by
  induction hits with
  | nil => rfl
  | cons hit hits ih =>
    rw [show landed (hit :: hits) = lands hit.2 hit.1.keywords ++ landed hits from rfl,
      List.any_append, ih, List.any_cons, lands]
    refine congrArg (· || (hits.any fun hit =>
      decide (0 < hit.2 ∧ .deathtouch ∈ hit.1.keywords))) ?_
    split
    · simp [*]
    · rename_i some
      simp [Nat.pos_of_ne_zero some]

/-- Spec: events.md, `damage`.
Why: what one `damage` puts where. -/
theorem into_dealt (source : Source) (at_ to : Target) (amount : Nat) (keywords : List Keyword) :
    (dealt source at_ amount keywords).flatMap (Event.into to)
      = if at_ = to then lands amount keywords else [] := by
  unfold dealt lands
  split <;> simp [Event.into]

/-- What an attacker gives one of its blockers. -/
noncomputable def State.share (state : State) (blocker attacker : Permanent) : Option (Permanent × Nat) :=
  let blockers := state.blockersOf attacker.number
  if attacker.strikes (decide (state.phase = .damage true))
      && blockers.any (·.number = blocker.number) then
    some (attacker, if blockers.length = 1 ∧ .trample ∉ attacker.keywords then attacker.power
      else state.assigned.count blocker.number)
  else none

/-- Spec: chapter 6, "combat damage".
Why: a share is of its own attacker. -/
theorem State.share_of {state : State} {blocker attacker : Permanent} {hit : Permanent × Nat}
    (given : state.share blocker attacker = some hit) : hit.1 = attacker := by
  simp only [State.share] at given
  split at given
  · cases given
    rfl
  · cases given

/-- Spec: events.md.
Why: who attacks, and who blocks, is listed once. -/
theorem Tidy.attacking {state : State} (tidy : Tidy state) :
    (state.attacking.map (·.number)).Nodup :=
  (tidy.side state.active).sublist (List.filter_sublist.map _)

/-- Spec: events.md.
Why: the same for blockers. -/
theorem Tidy.blockers {state : State} (tidy : Tidy state) (number : Nat) :
    ((state.blockersOf number).map (·.number)).Nodup :=
  (tidy.side state.active.other).sublist (List.filter_sublist.map _)

/-- Spec: chapter 6, "combat damage".
Why: a creature that does not block an attacker gets no share of it. -/
theorem State.share_none {state : State} (tidy : Tidy state) {blocker attacker : Permanent}
    (theirs : blocker ∈ (state.player state.active.other).battlefield)
    (not : blocker ∉ state.blockersOf attacker.number) : state.share blocker attacker = none := by
  unfold State.share
  refine ite_eq_right fun both => not ?_
  obtain ⟨_, among⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨other, inside, same⟩ := List.any_eq_true.mp among
  have also : other ∈ (state.player state.active.other).battlefield :=
    (List.mem_filter.mp inside).1
  have one := lookup_of_mem (tidy.side _) also
  rw [of_decide_eq_true same, lookup_of_mem (tidy.side _) theirs] at one
  exact (Option.some.inj one) ▸ inside

/-- Spec: events.md, "Combat damage".
Why: where one attacker's damage lands. -/
theorem State.into_attacker {state : State} (tidy : Tidy state) {attacker : Permanent}
    (attacks : attacker ∈ state.attacking) (to : Target) :
    (state.attackerEvents attacker).flatMap (Event.into to)
      = ((state.blockersOf attacker.number).flatMap fun blocker =>
          if Target.permanent blocker.number = to then
            (state.share blocker attacker).toList.flatMap fun hit =>
              lands hit.2 attacker.keywords
          else [])
        ++ if Target.player state.active.other = to then
            lands (state.toPlayer attacker) attacker.keywords else [] := by
  rw [State.attackerEvents, List.flatMap_append, List.flatMap_assoc, into_dealt]
  refine congrArg (· ++ _) (flatMap_same fun blocker _ => ?_)
  have picked : (state.toBlocker blocker).flatMap (fun hit =>
        if hit.1.number = attacker.number then
          dealt (.permanent attacker.number) (.permanent blocker.number) hit.2 attacker.keywords
        else [])
      = (state.share blocker attacker).toList.flatMap fun hit =>
          dealt (.permanent attacker.number) (.permanent blocker.number) hit.2
            attacker.keywords := by
    rw [show state.toBlocker blocker = state.attacking.filterMap (state.share blocker) from rfl,
      filterMap_flatMap, List.flatMap_assoc,
      ← flatMap_pick (·.number) (fun a => (state.share blocker a).toList.flatMap fun hit =>
        dealt (.permanent attacker.number) (.permanent blocker.number) hit.2 attacker.keywords)
        tidy.attacking attacks]
    refine flatMap_same fun other _ => ?_
    cases given : state.share blocker other with
    | none => simp
    | some hit => simp [State.share_of given]
  rw [picked, List.flatMap_assoc]
  split
  · rename_i here
    exact flatMap_same fun hit _ => by rw [into_dealt, ite_eq_left here]
  · rename_i elsewhere
    exact List.flatMap_eq_nil_iff.mpr fun hit _ => by rw [into_dealt, ite_eq_right elsewhere]

/-- Spec: events.md, the same.
Why: where one blocker's damage lands. -/
theorem State.into_blocker {state : State} (blocker : Permanent)
    (to : Target) :
    (state.blockerEvents blocker).flatMap (Event.into to)
      = state.attacking.flatMap fun attacker =>
          if Target.permanent attacker.number = to then
            (state.blockersOf attacker.number).flatMap fun other =>
              if other.number = blocker.number then
                lands (other.combatPower state.phase) other.keywords
              else []
          else [] := by
  rw [State.blockerEvents, List.flatMap_assoc]
  refine flatMap_same fun attacker attacks => ?_
  have listed : state.toAttacker attacker
      = (state.blockersOf attacker.number).map fun p => (p, p.combatPower state.phase) :=
    ite_eq_left (List.mem_filter.mp attacks).2
  rw [listed, List.flatMap_assoc, List.flatMap_map]
  split
  · rename_i here
    refine flatMap_same fun other _ => ?_
    dsimp only
    split
    · rw [into_dealt, ite_eq_left here]
    · rfl
  · rename_i elsewhere
    refine List.flatMap_eq_nil_iff.mpr fun other _ => ?_
    dsimp only
    split
    · rw [into_dealt, ite_eq_right elsewhere]
    · rfl

/-- All the damage of a step. -/
noncomputable def State.damageEvents (state : State) : List Event :=
  state.attacking.flatMap state.attackerEvents
    ++ (state.player state.active.other).battlefield.flatMap state.blockerEvents

/-- Spec: chapter 6, "combat damage".
Why: what a defending creature takes. -/
theorem State.into_defender {state : State} (tidy : Tidy state) {defender : Permanent}
    (theirs : defender ∈ (state.player state.active.other).battlefield) :
    state.damageEvents.flatMap (Event.into (.permanent defender.number))
      = landed (state.toBlocker defender) := by
  have blockers : ((state.player state.active.other).battlefield.flatMap
      state.blockerEvents).flatMap (Event.into (.permanent defender.number)) = [] := by
    rw [List.flatMap_assoc]
    refine List.flatMap_eq_nil_iff.mpr fun other _ => ?_
    rw [State.into_blocker]
    refine List.flatMap_eq_nil_iff.mpr fun attacker attacks => ite_eq_right fun same => ?_
    exact tidy.apart state.active (List.mem_filter.mp attacks).1 theirs (Target.permanent.inj same)
  rw [State.damageEvents, List.flatMap_append, blockers, List.append_nil, List.flatMap_assoc,
    landed, show state.toBlocker defender = state.attacking.filterMap (state.share defender)
      from rfl, filterMap_flatMap, List.flatMap_assoc]
  refine flatMap_same fun attacker attacks => ?_
  rw [State.into_attacker tidy attacks, ite_eq_right (by simp), List.append_nil]
  have own : ((state.share defender attacker).toList.flatMap fun hit =>
        lands hit.2 hit.1.keywords)
      = (state.share defender attacker).toList.flatMap fun hit =>
          lands hit.2 attacker.keywords := by
    cases given : state.share defender attacker with
    | none => rfl
    | some hit => simp [State.share_of given]
  rw [own]
  by_cases blocks : defender ∈ state.blockersOf attacker.number
  · rw [← flatMap_pick (·.number) (fun b => (state.share b attacker).toList.flatMap fun hit =>
      lands hit.2 attacker.keywords) (tidy.blockers _) blocks]
    exact flatMap_same fun other _ => by simp [Target.permanent.injEq]
  · rw [State.share_none tidy theirs blocks]
    refine List.flatMap_eq_nil_iff.mpr fun other inside => ite_eq_right fun same => blocks ?_
    have one := lookup_of_mem (tidy.side _) (List.mem_filter.mp inside).1
    rw [Target.permanent.inj same, lookup_of_mem (tidy.side _) theirs] at one
    exact (Option.some.inj one) ▸ inside

/-- Spec: chapter 6, the same.
Why: what a creature of the player whose turn it is takes. -/
theorem State.into_active {state : State} (tidy : Tidy state) {mine : Permanent}
    (own : mine ∈ (state.player state.active).battlefield) :
    state.damageEvents.flatMap (Event.into (.permanent mine.number))
      = landed (state.toAttacker mine) := by
  have attackers : (state.attacking.flatMap state.attackerEvents).flatMap
      (Event.into (.permanent mine.number)) = [] := by
    rw [List.flatMap_assoc]
    refine List.flatMap_eq_nil_iff.mpr fun attacker attacks => ?_
    rw [State.into_attacker tidy attacks, ite_eq_right (by simp), List.append_nil]
    refine List.flatMap_eq_nil_iff.mpr fun other inside => ite_eq_right fun same => ?_
    exact tidy.apart state.active own (List.mem_filter.mp inside).1
      (Target.permanent.inj same).symm
  rw [State.damageEvents, List.flatMap_append, attackers, List.nil_append, List.flatMap_assoc]
  by_cases attacks : mine ∈ state.attacking
  · have listed : state.toAttacker mine
        = (state.blockersOf mine.number).map fun p => (p, p.combatPower state.phase) :=
      ite_eq_left (List.mem_filter.mp attacks).2
    rw [listed, landed, List.flatMap_map]
    conv => rhs; rw [State.blockersOf, filter_flatMap]
    refine flatMap_same fun blocker theirs => ?_
    rw [State.into_blocker]
    have one : (state.attacking.flatMap fun attacker =>
          if Target.permanent attacker.number = Target.permanent mine.number then
            (state.blockersOf attacker.number).flatMap fun other =>
              if other.number = blocker.number then
                lands (other.combatPower state.phase) other.keywords
              else []
          else [])
        = (state.blockersOf mine.number).flatMap fun other =>
            if other.number = blocker.number then
              lands (other.combatPower state.phase) other.keywords
            else [] := by
      rw [← flatMap_pick (·.number) (fun a => (state.blockersOf a.number).flatMap fun other =>
        if other.number = blocker.number then
          lands (other.combatPower state.phase) other.keywords
        else []) tidy.attacking attacks]
      exact flatMap_same fun other _ => by simp [Target.permanent.injEq]
    rw [one]
    split
    · rename_i blocks
      have among : blocker ∈ state.blockersOf mine.number :=
        List.mem_filter.mpr ⟨theirs, blocks⟩
      rw [← flatMap_pick (·.number) (fun other => lands (other.combatPower state.phase)
        other.keywords) (tidy.blockers _) among]
    · rename_i not
      refine List.flatMap_eq_nil_iff.mpr fun other inside => ite_eq_right fun same => not ?_
      have two := lookup_of_mem (tidy.side _) (List.mem_filter.mp inside).1
      rw [same, lookup_of_mem (tidy.side _) theirs] at two
      exact (Option.some.inj two) ▸ (List.mem_filter.mp inside).2
  · have none : state.toAttacker mine = [] :=
      ite_eq_right fun declared => attacks (List.mem_filter.mpr ⟨own, declared⟩)
    rw [none]
    refine List.flatMap_eq_nil_iff.mpr fun blocker _ => ?_
    rw [State.into_blocker]
    refine List.flatMap_eq_nil_iff.mpr fun attacker inside => ite_eq_right fun same => attacks ?_
    have two := lookup_of_mem (tidy.side _) (List.mem_filter.mp inside).1
    rw [Target.permanent.inj same, lookup_of_mem (tidy.side _) own] at two
    exact (Option.some.inj two) ▸ inside

/-- Spec: chapter 6, "combat damage".
Why: only the defending player is hit. -/
theorem State.into_players {state : State} (tidy : Tidy state) :
    state.damageEvents.flatMap (Event.into (.player state.active.other))
        = landed state.playerHits ∧
      state.damageEvents.flatMap (Event.into (.player state.active)) = [] := by
  have blockers : ∀ side, ((state.player state.active.other).battlefield.flatMap
      state.blockerEvents).flatMap (Event.into (.player side)) = [] := by
    intro side
    rw [List.flatMap_assoc]
    refine List.flatMap_eq_nil_iff.mpr fun other _ => ?_
    rw [State.into_blocker]
    exact List.flatMap_eq_nil_iff.mpr fun _ _ => ite_eq_right (by simp)
  have attackers : ∀ side, (state.attacking.flatMap state.attackerEvents).flatMap
        (Event.into (.player side))
      = state.attacking.flatMap fun attacker =>
          if state.active.other = side then
            lands (state.toPlayer attacker) attacker.keywords else [] := by
    intro side
    rw [List.flatMap_assoc]
    refine flatMap_same fun attacker attacks => ?_
    have none : ((state.blockersOf attacker.number).flatMap fun blocker =>
        if Target.permanent blocker.number = Target.player side then
          (state.share blocker attacker).toList.flatMap fun hit => lands hit.2 attacker.keywords
        else []) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => ite_eq_right (by simp)
    rw [State.into_attacker tidy attacks, none, List.nil_append]
    simp only [Target.player.injEq]
  constructor
  · rw [State.damageEvents, List.flatMap_append, blockers, List.append_nil, attackers]
    simp only [↓reduceIte, landed, State.playerHits, List.flatMap_map]
  · rw [State.damageEvents, List.flatMap_append, blockers, List.append_nil, attackers]
    have differ : state.active.other ≠ state.active := by cases state.active <;> decide
    exact List.flatMap_eq_nil_iff.mpr fun _ _ => ite_eq_right differ

/-- Spec: events.md, `damage`.
Why: a damage step reports only damage that is dealt. -/
theorem State.damage_only (state : State) : ∀ event ∈ state.damageEvents,
    ∃ source to amount deathtouch,
      event = .damage source to amount deathtouch ∧ 0 < amount := by
  have one : ∀ (source : Source) (to : Target) (amount : Nat) (keywords : List Keyword),
      ∀ event ∈ dealt source to amount keywords, ∃ source to amount deathtouch,
        event = .damage source to amount deathtouch ∧ 0 < amount := by
    intro source to amount keywords event member
    unfold dealt at member
    split at member
    · cases member
    · rename_i some
      exact ⟨_, _, _, _, List.mem_singleton.mp member, Nat.pos_of_ne_zero some⟩
  intro event member
  rcases List.mem_append.mp member with attacking | blocking
  · obtain ⟨attacker, _, among⟩ := List.mem_flatMap.mp attacking
    rcases List.mem_append.mp among with blockers | player
    · obtain ⟨blocker, _, hits⟩ := List.mem_flatMap.mp blockers
      obtain ⟨hit, _, reported⟩ := List.mem_flatMap.mp hits
      split at reported
      · exact one _ _ _ _ _ reported
      · cases reported
    · exact one _ _ _ _ _ player
  · obtain ⟨blocker, _, among⟩ := List.mem_flatMap.mp blocking
    obtain ⟨attacker, _, hits⟩ := List.mem_flatMap.mp among
    obtain ⟨hit, _, reported⟩ := List.mem_flatMap.mp hits
    split at reported
    · exact one _ _ _ _ _ reported
    · cases reported

/-- Spec: events.md, `gain`.
Why: a gain, and none of 0. -/
theorem State.replay_gain (state : State) (side : Side) (amount : Nat) :
    state.replay (gained side amount)
      = some (.next (state.update side fun player => { player with life := player.life + amount })) := by
  unfold gained
  split
  · rename_i none
    rw [State.update_id (by simp [none])]
    rfl
  · exact State.replay_one rfl

/-- Spec: events.md, "Combat damage".
Why: a damage step's events are its deal. -/
theorem State.replay_deal {state : State} (tidy : Tidy state) :
    state.replay state.dealEvents = some (.next state.deal) := by
  let cleared : Player → Player := fun player =>
    { player with battlefield := player.battlefield.map fun (permanent : Permanent) =>
        { permanent with struckEarly := permanent.note state.phase, touched := false } }
  let begun : State := { state.both cleared with assigned := [] }
  have first : state.replay [.combatDamage] = some (.next begun) := State.replay_one rfl
  have second := State.replay_gain begun .a
    (lifelinkGain (if Side.a = state.active then state.attackerHits else state.blockerHits))
  have third := State.replay_gain (begun.update .a fun player =>
      { player with life := player.life +
          lifelinkGain (if Side.a = state.active then state.attackerHits else state.blockerHits) })
    .b (lifelinkGain (if Side.b = state.active then state.attackerHits else state.blockerHits))
  unfold State.dealEvents
  dsimp only
  rw [List.append_assoc _ (state.attacking.flatMap _), ← State.damageEvents,
    List.append_assoc, List.append_assoc, State.replay_append _ first,
    State.replay_append _ second, State.replay_append _ third,
    State.replay_damage _ _ state.damage_only]
  refine congrArg some (congrArg Outcome.next ?_)
  obtain ⟨hit, safe⟩ := State.into_players tidy
  have struck : ∀ (player : Player) (side : Side) (hits : Permanent → Strikes) (gain loss : Nat),
      ((state.damageEvents.flatMap (Event.into (.player side))).map Prod.fst).sum = loss →
      (∀ p ∈ player.battlefield,
        state.damageEvents.flatMap (Event.into (.permanent p.number)) = landed (hits p)) →
      ({ cleared player with life := player.life + gain } : Player).wound side state.damageEvents
        = player.struck state.phase hits gain loss := by
    intro player side hits gain loss life each
    simp only [Player.wound, Player.struck, cleared, life, List.map_map, Player.mk.injEq,
      true_and, and_true]
    refine List.map_congr_left fun p member => ?_
    simp only [Function.comp, Permanent.mark, each p member, landed_sum, landed_any,
      Bool.false_or]
  have mine := struck (state.player state.active) state.active state.toAttacker
    (lifelinkGain state.attackerHits) 0 (by rw [safe]; rfl) (fun p own => State.into_active tidy own)
  have theirs := struck (state.player state.active.other) state.active.other state.toBlocker
    (lifelinkGain state.blockerHits) (state.playerHits.map Prod.snd).sum
    (by rw [hit, landed_sum]) (fun p own => State.into_defender tidy own)
  have players : ∀ {first first' second second' : Player}, first = first' → second = second' →
      ({ state with a := first, b := second, assigned := [] } : State)
        = { state with a := first', b := second', assigned := [] } := by
    rintro _ _ _ _ rfl rfl
    rfl
  unfold State.deal
  cases active : state.active with
  | a =>
    simp only [active, State.player, Side.other] at mine theirs
    exact players mine theirs
  | b =>
    simp only [active, State.player, Side.other] at mine theirs
    exact players theirs mine

/-- Spec: events.md, "combat damage and priority".
Why: a deal and the priority after it. -/
theorem State.replay_strike {state : State} (tidy : Tidy state) :
    state.replay state.strikeEvents = some (state.deal.grant state.active false) := by
  have dealing := State.replay_deal tidy
  rw [State.strikeEvents, State.replay_append _ dealing]
  exact State.replay_grant (tidy.replay dealing) _ _

/-! ## Steps -/

/-- Spec: events.md, "Second pass, stack empty".
Why: what a step or phase begins with. -/
theorem State.replay_begin {state : State} (tidy : Tidy state) (phase : Phase) :
    state.replay (state.beginEvents phase) = some (state.begin phase) := by
  have entering := State.replay_enter state phase
  have entered := tidy.replay entering
  unfold State.beginEvents State.begin
  dsimp only
  rw [State.replay_append _ entering]
  generalize state.enter phase = now at entered ⊢
  cases phase with
  | draw =>
    dsimp only
    split
    · exact State.replay_grant entered _ _
    cases cards : (now.player now.active).library.cards with
    | nil =>
      have none : (now.player now.active).draw = none := by
        unfold Player.draw
        split
        · rfl
        · rename_i held
          rw [held] at cards
          cases cards
      rw [none]
      rfl
    | cons card rest =>
      cases drew : (now.player now.active).draw with
      | none =>
        unfold Player.draw at drew
        split at drew
        · rename_i held
          rw [held] at cards
          cases cards
        · cases drew
      | some drawn =>
        have step : now.record (.draw now.active card)
            = some (.next (now.update now.active fun _ => drawn)) := by
          simp only [State.record, cards, ↓reduceIte, drew, Option.map_some]
        dsimp only
        rw [State.replay_cons _ step]
        exact State.replay_grant (entered.record step) _ _
  | attackers => exact State.replay_one rfl
  | blockers => exact State.replay_one rfl
  | damage early =>
    dsimp only
    split
    · exact State.replay_strike entered
    · exact State.replay_one rfl
  | secondMain =>
    dsimp only
    rw [State.replay_cons _ (show now.record .endCombat
      = some (.next { now with attackers := [], blocks := [], assigned := [] }) from rfl)]
    exact State.replay_grant (entered.record (event := .endCombat) rfl) _ _
  | cleanup =>
    dsimp only
    split
    · exact State.replay_one rfl
    · exact State.replay_finishTurn entered
  | _ => exact State.replay_grant entered _ _

/-- Spec: events.md, the same.
Why: the end of a step or phase. -/
theorem State.replay_advance {state : State} (tidy : Tidy state) :
    state.replay state.advanceEvents = some state.advance := by
  unfold State.advanceEvents State.advance
  split
  · exact State.replay_finishTurn tidy
  · exact State.replay_begin tidy _

/-! ## Resolving -/

/-- Spec: events.md, "Effects".
Why: one effect on a target that is still there. -/
theorem State.replay_affect {state : State} (tidy : Tidy state) (controller : Side)
    (source : Source) (traits : List Keyword) (effect : Effect) (target : Target)
    (there : state.present target = true) :
    state.replay (state.affectEvents controller source traits effect target)
      = some (.next ((state.linked controller traits effect).affect traits effect target)) := by
  have unlinked : (∀ amount, effect ≠ .damage amount) →
      state.linked controller traits effect = state := by
    intro other
    unfold State.linked
    refine State.update_id ?_
    cases effect with
    | damage amount => exact absurd rfl (other amount)
    | _ => simp only [Nat.add_zero]
  cases effect with
  | addMana colors =>
    rw [unlinked nofun]
    cases target <;> rfl
  | damage amount =>
    have gains : state.replay (gained controller (if .lifelink ∈ traits then amount else 0))
        = some (.next (state.linked controller traits (.damage amount))) :=
      State.replay_gain state controller _
    unfold State.affectEvents
    rw [State.replay_append _ gains]
    generalize state.linked controller traits (.damage amount) = after
    unfold dealt
    split
    · rename_i none
      subst none
      cases target with
      | player side =>
        simp only [State.affect, Nat.sub_zero]
        rw [State.update_id (by rfl)]
        rfl
      | permanent number =>
        have still : after.affect traits (.damage 0) (.permanent number) = after := by
          have same : ∀ player : Player, (player.change number fun permanent =>
              { permanent with
                damage := permanent.damage + 0
                touched := permanent.touched || decide (0 < 0 ∧ .deathtouch ∈ traits) }) = player := by
            intro player
            simp [Player.change]
          simp only [State.affect, State.both, same]
        rw [still]
        rfl
    · refine State.replay_one ?_
      cases target with
      | player side => rfl
      | permanent number =>
        simp only [State.record, State.affect, State.alter, Bool.decide_and]
  | pump power toughness =>
    rw [unlinked nofun]
    cases target with
    | player side => rfl
    | permanent number => exact State.replay_one rfl
  | grant trait =>
    rw [unlinked nofun]
    cases target with
    | player side => rfl
    | permanent number => exact State.replay_one rfl
  | destroy nonblack nonartifact limit =>
    rw [unlinked nofun]
    cases target with
    | player side => rfl
    | permanent number =>
      have gone : ∀ (side : Side) (p : Permanent),
          lookup (state.player side).battlefield number = some p →
          lookup (state.player side.other).battlefield number = none →
          state.replay (if .indestructible ∈ p.keywords then [] else [Event.destroy side number p.card])
            = some (.next (if .indestructible ∈ p.keywords then state
                else state.both (·.bury number))) := by
        intro side p found absent
        split
        · rfl
        refine State.replay_one ?_
        have other : (state.player side.other).bury number = state.player side.other := by
          unfold Player.bury
          rw [absent]
        have both : state.both (·.bury number) = state.update side (·.bury number) := by
          cases side <;> simp only [State.player, Side.other] at other <;>
            simp only [State.both, State.update, other]
        rw [both]
        simp [State.record, State.leaves, found]
      have alone : ∀ (side : Side) (p : Permanent),
          lookup (state.player side).battlefield number = some p →
          lookup (state.player side.other).battlefield number = none := by
        intro side p found
        refine List.find?_eq_none.mpr fun q inside same => ?_
        unfold lookup at found
        have named : p.number = number := by
          have := List.find?_some found
          exact of_decide_eq_true this
        exact tidy.apart side (List.mem_of_find?_eq_some found) inside
          (named.trans (of_decide_eq_true same).symm)
      simp only [State.affectEvents, State.affect, State.player]
      simp only [State.present, State.find] at there ⊢
      by_cases onA : ∃ p, lookup state.a.battlefield number = some p
      · obtain ⟨p, first⟩ := onA
        have none := alone .a p first
        simp only [State.player, Side.other] at none
        have done := gone .a p first none
        simpa [State.player, first, none] using done
      · have first : lookup state.a.battlefield number = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun p found => onA ⟨p, found⟩
        by_cases onB : ∃ p, lookup state.b.battlefield number = some p
        · obtain ⟨p, second⟩ := onB
          have done := gone .b p second first
          simpa [State.player, first, second] using done
        · have second : lookup state.b.battlefield number = none :=
            Option.eq_none_iff_forall_ne_some.mpr fun p found => onB ⟨p, found⟩
          simp [first, second] at there

/-- Spec: events.md, "an effect that does nothing reports nothing".
Why: one effect of a list. -/
theorem State.replay_act {state : State} (tidy : Tidy state) (controller : Side) (source : Source)
    (traits : List Keyword) (target : Option Target) (effect : Effect) :
    state.replay (state.actEvents controller source traits target effect)
      = some (.next (state.act controller traits target effect)) := by
  have aimed : state.replay (match target with
        | some target =>
          if state.present target then
            state.affectEvents controller source traits effect target
          else []
        | none => [])
      = some (.next (match target with
        | some target =>
          if state.present target then
            (state.linked controller traits effect).affect traits effect target
          else state
        | none => state)) := by
    cases target with
    | none => rfl
    | some target =>
      dsimp only
      split
      · rename_i there
        exact State.replay_affect tidy controller source traits effect target there
      · rfl
  cases effect with
  | addMana colors => exact State.replay_one rfl
  | _ => exact aimed

/-- Spec: events.md, "in the order of the list".
Why: the effects one after another. -/
theorem State.replay_effects {state : State} (tidy : Tidy state) (controller : Side)
    (source : Source) (traits : List Keyword) (target : Option Target) (effects : List Effect) :
    state.replay (state.effectEvents controller source traits target effects)
      = some (.next (effects.foldl (State.act controller traits target) state)) := by
  induction effects generalizing state with
  | nil => rfl
  | cons effect rest ih =>
    have first := State.replay_act tidy controller source traits target effect
    rw [State.effectEvents, State.replay_append _ first]
    exact ih (tidy.replay first)

/-- Spec: events.md, "or `illegal_target`".
Why: the target is checked once. -/
theorem State.replay_attempt {state : State} (tidy : Tidy state) (controller : Side)
    (source : Source) (traits : List Keyword) (effects : List Effect) (target : Option Target) :
    state.replay (state.attemptEvents controller source traits effects target)
      = some (.next (state.attempt controller traits effects target)) := by
  unfold State.attemptEvents State.attempt
  split
  · exact State.replay_effects tidy controller source traits target effects
  · rfl

/-- Spec: events.md, "Second pass, stack not empty".
Why: resolving an object. -/
theorem State.replay_resolve {state : State} (tidy : Tidy state) (object : Object) :
    state.replay (state.resolveEvents object) = some (.next (state.resolve object)) := by
  cases object with
  | spell controller card target =>
    unfold State.resolveEvents State.resolve
    dsimp only
    split
    · refine State.replay_one ?_
      simp [State.record]
    · have tried := State.replay_attempt tidy controller (.spell card) card.keywords card.effects
        target
      rw [State.replay_append _ tried]
      exact State.replay_one rfl
  | ability controller source effects target =>
    exact State.replay_attempt tidy controller (.permanent source.1) (state.sourceTraits source)
      effects target

/-- Spec: events.md, "First pass" and "Second pass".
Why: passing. -/
theorem State.replay_pass {state : State} (tidy : Tidy state) :
    state.replay state.passEvents = some state.pass := by
  unfold State.passEvents State.pass
  cases stage : state.stage with
  | attacking | blocking | dividing | discarding | keeping => rfl
  | priority passed =>
    cases passed with
    | false => exact State.replay_grant tidy _ _
    | true =>
    dsimp only
    cases stack : state.stack with
    | nil => exact State.replay_advance tidy
    | cons top rest =>
      have popped : state.record .resolve
          = some (.next { state with stage := .priority true, stack := rest }) := by
        simp [State.record, stack, ← stage]
      have resolved := State.replay_resolve (tidy.record popped) top
      dsimp only
      rw [List.cons_append, State.replay_cons _ popped, State.replay_append _ resolved]
      exact State.replay_grant ((tidy.record popped).replay resolved) _ _

/-! ## Moves -/

/-- Spec: chapter 6, "moves".
Why: a move that names a card is offered only for a card held, and an attack only by a creature
of the player moving. -/
theorem State.offered {state : State} {move : Move} (legal : move ∈ state.moves) :
    match move with
    | .land card | .cast card .. | .discard card => card ∈ (state.player state.acting).hand
    | .attack number =>
      ∃ p ∈ (state.player state.acting).battlefield, p.number = number
    | .activate number ability .. =>
      ∃ p, lookup (state.player state.acting).battlefield number = some p ∧
        ability ∈ p.card.abilities
    | _ => True := by
  have listed : ∀ (other : Move), other ∈ state.priorityMoves →
      match other with
      | .land card | .cast card .. | .discard card => card ∈ (state.player state.acting).hand
      | .attack _ => False
      | .activate number ability .. =>
        ∃ p, lookup (state.player state.acting).battlefield number = some p ∧
          ability ∈ p.card.abilities
      | _ => True := by
    intro other member
    unfold State.priorityMoves at member
    simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at member
    rcases member with ((lands | casts) | uses) | rfl
    · split at lands
      · obtain ⟨card, held, rfl⟩ := List.mem_map.mp lands
        exact List.mem_eraseDups.mp (List.mem_filter.mp held).1
      · cases lands
    · obtain ⟨card, held, cast⟩ := casts
      have inHand := List.mem_eraseDups.mp (List.mem_filter.mp held).1
      have shape : ∃ spent target, other = .cast card spent target := by
        unfold State.casts at cast
        dsimp only at cast
        split at cast
        · split at cast
          · obtain ⟨spent, _, same⟩ := List.mem_map.mp cast
            exact ⟨spent, _, same.symm⟩
          · cases cast
        · obtain ⟨target, _, among⟩ := List.mem_flatMap.mp cast
          obtain ⟨spent, _, same⟩ := List.mem_map.mp among
          exact ⟨spent, target, same.symm⟩
      obtain ⟨spent, target, rfl⟩ := shape
      exact inHand
    · obtain ⟨number, _, use⟩ := uses
      unfold State.uses at use
      dsimp only at use
      split at use
      · cases use
      · rename_i permanent found
        obtain ⟨ability, held, paid⟩ := List.mem_flatMap.mp use
        obtain ⟨paid, _, among⟩ := List.mem_flatMap.mp paid
        obtain ⟨target, _, rfl⟩ := List.mem_map.mp among
        exact ⟨permanent, found, held⟩
    · trivial
  have done : ∀ (moves : List Move) (other : Move), other ∈ orDone moves →
      other = .done ∨ other ∈ moves := by
    intro moves other member
    unfold orDone at member
    split at member
    · exact .inl (List.mem_singleton.mp member)
    · exact .inr member
  have declared : ∀ (chosen : List Nat) (choices : List Move) (other : Move),
      other ∈ state.declare chosen choices → other = .done ∨ other ∈ choices := by
    intro chosen choices other member
    unfold State.declare at member
    split at member
    · rcases List.mem_append.mp member with among | last
      · exact .inr (List.mem_filter.mp among).1
      · exact .inl (List.mem_singleton.mp last)
    · split at member
      · exact done _ _ member
      · rcases List.mem_append.mp member with among | last
        · exact .inr among
        · exact .inl (List.mem_singleton.mp last)
    · rcases List.mem_append.mp member with among | last
      · exact .inr among
      · exact .inl (List.mem_singleton.mp last)
  unfold State.moves at legal
  dsimp only at legal
  split at legal
  · have := listed move legal
    cases move <;> first | exact this | exact this.elim | trivial
  · rcases declared _ _ _ legal with rfl | option
    · trivial
    obtain ⟨p, inside, rfl⟩ := List.mem_map.mp option
    exact ⟨p, (List.mem_filter.mp inside).1, rfl⟩
  · rcases declared _ _ _ legal with rfl | option
    · trivial
    obtain ⟨blocker, _, among⟩ := List.mem_flatMap.mp option
    obtain ⟨attacker, _, rfl⟩ := List.mem_map.mp among
    trivial
  · rcases List.mem_append.mp legal with first | second
    · rcases done _ _ first with rfl | option
      · trivial
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp option
      trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp second
      trivial
  · rcases done _ _ legal with rfl | option
    · trivial
    split at option
    · obtain ⟨card, held, rfl⟩ := List.mem_map.mp option
      exact List.mem_eraseDups.mp held
    · cases option
  · rcases done _ _ legal with rfl | option
    · trivial
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp option
    trivial

/-- Spec: events.md, `spend`.
Why: paying takes the mana spent from the pool, and nothing else from it. -/
theorem payFrom_pool (cost : Cost) (start paid : Paid) (member : paid ∈ payFrom cost start) :
    ∃ taken, paid.spent = start.spent ++ taken ∧ paid.pool = taken.foldl List.erase start.pool := by
  induction cost generalizing start with
  | nil =>
    rw [payFrom, List.mem_singleton] at member
    exact ⟨[], by simp [member]⟩
  | cons component cost ih =>
    rw [payFrom] at member
    obtain ⟨middle, first, rest⟩ := List.mem_flatMap.mp member
    obtain ⟨taken, all, pooled⟩ := ih _ rest
    cases component with
    | mana mana =>
      obtain ⟨spent, _, rfl⟩ := List.mem_map.mp first
      exact ⟨spent ++ taken, by rw [all, List.append_assoc], by rw [pooled, List.foldl_append]⟩
    | tap =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      exact ⟨taken, all, pooled⟩
    | sacrifice =>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      exact ⟨taken, all, pooled⟩

/-- Spec: events.md, "`spend`, as the cost asks".
Why: a cost with no mana spends none. -/
theorem Cost.mana_none {cost : Cost} (none : cost.any Component.isMana = false) :
    (Cost.mana cost).total = 0 := by
  induction cost with
  | nil => rfl
  | cons component cost ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at none
    cases component with
    | mana => cases none.1
    | tap => exact ih none.2
    | sacrifice => exact ih none.2

/-- Spec: events.md, "`mana` for a mana ability, one for each of its effects".
Why: one after another they add what all add together. -/
theorem State.replay_manas (state : State) (side : Side) (effects : List Effect)
    (sorted : Color.sorted (state.player side).pool = (state.player side).pool) :
    state.replay (effects.map fun effect => .mana side effect.adds)
      = some (.next (state.update side fun player =>
          { player with pool := Color.sorted (effects.flatMap Effect.adds ++ player.pool) })) := by
  induction effects generalizing state with
  | nil =>
    rw [State.update_id (by simp [sorted])]
    rfl
  | cons effect rest ih =>
    have step : state.record (.mana side effect.adds) = some (.next (state.update side
        fun player => { player with pool := Color.sorted (effect.adds ++ player.pool) })) := rfl
    rw [List.map_cons, State.replay_cons _ step, ih, State.update_update]
    · refine congrArg some (congrArg Outcome.next (State.update_congr ?_))
      dsimp only
      refine congrArg (fun pool => { state.player side with pool := pool })
        (Color.sorted_perm ?_)
      rw [List.flatMap_cons, List.append_assoc]
      refine ((sorted_same _).append_left _).trans ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · rw [State.update_player, ite_eq_left rfl]
      exact Color.sorted_perm (sorted_same _)

/-- What paying for an ability leaves, before priority is given. -/
noncomputable def State.used (state : State) (permanent : Permanent) (ability : Ability)
    (target : Option Target) (after : Used) : State :=
  let paid := state.update state.acting fun player =>
    { player with
      battlefield := after.battlefield
      graveyard := player.graveyard ++ after.buried
      pool := after.pool }
  if ability.isMana then paid else
    { paid with
      stack := .ability state.acting (permanent.number, permanent.card.keywords)
        ability.effects target :: paid.stack }

/-- Spec: events.md, "Activate".
Why: paying for an ability and what it then does. -/
theorem State.replay_paying {state : State} (tidy : Tidy state) (number : Nat)
    (ability : Ability) (spent : List Color) (target : Option Target) {permanent : Permanent}
    {after : Used} (found : lookup (state.player state.acting).battlefield number = some permanent)
    (used : useAbility (state.player state.acting).battlefield
      (state.player state.acting).pool number ability spent = some after) :
    state.replay (state.activateEvents number permanent ability spent target)
      = some (.next (state.used permanent ability target after)) := by
  obtain ⟨before, same, later, paid, split, again, among, taken, pooled, shape⟩ :=
    useAbility_some used
  rw [found] at again
  cases again
  have distinct := tidy.side state.acting
  have sorted : Color.sorted (state.player state.acting).pool
      = (state.player state.acting).pool := by
    cases state.acting
    · exact tidy.sortedA
    · exact tidy.sortedB
  have named : permanent.number = number := by
    unfold lookup at found
    have := List.find?_some found
    exact of_decide_eq_true this
  -- The pool after paying.
  obtain ⟨gone, all, left⟩ := payFrom_pool _ _ _ among
  rw [List.nil_append] at all
  rw [← all, taken] at left
  have size : spent.length = (Cost.mana ability.cost).total := by
    obtain ⟨other, whole, _, length, _⟩ := payFrom_parts _ _ _ among
    rw [List.nil_append, taken] at whole
    rw [whole, length]
  have source := (payFrom_parts _ _ _ among).choose_spec.2.2.2.2.2.2
  change paid.source = _ at source
  have spentUp : state.replay
        (if ability.cost.any Component.isMana then [.spend state.acting spent] else [])
      = some (.next (state.update state.acting fun player =>
          { player with pool := paid.pool })) := by
    split
    · refine State.replay_one ?_
      exact congrArg some (congrArg Outcome.next (State.update_congr (by rw [left])))
    · rename_i none
      have nothing : spent = [] := List.length_eq_zero_iff.mp
        (size.trans (Cost.mana_none (by simpa using none)))
      rw [State.update_id (by rw [left, nothing]; rfl)]
      rfl
  -- The permanent, once tapped or not, and then gone or not.
  let tapped : Permanent :=
    if .tap ∈ ability.cost then { permanent with tapped := true } else permanent
  have tappedNumber : tapped.number = permanent.number := by
    simp only [tapped]
    split <;> rfl
  have tappedCard : tapped.card = permanent.card := by
    simp only [tapped]
    split <;> rfl
  let spentState := state.update state.acting fun player => { player with pool := paid.pool }
  have tapping : spentState.replay (if .tap ∈ ability.cost then [.tap number] else [])
      = some (.next (state.update state.acting fun player =>
          { player with pool := paid.pool, battlefield := before ++ tapped :: later })) := by
    simp only [tapped]
    split
    · refine State.replay_one ?_
      show some (Outcome.next (spentState.both (·.change number fun p =>
        { p with tapped := true }))) = _
      have others : ∀ p ∈ (state.player state.acting.other).battlefield,
          p.number ≠ number := fun p inside =>
        named ▸ (tidy.apart state.acting (by rw [split]; simp) inside).symm
      have unchanged : (state.player state.acting.other).change number
          (fun p => { p with tapped := true }) = state.player state.acting.other := by
        have : (state.player state.acting.other).battlefield.map (fun p =>
              if p.number = number then { p with tapped := true } else p)
            = (state.player state.acting.other).battlefield := by
          refine (List.map_congr_left fun p inside => ?_).trans (List.map_id _)
          exact ite_eq_right (others p inside)
        simp only [Player.change, this]
      have changed : (state.player state.acting).battlefield.map (fun p =>
            if p.number = number then { p with tapped := true } else p)
          = before ++ { permanent with tapped := true } :: later := by
        have apart := distinct
        rw [split, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at apart
        have early : before.map (fun p =>
            if p.number = number then { p with tapped := true } else p) = before := by
          refine (List.map_congr_left fun p inside => ?_).trans (List.map_id _)
          refine ite_eq_right fun clash => ?_
          exact apart.2.2 _ (List.mem_map_of_mem inside) _ (List.mem_cons_self ..)
            (clash.trans named.symm)
        have rest : later.map (fun p =>
            if p.number = number then { p with tapped := true } else p) = later := by
          refine (List.map_congr_left fun p inside => ?_).trans (List.map_id _)
          refine ite_eq_right fun clash => apart.2.1.1 ?_
          rw [named, ← clash]
          exact List.mem_map_of_mem inside
        rw [split, List.map_append, List.map_cons, early, rest, ite_eq_left named]
      simp only [spentState]
      cases side : state.acting <;> rw [side] at unchanged changed <;>
        simp only [State.player, Side.other] at unchanged changed <;>
        simp only [State.both, State.update, unchanged] <;>
        simp only [Player.change, changed]
    · rw [show spentState = state.update state.acting fun player =>
          { player with pool := paid.pool, battlefield := before ++ permanent :: later } from
        State.update_congr (by rw [split])]
      rfl
  let tappedState := state.update state.acting fun player =>
    { player with pool := paid.pool, battlefield := before ++ tapped :: later }
  have numbers : ((before ++ tapped :: later).map (·.number)).Nodup := by
    rw [split] at distinct
    simpa [tappedNumber] using distinct
  have sacrificing : tappedState.replay
        (if .sacrifice ∈ ability.cost then
          [.sacrifice state.acting number permanent.card] else [])
      = some (.next (state.update state.acting fun player =>
          { player with
            pool := paid.pool
            battlefield := after.battlefield
            graveyard := player.graveyard ++ after.buried })) := by
    rcases shape with ⟨none, board, buried⟩ | ⟨now, some_, board, buried⟩
    · have sacrificed : Component.sacrifice ∈ ability.cost := by
        rw [source] at none
        split at none
        · assumption
        split at none <;> cases none
      rw [ite_eq_left sacrificed]
      refine State.replay_one ?_
      have here : tappedState.player state.acting = { state.player state.acting with
          pool := paid.pool, battlefield := before ++ tapped :: later } := by
        simp only [tappedState, State.update_player, ↓reduceIte]
      have removed := Player.bury_split (player := tappedState.player state.acting)
        (before := before) (after := later) (gone := tapped) (by rw [here]) (by rw [here]; exact numbers)
      rw [tappedNumber, named] at removed
      have there : lookup (tappedState.player state.acting).battlefield number
          = some tapped := by
        rw [here, ← named, ← tappedNumber]
        exact lookup_of_mem numbers (by simp)
      show (tappedState.leaves state.acting number permanent.card).map Outcome.next = _
      simp only [State.leaves, there, Option.any_some, tappedCard, decide_true, ↓reduceIte,
        Option.map_some]
      refine congrArg some (congrArg Outcome.next ?_)
      simp only [tappedState, State.update_update]
      refine State.update_congr ?_
      rw [here] at removed
      rw [removed, board, buried, tappedCard]
    · have kept : Component.sacrifice ∉ ability.cost := by
        intro sacrificed
        rw [source, ite_eq_left sacrificed] at some_
        cases some_
      have still : now = tapped := by
        rw [source, ite_eq_right kept] at some_
        simp only [tapped]
        split
        · rename_i has
          rw [ite_eq_left has] at some_
          exact (Option.some.inj some_).symm
        · rename_i has
          rw [ite_eq_right has] at some_
          exact (Option.some.inj some_).symm
      rw [ite_eq_right kept]
      simp only [tappedState, board, buried, still, List.append_nil]
      rfl
  unfold State.activateEvents
  rw [List.append_assoc, List.append_assoc, State.replay_append _ spentUp,
    State.replay_append _ tapping, State.replay_append _ sacrificing]
  simp only [State.used]
  cases kind : ability.isMana with
  | true =>
    simp only [↓reduceIte]
    rw [State.replay_manas, State.update_update]
    · refine congrArg some (congrArg Outcome.next (State.update_congr ?_))
      rw [pooled, kind]
      rfl
    · rw [State.update_player, ite_eq_left rfl]
      show Color.sorted paid.pool = paid.pool
      rw [left]
      exact Color.sorted_spent sorted _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pooled, kind]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine State.replay_one ?_
    cases state.acting <;> simp [State.record, State.update, named]

/-- Spec: events.md, "Activate".
Why: using an ability. -/
theorem State.replay_activate {state : State} (tidy : Tidy state) (number : Nat)
    (ability : Ability) (spent : List Color) (target : Option Target) :
    state.replay (state.events (.activate number ability spent target))
      = some (state.apply (.activate number ability spent target)) := by
  unfold State.events State.apply
  dsimp only
  cases found : lookup (state.player state.acting).battlefield number with
  | none => rfl
  | some permanent =>
    cases used : useAbility (state.player state.acting).battlefield
        (state.player state.acting).pool number ability spent with
    | none => rfl
    | some after =>
      dsimp only
      have replayed := State.replay_paying tidy number ability spent target found used
      show state.replay (state.activateEvents number permanent ability spent target
        ++ (state.used permanent ability target after).grantEvents state.acting false)
          = some ((state.used permanent ability target after).grant state.acting false)
      rw [State.replay_append _ replayed]
      exact State.replay_grant (tidy.replay replayed) _ _

/-- Spec: events.md, "Keep".
Why: the legends not kept die. -/
theorem State.replay_keep {state : State} (tidy : Tidy state) (number : Nat) :
    state.replay (state.keepEvents number)
      = some (.next (state.update state.acting (·.keep number))) := by
  unfold State.keepEvents
  dsimp only
  cases found : lookup (state.player state.acting).battlefield number with
  | none =>
    rw [State.update_id (by unfold Player.keep; rw [found])]
    rfl
  | some kept =>
    obtain ⟨before, after, split, at_, named⟩ := lookup_split found
    have distinct := tidy.side state.acting
    dsimp only
    rw [State.replay_removals state.acting
      (fun p => .die state.acting p.number p.card .legend) (fun _ _ => rfl)
      (fun p => decide (p.card = kept.card ∧ p.number ≠ number)) _ [] state rfl distinct]
    refine congrArg some (congrArg Outcome.next (State.update_congr ?_))
    have apart := distinct
    rw [split, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at apart
    have early : ∀ p ∈ before, p.number ≠ number := fun p inside same =>
      apart.2.2 _ (List.mem_map_of_mem inside) _ (List.mem_cons_self ..) (same.trans named.symm)
    have late : ∀ p ∈ after, p.number ≠ number := fun p inside same => apart.2.1.1 (by
      rw [named, ← same]
      exact List.mem_map_of_mem inside)
    have keeps : ∀ part : List Permanent, (∀ p ∈ part, p.number ≠ number) →
        (part.filter fun p => !decide (p.card = kept.card ∧ p.number ≠ number))
            = part.filter (fun p => decide (p.card ≠ kept.card)) ∧
          (part.filter fun p => decide (p.card = kept.card ∧ p.number ≠ number))
            = part.filter (fun p => !decide (p.card ≠ kept.card)) := by
      intro part others
      constructor <;>
        · refine List.filter_congr fun p inside => ?_
          simp [others p inside]
    unfold Player.keep
    rw [found]
    simp only [at_]
    have rest : (before ++ kept :: after).drop (before.length + 1) = after := by simp
    simp only [split, List.take_left, rest, List.nil_append]
    rw [List.filter_append, List.filter_append, List.filter_cons_of_pos (by simp [named]),
      List.filter_cons_of_neg (by simp [named]), (keeps before early).1, (keeps before early).2,
      (keeps after late).1, (keeps after late).2]

/-- Spec: events.md, LOG-1.1.
Why: what any legal move reports, applied, gives what making it gives. -/
theorem State.replay_events {state : State} (tidy : Tidy state) {move : Move}
    (legal : move ∈ state.moves) :
    state.replay (state.events move) = some (state.apply move) := by
  have offered := State.offered legal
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
    unfold State.events State.apply
    dsimp only
    rw [State.replay_cons _ step]
    exact State.replay_grant (tidy.record step) _ _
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
    unfold State.events State.apply
    dsimp only
    rw [State.replay_cons _ first, State.replay_cons _ second]
    exact State.replay_grant ((tidy.record first).record second) _ _
  | activate number ability spent target => exact State.replay_activate tidy _ _ _ _
  | pass => exact State.replay_pass tidy
  | attack number =>
    obtain ⟨p, own, named⟩ := offered
    have found : state.find number = some p := by
      have there := lookup_of_mem (tidy.side state.acting) own
      rw [named] at there
      have absent : lookup (state.player state.acting.other).battlefield number = none :=
        List.find?_eq_none.mpr fun q inside same =>
          tidy.apart state.acting own inside (named.trans (of_decide_eq_true same).symm)
      unfold State.find
      cases side : state.acting <;> rw [side] at there absent <;>
        simp only [State.player, Side.other] at there absent <;> simp [there, absent]
    have untouched : ∀ q ∈ (state.player state.acting.other).battlefield, q.number ≠ number :=
      fun q inside => named ▸ (tidy.apart state.acting own inside).symm
    have alone : ∀ q ∈ (state.player state.acting).battlefield, q.number = number → q = p := by
      intro q inside same
      have one := lookup_of_mem (tidy.side state.acting) inside
      rw [same, ← named, lookup_of_mem (tidy.side state.acting) own] at one
      exact (Option.some.inj one).symm
    have tapping : state.replay
          (if (state.find number).any (fun p => decide (.vigilance ∈ p.keywords)) then []
            else [.tap number])
        = some (.next (state.update state.acting (·.change number Permanent.onAttack))) := by
      rw [found, Option.any_some]
      split
      · rename_i vigilant
        rw [decide_eq_true_eq] at vigilant
        rw [State.update_id]
        · rfl
        have : (state.player state.acting).battlefield.map (fun q =>
              if q.number = number then q.onAttack else q)
            = (state.player state.acting).battlefield := by
          refine (List.map_congr_left fun q inside => ?_).trans (List.map_id _)
          split
          · rename_i same
            rw [alone q inside same]
            simp [Permanent.onAttack, vigilant]
          · rfl
        simp only [Player.change, this]
      · rename_i plain
        rw [decide_eq_true_eq] at plain
        refine State.replay_one ?_
        show some (Outcome.next (state.both (·.change number fun q => { q with tapped := true })))
          = _
        have others : (state.player state.acting.other).change number
            (fun q => { q with tapped := true }) = state.player state.acting.other := by
          have : (state.player state.acting.other).battlefield.map (fun q =>
                if q.number = number then { q with tapped := true } else q)
              = (state.player state.acting.other).battlefield := by
            refine (List.map_congr_left fun q inside => ?_).trans (List.map_id _)
            exact ite_eq_right (untouched q inside)
          simp only [Player.change, this]
        have mine : (state.player state.acting).change number (fun q => { q with tapped := true })
            = (state.player state.acting).change number Permanent.onAttack := by
          have : (state.player state.acting).battlefield.map (fun q =>
                if q.number = number then { q with tapped := true } else q)
              = (state.player state.acting).battlefield.map (fun q =>
                if q.number = number then q.onAttack else q) := by
            refine List.map_congr_left fun q inside => ?_
            split
            · rename_i same
              rw [alone q inside same]
              simp [Permanent.onAttack, plain]
            · rfl
          simp only [Player.change, this]
        cases side : state.acting <;> rw [side] at others mine <;>
          simp only [State.player, Side.other] at others mine <;>
          simp only [State.both, State.update, others, mine]
    unfold State.events State.apply
    dsimp only
    rw [State.replay_append _ tapping]
    refine State.replay_one ?_
    cases state.acting <;> rfl
  | block blocker attacker => exact State.replay_one rfl
  | done =>
    unfold State.events State.apply
    cases state.stage with
    | priority => rfl
    | attacking | blocking => exact State.replay_grant tidy _ _
    | dividing => exact State.replay_strike tidy
    | discarding | keeping => exact State.replay_advance tidy
  | assign blocker =>
    have step : state.record (.assign blocker)
        = some (.next { state with assigned := blocker :: state.assigned }) := rfl
    unfold State.events State.apply
    dsimp only
    rw [State.replay_cons _ step]
    split
    · exact State.replay_strike (tidy.record step)
    · rfl
  | discard card =>
    have step : state.record (.discard state.acting card)
        = some (.next (state.update state.acting fun player =>
            { player with
              hand := player.hand.erase card
              graveyard := player.graveyard ++ [card] })) := by
      simp only [State.record, hand card _ offered, Option.map_some]
    unfold State.events State.apply
    dsimp only
    rw [State.replay_cons _ step]
    split
    · rfl
    · exact State.replay_advance (tidy.record step)
  | keep number =>
    unfold State.events State.apply
    cases state.stage with
    | keeping side =>
      dsimp only
      have first := State.replay_keep tidy number
      rw [State.replay_append _ first]
      exact State.replay_grant (tidy.replay first) _ _
    | _ => rfl

/-- Spec: chapter 6, "the deal".
Why: nothing is on the battlefield and the pools are empty. -/
theorem Tidy.start (first : Side) (mine theirs : List Card) :
    Tidy (State.start first mine theirs) :=
  ⟨List.nodup_nil, nofun, rfl, rfl⟩

/-- Spec: events.md.
Why: what every state reached from the deal keeps. -/
theorem Tidy.reachable {first : Side} {mine theirs : List Card} {state : State}
    (reached : Spec.Reachable (State.start first mine theirs) state) : Tidy state := by
  induction reached with
  | start => exact Tidy.start _ _ _
  | move _ legal applied ih =>
    have done := State.replay_events ih legal
    rw [applied] at done
    exact ih.replay done

/-! ## Saying why -/

/-- Each event is right of the state the ones before it leave. -/
def Right (state : State) (events : List Event) : Prop :=
  ∀ before event after, events = before ++ event :: after →
    ∃ mid, state.replay before = some (.next mid) ∧ Spec.Justified mid event

/-- Spec: events.md.
Why: what leads somewhere gets there after every beginning of it. -/
theorem State.replay_before {state : State} {before after : List Event} {event : Event}
    {outcome : Outcome State} (done : state.replay (before ++ event :: after) = some outcome) :
    ∃ mid, state.replay before = some (.next mid) := by
  induction before generalizing state with
  | nil => exact ⟨state, rfl⟩
  | cons first before ih =>
    rw [List.cons_append, State.replay] at done
    rw [State.replay]
    split at done
    · exact ih done
    · split at done
      · rename_i empty
        simp at empty
      · cases done
    · cases done

/-- Spec: LOG-1.4.
Why: events that give no reason are right wherever they fit. -/
theorem Right.free {state : State} {events : List Event} {outcome : Outcome State}
    (plain : ∀ event ∈ events, ∀ mid : State, Spec.Justified mid event)
    (done : state.replay events = some outcome) : Right state events := by
  intro before event after split
  obtain ⟨mid, there⟩ := State.replay_before (split ▸ done)
  exact ⟨mid, there, plain event (by simp [split]) mid⟩

/-- Spec: LOG-1.4.
Why: one event that is right. -/
theorem Right.one {state : State} {event : Event} (fair : Spec.Justified state event) :
    Right state [event] := by
  intro before other after split
  cases before with
  | nil =>
    cases split
    exact ⟨state, rfl, fair⟩
  | cons first before => simp at split

/-- Spec: LOG-1.4.
Why: a right event, then right events. -/
theorem Right.cons {state mid : State} {event : Event} {rest : List Event}
    (fair : Spec.Justified state event) (step : state.record event = some (.next mid))
    (right : Right mid rest) : Right state (event :: rest) := by
  intro before other after split
  cases before with
  | nil =>
    cases split
    exact ⟨state, rfl, fair⟩
  | cons first before =>
    rw [List.cons_append, List.cons.injEq] at split
    obtain ⟨rfl, split⟩ := split
    rw [State.replay_cons _ step]
    exact right before other after split

/-- Spec: LOG-1.4.
Why: one right piece after another. -/
theorem Right.append {state mid : State} {first second : List Event}
    (one : Right state first) (done : state.replay first = some (.next mid))
    (two : Right mid second) : Right state (first ++ second) := by
  induction first generalizing state with
  | nil =>
    cases done
    exact two
  | cons event first ih =>
    obtain ⟨_, here, fair⟩ := one [] event first rfl
    cases here
    rw [State.replay] at done
    split at done
    · rename_i after recorded
      refine Right.cons fair recorded (ih (fun before other later split => ?_) done)
      obtain ⟨at_, there, right⟩ := one (event :: before) other later (by rw [split]; rfl)
      rw [State.replay_cons _ recorded] at there
      exact ⟨at_, there, right⟩
    · split at done <;> cases done
    · cases done

/-- Spec: chapter 6, "the legend rule".
Why: two permanents of one card make two copies of it. -/
theorem two_copies {board : List Permanent} {one other : Permanent} (first : one ∈ board)
    (second : other ∈ board) (differ : one ≠ other) (same : one.card = other.card) :
    1 < (board.map (·.card)).count one.card := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem first
  have elsewhere : other ∈ before ∨ other ∈ after := by
    rcases List.mem_append.mp second with early | late
    · exact .inl early
    rcases List.mem_cons.mp late with equal | later
    · exact absurd equal.symm differ
    · exact .inr later
  have found : ∀ part : List Permanent, other ∈ part → 0 < (part.map (·.card)).count one.card :=
    fun part inside => List.count_pos_iff.mpr (same ▸ List.mem_map_of_mem inside)
  rw [List.map_append, List.map_cons, List.count_append, List.count_cons_self]
  rcases elsewhere with early | late
  · have := found _ early
    omega
  · have := found _ late
    omega

/-- Spec: chapter 6, "moved to its owner's graveyard".
Why: the removals are right while what stays is there. -/
theorem Right.removals (side : Side) (event : Permanent → Event)
    (does : ∀ (state : State) (p : Permanent),
      state.record (event p) = (state.leaves side p.number p.card).map .next)
    (gone : Permanent → Bool) (rest kept : List Permanent) (state : State)
    (split : (state.player side).battlefield = kept ++ rest)
    (distinct : ((kept ++ rest).map (·.number)).Nodup)
    (fair : ∀ (mid : State) (p : Permanent), p ∈ kept ++ rest → gone p = true →
      p ∈ (mid.player side).battlefield →
      (∀ q ∈ kept ++ rest, gone q = false → q ∈ (mid.player side).battlefield) →
      Spec.Justified mid (event p)) :
    Right state ((rest.filter gone).map event) := by
  induction rest generalizing kept state with
  | nil =>
    intro before other after impossible
    simp at impossible
  | cons first rest ih =>
    cases goes : gone first
    · rw [List.filter_cons_of_neg (by simp [goes])]
      refine ih (kept ++ [first]) state (by simpa using split) (by simpa using distinct) ?_
      simpa using fair
    · rw [List.filter_cons_of_pos goes, List.map_cons]
      have here : ((state.player side).battlefield.map (·.number)).Nodup := split ▸ distinct
      have found := lookup_of_mem here (permanent := first) (by rw [split]; simp)
      have step : state.record (event first)
          = some (.next (state.update side (·.bury first.number))) := by
        rw [does, State.leaves, found]
        simp
      have buried := Player.bury_split split here
      have now : ((state.update side (·.bury first.number)).player side).battlefield
          = kept ++ rest := by
        rw [State.update_player, ite_eq_left rfl, buried]
      have less : (kept ++ rest).Sublist (kept ++ first :: rest) :=
        (List.sublist_cons_self first rest).append_left kept
      refine Right.cons (fair state first (by simp) goes (by rw [split]; simp)
        (fun q inside _ => split ▸ inside)) step
        (ih kept _ now (distinct.sublist (less.map _)) fun mid p inside leaves present stays => ?_)
      refine fair mid p (less.subset inside) leaves present fun q among remains => ?_
      refine stays q ?_ remains
      rcases List.mem_append.mp among with early | late
      · exact List.mem_append_left _ early
      rcases List.mem_cons.mp late with rfl | later
      · rw [goes] at remains
        cases remains
      · exact List.mem_append_right _ later

/-- Spec: chapter 6, "state-based actions".
Why: a creature that dies does so by the rule reported. -/
theorem Right.deaths {state : State} (tidy : Tidy state) (side : Side) :
    Right state ((state.player side).deaths side) := by
  refine Right.removals side (fun p => .die side p.number p.card p.death) (fun _ _ => rfl)
    Permanent.dies _ [] state rfl (tidy.side side) fun mid p _ dies present _ => ?_
  refine ⟨p, present, rfl, rfl, ?_⟩
  simp only [Permanent.dies, Bool.and_eq_true, decide_eq_true_eq] at dies
  by_cases none : p.toughness = 0
  · rw [Permanent.death, ite_eq_left none]
    exact ⟨dies.1, none⟩
  · rw [Permanent.death, ite_eq_right none]
    exact ⟨dies.1, Nat.pos_of_ne_zero none, dies.2.resolve_left none⟩

/-- Spec: events.md, "Priority".
Why: giving priority says why it ends a game or a creature. -/
theorem Right.grant {state : State} (tidy : Tidy state) (side : Side) (passed : Bool) :
    Right state (state.grantEvents side passed) := by
  unfold State.grantEvents
  split
  · rename_i dead
    exact Right.one dead
  split
  · rename_i dead
    exact Right.one dead
  have first := State.replay_deaths tidy .a
  have middle := tidy.replay first
  have second := State.replay_deaths middle .b
  have one := Right.deaths tidy .a
  have two := Right.deaths middle .b
  have same : (state.update .a Player.sweep).player .b = state.player .b := rfl
  rw [same] at second two
  show Right state ((state.player .a).deaths .a ++ (state.player .b).deaths .b ++ _)
  rw [List.append_assoc]
  refine one.append first (two.append second (Right.one ?_))
  cases (state.both Player.sweep).chooser <;> trivial

/-- Spec: LOG-1.4.
Why: a damage step's events give no rule. -/
theorem State.dealt_plain {state : State} : ∀ event ∈ state.dealEvents,
    ∀ mid : State, Spec.Justified mid event := by
  intro event member mid
  unfold State.dealEvents at member
  dsimp only at member
  rw [List.append_assoc _ (state.attacking.flatMap _), ← State.damageEvents] at member
  rcases List.mem_append.mp member with early | damage
  · have gain : ∀ (side : Side) (amount : Nat), event ∈ gained side amount →
        Spec.Justified mid event := by
      intro side amount among
      unfold gained at among
      split at among
      · cases among
      · cases List.mem_singleton.mp among
        trivial
    rcases List.mem_append.mp early with first | second
    · rcases List.mem_append.mp first with combat | one
      · cases List.mem_singleton.mp combat
        trivial
      · exact gain _ _ one
    · exact gain _ _ second
  · obtain ⟨_, _, _, _, rfl, _⟩ := state.damage_only event damage
    trivial

/-- Spec: events.md, "Entering cleanup".
Why: the end of a turn. -/
theorem Right.finishTurn {state : State} (tidy : Tidy state) :
    Right state state.finishTurnEvents := by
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
  have entered := State.replay_enter next .upkeep
  have tidied := (tidy.replay begun).replay entered
  unfold State.finishTurnEvents
  simp only
  rw [List.append_assoc]
  refine (Right.free (fun event member mid => ?_) begun).append begun
    ((Right.free (fun event member mid => ?_) entered).append entered (Right.grant tidied _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> trivial
  · unfold State.enterEvents at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (one | two) | rfl
    · split at one
      · cases one
      · cases List.mem_singleton.mp one
        trivial
    · split at two
      · cases two
      · cases List.mem_singleton.mp two
        trivial
    · trivial

/-- Spec: events.md, "`lose` when there is none".
Why: what a step begins with. -/
theorem Right.begin {state : State} (tidy : Tidy state) (phase : Phase) :
    Right state (state.beginEvents phase) := by
  have entering := State.replay_enter state phase
  have entered := tidy.replay entering
  have quiet : Right state (state.enterEvents phase) := by
    refine Right.free (fun event member mid => ?_) entering
    unfold State.enterEvents at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (one | two) | rfl
    · split at one
      · cases one
      · cases List.mem_singleton.mp one
        trivial
    · split at two
      · cases two
      · cases List.mem_singleton.mp two
        trivial
    · trivial
  unfold State.beginEvents
  dsimp only
  refine quiet.append entering ?_
  generalize state.enter phase = now at entered ⊢
  cases phase with
  | draw =>
    dsimp only
    split
    · exact Right.grant entered _ _
    split
    · rename_i card rest drawn cards drew
      have step : now.record (.draw now.active card)
          = some (.next (now.update now.active fun _ => drawn)) := by
        simp only [State.record, cards, ↓reduceIte, drew, Option.map_some]
      exact Right.cons (by trivial) step (Right.grant (entered.record step) _ _)
    · rename_i missing
      refine Right.one ?_
      show (now.player now.active).library.cards = []
      cases cards : (now.player now.active).library.cards with
      | nil => rfl
      | cons card rest =>
        cases drew : (now.player now.active).draw with
        | some drawn => exact (missing card rest drawn cards drew).elim
        | none =>
          unfold Player.draw at drew
          split at drew
          · rename_i held
            rw [held] at cards
            cases cards
          · cases drew
  | attackers => exact Right.one (by trivial)
  | blockers => exact Right.one (by trivial)
  | damage early =>
    dsimp only
    split
    · have dealing := State.replay_deal entered
      refine (Right.free (fun event member mid => ?_) dealing).append dealing
        (Right.grant (entered.replay dealing) _ _)
      exact State.dealt_plain event member mid
    · exact Right.one (by trivial)
  | secondMain =>
    exact Right.cons (by trivial) (show now.record .endCombat
      = some (.next { now with attackers := [], blocks := [], assigned := [] }) from rfl)
      (Right.grant (entered.record (event := .endCombat) rfl) _ _)
  | cleanup =>
    dsimp only
    split
    · exact Right.one (by trivial)
    · exact Right.finishTurn entered
  | _ => exact Right.grant entered _ _

/-- Spec: events.md, the same.
Why: the end of a step or phase. -/
theorem Right.advance {state : State} (tidy : Tidy state) : Right state state.advanceEvents := by
  unfold State.advanceEvents
  split
  · exact Right.finishTurn tidy
  · exact Right.begin tidy _

/-- Spec: events.md, "Effects".
Why: a creature destroyed is one that can be. -/
theorem Right.act {state : State} (tidy : Tidy state) (controller : Side) (source : Source)
    (traits : List Keyword) (target : Option Target) (effect : Effect) :
    Right state (state.actEvents controller source traits target effect) := by
  have done := State.replay_act tidy controller source traits target effect
  have plain : (∀ a b c, effect ≠ .destroy a b c) →
      ∀ event ∈ state.actEvents controller source traits target effect,
        ∀ mid : State, Spec.Justified mid event := by
    intro other event member mid
    have gain : ∀ (side : Side) (amount : Nat), event ∈ gained side amount →
        Spec.Justified mid event := by
      intro side amount among
      unfold gained at among
      split at among
      · cases among
      · cases List.mem_singleton.mp among
        trivial
    have hurt : ∀ (to : Target) (amount : Nat), event ∈ dealt source to amount traits →
        Spec.Justified mid event := by
      intro to amount among
      unfold dealt at among
      split at among
      · cases among
      · cases List.mem_singleton.mp among
        trivial
    cases effect with
    | addMana colors =>
      cases List.mem_singleton.mp member
      trivial
    | destroy a b c => exact absurd rfl (other a b c)
    | damage amount =>
      cases target with
      | none => cases member
      | some target =>
        simp only [State.actEvents, State.affectEvents] at member
        split at member
        · rcases List.mem_append.mp member with one | two
          · exact gain _ _ one
          · exact hurt _ _ two
        · cases member
    | pump _ _ | grant _ =>
      cases target with
      | none => cases member
      | some target =>
        simp only [State.actEvents] at member
        split at member
        · cases target with
          | player side => cases member
          | permanent number =>
            cases List.mem_singleton.mp member
            trivial
        · cases member
  cases kind : effect with
  | destroy nonblack nonartifact limit =>
    subst kind
    cases target with
    | none =>
      intro before event after impossible
      simp [State.actEvents] at impossible
    | some target =>
      simp only [State.actEvents]
      split
      · cases target with
        | player side =>
          intro before event after impossible
          simp [State.affectEvents] at impossible
        | permanent number =>
          have owned : ∀ (side : Side) (p : Permanent),
              lookup (state.player side).battlefield number = some p →
              Right state (if .indestructible ∈ p.keywords then []
                else [Event.destroy side number p.card]) := by
            intro side p found
            split
            · intro before event after impossible
              simp at impossible
            · rename_i can
              unfold lookup at found
              have named : p.number = number := by
                have := List.find?_some found
                exact of_decide_eq_true this
              exact Right.one ⟨p, List.mem_of_find?_eq_some found, named, rfl, can⟩
          have nothing : Right state [] := fun before event after impossible => by
            simp at impossible
          simp only [State.affectEvents]
          cases first : lookup (state.player .a).battlefield number with
          | some p =>
            have absent : lookup (state.player .b).battlefield number = none := by
              refine List.find?_eq_none.mpr fun q inside same => ?_
              unfold lookup at first
              have named : p.number = number := by
                have := List.find?_some first
                exact of_decide_eq_true this
              exact tidy.apart .a (List.mem_of_find?_eq_some first) inside
                (named.trans (of_decide_eq_true same).symm)
            rw [absent]
            simpa using owned .a p first
          | none =>
            cases second : lookup (state.player .b).battlefield number with
            | none => simpa using nothing
            | some p => simpa using owned .b p second
      · intro before event after impossible
        simp at impossible
  | _ =>
    rw [← kind]
    exact Right.free (plain (by rw [kind]; nofun)) done

/-- Spec: events.md, "in the order of the list".
Why: the effects one after another. -/
theorem Right.effects {state : State} (tidy : Tidy state) (controller : Side) (source : Source)
    (traits : List Keyword) (target : Option Target) (effects : List Effect) :
    Right state (state.effectEvents controller source traits target effects) := by
  induction effects generalizing state with
  | nil =>
    intro before event after impossible
    simp [State.effectEvents] at impossible
  | cons effect rest ih =>
    have first := State.replay_act tidy controller source traits target effect
    exact (Right.act tidy controller source traits target effect).append first
      (ih (tidy.replay first))

/-- Spec: events.md, "or `illegal_target`".
Why: the same of a whole list. -/
theorem Right.attempt {state : State} (tidy : Tidy state) (controller : Side) (source : Source)
    (traits : List Keyword) (effects : List Effect) (target : Option Target) :
    Right state (state.attemptEvents controller source traits effects target) := by
  unfold State.attemptEvents
  split
  · exact Right.effects tidy controller source traits target effects
  · exact Right.one (by trivial)

/-- Spec: events.md, "Second pass, stack not empty".
Why: resolving. -/
theorem Right.resolve {state : State} (tidy : Tidy state) (object : Object) :
    Right state (state.resolveEvents object) := by
  cases object with
  | spell controller card target =>
    unfold State.resolveEvents
    dsimp only
    split
    · exact Right.one (by trivial)
    · exact (Right.attempt tidy controller (.spell card) card.keywords card.effects target).append
        (State.replay_attempt tidy controller (.spell card) card.keywords card.effects target)
        (Right.one (by trivial))
  | ability controller source effects target =>
    exact Right.attempt tidy _ _ _ _ _

/-- Spec: events.md, LOG-1.4.
Why: every reason a move's events give is right where it is given. -/
theorem Right.events {state : State} (tidy : Tidy state) {move : Move}
    (legal : move ∈ state.moves) : Right state (state.events move) := by
  have done := State.replay_events tidy legal
  have nothing : ∀ now : State, Right now [] := fun _ before event after impossible => by
    simp at impossible
  have strike : ∀ now : State, Tidy now → Right now now.strikeEvents := by
    intro now tidied
    have dealing := State.replay_deal tidied
    exact (Right.free State.dealt_plain dealing).append dealing
      (Right.grant (tidied.replay dealing) _ _)
  cases move with
  | land card =>
    unfold State.events at done ⊢
    dsimp only at done ⊢
    obtain ⟨mid, there⟩ := State.replay_before (before := []) done
    cases step : state.record (.land state.acting card state.number) with
    | none => simp [State.replay, step] at done
    | some outcome =>
      have offered := State.offered legal
      have exact_ : state.record (.land state.acting card state.number)
          = some (.next { state.update state.acting (fun player =>
              { player.enter state.number card with
                hand := player.hand.erase card
                landsPlayed := player.landsPlayed + 1 }) with number := state.number + 1 }) := by
        have held : card ∈ (state.player state.acting).hand := offered
        simp only [State.record, ↓reduceIte, State.fromHand, held, Option.map_some]
        rfl
      exact Right.cons (by trivial) exact_ (Right.grant (tidy.record exact_) _ _)
  | cast card spent target =>
    have held : card ∈ (state.player state.acting).hand := State.offered legal
    let mid : State := { state.update state.acting (fun player =>
      { player with hand := player.hand.erase card }) with
      stack := .spell state.acting card target :: state.stack }
    have first : state.record (.cast state.acting card target) = some (.next mid) := by
      simp only [State.record, State.fromHand, held, ↓reduceIte, Option.map_some, mid, id]
      cases state.acting <;> rfl
    have second : mid.record (.spend state.acting spent)
        = some (.next { state.update state.acting (fun player =>
            { player with
              hand := player.hand.erase card
              pool := spent.foldl List.erase player.pool }) with
          stack := .spell state.acting card target :: state.stack }) := by
      simp only [State.record, mid]
      cases state.acting <;> rfl
    unfold State.events
    exact Right.cons (by trivial) first (Right.cons (by trivial) second
      (Right.grant ((tidy.record first).record second) _ _))
  | activate number ability spent target =>
    unfold State.events at done ⊢
    dsimp only at done ⊢
    split
    · rename_i permanent used found use
      have replayed := State.replay_paying tidy number ability spent target found use
      show Right state (state.activateEvents number permanent ability spent target
        ++ (state.used permanent ability target used).grantEvents state.acting false)
      have plain : ∀ event ∈ state.activateEvents number permanent ability spent target,
          ∀ mid : State, Spec.Justified mid event := by
        intro event member mid
        unfold State.activateEvents at member
        simp only [List.mem_append] at member
        rcases member with ((pays | taps) | sacrifices) | last
        · split at pays
          · cases List.mem_singleton.mp pays
            trivial
          · cases pays
        · split at taps
          · cases List.mem_singleton.mp taps
            trivial
          · cases taps
        · split at sacrifices
          · cases List.mem_singleton.mp sacrifices
            trivial
          · cases sacrifices
        · split at last
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp last
            trivial
          · cases List.mem_singleton.mp last
            trivial
      exact (Right.free plain replayed).append replayed (Right.grant (tidy.replay replayed) _ _)
    · exact nothing _
  | pass =>
    unfold State.events State.passEvents
    dsimp only
    split
    · exact Right.grant tidy _ _
    · rename_i passed
      split
      · rename_i top rest stack
        have popped : state.record .resolve
            = some (.next { state with stage := .priority true, stack := rest }) := by
          simp [State.record, stack, ← passed]
        rw [← passed] at popped
        have resolved := State.replay_resolve (tidy.record popped) top
        exact Right.cons (by trivial) popped
          ((Right.resolve (tidy.record popped) top).append resolved
            (Right.grant ((tidy.record popped).replay resolved) _ _))
      · exact Right.advance tidy
    · exact nothing _
  | attack number =>
    unfold State.events at done ⊢
    refine Right.free (fun event member mid => ?_) done
    rcases List.mem_append.mp member with first | second
    · split at first
      · cases first
      · cases List.mem_singleton.mp first
        trivial
    · cases List.mem_singleton.mp second
      trivial
  | block blocker attacker => exact Right.one (by trivial)
  | done =>
    unfold State.events
    cases state.stage with
    | priority => exact nothing _
    | attacking | blocking => exact Right.grant tidy _ _
    | dividing => exact strike state tidy
    | discarding | keeping => exact Right.advance tidy
  | assign blocker =>
    have step : state.record (.assign blocker)
        = some (.next { state with assigned := blocker :: state.assigned }) := rfl
    unfold State.events
    dsimp only
    refine Right.cons (by trivial) step ?_
    split
    · exact strike _ (tidy.record step)
    · exact nothing _
  | discard card =>
    have held : card ∈ (state.player state.acting).hand := State.offered legal
    have step : state.record (.discard state.acting card)
        = some (.next (state.update state.acting fun player =>
            { player with
              hand := player.hand.erase card
              graveyard := player.graveyard ++ [card] })) := by
      simp only [State.record, State.fromHand, held, ↓reduceIte, Option.map_some]
    unfold State.events
    dsimp only
    refine Right.cons (by trivial) step ?_
    split
    · exact nothing _
    · exact Right.advance (tidy.record step)
  | keep number =>
    unfold State.events
    cases state.stage with
    | keeping side =>
      dsimp only
      have first := State.replay_keep tidy number
      refine Right.append ?_ first (Right.grant (tidy.replay first) _ _)
      obtain ⟨_, offered⟩ := State.keep_mem legal
      obtain ⟨_, shares⟩ := List.mem_filter.mp offered
      unfold State.keepEvents
      dsimp only
      cases found : lookup (state.player state.acting).battlefield number with
      | none => exact nothing _
      | some kept =>
        rw [found] at shares
        simp only [Option.any_some, Player.shares, Bool.and_eq_true, decide_eq_true_eq] at shares
        obtain ⟨_, _, split, _, named⟩ := lookup_split found
        refine Right.removals state.acting
          (fun p => .die state.acting p.number p.card .legend) (fun _ _ => rfl)
          (fun p => decide (p.card = kept.card ∧ p.number ≠ number)) _ [] state rfl
          (tidy.side _) fun mid p _ goes present stays => ?_
        obtain ⟨card, other⟩ := of_decide_eq_true goes
        have survivor := stays kept (List.mem_of_find?_eq_some found) (by simp [named])
        refine ⟨p, present, rfl, rfl, card ▸ shares.1, ?_⟩
        rw [card]
        have differ : p ≠ kept := fun same => other (same ▸ named)
        exact two_copies survivor present differ.symm card.symm
    | _ => exact nothing _


/-! ## What deals damage -/

/-- Spec: LOG-1.4.
Why: damage of a resolving object comes from its source, with that source's keywords. -/
theorem State.attempt_source {state : State} {controller : Side} {source dealer : Source}
    {traits : List Keyword} {effects : List Effect} {target : Option Target} {to : Target}
    {amount : Nat} {deathtouch : Bool}
    (member : .damage dealer to amount deathtouch
      ∈ state.attemptEvents controller source traits effects target) :
    dealer = source ∧ deathtouch = decide (.deathtouch ∈ traits) := by
  unfold State.attemptEvents at member
  split at member
  rotate_left
  · simp at member
  rename_i checked
  clear checked
  induction effects generalizing state with
  | nil => simp [State.effectEvents] at member
  | cons effect rest ih =>
    rw [State.effectEvents] at member
    rcases List.mem_append.mp member with now | later
    rotate_left
    · exact ih later
    have gain : ∀ (side : Side) (count : Nat),
        Event.damage dealer to amount deathtouch ∉ gained side count := by
      intro side count among
      unfold gained at among
      split at among <;> simp at among
    cases effect with
    | addMana colors => simp [State.actEvents] at now
    | damage count =>
      cases target with
      | none => simp [State.actEvents] at now
      | some aim =>
        simp only [State.actEvents, State.affectEvents] at now
        split at now
        rotate_left
        · simp at now
        rcases List.mem_append.mp now with one | two
        · exact absurd one (gain _ _)
        unfold dealt at two
        split at two
        · simp at two
        · cases List.mem_singleton.mp two
          exact ⟨rfl, rfl⟩
    | pump _ _ | grant _ =>
      cases target with
      | none => simp [State.actEvents] at now
      | some aim =>
        simp only [State.actEvents] at now
        split at now
        · cases aim <;> simp [State.affectEvents] at now
        · simp at now
    | destroy _ _ _ =>
      cases target with
      | none => simp [State.actEvents] at now
      | some aim =>
        simp only [State.actEvents] at now
        split at now
        rotate_left
        · simp at now
        cases aim with
        | player side => simp [State.affectEvents] at now
        | permanent number =>
          simp only [State.affectEvents, List.mem_append, List.mem_flatMap] at now
          rcases now with ⟨_, _, among⟩ | ⟨_, _, among⟩ <;>
            (split at among <;> simp at among)

/-- Spec: LOG-1.4.
Why: combat damage comes from a creature on the battlefield, with its keywords. -/
theorem State.deal_source {state : State} {source : Source} {to : Target} {amount : Nat}
    {deathtouch : Bool} (member : .damage source to amount deathtouch ∈ state.dealEvents) :
    ∃ p ∈ Spec.permanents state, p.card.isCreature = true ∧ source = .permanent p.number ∧
      deathtouch = decide (.deathtouch ∈ p.keywords) := by
  have listed : ∀ side, ∀ p ∈ (state.player side).battlefield, p ∈ Spec.permanents state := by
    intro side p inside
    cases side
    · exact List.mem_append_left _ inside
    · exact List.mem_append_right _ inside
  have from_ : ∀ (p : Permanent) (aim : Target) (count : Nat),
      Event.damage source to amount deathtouch ∈ dealt (.permanent p.number) aim count p.keywords →
      source = .permanent p.number ∧ deathtouch = decide (.deathtouch ∈ p.keywords) := by
    intro p aim count among
    unfold dealt at among
    split at among
    · simp at among
    · cases List.mem_singleton.mp among
      exact ⟨rfl, rfl⟩
  have gain : ∀ (side : Side) (count : Nat),
      Event.damage source to amount deathtouch ∉ gained side count := by
    intro side count among
    unfold gained at among
    split at among <;> simp at among
  unfold State.dealEvents at member
  dsimp only at member
  rw [List.append_assoc _ (state.attacking.flatMap _), ← State.damageEvents] at member
  rcases List.mem_append.mp member with early | damage
  · simp only [List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at early
    rcases early with one | two
    · exact absurd one (gain _ _)
    · exact absurd two (gain _ _)
  rcases List.mem_append.mp damage with attacking | blocking
  · obtain ⟨attacker, attacks, among⟩ := List.mem_flatMap.mp attacking
    obtain ⟨inside, is⟩ := List.mem_filter.mp attacks
    have creature : attacker.card.isCreature = true := (Bool.and_eq_true_iff.mp is).1
    refine ⟨attacker, listed _ _ inside, creature, ?_⟩
    rcases List.mem_append.mp among with blockers | player
    · obtain ⟨blocker, _, hits⟩ := List.mem_flatMap.mp blockers
      obtain ⟨hit, _, reported⟩ := List.mem_flatMap.mp hits
      split at reported
      · exact from_ _ _ _ reported
      · simp at reported
    · exact from_ _ _ _ player
  · obtain ⟨blocker, theirs, among⟩ := List.mem_flatMap.mp blocking
    obtain ⟨attacker, _, hits⟩ := List.mem_flatMap.mp among
    obtain ⟨hit, struck, reported⟩ := List.mem_flatMap.mp hits
    unfold State.toAttacker at struck
    split at struck
    rotate_left
    · simp at struck
    obtain ⟨other, blocks, same⟩ := List.mem_map.mp struck
    cases same
    split at reported
    rotate_left
    · simp at reported
    rename_i number
    obtain ⟨inside, is⟩ := List.mem_filter.mp blocks
    refine ⟨other, listed _ _ inside, (Bool.and_eq_true_iff.mp is).1, ?_⟩
    rw [← show other.number = blocker.number from number] at reported
    exact from_ _ _ _ reported

end Mtg
