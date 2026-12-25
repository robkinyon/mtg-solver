import Mtg.Sum
import Mtg.Codec
import Mtg.Layer
import Mtg.Parallel

/-! The weighted-game kernel: exact outcome counting for any `Game`, by a
reference recurrence and by a layered solver that merges equal states. A state
budget may set states aside; their completions are then reported as unknown. -/
namespace Mtg

/-- A branch either continues, or finishes with a dense outcome index and the
number of completions that share that ending. -/
inductive Step (σ : Type) where
  | pending (state : σ)
  | done (outcome completions : Nat)

structure Game where
  State : Type
  /-- The state invariant. -/
  Valid : State → Prop
  /-- Every continuing branch lowers it, so play terminates. -/
  rank : State → Nat
  /-- The number of equally likely ways to finish from a state. -/
  completions : State → Nat
  /-- The number of dense outcome indexes. -/
  outcomes : Nat
  /-- The branches from a state, each with the number of ways to take it. -/
  expand : State → List (Nat × Step State)
  codec : Codec State
  follows : ∀ s, Valid s → ∀ p ∈ expand s,
    match p.2 with
    | .pending t => Valid t ∧ rank t < rank s
    | .done outcome _ => outcome < outcomes
  /-- The transition neither loses nor invents a completion. -/
  conserves : ∀ s, Valid s →
    wsum (fun | .pending t => completions t | .done _ c => c) (expand s) = completions s

namespace Game
variable (G : Game)

/-! ## The reference recurrence: depth first, sharing no storage with the solver -/

def value (f : Nat → Nat) (s : G.State) : Nat :=
  wsum (fun
    | .pending t => if _h : G.rank t < G.rank s then value f t else 0
    | .done outcome c => c * f outcome) (G.expand s)
termination_by G.rank s

def worth (f : Nat → Nat) : Step G.State → Nat
  | .pending t => G.value f t
  | .done outcome c => c * f outcome

theorem value_eq (f : Nat → Nat) (s : G.State) (h : G.Valid s) :
    G.value f s = wsum (G.worth f) (G.expand s) := by
  rw [value]
  apply wsum_congr
  intro p hp
  have := G.follows s h p hp
  cases hs : p.2 with
  | pending t => simp_all [worth]
  | done o c => simp [worth]

/-- Valuing every outcome as one counts the completions, so outcomes partition them. -/
theorem value_one (s : G.State) (h : G.Valid s) : G.value (fun _ => 1) s = G.completions s := by
  rw [G.value_eq _ s h, ← G.conserves s h]
  apply wsum_congr
  intro p hp
  have := G.follows s h p hp
  cases hs : p.2 with
  | pending t =>
    simp [hs] at this
    have _ := this.2
    exact value_one t this.1
  | done o c => simp [worth]
termination_by G.rank s

/-- No state is worth more than its completions under an indicator valuation. -/
theorem value_le (f : Nat → Nat) (hf : ∀ i, f i ≤ 1) (s : G.State) (h : G.Valid s) :
    G.value f s ≤ G.completions s := by
  rw [G.value_eq _ s h, ← G.conserves s h]
  apply wsum_le
  intro p hp
  have := G.follows s h p hp
  cases hs : p.2 with
  | pending t =>
    simp [hs] at this
    have _ := this.2
    exact value_le f hf t this.1
  | done o c => simpa [worth] using Nat.mul_le_mul_left c (hf o)
termination_by G.rank s

/-! ## Layers -/

/-- A measure of states, read off a packed key. -/
def onKey (g : G.State → Nat) (key : ByteArray) : Nat := ((G.codec.decode key).map g).getD 0

@[simp] theorem onKey_encode (g s) : G.onKey g (G.codec.encode s) = g s := by
  simp [onKey, Codec.decode_encode]

/-- What a layer is worth under a valuation of outcomes. -/
def held (l : Layer) (f : Nat → Nat) : Nat := l.sum (G.onKey (G.value f))

/-- The keys a layer may hold: packed valid states of rank below the bound. -/
def Below (bound : Nat) (l : Layer) : Prop :=
  l.All fun key => ∃ s, G.Valid s ∧ G.rank s < bound ∧ key = G.codec.encode s

/-- Going from holdings `before` to `after` sets aside some valid states,
adding their completions to `unknown`. A zero budget sets none aside. -/
def Shed (budget u u' : Nat) (before after : (Nat → Nat) → Nat) : Prop :=
  ∃ lost : List (Nat × G.State), (∀ p ∈ lost, G.Valid p.2) ∧ u' = u + wsum G.completions lost ∧
    (budget = 0 → lost = []) ∧ ∀ f, after f + wsum (G.value f) lost = before f

variable {G}

theorem Shed.refl {budget u before after} (h : ∀ f, after f = before f) :
    G.Shed budget u u before after :=
  ⟨[], by simp, by simp, by simp, by simp [h]⟩

theorem Shed.trans {budget u u' u'' a b c} (h : G.Shed budget u u' a b)
    (k : G.Shed budget u' u'' b c) : G.Shed budget u u'' a c := by
  obtain ⟨l, hl, hu, hz, hs⟩ := h
  obtain ⟨r, hr, hu', hz', hs'⟩ := k
  refine ⟨l ++ r, ?_, ?_, ?_, ?_⟩
  · intro p hp; rcases List.mem_append.mp hp with hp | hp
    · exact hl p hp
    · exact hr p hp
  · simp; omega
  · intro hb; simp [hz hb, hz' hb]
  · intro f; have := hs f; have := hs' f; simp; omega

/-- Add the same new holdings to both sides, or restate them. -/
theorem Shed.congr {budget u u' a b a' b'} (h : G.Shed budget u u' a b) (extra : (Nat → Nat) → Nat)
    (ha : ∀ f, a' f = a f + extra f) (hb : ∀ f, b' f = b f + extra f) :
    G.Shed budget u u' a' b' := by
  obtain ⟨l, hl, hu, hz, hs⟩ := h
  exact ⟨l, hl, hu, hz, fun f => by have := hs f; rw [ha, hb]; omega⟩

variable (G)

/-! ## The state budget -/

/-- Set aside the lightest states until at most `keep` remain. -/
def shedTo (keep : Nat) (l : Layer) (unknown : Nat) : Layer × Nat :=
  if l.size ≤ keep then (l, unknown) else
    match _h : l.popLightest with
    | some ((key, weight), rest) =>
      shedTo keep rest (unknown + weight * ((G.codec.decode key).map G.completions).getD 0)
    | none => (l, unknown)
termination_by l.size
decreasing_by have := (Layer.popLightest_spec _h).size; omega

/-- Above the budget, shed until a quarter of it is free. A zero budget keeps everything. -/
def trim (budget : Nat) (l : Layer) (unknown : Nat) : Layer × Nat :=
  if budget = 0 ∨ l.size ≤ budget then (l, unknown) else G.shedTo (budget - budget / 4) l unknown

theorem shedTo_spec (bound budget keep : Nat) (hb : budget ≠ 0) (l : Layer) (u : Nat)
    (h : G.Below bound l) :
    G.Below bound (G.shedTo keep l u).1 ∧
      G.Shed budget u (G.shedTo keep l u).2 (G.held l) (G.held (G.shedTo keep l u).1) := by
  induction l, u using shedTo.induct (G := G) (keep := keep) with
  | case1 l u hs => rw [shedTo, ite_eq_left hs]; exact ⟨h, .refl fun _ => rfl⟩
  | case2 l u hs key weight rest hp ih =>
    have took := Layer.popLightest_spec hp
    obtain ⟨⟨s, hv, _, hk⟩, hrest⟩ := took.all _ h
    have hk : key = G.codec.encode s := hk
    have step : G.Shed budget u (u + weight * G.completions s) (G.held l) (G.held rest) := by
      refine ⟨[(weight, s)], by simpa using hv, by simp, fun h => absurd h hb, fun f => ?_⟩
      have := took.sum (G.onKey (G.value f))
      simp [held, this, hk]; omega
    have hc : ((G.codec.decode key).map G.completions).getD 0 = G.completions s := by
      simp [hk, Codec.decode_encode]
    rw [hc] at ih
    have e : G.shedTo keep l u = G.shedTo keep rest (u + weight * G.completions s) := by
      rw [shedTo, ite_eq_right hs]
      split
      · rename_i hp'; rw [hp] at hp'; cases hp'; rw [hc]
      · rename_i hp'; rw [hp] at hp'; cases hp'
    rw [e]
    exact ⟨(ih hrest).1, step.trans (ih hrest).2⟩
  | case3 l u hs hp => exact absurd (Layer.popLightest_none hp) (by omega)

theorem trim_spec (bound budget : Nat) (l : Layer) (u : Nat) (h : G.Below bound l) :
    G.Below bound (G.trim budget l u).1 ∧
      G.Shed budget u (G.trim budget l u).2 (G.held l) (G.held (G.trim budget l u).1) := by
  unfold trim
  split
  · exact ⟨h, .refl fun _ => rfl⟩
  · rename_i hc
    exact G.shedTo_spec bound budget _ (fun e => hc (.inl e)) l u h

/-! ## Expanding a layer -/

/-- The layer being built, the finished completions, and the unknown remainder. -/
structure Acc where
  next : Layer
  counts : Array Nat
  unknown : Nat

def Acc.held (a : Acc) (f : Nat → Nat) : Nat := G.held a.next f + tally f a.counts

structure Ok (bound : Nat) (a : Acc) : Prop where
  below : G.Below bound a.next
  size : a.counts.size = G.outcomes

/-- Store a continuing branch, or count a finished one. -/
def addBranch (weight : Nat) (a : Acc) (p : Nat × Step G.State) : Acc :=
  let amount := weight * p.1
  if amount = 0 then a else
    let ⟨next, counts, unknown⟩ := a
    match p.2 with
    | .pending t => ⟨next.add (G.codec.encode t) amount, counts, unknown⟩
    | .done outcome c => ⟨next, counts.modify outcome (· + amount * c), unknown⟩

theorem addBranch_spec (bound weight : Nat) (a : Acc) (p : Nat × Step G.State)
    (ha : G.Ok bound a)
    (hp : match p.2 with
      | .pending t => G.Valid t ∧ G.rank t < bound
      | .done outcome _ => outcome < G.outcomes) :
    G.Ok bound (G.addBranch weight a p) ∧ (G.addBranch weight a p).unknown = a.unknown ∧
      ∀ f, Acc.held G (G.addBranch weight a p) f = Acc.held G a f + weight * (p.1 * G.worth f p.2) := by
  unfold addBranch
  dsimp only
  split
  · rename_i hz
    exact ⟨ha, rfl, fun f => by simp [← Nat.mul_assoc, hz]⟩
  · cases hs : p.2 with
    | pending t =>
      simp only [hs] at hp
      have add := Layer.add_spec a.next (G.codec.encode t) (weight * p.1)
      refine ⟨⟨add.2 _ ha.below ⟨t, hp.1, hp.2, rfl⟩, ha.size⟩, rfl, fun f => ?_⟩
      simp [Acc.held, Game.held, add.1, worth, Nat.mul_assoc]; omega
    | done o c =>
      simp only [hs] at hp
      refine ⟨⟨ha.below, by simpa using ha.size⟩, rfl, fun f => ?_⟩
      have := tally_modify f a.counts o (weight * p.1 * c) (ha.size ▸ hp)
      simp only [Nat.mul_assoc] at this
      simp [Acc.held, this, worth, Nat.mul_assoc]; omega

/-- Merge the branches of one state, then keep the new layer within the budget. -/
def mergeState (budget : Nat) (a : Acc) (p : Nat × List (Nat × Step G.State)) : Acc :=
  let ⟨next, counts, unknown⟩ := p.2.foldl (G.addBranch p.1) a
  let (next, unknown) := G.trim budget next unknown
  ⟨next, counts, unknown⟩

theorem branches_spec (bound weight : Nat) :
    ∀ (steps : List (Nat × Step G.State)) (a : Acc), G.Ok bound a →
      (∀ p ∈ steps, match p.2 with
        | .pending t => G.Valid t ∧ G.rank t < bound
        | .done outcome _ => outcome < G.outcomes) →
      let r := steps.foldl (G.addBranch weight) a
      G.Ok bound r ∧ r.unknown = a.unknown ∧
        ∀ f, Acc.held G r f = Acc.held G a f + weight * wsum (G.worth f) steps
  | [], a, ha, _ => ⟨ha, rfl, by simp⟩
  | p :: steps, a, ha, h => by
    have one := G.addBranch_spec bound weight a p ha (h p (by simp))
    have rest := branches_spec bound weight steps _ one.1 fun q hq => h q (by simp [hq])
    refine ⟨rest.1, rest.2.1.trans one.2.1, fun f => ?_⟩
    simp only [List.foldl_cons, rest.2.2 f, one.2.2 f, wsum_cons, Nat.mul_add, Nat.add_assoc]

theorem mergeState_spec (bound budget : Nat) (a : Acc) (w : Nat) (s : G.State)
    (ha : G.Ok bound a) (hv : G.Valid s) (hr : G.rank s ≤ bound) :
    let r := G.mergeState budget a (w, G.expand s)
    G.Ok bound r ∧ G.Shed budget a.unknown r.unknown
      (fun f => Acc.held G a f + w * G.value f s) (Acc.held G r) := by
  have m := G.branches_spec bound w (G.expand s) a ha fun p hp => by
    have := G.follows s hv p hp
    cases hs : p.2 with
    | pending t => simp [hs] at this; exact ⟨this.1, by omega⟩
    | done o c => simpa [hs] using this
  have t := G.trim_spec bound budget _
    ((G.expand s).foldl (G.addBranch w) a).unknown m.1.below
  refine ⟨⟨t.1, m.1.size⟩, ?_⟩
  refine m.2.1 ▸ t.2.congr (fun f => tally f ((G.expand s).foldl (G.addBranch w) a).counts)
    (fun f => ?_) (fun _ => rfl)
  have := m.2.2 f
  simp only [Acc.held] at this ⊢
  rw [G.value_eq f s hv]
  omega

/-- Remove up to `n` states, the last first, before computing their transitions. -/
def takeBatch : Nat → Layer → List (Nat × G.State) × Layer
  | 0, l => ([], l)
  | n + 1, l =>
    match l.pop with
    | some ((key, weight), rest) =>
      let (batch, rest) := takeBatch n rest
      match G.codec.decode key with
      | some s => ((weight, s) :: batch, rest)
      | none => (batch, rest)
    | none => ([], l)

theorem takeBatch_spec (bound : Nat) : ∀ (n : Nat) (l : Layer), G.Below bound l →
    let r := G.takeBatch n l
    G.Below bound r.2 ∧ (∀ p ∈ r.1, G.Valid p.2 ∧ G.rank p.2 < bound) ∧
      (0 < n → 0 < l.size → r.2.size < l.size) ∧ r.2.size ≤ l.size ∧
      ∀ f, G.held r.2 f + wsum (G.value f) r.1 = G.held l f
  | 0, l, h => by simp [takeBatch, h]
  | n + 1, l, h => by
    cases hp : l.pop with
    | none => simp [takeBatch, hp, h]; exact Layer.pop_none hp
    | some x =>
      obtain ⟨⟨key, weight⟩, rest⟩ := x
      have took := Layer.pop_spec hp
      obtain ⟨⟨s, hv, hr, hk⟩, hrest⟩ := took.all _ h
      have hk : key = G.codec.encode s := hk
      have ih := takeBatch_spec bound n rest hrest
      have hd : G.codec.decode key = some s := by rw [hk, Codec.decode_encode]
      simp only [takeBatch, hp, hd]
      refine ⟨ih.1, ?_, ?_, ?_, fun f => ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hv, hr⟩
        · exact ih.2.1 p hp
      · intro _ _; have := took.size; have := ih.2.2.2.1; omega
      · have := took.size; have := ih.2.2.2.1; omega
      · have := took.sum (G.onKey (G.value f))
        have := ih.2.2.2.2 f
        simp [held, hk] at *
        omega

/-- The batch bounds the pending results; the grain is one task's share of it. -/
def batchSize : Nat := 256
def grain : Nat := 4

/-- Expand a batch in parallel, then merge its states one at a time in order. -/
def mergeBatch (budget : Nat) (batch : List (Nat × G.State)) (a : Acc) : Acc :=
  (parMap grain (fun p => (p.1, G.expand p.2)) batch).foldl (G.mergeState budget) a

theorem mergeBatch_spec (bound budget : Nat) :
    ∀ (batch : List (Nat × G.State)) (a : Acc), G.Ok bound a →
      (∀ p ∈ batch, G.Valid p.2 ∧ G.rank p.2 ≤ bound) →
      let r := G.mergeBatch budget batch a
      G.Ok bound r ∧ G.Shed budget a.unknown r.unknown
        (fun f => Acc.held G a f + wsum (G.value f) batch) (Acc.held G r) := by
  intro batch a
  simp only [mergeBatch, parMap_eq]
  induction batch generalizing a with
  | nil => intro ha _; exact ⟨ha, .refl (by simp)⟩
  | cons p batch ih =>
    intro ha h
    have hp := h p (by simp)
    have one := G.mergeState_spec bound budget a p.1 p.2 ha hp.1 hp.2
    have rest := ih _ one.1 fun q hq => h q (by simp [hq])
    refine ⟨rest.1, (one.2.congr (fun f => wsum (G.value f) batch) (fun f => ?_) (fun _ => rfl)).trans
      rest.2⟩
    simp only [wsum_cons]; omega

/-- Expand one whole layer. -/
def advance (budget : Nat) (layer : Layer) (a : Acc) : Acc :=
  if _h : layer.size = 0 then a else
    let r := G.takeBatch batchSize layer
    if _hs : r.2.size < layer.size then
      advance budget r.2 (G.mergeBatch budget r.1 a)
    else a
termination_by layer.size

theorem advance_spec (bound budget : Nat) (layer : Layer) (a : Acc)
    (hl : G.Below (bound + 1) layer) (ha : G.Ok bound a) :
    let r := G.advance budget layer a
    G.Ok bound r ∧ G.Shed budget a.unknown r.unknown
      (fun f => G.held layer f + Acc.held G a f) (Acc.held G r) := by
  induction layer, a using advance.induct (G := G) (budget := budget) with
  | case1 layer a h =>
    rw [advance, dite_eq_left h]
    refine ⟨ha, .refl fun f => ?_⟩
    have : layer.entries = #[] := Array.eq_empty_of_size_eq_zero h
    simp [held, Layer.sum, this]
  | case2 layer a h r hs ih =>
    rw [advance, dite_eq_right h]; simp only [r] at hs ih; simp only [dite_eq_left hs]
    have t := G.takeBatch_spec (bound + 1) batchSize layer hl
    have m := G.mergeBatch_spec bound budget _ a ha fun p hp =>
      ⟨(t.2.1 p hp).1, by have := (t.2.1 p hp).2; omega⟩
    have rest := ih t.1 m.1
    refine ⟨rest.1, (m.2.congr (G.held (G.takeBatch batchSize layer).2) (fun f => ?_)
      (fun _ => rfl)).trans (rest.2.congr (fun _ => 0) (fun f => by simp; omega) (by simp))⟩
    have := t.2.2.2.2 f
    omega
  | case3 layer a h r hs =>
    exact absurd ((G.takeBatch_spec _ batchSize layer hl).2.2.1 (by decide) (by omega)) hs

/-- Drain layer after layer until every completion has an outcome or was set
aside. `depth` bounds the ranks left, so it counts the layers still possible. -/
def solveFrom (budget : Nat) : Nat → Layer → Array Nat → Nat → Array Nat × Nat
  | 0, _, counts, unknown => (counts, unknown)
  | depth + 1, layer, counts, unknown =>
    if layer.size = 0 then (counts, unknown) else
      let a := G.advance budget layer ⟨{}, counts, unknown⟩
      solveFrom budget depth a.next a.counts a.unknown

def solve (budget bound : Nat) (start : Layer) : Array Nat × Nat :=
  G.solveFrom budget bound start (Array.replicate G.outcomes 0) 0

theorem solveFrom_spec (budget : Nat) : ∀ (depth : Nat) (layer : Layer) (counts : Array Nat) (u : Nat),
    G.Below depth layer → counts.size = G.outcomes →
    let r := G.solveFrom budget depth layer counts u
    r.1.size = G.outcomes ∧
      G.Shed budget u r.2 (fun f => G.held layer f + tally f counts) (fun f => tally f r.1) := by
  intro depth
  have empty : ∀ (layer : Layer) f, layer.entries = #[] → G.held layer f = 0 := by
    intro layer f h; simp [held, Layer.sum, h]
  induction depth with
  | zero =>
    intro layer counts u hl hc
    have : layer.entries = #[] := by
      refine Array.toList_eq_nil_iff.mp (List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_)
      obtain ⟨s, _, hr, _⟩ := hl e he
      omega
    exact ⟨hc, .refl fun f => by simp [solveFrom, empty _ f this]⟩
  | succ depth ih =>
    intro layer counts u hl hc
    by_cases h : layer.size = 0
    · simp only [solveFrom, ite_eq_left h]
      exact ⟨hc, .refl fun f => by simp [empty _ f (Array.eq_empty_of_size_eq_zero h)]⟩
    · simp only [solveFrom, ite_eq_right h]
      have a := G.advance_spec depth budget layer ⟨{}, counts, u⟩ hl ⟨Layer.all_empty _, hc⟩
      have rest := ih _ _ (G.advance budget layer ⟨{}, counts, u⟩).unknown a.1.below a.1.size
      exact ⟨rest.1, (a.2.congr (fun _ => 0) (fun f => by simp [Acc.held, held]) (fun _ => rfl)).trans rest.2⟩

/-- What it means to have counted `total`, the reference holdings, as outcome
counts plus an unknown remainder. -/
structure Correct (G : Game) (budget : Nat) (total : (Nat → Nat) → Nat) (counts : Array Nat)
    (unknown : Nat) : Prop where
  size : counts.size = G.outcomes
  /-- Under each indicator valuation the reference lies between the tally and
  the tally plus the remainder. -/
  bounds : ∀ f, (∀ i, f i ≤ 1) → tally f counts ≤ total f ∧ total f ≤ tally f counts + unknown
  /-- Outcomes and the unknown remainder partition all completions. -/
  mass : counts.toList.sum + unknown = total (fun _ => 1)
  /-- A zero budget is exact, for every valuation of outcomes. -/
  exact : budget = 0 → unknown = 0 ∧ ∀ f, tally f counts = total f

theorem correct_of_shed {budget unknown : Nat} {total : (Nat → Nat) → Nat} {counts : Array Nat}
    (size : counts.size = G.outcomes)
    (h : G.Shed budget 0 unknown total (fun f => tally f counts)) :
    G.Correct budget total counts unknown := by
  obtain ⟨lost, hv, hu, hz, hf⟩ := h
  have hu : unknown = wsum G.completions lost := by simpa using hu
  refine ⟨size, fun f hf1 => ?_, ?_, fun hb => ?_⟩
  · change ∀ f, tally f counts + wsum (G.value f) lost = total f at hf
    have le : wsum (G.value f) lost ≤ wsum G.completions lost :=
      wsum_le fun p hp => G.value_le f hf1 p.2 (hv p hp)
    have := hf f; omega
  · change ∀ f, tally f counts + wsum (G.value f) lost = total f at hf
    have one : wsum (G.value fun _ => 1) lost = wsum G.completions lost :=
      wsum_congr fun p hp => G.value_one p.2 (hv p hp)
    have := hf fun _ => 1
    rw [tally_one] at this; omega
  · refine ⟨by simp [hu, hz hb], fun f => ?_⟩
    simpa [hz hb] using hf f

/-- The solver against the reference. -/
theorem solve_correct (budget bound : Nat) (start : Layer) (h : G.Below bound start) :
    G.Correct budget (G.held start) (G.solve budget bound start).1 (G.solve budget bound start).2 := by
  have s := G.solveFrom_spec budget bound start (Array.replicate G.outcomes 0) 0 h (by simp)
  exact G.correct_of_shed s.1 (s.2.congr (fun _ => 0) (fun f => by simp [tally_zero]) (by simp [solve]))

/-! ## Seeding -/

/-- Add each item's weight to the state made from it, within the budget. -/
def seed {α : Type} (budget : Nat) (make : α → G.State) (items : List (Nat × α)) (a : Layer × Nat) : Layer × Nat :=
  items.foldl (fun a p =>
    let (layer, unknown) := a
    G.trim budget (if p.1 = 0 then layer else layer.add (G.codec.encode (make p.2)) p.1) unknown) a

theorem seed_spec {α : Type} (bound budget : Nat) (make : α → G.State) :
    ∀ (items : List (Nat × α)) (l : Layer) (u : Nat), G.Below bound l →
      (∀ p ∈ items, G.Valid (make p.2) ∧ G.rank (make p.2) < bound) →
      let r := G.seed budget make items (l, u)
      G.Below bound r.1 ∧ G.Shed budget u r.2
        (fun f => G.held l f + wsum (fun x => G.value f (make x)) items) (G.held r.1)
  | [], l, u, hl, _ => ⟨hl, .refl fun _ => rfl⟩
  | p :: items, l, u, hl, h => by
    have hp := h p (by simp)
    let added := if p.1 = 0 then l else l.add (G.codec.encode (make p.2)) p.1
    have ha : G.Below bound added ∧
        ∀ f, G.held added f = G.held l f + p.1 * G.value f (make p.2) := by
      by_cases hz : p.1 = 0
      · simp [added, hz, hl]
      · have add := Layer.add_spec l (G.codec.encode (make p.2)) p.1
        simp only [added, ite_eq_right hz]
        exact ⟨add.2 _ hl ⟨_, hp.1, hp.2, rfl⟩, fun f => by simp [held, add.1]⟩
    have t := G.trim_spec bound budget added u ha.1
    have rest := seed_spec bound budget make items _ (G.trim budget added u).2 t.1
      fun q hq => h q (by simp [hq])
    refine ⟨rest.1, (t.2.congr (fun f => wsum (fun x => G.value f (make x)) items)
      (fun f => ?_) (fun _ => rfl)).trans rest.2⟩
    have h1 := wsum_cons (m := fun x => G.value f (make x)) (l := items) p
    have h2 := ha.2 f
    simp only [added] at h1 h2 ⊢; omega

end Game
end Mtg
