import Mtg.Kernel
import Mtg.Engine

/-! Drawing without replacement: one branch per card type, weighted by its
remaining copies. -/
namespace Mtg

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, fact n > 0
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

def factorials (maximum : Nat) : Array Nat := Array.ofFn (n := maximum + 1) fun i => fact i.val

theorem factorials_get {maximum n : Nat} (h : n ≤ maximum) : (factorials maximum).getD n 0 = fact n := by
  have : n < maximum + 1 := by omega
  simp [factorials, this]

/-- Counting each slot's copies against the same number counts every card. -/
theorem sum_range_count {β : Type} (a : Array Nat) (k : Nat) (f : Nat → Nat × β) (m : β → Nat)
    (h : ∀ i < a.size, (f i).1 = count a i ∧ (count a i > 0 → m (f i).2 = k)) :
    wsum m ((List.range a.size).map f) = total a * k := by
  have : ∀ n ≤ a.size, wsum m ((List.range n).map f) = (a.toList.take n).sum * k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hn' : n < a.size := by omega
      have c : count a n = a[n] := by simp [count, Array.getD, hn']
      have ⟨h1, h2⟩ := h n hn'
      have hm : (f n).1 * m (f n).2 = a[n] * k := by
        by_cases hz : count a n = 0
        · rw [h1, hz, show a[n] = 0 from c ▸ hz]; simp
        · rw [h1, h2 (by omega), c]
      rw [List.range_succ, List.map_append, wsum_append, ih (by omega),
        List.take_succ_eq_append_getElem (by simpa using hn')]
      simp [hm, Nat.add_mul]
  have := this a.size (Nat.le_refl _)
  rwa [List.take_of_length_le (by simp)] at this

/-- The cards drawn so far and the cards still in the library. -/
structure Opening where
  hand : Array Nat
  library : Array Nat

def Opening.codec : Codec Opening :=
  Codec.via (Codec.pair (Codec.array Codec.nat) (Codec.array Codec.nat))
    (fun o => (o.hand, o.library)) (fun p => ⟨p.1, p.2⟩) (fun _ => rfl)

def undealt (deck : Array Nat) : Opening := ⟨Array.replicate deck.size 0, deck⟩

/-- A state reached by drawing `drawn` cards from the deck. -/
structure Fits (deck : Array Nat) (drawn : Nat) (o : Opening) : Prop where
  hand : o.hand.size = deck.size
  library : o.library.size = deck.size
  total : total o.library + drawn = total deck

def draw (o : Opening) (i : Nat) : Nat × Opening :=
  if count o.library i = 0 then (0, o)
  else (count o.library i,
    ⟨o.hand.setIfInBounds i (count o.hand i + 1), o.library.setIfInBounds i (count o.library i - 1)⟩)

def draws (o : Opening) : List (Nat × Opening) := (List.range o.library.size).map (draw o)

/-- The specification of dealing: draw `k` cards one at a time, in every order. -/
def dealValue (f : Opening → Nat) : Nat → Opening → Nat
  | 0, o => f o
  | k + 1, o => wsum (dealValue f k) (draws o)

theorem draws_fit {deck drawn o} (h : Fits deck drawn o) :
    ∀ p ∈ draws o, p.1 > 0 → Fits deck (drawn + 1) p.2 := by
  intro p hp hpos
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  unfold draw at hpos ⊢
  split at hpos
  · simp at hpos
  · rename_i hz
    have d := total_dec o.library i (by omega)
    have := h.total
    rw [ite_eq_right hz]
    exact ⟨by simpa using h.hand, by simpa using h.library, show total (o.library.setIfInBounds i (count o.library i - 1)) + (drawn + 1) = total deck by omega⟩

/-- Every order of the whole library belongs to exactly one sequence of draws. -/
theorem deals_are_orders : ∀ (k : Nat) (o : Opening), k ≤ total o.library →
    dealValue (fun o => fact (total o.library)) k o = fact (total o.library)
  | 0, _, _ => rfl
  | k + 1, o, h => by
    have : wsum (dealValue (fun o => fact (total o.library)) k) (draws o)
        = total o.library * fact (total o.library - 1) := by
      refine sum_range_count o.library _ (draw o) _ fun i _ => ?_
      refine ⟨by unfold draw; split <;> simp [*], fun hp => ?_⟩
      have d := total_dec o.library i hp
      have e : (draw o i).2.library = o.library.setIfInBounds i (count o.library i - 1) := by
        rw [draw, ite_eq_right (by omega)]
      have t : total (draw o i).2.library = total o.library - 1 := by rw [e]; omega
      rw [deals_are_orders k _ (by omega), t]
    rw [dealValue, this]
    obtain ⟨n, hn⟩ : ∃ n, total o.library = n + 1 := ⟨total o.library - 1, by omega⟩
    simp [hn, fact]

/-! ## Merged dealing -/

def onOpening (g : Opening → Nat) (key : ByteArray) : Nat := ((Opening.codec.decode key).map g).getD 0

@[simp] theorem onOpening_encode (g o) : onOpening g (Opening.codec.encode o) = g o := by
  simp [onOpening, Codec.decode_encode]

def Dealt (deck : Array Nat) (drawn : Nat) (l : Layer) : Prop :=
  l.All fun key => ∃ o, Fits deck drawn o ∧ key = Opening.codec.encode o

/-- Add the draws from one state, whose weight scales each branch. -/
def mergeDraws (weight : Nat) (branches : List (Nat × Opening)) (next : Layer) : Layer :=
  branches.foldl (fun next p =>
    if weight * p.1 = 0 then next else next.add (Opening.codec.encode p.2) (weight * p.1)) next

theorem mergeDraws_spec (deck drawn weight) :
    ∀ (branches : List (Nat × Opening)) (next : Layer), Dealt deck drawn next →
      (∀ p ∈ branches, p.1 > 0 → Fits deck drawn p.2) →
      Dealt deck drawn (mergeDraws weight branches next) ∧
      ∀ g, (mergeDraws weight branches next).sum (onOpening g) =
        next.sum (onOpening g) + weight * wsum g branches
  | [], next, h, _ => ⟨h, by simp [mergeDraws]⟩
  | p :: branches, next, h, hb => by
    let added := if weight * p.1 = 0 then next else next.add (Opening.codec.encode p.2) (weight * p.1)
    have ha : Dealt deck drawn added ∧
        ∀ g, added.sum (onOpening g) = next.sum (onOpening g) + weight * (p.1 * g p.2) := by
      by_cases hz : weight * p.1 = 0
      · simp [added, hz, h, ← Nat.mul_assoc]
      · have add := Layer.add_spec next (Opening.codec.encode p.2) (weight * p.1)
        have hp : p.1 > 0 := Nat.pos_of_ne_zero fun e => hz (by simp [e])
        simp only [added, ite_eq_right hz]
        exact ⟨add.2 _ h ⟨p.2, hb p (by simp) hp, rfl⟩, fun g => by simp [add.1, Nat.mul_assoc]⟩
    have rest := mergeDraws_spec deck drawn weight branches added ha.1 fun q hq => hb q (by simp [hq])
    refine ⟨rest.1, fun g => ?_⟩
    have := rest.2 g
    have := ha.2 g
    simp only [mergeDraws, List.foldl_cons, wsum_cons, Nat.mul_add, added] at *
    omega

/-- Replace every dealt state by its draws. -/
def drawLayer (layer next : Layer) : Layer :=
  match _h : layer.pop with
  | some ((key, weight), rest) =>
    match Opening.codec.decode key with
    | some o => drawLayer rest (mergeDraws weight (draws o) next)
    | none => drawLayer rest next
  | none => next
termination_by layer.size
decreasing_by all_goals (have := (Layer.pop_spec _h).size; omega)

theorem drawLayer_spec (deck drawn) (layer next : Layer) (hl : Dealt deck drawn layer)
    (hn : Dealt deck (drawn + 1) next) :
    Dealt deck (drawn + 1) (drawLayer layer next) ∧
    ∀ f after, (drawLayer layer next).sum (onOpening (dealValue f after)) =
      layer.sum (onOpening (dealValue f (after + 1))) + next.sum (onOpening (dealValue f after)) := by
  induction layer, next using drawLayer.induct with
  | case1 layer next key weight rest hp o hd ih =>
    have took := Layer.pop_spec hp
    obtain ⟨⟨o', ho, hk⟩, hrest⟩ := took.all _ hl
    have hk : key = Opening.codec.encode o' := hk
    have : o' = o := by rw [hk, Codec.decode_encode] at hd; exact Option.some.inj hd
    subst this
    have m := mergeDraws_spec deck (drawn + 1) weight (draws o') next hn (draws_fit ho)
    have r := ih hrest m.1
    have e : drawLayer layer next = drawLayer rest (mergeDraws weight (draws o') next) := by
      rw [drawLayer]
      split
      · rename_i h'; rw [hp] at h'; cases h'; simp [hd]
      · rename_i h'; rw [hp] at h'; cases h'
    refine e ▸ ⟨r.1, fun f after => ?_⟩
    have := r.2 f after
    have := m.2 (dealValue f after)
    have := took.sum (onOpening (dealValue f (after + 1)))
    have : onOpening (dealValue f (after + 1)) key = wsum (dealValue f after) (draws o') := by
      simp [hk, dealValue]
    simp only [] at *
    simp only [this] at *
    omega
  | case2 layer next key weight rest hp hd ih =>
    obtain ⟨⟨o, _, hk⟩, _⟩ := (Layer.pop_spec hp).all _ hl
    have hk : key = Opening.codec.encode o := hk
    simp [hk, Codec.decode_encode] at hd
  | case3 layer next hp =>
    have : layer.entries = #[] := Array.eq_empty_of_size_eq_zero (Layer.pop_none hp)
    have e : drawLayer layer next = next := by
      rw [drawLayer]
      split
      · rename_i h'; rw [hp] at h'; cases h'
      · rfl
    rw [e]; exact ⟨hn, fun f after => by simp [Layer.sum, this]⟩

def drawLayers : Nat → Layer → Layer
  | 0, l => l
  | k + 1, l => drawLayers k (drawLayer l {})

theorem drawLayers_spec (deck) : ∀ (k drawn : Nat) (l : Layer), Dealt deck drawn l →
    Dealt deck (drawn + k) (drawLayers k l) ∧
    ∀ f, (drawLayers k l).sum (onOpening f) = l.sum (onOpening (dealValue f k))
  | 0, _, _, h => ⟨h, fun _ => rfl⟩
  | k + 1, drawn, l, h => by
    have one := drawLayer_spec deck drawn l {} h (Layer.all_empty _)
    have rest := drawLayers_spec deck k (drawn + 1) _ one.1
    have e : drawn + 1 + k = drawn + (k + 1) := by omega
    refine ⟨e ▸ rest.1, fun f => ?_⟩
    have := one.2 f k
    simp [drawLayers, rest.2, this]

def openers (entries : List (ByteArray × Nat)) : List (Nat × Opening) :=
  entries.filterMap fun e => (Opening.codec.decode e.1).map fun o => (e.2, o)

/-- Draw a hand one card at a time, merging equal hands after every draw. Each
weight counts the ordered draws that give that hand. Hands are listed heaviest
first, so that a budget can keep a leading part. -/
def hands (deck : Array Nat) (k : Nat) : List (Nat × Opening) :=
  openers ((drawLayers k (({} : Layer).add (Opening.codec.encode (undealt deck)) 1)).entries.toList.mergeSort
    Layer.heavier)

private theorem openers_spec (deck drawn) : ∀ (l : List (ByteArray × Nat)),
    (∀ e ∈ l, ∃ o, Fits deck drawn o ∧ e.1 = Opening.codec.encode o) →
    (∀ p ∈ openers l, Fits deck drawn p.2) ∧
    ∀ f, wsum f (openers l) = (l.map fun e => e.2 * onOpening f e.1).sum
  | [], _ => by simp [openers]
  | e :: l, h => by
    obtain ⟨o, ho, hk⟩ := h e (by simp)
    have ih := openers_spec deck drawn l fun x hx => h x (by simp [hx])
    have eq : openers (e :: l) = (e.2, o) :: openers l := by
      simp [openers, hk, Codec.decode_encode]
    refine ⟨fun p hp => ?_, fun f => by simp [eq, ih.2, hk]⟩
    rw [eq] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ho
    · exact ih.1 p hp

theorem hands_spec (deck : Array Nat) (k : Nat) :
    (∀ p ∈ hands deck k, Fits deck k p.2) ∧
    ∀ f, wsum f (hands deck k) = dealValue f k (undealt deck) := by
  have start := Layer.add_spec {} (Opening.codec.encode (undealt deck)) 1
  have s0 : Dealt deck 0 (({} : Layer).add (Opening.codec.encode (undealt deck)) 1) :=
    start.2 _ (Layer.all_empty _) ⟨undealt deck, ⟨by simp [undealt], rfl, rfl⟩, rfl⟩
  have r := drawLayers_spec deck k 0 _ s0
  rw [Nat.zero_add] at r
  have perm := List.mergeSort_perm (drawLayers k (({} : Layer).add
    (Opening.codec.encode (undealt deck)) 1)).entries.toList Layer.heavier
  have o := openers_spec deck k _ fun e he => r.1 e (perm.mem_iff.mp he)
  refine ⟨o.1, fun f => ?_⟩
  unfold hands
  rw [o.2, (perm.map _).sum_nat]
  have := r.2 f
  simp only [Layer.sum] at this
  rw [this]
  have := start.1 (onOpening (dealValue f k))
  simpa [Layer.sum] using this

end Mtg
