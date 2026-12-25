import Mtg.Deal

/-! One deck played against a passive opponent, counted by winning turn. -/
namespace Mtg

def Color.toByte : Color → UInt8
  | .white => 0 | .blue => 1 | .black => 2 | .red => 3 | .green => 4 | .colorless => 5
def Color.ofByte (b : UInt8) : Color :=
  if b = 0 then .white else if b = 1 then .blue else if b = 2 then .black
  else if b = 3 then .red else if b = 4 then .green else .colorless

def Color.codec : Codec Color := Codec.via Codec.byte Color.toByte Color.ofByte fun c => by cases c <;> rfl

def Phase.codec : Codec Phase :=
  Codec.via Codec.byte (fun p => if p = .land then 0 else 1) (fun b => if b = 0 then .land else .spell)
    fun p => by cases p <;> rfl

def Pool.codec : Codec Pool :=
  let n := Codec.nat
  Codec.via (n.pair (n.pair (n.pair (n.pair (n.pair n)))))
    (fun p => (p.white, p.blue, p.black, p.red, p.green, p.colorless))
    (fun (w, u, b, r, g, c) => ⟨w, u, b, r, g, c⟩) fun _ => rfl

def TapSource.codec : Codec TapSource :=
  Codec.via (Codec.nat.pair ((Codec.list Color.codec).pair Codec.nat))
    (fun s => (s.index, s.colors, s.copies)) (fun (i, c, n) => ⟨i, c, n⟩) fun _ => rfl

def State.codec : Codec State :=
  let n := Codec.nat
  let counts := Codec.array n
  Codec.via (counts.pair (counts.pair (Pool.codec.pair (n.pair (n.pair (n.pair
      (Phase.codec.pair (Codec.list TapSource.codec))))))))
    (fun s => (s.hand, s.permanents, s.mana, s.life, s.turn, s.landPlays, s.phase, s.sources))
    (fun (h, p, m, l, t, x, ph, so) => ⟨h, p, m, l, t, x, ph, so⟩) fun _ => rfl

namespace Goldfish

structure Rules where
  cards : Cards
  strategy : Strategy
  lookahead : Nat
  /-- The most cards a library holds between turns. -/
  maxLeft : Nat
  lastTurn : Nat

/-- The end of a turn and the cards left in the library. -/
structure Position where
  game : State
  remaining : Array Nat

def left (s : Position) : Nat := total s.remaining

def codec : Codec Position :=
  Codec.via (State.codec.pair (Codec.array Codec.nat)) (fun s => (s.game, s.remaining))
    (fun p => ⟨p.1, p.2⟩) fun _ => rfl

structure Valid (r : Rules) (s : Position) : Prop where
  hand : s.game.hand.size = r.cards.size
  permanents : s.game.permanents.size = r.cards.size
  remaining : s.remaining.size = r.cards.size
  left : left s ≤ r.maxLeft
  turns : s.game.turn + Goldfish.left s ≤ r.lastTurn

def finished (s : Position) : Bool := s.game.life = 0 || left s = 0

/-- A finished game keeps every order of its undrawn cards. -/
def settle (r : Rules) (completions : Position → Nat) (s : Position) : Step Position :=
  if s.game.life = 0 then .done s.game.turn (completions s)
  else if left s = 0 then .done (r.lastTurn + 1) 1
  else .pending s

/-- A settled state finishes on an outcome in range keeping every order, or
continues unfinished. -/
theorem settle_cases (r : Rules) (completions : Position → Nat) (s : Position) :
    (∃ o c, settle r completions s = .done o c ∧
      (o = s.game.turn ∧ c = completions s ∨ o = r.lastTurn + 1 ∧ c = 1 ∧ left s = 0)) ∨
    (settle r completions s = .pending s ∧ finished s = false) := by
  unfold settle finished
  split
  · exact .inl ⟨_, _, rfl, .inl ⟨rfl, rfl⟩⟩
  · split
    · exact .inl ⟨_, _, rfl, .inr ⟨rfl, rfl, by assumption⟩⟩
    · exact .inr ⟨rfl, by simp [*]⟩

/-- The completions a branch carries. -/
def branchMass (completions : Position → Nat) : Step Position → Nat
  | .pending s => completions s
  | .done _ n => n

/-- Draw one copy of a card and play the following turn. -/
def successor (r : Rules) (s : Position) (i : Nat) : Position :=
  let library := s.remaining.setIfInBounds i (count s.remaining i - 1)
  let horizon := min r.lookahead (total library)
  ⟨runPlannedTurn (addDrawn s.game i) r.cards r.strategy horizon, library⟩

def expand (r : Rules) (completions : Position → Nat) (s : Position) : List (Nat × Step Position) :=
  if finished s then [(1, settle r completions s)] else
    (List.range s.remaining.size).map fun i =>
      if count s.remaining i = 0 then (0, .done 0 0)
      else (count s.remaining i, settle r completions (successor r s i))

theorem successor_valid {r s i} (h : Valid r s) (hi : count s.remaining i > 0) :
    Valid r (successor r s i) ∧ left (successor r s i) + 1 = left s := by
  have d := total_dec s.remaining i hi
  have t := runPlannedTurn_spec (addDrawn s.game i) r.cards r.strategy
    (min r.lookahead (total (s.remaining.setIfInBounds i (count s.remaining i - 1))))
  have e : left (successor r s i) + 1 = left s := d
  have turn : (successor r s i).game.turn = s.game.turn + 1 := t.turn
  have := h.left
  have := h.turns
  refine ⟨⟨?_, ?_, ?_, by omega, by omega⟩, e⟩
  · exact t.hand.trans (by simpa [addDrawn] using h.hand)
  · exact t.permanents.trans h.permanents
  · simpa [successor] using h.remaining

def game (r : Rules) : Game :=
  let table := factorials r.maxLeft
  let completions := fun s : Position => table.getD (left s) 0
  { State := Position
    Valid := Valid r
    rank := left
    completions := completions
    outcomes := r.lastTurn + 2
    expand := expand r completions
    codec := codec
    follows := fun s h p hp => by
      unfold expand at hp
      split at hp
      · rename_i hf
        simp at hp; subst hp
        have := h.turns
        rcases settle_cases r completions s with ⟨o, c, e, ho⟩ | ⟨_, hn⟩
        · simp only [e]; omega
        · simp [hf] at hn
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        by_cases hz : count s.remaining i = 0
        · simp only [ite_eq_left hz]; omega
        · have v := successor_valid h (i := i) (by omega)
          have := v.1.turns
          simp only [ite_eq_right hz]
          rcases settle_cases r completions (successor r s i) with ⟨o, c, e, ho⟩ | ⟨e, _⟩
          · simp only [e]; omega
          · simp only [e]; exact ⟨v.1, by omega⟩
    conserves := fun s h => by
      suffices wsum (branchMass completions) (expand r completions s) = completions s by
        refine (wsum_congr fun p _ => ?_).trans this
        cases p.2 <;> rfl
      have c : ∀ t, left t ≤ r.maxLeft → completions t = fact (left t) := fun t ht => factorials_get ht
      have settled : ∀ t, left t ≤ r.maxLeft →
          branchMass completions (settle r completions t) = fact (left t) := by
        intro t ht
        rcases settle_cases r completions t with ⟨o, n, e, hn⟩ | ⟨e, _⟩
        · rw [e]; show n = _
          rcases hn with ⟨_, hn⟩ | ⟨_, hn, hz⟩
          · exact hn.trans (c t ht)
          · simp [hn, hz, fact]
        · rw [e]; exact c t ht
      unfold expand
      rw [c s h.left]
      split
      · simp only [wsum_cons, wsum_nil, Nat.one_mul, Nat.add_zero]
        exact settled s h.left
      · rename_i hf
        simp [finished] at hf
        have := sum_range_count s.remaining (fact (left s - 1))
          (fun i => if count s.remaining i = 0 then (0, Step.done 0 0)
            else (count s.remaining i, settle r completions (successor r s i)))
          (branchMass completions) fun i _ => by
            refine ⟨by split <;> simp [*], fun hp => ?_⟩
            have v := successor_valid h hp
            have := h.left
            simp only [ite_eq_right (show count s.remaining i ≠ 0 by omega)]
            rw [settled _ (by omega), show left (successor r s i) = left s - 1 by omega]
        refine this.trans ?_
        obtain ⟨n, hn⟩ : ∃ n, left s = n + 1 := ⟨left s - 1, by omega⟩
        show left s * fact (left s - 1) = fact (left s)
        simp [hn, fact] }

/-- The state after turn one for a dealt opening, without a normal draw. -/
def join (r : Rules) (life : Nat) (o : Opening) : Position :=
  let initial : State := { hand := o.hand, permanents := Array.replicate r.cards.size 0, life := life }
  ⟨runPlannedTurn initial r.cards r.strategy (min r.lookahead (total o.library)), o.library⟩

/-! ## The analysis -/

structure Result where
  turnCounts : Array Nat
  exhausted : Nat
  processed : Nat
  unknown : Nat

def rules (cards : Cards) (strategy : Strategy) (lookahead : Nat) (deck : Array Nat) (requested : Nat) : Rules :=
  ⟨cards, strategy, lookahead, total deck - min requested (total deck), total deck + 1⟩

/-- Divide, or report that the division was not exact. -/
def quotient (value orders : Nat) : Except String Nat :=
  if value % orders = 0 then .ok (value / orders) else .error "Opening orders do not divide a count."

/-- Seed one turn-one layer within the budget and solve it, in ordered deals. -/
def solveOpenings (r : Rules) (life budget : Nat) (openers : List (Nat × Opening)) : Array Nat × Nat :=
  let G := game r
  let (table, seeded) := G.seed budget (join r life) openers ({}, 0)
  G.solveFrom budget (r.maxLeft + 1) table (Array.replicate G.outcomes 0) seeded

/-- Analyze every opening hand and every order of the remaining cards. Counts
leave out the orders of the opening draws, which do not affect play. -/
def analyze (cards : Cards) (strategy : Strategy) (lookahead : Nat) (deck : Array Nat)
    (requested life budget : Nat) : Except String Result := do
  let draw := min requested (total deck)
  let r := rules cards strategy lookahead deck requested
  let (tally, missing) := solveOpenings r life budget (hands deck draw)
  let orders := fact draw
  let counts ← tally.toList.mapM fun c => quotient c orders
  let unknown ← quotient missing orders
  let turns := (counts.take (r.lastTurn + 1)).toArray
  return ⟨turns, counts.getD (r.lastTurn + 1) 0, counts.sum, unknown⟩

/-! ## What the analysis means -/

/-- Every ordered opening with the reference recurrence, under a valuation of outcomes. -/
def openingValue (r : Rules) (life : Nat) (deck : Array Nat) (draw : Nat) (f : Nat → Nat) : Nat :=
  dealValue (fun o => (game r).value f (join r life o)) draw (undealt deck)

theorem join_valid {cards strategy lookahead deck requested life o}
    (hd : deck.size = cards.size) (h : Fits deck (min requested (total deck)) o) :
    let r := rules cards strategy lookahead deck requested
    Valid r (join r life o) ∧ left (join r life o) = total deck - min requested (total deck) := by
  intro r
  have t := runPlannedTurn_spec
    { hand := o.hand, permanents := Array.replicate r.cards.size 0, life := life } r.cards r.strategy
    (min r.lookahead (total o.library))
  have := h.total
  have e : left (join r life o) = total deck - min requested (total deck) := by
    show total o.library = _; omega
  have turn : (join r life o).game.turn = 1 := t.turn
  have m : r.maxLeft = total deck - min requested (total deck) := rfl
  have l : r.lastTurn = total deck + 1 := rfl
  refine ⟨⟨?_, ?_, ?_, by omega, by omega⟩, e⟩
  · exact t.hand.trans (h.hand.trans hd)
  · exact t.permanents.trans Array.size_replicate
  · exact h.library.trans hd

/-- Solving the dealt openings counts exactly the reference values of those openings. -/
theorem solveOpenings_correct (cards strategy lookahead) (deck : Array Nat) (requested life budget : Nat)
    (hd : deck.size = cards.size) :
    let r := rules cards strategy lookahead deck requested
    let draw := min requested (total deck)
    let out := solveOpenings r life budget (hands deck draw)
    (game r).Correct budget (openingValue r life deck draw) out.1 out.2 := by
  intro r draw out
  have h := hands_spec deck draw
  have valid : ∀ p ∈ hands deck draw,
      (game r).Valid (join r life p.2) ∧ (game r).rank (join r life p.2) < r.maxLeft + 1 := by
    intro p hp
    have v := join_valid (strategy := strategy) (lookahead := lookahead) (life := life) hd (h.1 p hp)
    have m : r.maxLeft = total deck - draw := rfl
    refine ⟨v.1, ?_⟩
    show left (join r life p.2) < r.maxLeft + 1
    have e : left (join r life p.2) = total deck - draw := v.2
    omega
  have s := (game r).seed_spec (r.maxLeft + 1) budget (join r life) (hands deck draw) {} 0
    (Layer.all_empty _) valid
  have t := (game r).solveFrom_spec budget (r.maxLeft + 1)
    ((game r).seed budget (join r life) (hands deck draw) ({}, 0)).1
    (Array.replicate (game r).outcomes 0)
    ((game r).seed budget (join r life) (hands deck draw) ({}, 0)).2 s.1 (by simp)
  refine (game r).correct_of_shed t.1 ((s.2.trans (t.2.congr (fun _ => 0) (fun f => ?_) (fun _ => rfl))).congr
    (fun _ => 0) (fun f => ?_) (fun _ => rfl))
  · simp [tally_zero]
  · simp [openingValue, Game.held, ← h.2]

private theorem mapM_quotient (orders : Nat) : ∀ (l r : List Nat),
    l.mapM (fun c => quotient c orders) = .ok r → l = r.map (· * orders)
  | [], r, h => by
    simp [pure, Except.pure] at h; subst h; rfl
  | c :: l, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i q hq
      split at h
      · cases h
      · rename_i qs hqs
        cases h
        unfold quotient at hq
        split at hq
        · rename_i hz
          cases hq
          have ih := mapM_quotient orders l qs hqs
          simp [← ih, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)]
        · cases hq

private theorem tallyFrom_scale (f : Nat → Nat) (k : Nat) : ∀ (l : List Nat) (i : Nat),
    tallyFrom f i (l.map (· * k)) = tallyFrom f i l * k
  | [], _ => by simp [tallyFrom]
  | c :: l, i => by
    simp [tallyFrom, tallyFrom_scale f k l, Nat.add_mul, Nat.mul_right_comm]

private theorem sum_scale (k : Nat) : ∀ l : List Nat, (l.map (· * k)).sum = l.sum * k
  | [] => by simp
  | c :: l => by simp [sum_scale k l, Nat.add_mul]

/-- **The end-to-end theorem.** A successful analysis lists counts per outcome
(`counts`) that, times the opening orders, bracket the reference value of every
indicator valuation; together with `unknown` they account for every deal; and
with no state budget they equal the reference for every valuation. -/
theorem analyze_correct {cards strategy lookahead} {deck : Array Nat} {requested life budget : Nat}
    {result : Result} (hd : deck.size = cards.size)
    (h : analyze cards strategy lookahead deck requested life budget = .ok result) :
    let r := rules cards strategy lookahead deck requested
    let draw := min requested (total deck)
    let orders := fact draw
    let value := openingValue r life deck draw
    ∃ counts : List Nat,
      counts.length = r.lastTurn + 2 ∧
      result.turnCounts.toList = counts.take (r.lastTurn + 1) ∧
      result.exhausted = counts.getD (r.lastTurn + 1) 0 ∧
      result.processed = counts.sum ∧
      (∀ f, (∀ i, f i ≤ 1) → tallyFrom f 0 counts * orders ≤ value f ∧
        value f ≤ (tallyFrom f 0 counts + result.unknown) * orders) ∧
      (result.processed + result.unknown) * orders = fact (total deck) ∧
      (budget = 0 → result.unknown = 0 ∧ ∀ f, tallyFrom f 0 counts * orders = value f) := by
  intro r draw orders value
  have c := solveOpenings_correct cards strategy lookahead deck requested life budget hd
  unfold analyze at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i counts hcounts
  split at h
  · cases h
  rename_i unknown hunknown
  cases h
  have hq := mapM_quotient _ _ _ hcounts
  have hu : (solveOpenings r life budget (hands deck draw)).2 = unknown * orders := by
    have := mapM_quotient orders [(solveOpenings r life budget (hands deck draw)).2] [unknown] (by
      rw [List.mapM_cons]
      simp [show quotient (solveOpenings r life budget (hands deck draw)).2 orders = .ok unknown from hunknown,
        bind, Except.bind, pure, Except.pure])
    simpa using this
  have tallies : ∀ f, tally f (solveOpenings r life budget (hands deck draw)).1 = tallyFrom f 0 counts * orders := by
    intro f
    unfold tally
    rw [show (solveOpenings r life budget (hands deck draw)).1.toList = counts.map (· * orders) from hq,
      tallyFrom_scale]
  have mass : value (fun _ => 1) = fact (total deck) := by
    have one : ∀ p ∈ hands deck draw, (game r).value (fun _ => 1) (join r life p.2) = fact (total p.2.library) := by
      intro p hp
      have v := join_valid (strategy := strategy) (lookahead := lookahead) (life := life) hd ((hands_spec deck draw).1 p hp)
      rw [(game r).value_one _ v.1]
      exact factorials_get v.1.left
    show dealValue _ draw (undealt deck) = _
    rw [← (hands_spec deck draw).2, wsum_congr (n := fun o => fact (total o.library)) one,
      (hands_spec deck draw).2]
    exact deals_are_orders draw (undealt deck) (Nat.min_le_right ..)
  refine ⟨counts, ?_, List.toList_toArray, rfl, rfl, fun f hf => ?_, ?_, fun hb => ?_⟩
  · have := c.size
    have e := congrArg List.length hq
    simp only [Array.length_toList, List.length_map] at e
    exact e.symm.trans this
  · have b := c.bounds f hf
    rw [tallies, hu] at b
    simpa only [Nat.add_mul] using b
  · have m := c.mass
    rw [show (solveOpenings r life budget (hands deck draw)).1.toList = counts.map (· * orders) from hq,
      sum_scale, hu] at m
    simpa only [Nat.add_mul] using m.trans mass
  · have e := c.exact hb
    refine ⟨?_, fun f => (tallies f).symm.trans (e.2 f)⟩
    have : unknown * orders = 0 := hu ▸ e.1
    exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt (fact_pos _))

end Goldfish
end Mtg
