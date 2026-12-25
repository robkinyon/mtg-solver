import Mtg.Match
import Mtg.Deal
import Mtg.Shuffle
import Mtg.Parallel

/-! Sampled games. Each library is shuffled before play and drawn from the front. -/
namespace Mtg

/-- The order lists exactly the library's cards. -/
def Arranges (order : List Nat) (library : Array Nat) : Prop := ∀ i, order.count i = count library i

private theorem count_cardList_aux (counts : Array Nat) (i : Nat) : ∀ n,
    ((List.range n).flatMap fun k => List.replicate (count counts k) k).count i =
      if i < n then count counts i else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.count_append, count_cardList_aux counts i n]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_replicate, beq_iff_eq]
    by_cases h : n = i
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases h' : i < n
      · rw [ite_eq_left h', ite_eq_left (by omega)]; omega
      · rw [ite_eq_right h', ite_eq_right (by omega)]

theorem cardList_arranges (counts : Array Nat) : Arranges (cardList counts) counts := by
  intro i
  unfold cardList
  rw [count_cardList_aux]
  split
  · rfl
  · rename_i h
    simp [count, Array.getD, h]

theorem order_arranges (counts : Array Nat) (seed stream : UInt64) :
    Arranges (order counts seed stream) counts := fun i =>
  ((shuffle_perm _ _).count_eq i).trans (cardList_arranges counts i)

/-- The front card of an arranged library is a legal draw, and the rest arranges
what is left. -/
theorem take_front {c : Nat} {rest : List Nat} {library : Array Nat} (h : Arranges (c :: rest) library) :
    count library c > 0 ∧ Arranges rest (library.setIfInBounds c (count library c - 1)) := by
  have hc := h c
  simp at hc
  have pos : count library c > 0 := by omega
  refine ⟨pos, fun i => ?_⟩
  have hi := count_pos pos
  by_cases e : c = i
  · subst e
    have : count (library.setIfInBounds c (count library c - 1)) c = count library c - 1 := by
      simp [count, Array.getD, hi]
    omega
  · have : count (library.setIfInBounds c (count library c - 1)) i = count library i := by
      simp [count, Array.getElem?_setIfInBounds_ne e]
    rw [this, ← h i, List.count_cons_of_ne e]

theorem empty_of_arranges {library : Array Nat} (h : Arranges [] library) : total library = 0 := by
  have z : ∀ x ∈ library.toList, x = 0 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi : i < library.size := by simpa using hi
    have := h i
    simp [count, Array.getD, hi] at this
    simpa using this.symm
  exact List.sum_eq_zero_iff_forall_eq_nat.mpr z

/-- An exhausted order is a failed draw, which `play` scores without running the turn. -/
theorem deck_out (cards : Cards) (seats : Seats) (state : MatchState) (draw : Nat)
    (hs : state.skipDraw = false) (h : Arranges [] (state.library state.active)) :
    takeTurn state cards seats draw = .won state.active.opponent := by
  have : total (state.seat state.active).library = 0 := empty_of_arranges h
  simp [takeTurn, hs, this]

/-- Play to the end, drawing each library from the front of its order. Every draw
is of a card still in that library, and every game ends. -/
def play (cards : Cards) (seats : Seats) (state : MatchState) (a b : List Nat)
    (ha : Arranges a (state.library .a)) (hb : Arranges b (state.library .b)) : Side :=
  match hs : state.skipDraw with
  | true =>
    match ht : takeTurn state cards seats 0 with
    | .won side => side
    | .continues next =>
      have p := takeTurn_spec _ _ _ _ _ ht
      have same : ∀ side, next.library side = state.library side := by
        intro side
        have own := p.own
        rw [hs] at own
        have other := p.other
        revert own other
        cases side <;> cases state.active <;> simp [Side.opponent] <;> intros <;> assumption
      play cards seats next a b (same .a ▸ ha) (same .b ▸ hb)
  | false =>
    match hact : state.active with
    | .a =>
      match a, ha with
      | [], _ => .b
      | c :: rest, ha =>
        match ht : takeTurn state cards seats c with
        | .won side => side
        | .continues next =>
          have p := takeTurn_spec _ _ _ _ _ ht
          have own : next.library .a = (state.library .a).setIfInBounds c (count (state.library .a) c - 1) := by
            simpa [hact, hs] using p.own
          have other : next.library .b = state.library .b := by simpa [hact, Side.opponent] using p.other
          play cards seats next rest b (own ▸ (take_front ha).2) (other ▸ hb)
    | .b =>
      match b, hb with
      | [], _ => .a
      | c :: rest, hb =>
        match ht : takeTurn state cards seats c with
        | .won side => side
        | .continues next =>
          have p := takeTurn_spec _ _ _ _ _ ht
          have own : next.library .b = (state.library .b).setIfInBounds c (count (state.library .b) c - 1) := by
            simpa [hact, hs] using p.own
          have other : next.library .a = state.library .a := by simpa [hact, Side.opponent] using p.other
          play cards seats next a rest (other ▸ ha) (own ▸ (take_front hb).2)
termination_by a.length + b.length + (if state.skipDraw then 1 else 0)
decreasing_by
  all_goals simp [p.drew, hs]
  all_goals omega

/-- Move the first cards of an order into the hand, one draw at a time. -/
def dealHand : Nat → (o : Opening) → (order : List Nat) → Arranges order o.library →
    { p : Opening × List Nat // Arranges p.2 p.1.library }
  | n + 1, o, c :: rest, h =>
    dealHand n ⟨o.hand.setIfInBounds c (count o.hand c + 1), o.library.setIfInBounds c (count o.library c - 1)⟩
      rest (take_front h).2
  | _, o, order, h => ⟨(o, order), h⟩

/-- Deal both opening hands from their libraries' orders and play the game. -/
def playDeal (cards : Cards) (seats : Seats) (a b : Array Nat) (handSize life : Nat) (first : Side)
    (aOrder bOrder : List Nat) (ha : Arranges aOrder a) (hb : Arranges bOrder b) : Side :=
  let ⟨(aOpening, aRest), ra⟩ := dealHand (min handSize (total a)) (undealt a) aOrder ha
  let ⟨(bOpening, bRest), rb⟩ := dealHand (min handSize (total b)) (undealt b) bOrder hb
  let none := zeros cards.size
  let player := fun o : Opening => (⟨o.hand, none, o.library, life, 0, none, []⟩ : Player)
  play cards seats ⟨player aOpening, player bOpening, first, true⟩ aRest bRest ra rb

/-- One sampled game. Even games have A on the play. Each game shuffles both
decks from its own streams, so a result depends only on the seed and its number. -/
def playGame (cards : Cards) (seats : Seats) (a b : Array Nat) (handSize life : Nat) (seed : UInt64)
    (game : Nat) : Side :=
  let stream := (2 * game).toUInt64
  playDeal cards seats a b handSize life (if game % 2 = 0 then .a else .b)
    (order a seed stream) (order b seed (stream + 1)) (order_arranges a seed stream)
    (order_arranges b seed (stream + 1))

end Mtg
