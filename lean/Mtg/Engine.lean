import Mtg.Mana

/-! Game state, compiled card data, action selection and turn transitions, with
the forecast that ranks alternative plays. -/
namespace Mtg

inductive Phase | land | spell
  deriving DecidableEq, Repr, Inhabited

inductive Action where
  | pass
  | cast (index : Nat)
  | useAbility (index : Nat) (color : Color)
  deriving DecidableEq

inductive Kind | land | instant | artifact | creature
  deriving DecidableEq, Repr, Inhabited

inductive Combat | always | trade | safe | never
  deriving DecidableEq, Inhabited

def willFight (style : Combat) (power toughness otherPower otherToughness : Nat) : Bool :=
  match style with
  | .always => true
  | .trade => decide (otherPower < toughness ∨ power ≥ otherToughness)
  | .safe => decide (otherPower < toughness)
  | .never => false

/-- One player's policy. Goldfish play reads only the sequencing, attack and pump settings. -/
structure Strategy where
  lookahead : Nat := 2
  preferCreatures : Bool := true
  preferAffordableLands : Bool := true
  reserveManaCreatures : Bool := true
  conserveSacrificeMana : Bool := true
  attack : Combat := .always
  pumpCombat : Bool := true
  block : Combat := .always
  preferStrongestTarget : Bool := true
  redirectDamage : Bool := true
  defensiveReplies : Bool := true
  goFaceAtLife : Nat := 0
  killMinPower : Nat := 0

inductive Ability where
  | none
  | sacrificeForMana (amount : Nat)
  | sacrificeForFixedMana (fixed : Pool)
  | sacrificeForDamage (amount : Nat)
  deriving DecidableEq, Inhabited

structure Card where
  kind : Kind
  cost : Cost
  tap : List Color
  castDamage : Nat
  ability : Ability
  power : Nat
  toughness : Nat
  battleCry : Nat
  requiresCompanion : Bool
  reflect : Bool
  pump : Nat
  destroy : Bool
  destroyable : Bool
  deriving Inhabited

namespace Card
def activationMana (c : Card) : Nat :=
  match c.ability with
  | .sacrificeForMana n => n
  | .sacrificeForFixedMana p => p.total
  | _ => 0

def shouldBePlayed (c : Card) (phase : Phase) : Bool :=
  if c.kind = .land then phase == .land else phase == .spell && c.pump == 0 && !c.destroy

def isManaSource (c : Card) : Bool :=
  c.kind == .land || (c.kind == .artifact && (!c.tap.isEmpty || c.activationMana > 0))
end Card

structure State where
  hand : Array Nat
  permanents : Array Nat
  mana : Pool := {}
  life : Nat
  turn : Nat := 0
  landPlays : Nat := 0
  phase : Phase := .spell
  sources : List TapSource := []
  deriving DecidableEq, Inhabited

/-- Cards in a count vector. -/
def total (counts : Array Nat) : Nat := counts.toList.sum

@[inline] def count (counts : Array Nat) (i : Nat) : Nat := counts.getD i 0

private theorem sum_set : ∀ (l : List Nat) (i v : Nat) (h : i < l.length),
    (l.set i v).sum + l[i] = l.sum + v
  | x :: l, 0, v, _ => by simp; omega
  | x :: l, i + 1, v, h => by
    have := sum_set l i v (by simpa using h)
    simp [List.set]; omega

theorem total_set (a : Array Nat) (i v : Nat) (h : i < a.size) :
    total (a.setIfInBounds i v) + count a i = total a + v := by
  have := sum_set a.toList i v (by simpa using h)
  simpa [total, count, Array.getD, h, Array.getElem_toList] using this

theorem count_pos {a : Array Nat} {i : Nat} (h : count a i > 0) : i < a.size := by
  refine Decidable.byContradiction fun hn => ?_
  simp [count, Array.getD, hn] at h

def removeFromHand (s : State) (i : Nat) : State :=
  { s with hand := s.hand.setIfInBounds i (count s.hand i - 1) }

theorem total_dec (a : Array Nat) (i : Nat) (h : count a i > 0) :
    total (a.setIfInBounds i (count a i - 1)) + 1 = total a := by
  have := total_set a i (count a i - 1) (count_pos h); omega

theorem total_inc (a : Array Nat) (i : Nat) (h : i < a.size) :
    total (a.setIfInBounds i (count a i + 1)) = total a + 1 := by
  have := total_set a i (count a i + 1) h; omega

/-- A hand card counts twice, so moving it to the battlefield lowers this. -/
def actionCount (s : State) : Nat := 2 * total s.hand + total s.permanents

/-- What every transition within a turn keeps. -/
structure Keeps (s t : State) : Prop where
  turn : t.turn = s.turn
  phase : t.phase = s.phase
  life : t.life ≤ s.life
  hand : t.hand.size = s.hand.size
  permanents : t.permanents.size = s.permanents.size

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, rfl, Nat.le_refl _, rfl, rfl⟩
theorem Keeps.trans {a b c : State} (h : Keeps a b) (k : Keeps b c) : Keeps a c :=
  ⟨k.turn.trans h.turn, k.phase.trans h.phase, Nat.le_trans k.life h.life,
    k.hand.trans h.hand, k.permanents.trans h.permanents⟩

abbrev Cards := Array Card
abbrev card (cards : Cards) (i : Nat) : Card := cards.getD i default

def indices (cards : Cards) : List Nat := List.range cards.size

/-! ## Mana -/

def handCost (s : State) (cards : Cards) : Cost :=
  (indices cards).foldr (fun i rest =>
    let n := count s.hand i
    let c := card cards i
    if n = 0 || c.isManaSource then rest
    else ⟨rest.generic + c.cost.generic * n, rest.colored.add (c.cost.colored.scale n)⟩)
    ⟨0, {}⟩

def sacrificeMana (s : State) (cards : Cards) : Nat :=
  (indices cards).foldr (fun i rest => count s.permanents i * (card cards i).activationMana + rest) 0

def canFund (s : State) (cost : Cost) : Bool := (fundCost s.mana s.sources cost).ok

def unpayableSpell (s : State) (cards : Cards) : Bool :=
  (indices cards).any fun i => !(card cards i).isManaSource && !canFund s (card cards i).cost

def handShort (s : State) (cards : Cards) : Bool :=
  let cost := handCost s cards
  let sacrifice := sacrificeMana s cards
  cost.total > available s.mana s.sources + sacrifice || (sacrifice == 0 && !canFund s cost)

def needsSource (c : Card) (s : State) (cards : Cards) : Bool :=
  (c.kind == .land && unpayableSpell s cards) || handShort s cards

def recommended (c : Card) (s : State) (cards : Cards) : Bool :=
  c.shouldBePlayed s.phase && (!c.isManaSource || needsSource c s cards)

def readySources (s : State) (cards : Cards) : List TapSource :=
  (indices cards).filterMap fun i =>
    let n := count s.permanents i
    let tap := (card cards i).tap
    if n = 0 || tap.isEmpty then none else some ⟨i, tap, n⟩

def payCost (s : State) (cost : Cost) : State :=
  let paid := fundCost s.mana s.sources cost
  { s with mana := payMana paid.pool cost, sources := paid.sources }

def manaDemand (s : State) (cards : Cards) : Pool :=
  (indices cards).foldr (fun i rest =>
    let n := count s.hand i
    let c := card cards i
    if n = 0 || c.kind == .land then rest else (c.cost.colored.scale n).add rest) {}

def affordableCards (s : State) (pool : Pool) (cards : Cards) : Nat :=
  (indices cards).foldr (fun i rest =>
    let n := count s.hand i
    let c := card cards i
    (if n > 0 && c.kind != .land && (fundCost pool s.sources c.cost).ok then n else 0) + rest) 0

def colorPotential (cs : List Color) (copies : Nat) : Pool :=
  cs.foldr (fun c rest => (manaOf c copies).add rest) {}

def sourcePotential (sources : List TapSource) : Pool :=
  sources.foldr (fun s rest => (colorPotential s.colors s.copies).add rest) {}

def manaPreference (s : State) (pool : Pool) (cards : Cards) (demand : Pool) : Nat :=
  affordableCards s pool cards * (demand.total + 1) +
    ((pool.add (sourcePotential s.sources)).min demand).total

def landPreference (s : State) (i : Nat) (cards : Cards) : Nat :=
  let candidate := { s with sources := addSource i (card cards i).tap s.sources }
  manaPreference candidate candidate.mana cards (manaDemand s cards)

def preferredManaColor (s : State) (cards : Cards) (amount : Nat) : Color :=
  let demand := manaDemand s cards
  if demand.total = demand.red then .red else
    colors.tail.foldl (fun best c =>
      if manaPreference s (s.mana.add (manaOf c amount)) cards demand >
        manaPreference s (s.mana.add (manaOf best amount)) cards demand then c else best) .red

def activationColor (c : Card) (s : State) (cards : Cards) : Color :=
  match c.ability with
  | .sacrificeForMana _ => preferredManaColor s cards c.activationMana
  | _ => .red

def manaActivationChoices (c : Card) (s : State) (cards : Cards) : List Color :=
  match c.ability with
  | .sacrificeForMana _ =>
    let demand := manaDemand s cards
    if demand.total = demand.red then [.red] else colors
  | _ => [.red]

/-! ## Combat -/

def combatParticipants (avail : Array Nat) (cards : Cards) (allowMultiple : Bool) : Array Nat :=
  let creatures := Array.ofFn (n := cards.size) fun i =>
    if (card cards i.val).kind = .creature then count avail i.val else 0
  if allowMultiple && total creatures ≥ 2 then creatures
  else Array.ofFn (n := cards.size) fun i =>
    if (card cards i.val).requiresCompanion then 0 else count creatures i.val

def battleCryBonus (attackers : Array Nat) (cards : Cards) : Nat :=
  (indices cards).foldr (fun i rest => count attackers i * (card cards i).battleCry + rest) 0

/-- An attacker receives every other attacker's bonus. -/
def attackPower (c : Card) (bonus : Nat) : Nat := c.power + (bonus - c.battleCry)

def sumAttackDamage (attackers : Array Nat) (cards : Cards) (bonus : Nat) : Nat :=
  (indices cards).foldr (fun i rest => count attackers i * attackPower (card cards i) bonus + rest) 0

/-- A mana creature stays back while the hand needs mana. -/
def attackReady (s : State) (cards : Cards) (strategy : Strategy) : Array Nat :=
  Array.ofFn (n := cards.size) fun i =>
    let c := card cards i.val
    if strategy.attack = .never || (strategy.reserveManaCreatures && c.kind == .creature &&
        !c.tap.isEmpty && (manaDemand s cards).total > 0) then 0
    else count s.permanents i.val

def tapAttackers (s : State) (attackers : Array Nat) (cards : Cards) : State :=
  { s with sources := (indices cards).foldl (fun sources i =>
      if count attackers i = 0 || (card cards i).tap.isEmpty then sources
      else removeSourceCopies i sources (count attackers i)) s.sources }

def boostTarget (participants : Array Nat) (cards : Cards) : Nat :=
  ((indices cards).find? fun i => count participants i > 0).getD cards.size

def canCastTargeted (cards : Cards) (i : Nat) (s : State) : Bool :=
  count s.hand i > 0 && canFund s (card cards i).cost

def castTargeted (cards : Cards) (i : Nat) (s : State) : State :=
  removeFromHand (payCost s (card cards i).cost) i

/-- Cast every affordable pump on the chosen attacker, returning the added power. -/
def pumpCombat (s : State) (cards : Cards) (strategy : Strategy) (target i amount : Nat) : State × Nat :=
  if h : i ≥ cards.size ∨ target ≥ cards.size ∨ strategy.pumpCombat = false then (s, amount) else
    if _hc : (card cards i).pump > 0 ∧ canCastTargeted cards i s = true then
      pumpCombat (castTargeted cards i s) cards strategy target i (amount + (card cards i).pump)
    else pumpCombat s cards strategy target (i + 1) amount
termination_by (total s.hand, cards.size - i)
decreasing_by
  · apply Prod.Lex.left
    have hp : count s.hand i > 0 := by
      have := _hc.2; simp [canCastTargeted] at this; exact this.1
    have := total_dec s.hand i hp
    simp only [castTargeted, removeFromHand, payCost]; omega
  · apply Prod.Lex.right; omega

def combatDamage (s : State) (cards : Cards) (strategy : Strategy) : Nat :=
  let attackers := combatParticipants (attackReady s cards strategy) cards true
  sumAttackDamage attackers cards (battleCryBonus attackers cards)

/-! ## Plays -/

def inPlayPhase (c : Card) (s : State) : Bool :=
  (c.kind == .land && s.phase == .land && s.landPlays < 1) || (c.kind != .land && s.phase == .spell)

def canBePlayed (cards : Cards) (i : Nat) (s : State) : Bool :=
  let c := card cards i
  c.pump == 0 && !c.destroy && i < s.permanents.size && count s.hand i > 0 && canFund s c.cost

def playable (cards : Cards) (i : Nat) (s : State) : Bool :=
  inPlayPhase (card cards i) s && canBePlayed cards i s

def playCard (cards : Cards) (i : Nat) (s : State) : State :=
  let c := card cards i
  let paid := { payCost s c.cost with landPlays := s.landPlays + (if c.kind = .land then 1 else 0) }
  if c.kind = .instant then { removeFromHand paid i with life := s.life - c.castDamage }
  else
    let moved := { removeFromHand paid i with
      permanents := paid.permanents.setIfInBounds i (count paid.permanents i + 1) }
    if c.kind = .creature then moved else { moved with sources := addSource i c.tap moved.sources }

theorem playCard_spec (cards : Cards) (i : Nat) (s : State) (h : playable cards i s = true) :
    Keeps s (playCard cards i s) ∧ actionCount (playCard cards i s) < actionCount s := by
  simp only [playable, canBePlayed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, ⟨⟨_, hp⟩, hc⟩, _⟩ := h
  have hd := total_dec s.hand i hc
  have hm := total_inc s.permanents i hp
  unfold playCard
  dsimp only
  split
  · refine ⟨⟨rfl, rfl, by simp, by simp [removeFromHand, payCost], rfl⟩, ?_⟩
    simp only [actionCount, removeFromHand, payCost]; omega
  · split <;>
    · refine ⟨⟨rfl, rfl, Nat.le_refl _, by simp [removeFromHand, payCost],
        by simp [payCost]⟩, ?_⟩
      simp only [actionCount, removeFromHand, payCost]; omega

def pendingSpells (s : State) (cards : Cards) : Nat × Nat :=
  (indices cards).foldr (fun i (cost, damage) =>
    let c := card cards i
    let n := count s.hand i
    if c.cost.total = 0 || !c.shouldBePlayed s.phase then (cost, damage)
    else (cost + n * c.cost.total, damage + n * c.castDamage)) (0, 0)

def wantsMana (s : State) (cards : Cards) (production : Pool) : Bool :=
  let (cost, damage) := pendingSpells s cards
  let tot := available s.mana s.sources
  let amount := production.total
  let charged := s.mana.add production
  cost ≥ tot + amount || (cost > tot && cost ≤ tot + amount && damage ≥ s.life) ||
    (cost ≤ tot && affordableCards s charged cards > affordableCards s s.mana cards)

def shouldActivate (cards : Cards) (i : Nat) (s : State) (strategy : Strategy) : Bool :=
  if s.life = 0 || count s.permanents i = 0 then false else
    match (card cards i).ability with
    | .none => false
    | .sacrificeForDamage n => s.life ≤ count s.permanents i * n
    | .sacrificeForMana n => !strategy.conserveSacrificeMana ||
        wantsMana s cards (manaOf (preferredManaColor s cards n) n)
    | .sacrificeForFixedMana p => !strategy.conserveSacrificeMana || wantsMana s cards p

def activate (cards : Cards) (i : Nat) (s : State) (color : Color) : State :=
  if s.life = 0 || count s.permanents i = 0 then s else
    let sacrificed := { s with
      permanents := s.permanents.setIfInBounds i (count s.permanents i - 1)
      sources := removeSourceCopies i s.sources 1 }
    match (card cards i).ability with
    | .none => s
    | .sacrificeForMana n =>
      if color = .colorless then s else { sacrificed with mana := s.mana.add (manaOf color n) }
    | .sacrificeForFixedMana p => { sacrificed with mana := s.mana.add p }
    | .sacrificeForDamage n => { sacrificed with life := s.life - n }

theorem activate_spec (cards : Cards) (i : Nat) (s : State) (color : Color) :
    Keeps s (activate cards i s color) ∧
      (activate cards i s color ≠ s → actionCount (activate cards i s color) < actionCount s) := by
  have same : Keeps s s ∧ (s ≠ s → actionCount s < actionCount s) := ⟨.refl s, fun h => absurd rfl h⟩
  unfold activate
  split
  · exact same
  · rename_i h
    simp at h
    have hp : count s.permanents i > 0 := by omega
    have hd := total_dec s.permanents i hp
    have drop : ∀ t : State, t.turn = s.turn → t.phase = s.phase → t.life ≤ s.life → t.hand = s.hand →
        t.permanents = s.permanents.setIfInBounds i (count s.permanents i - 1) →
        Keeps s t ∧ (t ≠ s → actionCount t < actionCount s) := by
      intro t h1 h2 h3 h4 h5
      refine ⟨⟨h1, h2, h3, by rw [h4], by simp [h5]⟩, fun _ => ?_⟩
      simp only [actionCount, h4, h5]; omega
    dsimp only
    split
    · exact same
    · split
      · exact same
      · exact drop _ rfl rfl (Nat.le_refl _) rfl rfl
    · exact drop _ rfl rfl (Nat.le_refl _) rfl rfl
    · exact drop _ rfl rfl (Nat.sub_le _ _) rfl rfl

structure Move where
  next : State
  action : Action

def unreachableRank : Nat := 1000000

def turnsToKill (life damage : Nat) : Nat :=
  if life = 0 then 0 else if damage = 0 then unreachableRank else 1 + (life - 1) / damage

/-- Lexicographic order on play keys. -/
def before : List Int → List Int → Bool
  | _, [] => false
  | [], _ => true
  | a :: as, b :: bs => a < b || (a == b && before as bs)

def playKey (i : Nat) (s : State) (cards : Cards) (strategy : Strategy) : List Int :=
  let c := card cards i
  let after := playCard cards i s
  let damage := combatDamage after cards strategy
  [if after.life = 0 then 0 else 1,
    if strategy.preferCreatures && c.kind != .creature then 1 else 0,
    (turnsToKill after.life damage : Int),
    (after.life : Int) - damage,
    -(available after.mana after.sources : Int),
    if c.requiresCompanion then 1 else 0,
    -(c.battleCry : Int)]

/-- The first recommended legal card. -/
def firstPlayable (s : State) (cards : Cards) : Option Nat :=
  (indices cards).find? fun i => playable cards i s && recommended (card cards i) s cards

def later (cards : Cards) (first : Nat) : List Nat := List.range' (first + 1) (cards.size - (first + 1))

def preferredLand (s : State) (cards : Cards) (first : Nat) : Nat :=
  (later cards first).foldl (fun best i =>
    let c := card cards i
    if c.kind == .land && playable cards i s && recommended c s cards &&
      landPreference s i cards > landPreference s best cards then i else best) first

/-- The spell whose resulting board is strictly best; ties keep the earlier card. -/
def bestPlay (s : State) (cards : Cards) (strategy : Strategy) (first : Nat) : Nat :=
  ((later cards first).foldl (fun (best : Nat × Option (List Int)) i =>
    if playable cards i s && recommended (card cards i) s cards then
      let incumbent := match best.2 with
        | some k => k
        | none => playKey best.1 s cards strategy
      let key := playKey i s cards strategy
      if before key incumbent then (i, some key) else (best.1, some incumbent)
    else best) (first, none)).1

theorem foldl_keeps {β γ} (P : β → Prop) (f : β → γ → β) (l : List γ) (init : β) (h : P init)
    (step : ∀ b, ∀ x ∈ l, P b → P (f b x)) : P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h
  | cons x l ih =>
    exact ih _ (step _ x (by simp) h) fun b y hy => step b y (by simp [hy])

theorem preferredLand_playable (s cards first) (h : playable cards first s = true) :
    playable cards (preferredLand s cards first) s = true := by
  refine foldl_keeps (fun i => playable cards i s = true) _ _ _ h fun best i _ hb => ?_
  dsimp only
  split
  · rename_i h; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  · exact hb

theorem bestPlay_playable (s cards strategy first) (h : playable cards first s = true) :
    playable cards (bestPlay s cards strategy first) s = true := by
  refine foldl_keeps (fun b : Nat × Option (List Int) => playable cards b.1 s = true) _ _ _ h
    fun best i _ hb => ?_
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    dsimp only
    split <;> split <;> first | exact h.1 | exact hb
  · exact hb

def firstAbility (s : State) (cards : Cards) (strategy : Strategy) : Move :=
  ((indices cards).findSome? fun i =>
    if shouldActivate cards i s strategy then
      let color := activationColor (card cards i) s cards
      let acted := activate cards i s color
      if acted = s then none else some ⟨acted, .useAbility i color⟩
    else none).getD ⟨s, .pass⟩

/-- A move either passes, or takes an action that makes progress. -/
structure Progress (s : State) (m : Move) : Prop where
  keeps : Keeps s m.next
  pass : m.action = .pass → m.next = s
  act : m.action ≠ .pass → actionCount m.next < actionCount s

theorem Progress.stay (s : State) : Progress s ⟨s, .pass⟩ :=
  ⟨.refl s, fun _ => rfl, fun h => absurd rfl h⟩

theorem firstAbility_spec (s cards strategy) : Progress s (firstAbility s cards strategy) := by
  unfold firstAbility
  cases h : (indices cards).findSome? _ with
  | none => exact .stay s
  | some m =>
    obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
    split at hi
    · dsimp only at hi
      split at hi
      · simp at hi
      · rename_i hne
        cases hi
        have := activate_spec cards i s (activationColor (card cards i) s cards)
        exact ⟨this.1, by simp, fun _ => this.2 hne⟩
    · simp at hi

/-- The default action, including the strategy's preferences. -/
def policyMove (s : State) (cards : Cards) (strategy : Strategy) : Move :=
  match firstPlayable s cards with
  | some i =>
    let selected := if (card cards i).kind != .land then bestPlay s cards strategy i
      else if strategy.preferAffordableLands then preferredLand s cards i else i
    ⟨playCard cards selected s, .cast selected⟩
  | none => if s.phase = .spell then firstAbility s cards strategy else ⟨s, .pass⟩

theorem policyMove_spec (s cards strategy) : Progress s (policyMove s cards strategy) := by
  unfold policyMove
  split
  · rename_i i hi
    have hp : playable cards i s = true := by
      have := List.find?_some hi
      simp only [Bool.and_eq_true] at this; exact this.1
    have : ∀ j, playable cards j s = true → Progress s ⟨playCard cards j s, .cast j⟩ := by
      intro j hj
      have := playCard_spec cards j s hj
      exact ⟨this.1, by simp, fun _ => this.2⟩
    dsimp only
    split
    · exact this _ (bestPlay_playable _ _ _ _ hp)
    · split
      · exact this _ (preferredLand_playable _ _ _ hp)
      · exact this _ hp
  · split
    · exact firstAbility_spec ..
    · exact .stay s

/-- Follow the default policy to the end of the phase. -/
def resolve (s : State) (cards : Cards) (strategy : Strategy) : State :=
  let move := policyMove s cards strategy
  if _h : s.phase = .land ∨ move.action = .pass then move.next
  else resolve move.next cards strategy
termination_by actionCount s
decreasing_by exact (policyMove_spec s cards strategy).act fun e => _h (.inr e)

theorem resolve_keeps (s cards strategy) : Keeps s (resolve s cards strategy) := by
  induction s using resolve.induct (cards := cards) (strategy := strategy) with
  | case1 s move h => rw [resolve, dite_eq_left h]; exact (policyMove_spec ..).keeps
  | case2 s move h ih => rw [resolve, dite_eq_right h]; exact (policyMove_spec ..).keeps.trans ih

/-! ## Turns -/

def addDrawn (s : State) (i : Nat) : State :=
  { s with hand := s.hand.setIfInBounds i (count s.hand i + 1) }

def startTurn (s : State) (cards : Cards) : State :=
  { s with mana := {}, sources := readySources s cards, turn := s.turn + 1, landPlays := 0, phase := .land }

/-- Attack with the creatures that were in play before this turn. -/
def finishLandPhase (old afterLand : State) (cards : Cards) (strategy : Strategy) : State :=
  let attackers := combatParticipants (attackReady old cards strategy) cards true
  let tapped := tapAttackers afterLand attackers cards
  let (pumped, boost) := pumpCombat tapped cards strategy (boostTarget attackers cards) 0 0
  { pumped with life := afterLand.life - combatDamage old cards strategy - boost, phase := .spell, mana := {} }

theorem pumpCombat_keeps (s cards strategy target i amount) :
    Keeps s (pumpCombat s cards strategy target i amount).1 := by
  induction s, i, amount using pumpCombat.induct (cards := cards) (strategy := strategy) (target := target) with
  | case1 s i amount h => rw [pumpCombat, dite_eq_left h]; exact .refl s
  | case2 s i amount h hc ih =>
    rw [pumpCombat, dite_eq_right h, dite_eq_left hc]
    refine Keeps.trans ?_ ih
    exact ⟨rfl, rfl, Nat.le_refl _, by simp [castTargeted, removeFromHand, payCost], rfl⟩
  | case3 s i amount h hc ih => rw [pumpCombat, dite_eq_right h, dite_eq_right hc]; exact ih

/-- The state after the land phase, attacked, one turn on. -/
structure Attacked (s t : State) : Prop where
  turn : t.turn = s.turn
  phase : t.phase = .spell
  life : t.life ≤ s.life
  hand : t.hand.size = s.hand.size
  permanents : t.permanents.size = s.permanents.size

theorem finishLandPhase_spec (old s cards strategy) : Attacked s (finishLandPhase old s cards strategy) := by
  have k := pumpCombat_keeps (tapAttackers s (combatParticipants (attackReady old cards strategy) cards true) cards)
    cards strategy (boostTarget (combatParticipants (attackReady old cards strategy) cards true) cards) 0 0
  exact ⟨k.turn, rfl, Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _), k.hand, k.permanents⟩

/-- What a whole turn keeps. -/
structure NextTurn (s t : State) : Prop where
  turn : t.turn = s.turn + 1
  life : t.life ≤ s.life
  hand : t.hand.size = s.hand.size
  permanents : t.permanents.size = s.permanents.size

def runTurn (s : State) (cards : Cards) (strategy : Strategy) : State :=
  let begun := finishLandPhase s (resolve (startTurn s cards) cards strategy) cards strategy
  if begun.life > 0 then resolve begun cards strategy else begun

theorem runTurn_spec (s cards strategy) : NextTurn s (runTurn s cards strategy) := by
  have a := resolve_keeps (startTurn s cards) cards strategy
  have b := finishLandPhase_spec s (resolve (startTurn s cards) cards strategy) cards strategy
  have h : NextTurn s (finishLandPhase s (resolve (startTurn s cards) cards strategy) cards strategy) :=
    ⟨b.turn.trans a.turn, Nat.le_trans b.life a.life, b.hand.trans a.hand,
      b.permanents.trans a.permanents⟩
  unfold runTurn
  dsimp only
  split
  · have c := resolve_keeps (finishLandPhase s (resolve (startTurn s cards) cards strategy) cards strategy)
      cards strategy
    exact ⟨c.turn.trans h.turn, Nat.le_trans c.life h.life, c.hand.trans h.hand,
      c.permanents.trans h.permanents⟩
  · exact h

/-! ## Forecasts -/

/-- Turns until the policy wins without further draws. -/
def forecastRank (s : State) (cards : Cards) (strategy : Strategy) : Nat → Nat
  | 0 => if s.life = 0 then 0 else 1 + turnsToKill s.life (combatDamage s cards strategy)
  | horizon + 1 =>
    if s.life = 0 then 0 else 1 + forecastRank (runTurn s cards strategy) cards strategy horizon

def lethalRank (old phaseEnd : State) (cards : Cards) (strategy : Strategy) (horizon : Nat) : Nat :=
  let begun := if phaseEnd.phase = .land then finishLandPhase old phaseEnd cards strategy else phaseEnd
  let forecast := if phaseEnd.phase = .land ∧ begun.life > 0 then resolve begun cards strategy else begun
  forecastRank forecast cards strategy horizon

structure Forecast where
  finish : State
  rank : Nat
  first : Move

/-- A strictly earlier expected win replaces the best; ties keep it. -/
def compare (old candidate : State) (first : Move) (best : Forecast) (cards : Cards)
    (strategy : Strategy) (horizon : Nat) : Forecast :=
  let rank := lethalRank old candidate cards strategy horizon
  if rank < best.rank then ⟨candidate, rank, first⟩ else best

def scanActivations (old start current : State) (normal first : Move) (best : Forecast)
    (cards : Cards) (strategy : Strategy) (i horizon : Nat) (cs : List Color) : Forecast :=
  cs.foldl (fun best color =>
    if best.rank = 0 then best else
      let activated := activate cards i current color
      if activated = current || activated = normal.next then best else
        let move := if current = start then ⟨activated, .useAbility i color⟩ else first
        compare old (resolve activated cards strategy) move best cards strategy horizon) best

def tryCast (old start current : State) (normal first : Move) (best : Forecast)
    (cards : Cards) (strategy : Strategy) (horizon i : Nat) : Forecast :=
  if playable cards i current then
    let played := playCard cards i current
    if played = normal.next then best else
      let move := if current = start then ⟨played, .cast i⟩ else first
      compare old (resolve played cards strategy) move best cards strategy horizon
  else best

def scanAlternatives (old start current : State) (normal first : Move) (best : Forecast)
    (cards : Cards) (strategy : Strategy) (horizon : Nat) : Forecast :=
  (indices cards).foldl (fun best i =>
    if best.rank = 0 then best else
      let castBest := tryCast old start current normal first best cards strategy horizon i
      if current.phase = .spell && castBest.rank > 0 then
        scanActivations old start current normal first castBest cards strategy i horizon
          (manaActivationChoices (card cards i) current cards)
      else castBest) best

/-- The best forecast after also trying to pass, or to act differently, here. -/
def deviate (old start current : State) (normal first : Move) (best : Forecast) (cards : Cards)
    (strategy : Strategy) (horizon : Nat) : Forecast :=
  if current.life = 0 || best.rank = 0 then best else
    let passed := if normal.next = current then best else
      compare old current (if current = start then ⟨start, .pass⟩ else first) best cards strategy horizon
    scanAlternatives old start current normal first passed cards strategy horizon

/-- Try one deviation at each state of the default trajectory. -/
def searchPhase (old start current : State) (first : Move) (best : Forecast) (cards : Cards)
    (strategy : Strategy) (horizon : Nat) : Forecast :=
  let normal := policyMove current cards strategy
  let firstNormal := if current = start then normal else first
  let selected := deviate old start current normal firstNormal best cards strategy horizon
  if _h : normal.next = current then
    if selected.rank < horizon + unreachableRank + 2 &&
      selected.rank < lethalRank old current cards strategy horizon then selected
    else ⟨current, selected.rank, firstNormal⟩
  else searchPhase old start normal.next firstNormal selected cards strategy horizon
termination_by actionCount current
decreasing_by
  have p := policyMove_spec current cards strategy
  exact p.act fun e => _h (p.pass e)

def plannedPhase (old s : State) (cards : Cards) (strategy : Strategy) (horizon : Nat) : Forecast :=
  let first : Move := ⟨s, .pass⟩
  searchPhase old s s first ⟨s, horizon + unreachableRank + 2, first⟩ cards strategy horizon

/-! Every forecast ends in a state reached from where its phase started. -/

theorem compare_keeps {start old candidate : State} {first best cards strategy horizon}
    (hc : Keeps start candidate) (hb : Keeps start best.finish) :
    Keeps start (compare old candidate first best cards strategy horizon).finish := by
  unfold compare; dsimp only; split <;> assumption

theorem scanActivations_keeps {old start current normal first best cards strategy i horizon cs}
    (hc : Keeps start current) (hb : Keeps start best.finish) :
    Keeps start (scanActivations old start current normal first best cards strategy i horizon cs).finish := by
  refine foldl_keeps (fun b : Forecast => Keeps start b.finish) _ _ _ hb fun b color _ h => ?_
  split
  · exact h
  · dsimp only; split
    · exact h
    · exact compare_keeps ((hc.trans (activate_spec ..).1).trans (resolve_keeps ..)) h

theorem tryCast_keeps {old start current normal first best cards strategy horizon i}
    (hc : Keeps start current) (hb : Keeps start best.finish) :
    Keeps start (tryCast old start current normal first best cards strategy horizon i).finish := by
  unfold tryCast
  split
  · rename_i hp
    dsimp only; split
    · exact hb
    · exact compare_keeps ((hc.trans (playCard_spec _ _ _ hp).1).trans (resolve_keeps ..)) hb
  · exact hb

theorem scanAlternatives_keeps {old start current normal first best cards strategy horizon}
    (hc : Keeps start current) (hb : Keeps start best.finish) :
    Keeps start (scanAlternatives old start current normal first best cards strategy horizon).finish := by
  refine foldl_keeps (fun b : Forecast => Keeps start b.finish) _ _ _ hb fun b i _ h => ?_
  split
  · exact h
  · dsimp only; split
    · exact scanActivations_keeps hc (tryCast_keeps hc h)
    · exact tryCast_keeps hc h

theorem deviate_keeps {old start current normal first best cards strategy horizon}
    (hc : Keeps start current) (hb : Keeps start best.finish) :
    Keeps start (deviate old start current normal first best cards strategy horizon).finish := by
  unfold deviate
  split
  · exact hb
  · refine scanAlternatives_keeps hc ?_
    split
    · exact hb
    · exact compare_keeps hc hb

theorem searchPhase_keeps (old start current first best cards strategy horizon)
    (hc : Keeps start current) (hb : Keeps start best.finish) :
    Keeps start (searchPhase old start current first best cards strategy horizon).finish := by
  induction current, first, best using searchPhase.induct (old := old) (start := start)
      (cards := cards) (strategy := strategy) (horizon := horizon) with
  | case1 current first best normal firstNormal selected h hr =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h hr ⊢
    rw [ite_eq_left h, ite_eq_left hr]
    exact deviate_keeps hc hb
  | case2 current first best normal firstNormal selected h hr =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h hr ⊢
    rw [ite_eq_left h, ite_eq_right hr]
    exact hc
  | case3 current first best normal firstNormal selected h ih =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h ih ⊢
    rw [ite_eq_right h]
    exact ih (hc.trans (policyMove_spec ..).keeps) (deviate_keeps hc hb)

theorem plannedPhase_keeps (old s cards strategy horizon) :
    Keeps s (plannedPhase old s cards strategy horizon).finish :=
  searchPhase_keeps _ _ _ _ _ _ _ _ (.refl s) (.refl s)

/-! The first move of a forecast is a legal move from where its phase started. -/

theorem compare_first {start old candidate : State} {first best cards strategy horizon}
    (hf : Progress start first) (hb : Progress start best.first) :
    Progress start (compare old candidate first best cards strategy horizon).first := by
  unfold compare; dsimp only; split <;> assumption

private theorem chosen {start current : State} {first : Move} {acted : State} {action : Action}
    (hf : Progress start first) (hk : Keeps current acted) (ha : action ≠ .pass)
    (hd : acted ≠ current → actionCount acted < actionCount current) (hne : current = start → acted ≠ current) :
    Progress start (if current = start then ⟨acted, action⟩ else first) := by
  split
  · rename_i h
    exact ⟨h ▸ hk, fun e => absurd e ha, fun _ => h ▸ hd (hne h)⟩
  · exact hf

theorem scanActivations_first {old start current normal first best cards strategy i horizon cs}
    (hf : Progress start first) (hb : Progress start best.first) :
    Progress start (scanActivations old start current normal first best cards strategy i horizon cs).first := by
  refine foldl_keeps (fun b : Forecast => Progress start b.first) _ _ _ hb fun b color _ h => ?_
  split
  · exact h
  · dsimp only; split
    · exact h
    · rename_i hne
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hne
      have a := activate_spec cards i current color
      exact compare_first (chosen hf a.1 (by simp) a.2 fun _ => hne.1) h

theorem tryCast_first {old start current normal first best cards strategy horizon i}
    (hf : Progress start first) (hb : Progress start best.first) :
    Progress start (tryCast old start current normal first best cards strategy horizon i).first := by
  unfold tryCast
  split
  · rename_i hp
    dsimp only; split
    · exact hb
    · have a := playCard_spec cards i current hp
      refine compare_first (chosen hf a.1 (by simp) (fun _ => a.2) fun _ e => ?_) hb
      have d := a.2
      rw [e] at d
      exact Nat.lt_irrefl _ d
  · exact hb

theorem deviate_first {old start current normal first best cards strategy horizon}
    (hf : Progress start first) (hb : Progress start best.first) :
    Progress start (deviate old start current normal first best cards strategy horizon).first := by
  unfold deviate
  split
  · exact hb
  · refine foldl_keeps (fun b : Forecast => Progress start b.first) _ _ _ ?_ fun b i _ h => ?_
    · split
      · exact hb
      · refine compare_first ?_ hb
        split
        · exact .stay start
        · exact hf
    · split
      · exact h
      · dsimp only; split
        · exact scanActivations_first hf (tryCast_first hf h)
        · exact tryCast_first hf h

theorem searchPhase_first (old start current first best cards strategy horizon)
    (hn : Progress start (if current = start then policyMove current cards strategy else first))
    (hb : Progress start best.first) :
    Progress start (searchPhase old start current first best cards strategy horizon).first := by
  induction current, first, best using searchPhase.induct (old := old) (start := start)
      (cards := cards) (strategy := strategy) (horizon := horizon) with
  | case1 current first best normal firstNormal selected h hr =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h hr ⊢
    rw [ite_eq_left h, ite_eq_left hr]
    exact deviate_first hn hb
  | case2 current first best normal firstNormal selected h hr =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h hr ⊢
    rw [ite_eq_left h, ite_eq_right hr]
    exact hn
  | case3 current first best normal firstNormal selected h ih =>
    rw [searchPhase]
    simp only [normal, firstNormal, selected, dite_eq_ite] at h ih ⊢
    rw [ite_eq_right h]
    refine ih ?_ (deviate_first hn hb)
    split
    · rename_i e; rw [e]
      exact ⟨(policyMove_spec ..).keeps, (policyMove_spec ..).pass, (policyMove_spec ..).act⟩
    · exact hn

theorem plannedPhase_first (old s cards strategy horizon) :
    Progress s (plannedPhase old s cards strategy horizon).first := by
  refine searchPhase_first _ _ _ _ _ _ _ _ ?_ (.stay s)
  rw [ite_eq_left rfl]
  exact policyMove_spec ..

def runPlannedTurn (s : State) (cards : Cards) (strategy : Strategy) (horizon : Nat) : State :=
  let resolved := if horizon = 0 then runTurn s cards strategy else
    let land := (plannedPhase s (startTurn s cards) cards strategy horizon).finish
    let begun := finishLandPhase s land cards strategy
    if begun.life > 0 then (plannedPhase s begun cards strategy horizon).finish else begun
  { resolved with mana := {}, sources := [] }

theorem runPlannedTurn_spec (s cards strategy horizon) :
    NextTurn s (runPlannedTurn s cards strategy horizon) := by
  have clear : ∀ t : State, NextTurn s t → NextTurn s { t with mana := {}, sources := [] } :=
    fun t h => ⟨h.turn, h.life, h.hand, h.permanents⟩
  unfold runPlannedTurn
  apply clear
  split
  · exact runTurn_spec ..
  · have a := plannedPhase_keeps s (startTurn s cards) cards strategy horizon
    have b := finishLandPhase_spec s (plannedPhase s (startTurn s cards) cards strategy horizon).finish
      cards strategy
    have h : NextTurn s (finishLandPhase s (plannedPhase s (startTurn s cards) cards strategy horizon).finish
        cards strategy) :=
      ⟨b.turn.trans a.turn, Nat.le_trans b.life a.life, b.hand.trans a.hand,
        b.permanents.trans a.permanents⟩
    dsimp only
    split
    · have c := plannedPhase_keeps s (finishLandPhase s
        (plannedPhase s (startTurn s cards) cards strategy horizon).finish cards strategy) cards strategy horizon
      exact ⟨c.turn.trans h.turn, Nat.le_trans c.life h.life, c.hand.trans h.hand,
        c.permanents.trans h.permanents⟩
    · exact h

end Mtg
