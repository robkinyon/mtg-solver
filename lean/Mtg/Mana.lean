/-! Temporary colored pools, tap sources, costs, and payment. -/
namespace Mtg

inductive Color | white | blue | black | red | green | colorless
  deriving DecidableEq, Repr, Inhabited

structure Pool where
  white : Nat := 0
  blue : Nat := 0
  black : Nat := 0
  red : Nat := 0
  green : Nat := 0
  colorless : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure Cost where
  generic : Nat
  colored : Pool
  deriving DecidableEq, Repr, Inhabited

def colors : List Color := [.red, .white, .blue, .black, .green]

def manaOf (color : Color) (amount : Nat) : Pool :=
  match color with
  | .white => { white := amount }
  | .blue => { blue := amount }
  | .black => { black := amount }
  | .red => { red := amount }
  | .green => { green := amount }
  | .colorless => { colorless := amount }

namespace Pool
def total (p : Pool) : Nat := p.white + p.blue + p.black + p.red + p.green + p.colorless

def add (l r : Pool) : Pool :=
  ⟨l.white + r.white, l.blue + r.blue, l.black + r.black, l.red + r.red, l.green + r.green,
    l.colorless + r.colorless⟩

def scale (p : Pool) (n : Nat) : Pool :=
  ⟨p.white * n, p.blue * n, p.black * n, p.red * n, p.green * n, p.colorless * n⟩

def min (l r : Pool) : Pool :=
  ⟨Nat.min l.white r.white, Nat.min l.blue r.blue, Nat.min l.black r.black, Nat.min l.red r.red,
    Nat.min l.green r.green, Nat.min l.colorless r.colorless⟩

def sub (l r : Pool) : Pool :=
  ⟨l.white - r.white, l.blue - r.blue, l.black - r.black, l.red - r.red, l.green - r.green,
    l.colorless - r.colorless⟩

def Covers (p q : Pool) : Prop :=
  p.white ≥ q.white ∧ p.blue ≥ q.blue ∧ p.black ≥ q.black ∧ p.red ≥ q.red ∧ p.green ≥ q.green ∧
    p.colorless ≥ q.colorless

instance (p q : Pool) : Decidable (p.Covers q) := by unfold Covers; infer_instance
end Pool

def Cost.total (c : Cost) : Nat := c.generic + c.colored.total

def CanPay (p : Pool) (c : Cost) : Prop := p.Covers c.colored ∧ (c.generic = 0 ∨ p.total ≥ c.total)
instance (p : Pool) (c : Cost) : Decidable (CanPay p c) := by unfold CanPay; infer_instance

/-- Generic payment uses colorless first, then a fixed order of colored mana. -/
def payGeneric (p : Pool) (amount : Nat) : Pool :=
  let c := min p.colorless amount
  let w := min p.white (amount - c)
  let u := min p.blue (amount - c - w)
  let b := min p.black (amount - c - w - u)
  let r := min p.red (amount - c - w - u - b)
  let g := min p.green (amount - c - w - u - b - r)
  ⟨p.white - w, p.blue - u, p.black - b, p.red - r, p.green - g, p.colorless - c⟩

/-- Reserve every colored symbol before spending any generic mana. -/
def payMana (p : Pool) (cost : Cost) : Pool :=
  let reserved := p.sub cost.colored
  if cost.generic = 0 then reserved else payGeneric reserved cost.generic

/-- Taking what one color can give leaves no more than the others hold. -/
private theorem take (a n rest : Nat) (h : n ≤ a + rest) : n - min a n ≤ rest := by omega

theorem payGeneric_total (p : Pool) (amount : Nat) (h : amount ≤ p.total) :
    (payGeneric p amount).total + amount = p.total := by
  obtain ⟨w, u, b, r, g, c⟩ := p
  simp only [payGeneric, Pool.total] at h ⊢
  have h1 := take c amount (w + u + b + r + g) (by omega)
  have h2 := take w _ (u + b + r + g) (Nat.le_trans h1 (by omega))
  have h3 := take u _ (b + r + g) (Nat.le_trans h2 (by omega))
  have h4 := take b _ (r + g) (Nat.le_trans h3 (by omega))
  have h5 := take r _ g h4
  have l : ∀ x y : Nat, min x y ≤ x ∧ min x y ≤ y := fun x y => ⟨Nat.min_le_left .., Nat.min_le_right ..⟩
  have s : ∀ x y : Nat, y ≤ x → min x y = y := fun x y => Nat.min_eq_right
  rw [s g _ h5]
  have := l c amount
  have := l w (amount - min c amount)
  have := l u (amount - min c amount - min w (amount - min c amount))
  generalize min c amount = x1 at *
  generalize min w (amount - x1) = x2 at *
  generalize min u (amount - x1 - x2) = x3 at *
  have := l b (amount - x1 - x2 - x3)
  generalize min b (amount - x1 - x2 - x3) = x4 at *
  have := l r (amount - x1 - x2 - x3 - x4)
  generalize min r (amount - x1 - x2 - x3 - x4) = x5 at *
  omega

theorem payMana_total (p : Pool) (cost : Cost) (h : CanPay p cost) :
    (payMana p cost).total + cost.total = p.total := by
  obtain ⟨hc, hg⟩ := h
  have r : (p.sub cost.colored).total + cost.colored.total = p.total := by
    simp only [Pool.Covers] at hc; simp only [Pool.total, Pool.sub]; omega
  unfold payMana Cost.total at *
  dsimp only
  split
  · omega
  · have := payGeneric_total (p.sub cost.colored) cost.generic (by omega)
    omega

/-- Untapped copies of a permanent that can each produce one mana. -/
structure TapSource where
  index : Nat
  colors : List Color
  copies : Nat
  deriving DecidableEq, Repr, Inhabited

def sourceCount (s : List TapSource) : Nat := (s.map (·.copies)).sum

def available (p : Pool) (s : List TapSource) : Nat := p.total + sourceCount s

structure Payment where
  ok : Bool
  pool : Pool
  sources : List TapSource

def missingColor (p required : Pool) : Color :=
  if p.white < required.white then .white else if p.blue < required.blue then .blue
  else if p.black < required.black then .black else if p.red < required.red then .red
  else if p.green < required.green then .green else .colorless

/-- The first source matching, spent: fixed-color sources are preferred. Returns
the color it was tapped for and the sources left. -/
def tapOne (color : Color) (anyColor fixed : Bool) : List TapSource → Option (Color × List TapSource)
  | [] => none
  | s :: rest =>
    match s.colors with
    | c :: cs =>
      if s.copies > 0 ∧ (fixed = false ∨ cs = []) ∧ (anyColor = true ∨ color ∈ s.colors) then
        some (if anyColor then c else color,
          if s.copies = 1 then rest else { s with copies := s.copies - 1 } :: rest)
      else (tapOne color anyColor fixed rest).map fun (x, r) => (x, s :: r)
    | [] => (tapOne color anyColor fixed rest).map fun (x, r) => (x, s :: r)

theorem tapOne_count {color anyColor fixed} : ∀ {s : List TapSource} {x r},
    tapOne color anyColor fixed s = some (x, r) → sourceCount r + 1 = sourceCount s
  | [], _, _, h => by simp [tapOne] at h
  | s :: rest, x, r, h => by
    have ih : ∀ x r, tapOne color anyColor fixed rest = some (x, r) →
        sourceCount r + 1 = sourceCount rest := fun x r h => tapOne_count h
    have skip : ∀ {x r}, (tapOne color anyColor fixed rest).map (fun (x, r) => (x, s :: r)) = some (x, r) →
        sourceCount r + 1 = sourceCount (s :: rest) := by
      intro x r h
      obtain ⟨⟨y, q⟩, hq, e⟩ := Option.map_eq_some_iff.mp h
      injection e with _ e
      have := ih y q hq
      subst e; simp [sourceCount] at *; omega
    simp only [tapOne] at h
    split at h
    · split at h
      · rename_i hc
        injection h with h; injection h with _ h
        subst h
        split <;> simp [sourceCount] <;> omega
      · exact skip h
    · exact skip h

/-- Tap only enough sources to pay for a spell. -/
def fundCost (pool : Pool) (sources : List TapSource) (cost : Cost) : Payment :=
  if CanPay pool cost then ⟨true, pool, sources⟩ else
    let generic := decide (pool.Covers cost.colored)
    let color := missingColor pool cost.colored
    match _h : (tapOne color generic true sources).or (tapOne color generic false sources) with
    | none => ⟨false, pool, sources⟩
    | some (selected, rest) => fundCost (pool.add (manaOf selected 1)) rest cost
termination_by sourceCount sources
decreasing_by
  rcases Option.or_eq_some_iff.mp _h with h | ⟨_, h⟩ <;> have := tapOne_count h <;> omega

theorem total_add_one (p : Pool) (c : Color) : (p.add (manaOf c 1)).total = p.total + 1 := by
  cases c <;> simp [manaOf, Pool.add, Pool.total] <;> omega

/-- Funding pays what it says it can, and neither creates nor destroys mana. -/
theorem fundCost_spec (pool : Pool) (sources : List TapSource) (cost : Cost) :
    ((fundCost pool sources cost).ok = true → CanPay (fundCost pool sources cost).pool cost) ∧
    available (fundCost pool sources cost).pool (fundCost pool sources cost).sources =
      available pool sources := by
  induction pool, sources using fundCost.induct (cost := cost) with
  | case1 pool sources h => rw [fundCost, ite_eq_left h]; simp [h]
  | case2 pool sources h generic color hn =>
    rw [fundCost, ite_eq_right h]
    simp only [generic, color] at hn ⊢
    split <;> simp_all
  | case3 pool sources h generic color selected rest hs ih =>
    rw [fundCost, ite_eq_right h]
    simp only [generic, color] at hs ⊢
    split
    · simp_all
    · rename_i s r e
      rw [hs] at e; cases e
      refine ⟨ih.1, ih.2.trans ?_⟩
      have : sourceCount rest + 1 = sourceCount sources := by
        rcases Option.or_eq_some_iff.mp hs with h | ⟨_, h⟩ <;> exact tapOne_count h
      simp [available, total_add_one]; omega

def addSource (index : Nat) (cs : List Color) : List TapSource → List TapSource
  | [] => if cs = [] then [] else [⟨index, cs, 1⟩]
  | s :: rest =>
    if cs = [] then s :: rest
    else if index < s.index then ⟨index, cs, 1⟩ :: s :: rest
    else if index = s.index then { s with copies := s.copies + 1 } :: rest
    else s :: addSource index cs rest

def removeSourceCopies (index : Nat) : List TapSource → Nat → List TapSource
  | [], _ => []
  | s :: rest, amount =>
    if amount = 0 then s :: rest
    else if s.index ≠ index then s :: removeSourceCopies index rest amount
    else
      let removed := min s.copies amount
      let tail := removeSourceCopies index rest (amount - removed)
      if s.copies = removed then tail else { s with copies := s.copies - removed } :: tail

end Mtg
