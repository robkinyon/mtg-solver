import Mtg.Engine

/-! Card records as a catalog file writes them, in a canonical order, so that
nothing downstream can observe the order of the file. -/
namespace Mtg

structure CardDefinition where
  name : String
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
  colors : List Color
  artifactCreature : Bool
  deriving DecidableEq, Inhabited

def allColors : List Color := [.white, .blue, .black, .red, .green, .colorless]

private def flag (b : Bool) : Int := if b then 1 else 0
private def colorKey (cs : List Color) : List Int := allColors.map fun c => flag (c ∈ cs)
private def poolKey (p : Pool) : List Int := [p.white, p.blue, p.black, p.red, p.green, p.colorless]

/-- The mechanics part of the strategy's scan order: higher cost, then power, then
toughness, then fewer colors; the rest only makes the order total. -/
def mechanicsKey (c : CardDefinition) : List Int :=
  [-(c.cost.total : Int), -(c.power : Int), -(c.toughness : Int), c.tap.length,
    match c.kind with | .land => 0 | .artifact => 1 | .creature => 2 | .instant => 3,
    c.cost.generic] ++ poolKey c.cost.colored ++ colorKey c.tap ++ [-(c.castDamage : Int)] ++
  (match c.ability with
    | .none => [0, 0] ++ poolKey {}
    | .sacrificeForMana n => [1, -(n : Int)] ++ poolKey {}
    | .sacrificeForFixedMana p => [2, 0] ++ poolKey p
    | .sacrificeForDamage n => [3, -(n : Int)] ++ poolKey {}) ++
  [-(c.battleCry : Int), flag c.requiresCompanion, flag c.reflect, -(c.pump : Int), flag c.destroy] ++
  colorKey c.colors ++ [flag c.artifactCreature]

/-- Priority first, then the name, which alone separates equal mechanics. -/
def catalogLe (a b : CardDefinition) : Bool :=
  before (mechanicsKey a) (mechanicsKey b) ||
    (mechanicsKey a == mechanicsKey b && decide (a.name ≤ b.name))

theorem before_trans : ∀ {a b c : List Int}, before a b = true → before b c = true → before a c = true
  | _, [], _, h, _ => by simp [before] at h
  | _, _ :: _, [], _, h => by simp [before] at h
  | [], _ :: _, _ :: _, _, _ => by simp [before]
  | x :: a, y :: b, z :: c, h, k => by
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, before_trans h' k'⟩

theorem before_total : ∀ a b : List Int, a = b ∨ before a b = true ∨ before b a = true
  | [], [] => .inl rfl
  | [], _ :: _ => .inr (.inl (by simp [before]))
  | _ :: _, [] => .inr (.inr (by simp [before]))
  | x :: a, y :: b => by
    simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.cons.injEq]
    rcases Int.lt_trichotomy x y with h | h | h
    · exact .inr (.inl (.inl h))
    · subst h
      rcases before_total a b with h | h | h
      · exact .inl ⟨rfl, h⟩
      · exact .inr (.inl (.inr ⟨rfl, h⟩))
      · exact .inr (.inr (.inr ⟨rfl, h⟩))
    · exact .inr (.inr (.inl h))

theorem before_irrefl : ∀ a : List Int, before a a = false
  | [] => rfl
  | x :: a => by simp [before, before_irrefl a]

theorem catalogLe_trans (a b c : CardDefinition) (h : catalogLe a b) (k : catalogLe b c) : catalogLe a c := by
  simp only [catalogLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (before_trans h k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, Std.le_trans h' k'⟩

theorem catalogLe_total (a b : CardDefinition) : catalogLe a b || catalogLe b a := by
  simp only [catalogLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases before_total (mechanicsKey a) (mechanicsKey b) with h | h | h
  · rcases (Std.le_total (a := a.name) (b := b.name)) with n | n
    · exact .inl (.inr ⟨h, n⟩)
    · exact .inr (.inr ⟨h.symm, n⟩)
  · exact .inl (.inl h)
  · exact .inr (.inl h)

def canonical (definitions : List CardDefinition) : List CardDefinition := definitions.mergeSort catalogLe

/-- Reordering a catalog's records cannot change what the solver sees. -/
theorem catalog_order_irrelevant {a b : List CardDefinition} (h : a.Perm b)
    (names : ∀ x ∈ a, ∀ y ∈ a, x.name = y.name → x = y) : canonical a = canonical b := by
  have pa := List.mergeSort_perm a catalogLe
  have pb := List.mergeSort_perm b catalogLe
  refine List.Perm.eq_of_pairwise (le := fun x y => catalogLe x y = true) ?_
    (List.pairwise_mergeSort catalogLe_trans catalogLe_total a)
    (List.pairwise_mergeSort catalogLe_trans catalogLe_total b) (pa.trans (h.trans pb.symm))
  intro x y hx hy hxy hyx
  refine names x (pa.mem_iff.mp hx) y (h.mem_iff.mpr (pb.mem_iff.mp hy)) ?_
  simp only [catalogLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxy hyx
  rcases hxy with k | ⟨e, k⟩
  · rcases hyx with l | ⟨e, _⟩
    · exact absurd (before_trans k l) (by simp [before_irrefl])
    · exact absurd (e ▸ k) (by simp [before_irrefl])
  · rcases hyx with l | ⟨_, l⟩
    · exact absurd (e ▸ l) (by simp [before_irrefl])
    · exact Std.le_antisymm k l

/-- Drop what the rules never read; a card's position is its deck coordinate. -/
def CardDefinition.compile (c : CardDefinition) : Card :=
  { kind := c.kind, cost := c.cost, tap := c.tap, castDamage := c.castDamage, ability := c.ability
    power := c.power, toughness := c.toughness, battleCry := c.battleCry
    requiresCompanion := c.requiresCompanion, reflect := c.reflect, pump := c.pump, destroy := c.destroy
    destroyable := .black ∉ c.colors && c.kind != .artifact && !c.artifactCreature }

end Mtg
