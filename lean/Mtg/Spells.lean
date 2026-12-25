import Mtg.Engine

/-! Targets, taps, defensive replies and the active player's spell loop. -/
namespace Mtg

/-- Identical surviving copies with the same temporary adjustments. -/
structure Modifier where
  index : Nat
  powerBonus : Nat
  toughnessBonus : Nat
  copies : Nat
  tapped : Bool
  deriving DecidableEq

structure Defense where
  permanents : Array Nat
  tapped : Array Nat
  modifiers : List Modifier := []

/-- A card type and a group of modified copies; a group past the modifiers is an
unmodified copy. -/
structure Target where
  index : Nat
  group : Nat

structure SpellSide where
  game : State
  tapped : Array Nat
  modifiers : List Modifier := []
  deriving DecidableEq

/-- A surviving modifier follows its creature through the rest of the turn. -/
def SpellSide.board (s : SpellSide) : Defense := ⟨s.game.permanents, s.tapped, s.modifiers⟩

def noTarget (cards : Cards) : Target := ⟨cards.size, 0⟩

def modifiedCopies (modifiers : List Modifier) (index : Nat) (untappedOnly : Bool) : Nat :=
  modifiers.foldr (fun m rest =>
    (if m.index = index && (!untappedOnly || !m.tapped) then m.copies else 0) + rest) 0

/-- Ignore creatures too small to spend a kill on; ties keep catalog order. -/
def betterTarget (cards : Cards) (strategy : Strategy) (choice : Target × Nat) (candidate : Target)
    (power : Nat) : Target × Nat :=
  if power ≥ strategy.killMinPower &&
      (choice.1.index = cards.size || (strategy.preferStrongestTarget && power > choice.2))
  then (candidate, power) else choice

def targetCreature (board : Defense) (cards : Cards) (strategy : Strategy) (damage : Nat)
    (destroy : Bool) : Target :=
  let dies := fun toughness => destroy || (0 < toughness && toughness ≤ damage)
  ((indices cards).foldl (fun best i =>
    let c := card cards i
    if count board.permanents i > 0 && c.kind == .creature && (!destroy || c.destroyable) then
      let unmodified := if count board.permanents i > modifiedCopies board.modifiers i false &&
          dies c.toughness then betterTarget cards strategy best ⟨i, board.modifiers.length⟩ c.power
        else best
      (board.modifiers.foldl (fun (best, j) m =>
        (if m.index = i && m.copies > 0 && dies (c.toughness + m.toughnessBonus)
          then betterTarget cards strategy best ⟨i, j⟩ (c.power + m.powerBonus) else best, j + 1))
        (unmodified, 0)).1
    else best) (noTarget cards, 0)).1

def Card.activationDamage (c : Card) : Nat :=
  match c.ability with
  | .sacrificeForDamage n => n
  | _ => 0

def moveDamage (move : Move) (cards : Cards) : Nat :=
  match move.action with
  | .useAbility i _ => (card cards i).activationDamage
  | .cast i => if (card cards i).kind = .instant then (card cards i).castDamage else 0
  | .pass => 0

def Move.destroys (move : Move) (cards : Cards) : Bool :=
  match move.action with
  | .cast i => (card cards i).destroy
  | _ => false

/-- Life left to the controller of a hit creature. -/
def creatureHitLife (life : Nat) (c : Card) (damage : Nat) : Nat :=
  life - (if c.reflect then damage else 0)

/-! ## Removing creatures -/

def removeTarget (board : Defense) (target : Target) : Defense :=
  let i := target.index
  if count board.permanents i = 0 then board else
    let left := count board.permanents i - 1
    let group := board.modifiers[target.group]?.filter fun m => m.index = i && m.copies > 0
    let removedTapped : Bool := match group with
      | some m => m.tapped
      | none => count board.permanents i - count board.tapped i ≤ modifiedCopies board.modifiers i true
    let modifiers := match group with
      | some m => board.modifiers.set target.group { m with copies := m.copies - 1 }
      | none => board.modifiers
    ⟨board.permanents.setIfInBounds i left,
      board.tapped.setIfInBounds i (min left (count board.tapped i - (if removedTapped then 1 else 0))),
      modifiers⟩

theorem removeTarget_total_le (board : Defense) (target : Target) :
    total (removeTarget board target).permanents ≤ total board.permanents := by
  unfold removeTarget
  dsimp only
  split
  · exact Nat.le_refl _
  · rename_i h
    have := total_dec board.permanents target.index (by omega)
    dsimp only; omega

/-- Remove mana sources whose permanents left the battlefield. -/
def removedSources (sources : List TapSource) (before after : Array Nat) : List TapSource :=
  (List.range before.size).foldl (fun sources i =>
    removeSourceCopies i sources (count before i - count after i)) sources

def reconcile (s : State) (permanents : Array Nat) : State :=
  { s with permanents, sources := removedSources s.sources s.permanents permanents }

/-! ## Taps -/

def firstModifier (modifiers : List Modifier) (index : Nat) : Nat :=
  modifiers.findIdx fun m => m.index = index && m.copies > 0

def defaultTarget (board : Defense) (index : Nat) : Target :=
  ⟨index, if count board.permanents index > modifiedCopies board.modifiers index false
    then board.modifiers.length else firstModifier board.modifiers index⟩

def untappedCopies (sources : List TapSource) (index : Nat) : Nat :=
  sources.foldr (fun s rest => (if s.index = index then s.copies else 0) + rest) 0

def markModifierTaps (modifiers : List Modifier) (tapped permanents : Array Nat) : List Modifier :=
  modifiers.map fun m => { m with tapped := m.tapped || count tapped m.index ≥ count permanents m.index }

/-- Record the taps that paid a cost, keeping modifiers on surviving copies. -/
def afterMove (side : SpellSide) (move : Move) : SpellSide :=
  if side.game.sources = move.next.sources && side.game.permanents = move.next.permanents then
    { side with game := move.next }
  else
    let spentTaps (cast : Bool) : SpellSide :=
      let tapped := Array.ofFn (n := side.tapped.size) fun i =>
        let spent := if cast then
          untappedCopies side.game.sources i.val - untappedCopies move.next.sources i.val else 0
        min (count move.next.permanents i.val) (count side.tapped i.val + spent)
      ⟨move.next, tapped, markModifierTaps side.modifiers tapped move.next.permanents⟩
    match move.action with
    | .useAbility index _ =>
      if count side.game.permanents index > count move.next.permanents index &&
          side.game.permanents.size = side.tapped.size then
        let removed := removeTarget side.board (defaultTarget side.board index)
        ⟨move.next, removed.tapped, removed.modifiers⟩
      else spentTaps false
    | .cast _ => spentTaps true
    | .pass => spentTaps false

@[simp] theorem afterMove_game (side : SpellSide) (move : Move) : (afterMove side move).game = move.next := by
  unfold afterMove
  split
  · rfl
  · split
    · split <;> rfl
    · rfl
    · rfl

def mergeTaps (first second permanents : Array Nat) : Array Nat :=
  Array.ofFn (n := permanents.size) fun i => min (count permanents i.val) (count first i.val + count second i.val)

def clipTaps (tapped permanents : Array Nat) : Array Nat :=
  Array.ofFn (n := permanents.size) fun i => min (count permanents i.val) (count tapped i.val)

/-! ## Damage and removal -/

/-- Point already-paid damage at a creature when it can remove one; lethal damage
on the player takes precedence. -/
def applySpellTarget (before : State) (move : Move) (board : Defense) (cards : Cards)
    (strategy : Strategy) : State × Defense :=
  let damage := moveDamage move cards
  let destroy := move.destroys cards
  if move.next.life > 0 &&
      ((damage > 0 && strategy.redirectDamage && before.life > strategy.goFaceAtLife) || destroy) then
    let target := targetCreature board cards strategy damage destroy
    if target.index < cards.size then
      ({ move.next with life := creatureHitLife before.life (card cards target.index) damage },
        removeTarget board target)
    else (move.next, board)
  else (move.next, board)

theorem applySpellTarget_count (before move board cards strategy) :
    actionCount (applySpellTarget before move board cards strategy).1 = actionCount move.next := by
  unfold applySpellTarget
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- Try the colors of one mana ability until a spell becomes payable. -/
def fundColors (side : SpellSide) (cards : Cards) (spell i : Nat) : List Color → SpellSide
  | [] => side
  | color :: rest =>
    let charged := activate cards i side.game color
    if charged.mana.total > side.game.mana.total && canCastTargeted cards spell charged
    then afterMove side ⟨charged, .useAbility i color⟩
    else fundColors side cards spell i rest

/-- A player may use one mana ability to pay for an instant reply. -/
def fundReply (side : SpellSide) (cards : Cards) (spell : Nat) : SpellSide :=
  if canCastTargeted cards spell side.game then side else
    ((indices cards).findSome? fun i =>
      if (card cards i).activationMana > 0 then
        let candidate := fundColors side cards spell i
          (match (card cards i).ability with | .sacrificeForMana _ => colors | _ => [.red])
        if candidate = side then none else some candidate
      else none).getD side

/-- The first damaging ability that wins or removes a creature. -/
def damageAbilityMove (state : State) (board : Defense) (cards : Cards) (strategy : Strategy) :
    Move × Target :=
  ((indices cards).findSome? fun i =>
    let c := card cards i
    if c.activationDamage > 0 && count state.permanents i > 0 then
      let activated := activate cards i state .red
      if activated = state then none
      else if activated.life = 0 then some (⟨activated, .useAbility i .red⟩, noTarget cards)
      else
        let victim := targetCreature board cards strategy c.activationDamage false
        if victim.index < cards.size then some (⟨activated, .useAbility i .red⟩, victim) else none
    else none).getD (⟨state, .pass⟩, noTarget cards)

theorem damageAbilityMove_spec (state board cards strategy) :
    Progress state (damageAbilityMove state board cards strategy).1 := by
  unfold damageAbilityMove
  cases h : (indices cards).findSome? _ with
  | none => exact .stay state
  | some m =>
    obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some h
    have a := activate_spec cards i state .red
    have good : activate cards i state .red ≠ state →
        Progress state ⟨activate cards i state .red, .useAbility i .red⟩ :=
      fun ne => ⟨a.1, by simp, fun _ => a.2 ne⟩
    dsimp only at hi
    split at hi
    · split at hi
      · simp at hi
      · rename_i ne
        split at hi
        · cases hi; exact good ne
        · split at hi
          · cases hi; exact good ne
          · simp at hi
    · simp at hi

/-- Clear blockers or win with damaging abilities before combat. -/
def resolveDamageAbilities (start : State) (board : Defense) (cards : Cards) (strategy : Strategy) :
    State × Defense :=
  if start.life = 0 then (start, board) else
    let move := (damageAbilityMove start board cards strategy).1
    if _h : move.action = .pass then (start, board) else
      let after := applySpellTarget start move board cards strategy
      resolveDamageAbilities after.1 after.2 cards strategy
termination_by actionCount start
decreasing_by
  rw [applySpellTarget_count]
  exact (damageAbilityMove_spec start board cards strategy).act _h

/-! ## Replies -/

def hasReply (state : State) (cards : Cards) (strategy : Strategy) : Bool :=
  strategy.defensiveReplies && (indices cards).any fun i =>
    let c := card cards i
    (count state.hand i > 0 && c.kind == .instant && (c.castDamage > 0 || c.destroy)) ||
      (count state.permanents i > 0 && c.activationDamage > 0)

/-- Try each qualifying instant before falling back to a damaging ability. -/
def replyFrom (side : SpellSide) (threat : Defense) (cards : Cards) (strategy : Strategy) :
    SpellSide × Target :=
  if side.game.life = 0 then (side, noTarget cards) else
    let life := side.game.life
    let hit := fun (game : State) (victim : Target) (damage : Nat) =>
      { game with life := creatureHitLife life (card cards victim.index) damage }
    let instant := (indices cards).findSome? fun i =>
      let c := card cards i
      if count side.game.hand i > 0 && c.kind == .instant && (c.castDamage > 0 || c.destroy) then
        let victim := if c.castDamage < life || c.destroy
          then targetCreature threat cards strategy c.castDamage c.destroy else noTarget cards
        if victim.index < cards.size || (!c.destroy && c.castDamage ≥ life) then
          let funded := fundReply side cards i
          if canCastTargeted cards i funded.game then
            let cast := castTargeted cards i funded.game
            let paid := if c.destroy then cast else { cast with life := funded.game.life - c.castDamage }
            let after := afterMove funded ⟨paid, .cast i⟩
            some (if victim.index < cards.size
              then { after with game := hit paid victim c.castDamage } else after, victim)
          else none
        else none
      else none
    instant.getD <|
      let (move, victim) := damageAbilityMove side.game threat cards strategy
      if move.action = .pass then (side, noTarget cards) else
        let after := afterMove side move
        (if victim.index < cards.size
          then { after with game := hit after.game victim (moveDamage move cards) } else after, victim)

/-! ## The active player's spells -/

def removalMove (state : State) (board : Defense) (cards : Cards) (strategy : Strategy) : Move :=
  ((indices cards).find? fun i =>
    (card cards i).destroy && canCastTargeted cards i state &&
      (targetCreature board cards strategy 0 true).index < cards.size).elim
    ⟨state, .pass⟩ fun i => ⟨castTargeted cards i state, .cast i⟩

theorem removalMove_spec (state board cards strategy) :
    Progress state (removalMove state board cards strategy) := by
  unfold removalMove
  cases h : (indices cards).find? _ with
  | none => exact .stay state
  | some i =>
    have hc := List.find?_some h
    simp only [Bool.and_eq_true] at hc
    have hp : count state.hand i > 0 := by
      have := hc.1.2; simp [canCastTargeted] at this; exact this.1
    have d := total_dec state.hand i hp
    refine ⟨⟨rfl, rfl, Nat.le_refl _, by simp [castTargeted, removeFromHand, payCost], rfl⟩,
      by simp, fun _ => ?_⟩
    simp only [Option.elim, actionCount, castTargeted, removeFromHand, payCost]; omega

/-- One cast or activation, with removal and damage abilities as fallbacks. -/
def spellMove (prior state : State) (board : Defense) (cards : Cards) (strategy : Strategy)
    (horizon : Nat) : Move :=
  let first := if horizon = 0 then policyMove state cards strategy
    else (plannedPhase prior state cards strategy horizon).first
  let removal := if first.action = .pass then removalMove state board cards strategy else first
  if removal.action = .pass then (damageAbilityMove state board cards strategy).1 else removal

theorem spellMove_spec (prior state board cards strategy horizon) :
    Progress state (spellMove prior state board cards strategy horizon) := by
  have h : Progress state (if horizon = 0 then policyMove state cards strategy
      else (plannedPhase prior state cards strategy horizon).first) := by
    split
    · exact policyMove_spec ..
    · exact plannedPhase_first ..
  unfold spellMove
  generalize (if horizon = 0 then policyMove state cards strategy
    else (plannedPhase prior state cards strategy horizon).first) = first at h ⊢
  have removal : Progress state (if first.action = .pass then removalMove state board cards strategy else first) := by
    split
    · exact removalMove_spec ..
    · exact h
  dsimp only
  generalize (if first.action = .pass then removalMove state board cards strategy else first) = m at removal ⊢
  split
  · exact damageAbilityMove_spec ..
  · exact removal

/-- One decision at a time, with a defensive reply before each active cast. -/
def resolveSpells (prior : State) (start defender : SpellSide) (cards : Cards)
    (strategy opposing : Strategy) (horizon : Nat) : SpellSide × SpellSide :=
  if start.game.life = 0 || defender.game.life = 0 then (start, defender) else
    let move := spellMove prior start.game defender.board cards strategy horizon
    if _h : move.action = .pass then (start, defender) else
      let cast := match move.action with | .cast _ => true | _ => false
      let (reply, hit) := if cast && hasReply defender.game cards opposing
        then replyFrom defender start.board cards opposing else (defender, noTarget cards)
      if reply.game.life = 0 then (start, reply) else
        let targets := (moveDamage move cards > 0 || move.destroys cards) && move.next.life > 0
        let targeted := if targets then applySpellTarget start.game move reply.board cards strategy
          else (move.next, reply.board)
        let defense := if targets then
            ⟨reconcile reply.game targeted.2.permanents, targeted.2.tapped, targeted.2.modifiers⟩
          else reply
        let after := afterMove start ⟨targeted.1, move.action⟩
        let next := if hit.index < cards.size then
            let own := removeTarget after.board hit
            ⟨reconcile targeted.1 own.permanents, own.tapped, own.modifiers⟩
          else after
        have : actionCount next.game < actionCount start.game := by
          have progress := (spellMove_spec prior start.game defender.board cards strategy horizon).act _h
          have played : actionCount targeted.1 = actionCount move.next := by
            simp only [targeted]; split
            · exact applySpellTarget_count ..
            · rfl
          have : actionCount next.game ≤ actionCount targeted.1 := by
            simp only [next]; split
            · have := removeTarget_total_le after.board hit
              have e : after.board.permanents = targeted.1.permanents := by
                simp [after, SpellSide.board]
              rw [e] at this
              simp only [actionCount, reconcile]; omega
            · simp [after]
          have : actionCount move.next < actionCount start.game := progress
          omega
        resolveSpells prior next defense cards strategy opposing horizon
termination_by actionCount start.game
decreasing_by assumption

end Mtg
