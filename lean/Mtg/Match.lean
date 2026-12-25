import Mtg.Combat

/-! Two decks racing: one turn of a match. -/
namespace Mtg

inductive Side | a | b
  deriving DecidableEq

def Side.opponent : Side → Side
  | .a => .b
  | .b => .a

structure Player where
  hand : Array Nat
  permanents : Array Nat
  library : Array Nat
  life : Nat
  turn : Nat
  tapped : Array Nat
  readySources : List TapSource

structure MatchState where
  a : Player
  b : Player
  active : Side
  skipDraw : Bool

/-- Each player's own strategy, including how far that player looks ahead. -/
structure Seats where
  a : Strategy
  b : Strategy

def MatchState.seat (s : MatchState) : Side → Player
  | .a => s.a
  | .b => s.b

def MatchState.withSeat (s : MatchState) (side : Side) (p : Player) : MatchState :=
  match side with
  | .a => { s with a := p }
  | .b => { s with b := p }

def MatchState.library (s : MatchState) (side : Side) : Array Nat := (s.seat side).library

def willingAttackers (ready : Array Nat) (cards : Cards) (style : Combat) (blockers : Array Nat) : Array Nat :=
  Array.ofFn (n := cards.size) fun i =>
    let c := card cards i.val
    if (indices cards).all (fun j =>
      let o := card cards j
      !(count blockers j > 0 && o.kind == .creature) || willFight style c.power c.toughness o.power o.toughness)
    then count ready i.val else 0

/-- What a turn leaves: a winner, or both sides after the active player's spells. -/
inductive TurnEnd where
  | won (side : Side)
  | ended (active defender : SpellSide)

/-- Everything a turn does after its draw. -/
def turnBody (state : MatchState) (cards : Cards) (seats : Seats) (library : Array Nat) (turn : State) :
    TurnEnd :=
  let strategy := if state.active = .a then seats.a else seats.b
  let opposing := if state.active = .a then seats.b else seats.a
  let other := state.active.opponent
  let active := state.seat state.active
  let defending := state.seat other
  let horizon := min strategy.lookahead (total library)
  let started := startTurn turn cards
  let land := if horizon = 0 then resolve started cards strategy
    else (plannedPhase turn started cards strategy horizon).finish
  if land.life = 0 then .won state.active else
  let (land, damaged) := resolveDamageAbilities land ⟨defending.permanents, defending.tapped, []⟩ cards strategy
  if land.life = 0 then .won state.active else
  let reply : State :=
    { hand := defending.hand, permanents := damaged.permanents, life := active.life, turn := defending.turn
      sources := removedSources defending.readySources defending.permanents damaged.permanents }
  let defender : SpellSide := ⟨reply, damaged.tapped, []⟩
  let beforeRemoval := land
  let removal := removalMove land defender.board cards strategy
  let (land, defender) := if removal.action = .pass then (land, defender) else
    let (afterRemoval, removed) := applySpellTarget land removal defender.board cards strategy
    (afterRemoval, { defender with game := reconcile defender.game removed.permanents, tapped := removed.tapped })
  let precombatTaps := (afterMove ⟨beforeRemoval, zeros cards.size, []⟩ ⟨land, removal.action⟩).tapped
  let threat : Defense := ⟨land.permanents, zeros cards.size, []⟩
  let replies := combatDamage land cards strategy > 0 && hasReply defender.game cards opposing
  let (defender, battlefield) := if replies then
      let (response, target) := replyFrom defender threat cards opposing
      (response, (removeTarget threat target).permanents)
    else (defender, land.permanents)
  if replies && defender.game.life = 0 then .won other else
  let untapped := Array.ofFn (n := cards.size) fun i =>
    count defender.game.permanents i.val - count defender.tapped i.val
  let available := attackReady turn cards strategy
  -- An opponent low enough to go for the face is attacked with everything.
  let ready := if defender.game.life ≤ strategy.goFaceAtLife then available
    else willingAttackers available cards strategy.attack untapped
  let readyPresent := Array.ofFn (n := cards.size) fun i => min (count ready i.val) (count battlefield i.val)
  let attackers := combatParticipants readyPresent cards true
  let beforeCombat := tapAttackers (reconcile land battlefield) attackers cards
  let attackTarget := boostTarget attackers cards
  let (attackState, attackAmount) := pumpCombat beforeCombat cards strategy attackTarget 0 0
  let attackBoost : Boost := ⟨attackTarget, attackAmount⟩
  -- A defender who would otherwise die blocks with everything, unless they never block.
  let lethal := sumAttackDamage attackers cards (battleCryBonus attackers cards) + attackBoost.amount
    ≥ defender.game.life
  let blocking := if lethal && opposing.block ≠ .never then Combat.always else opposing.block
  let blockers := if opposing.block ≠ .never
    then combatParticipants untapped cards (total attackers ≥ 2) else zeros cards.size
  let defenseTarget := if total attackers > 0 then boostTarget blockers cards else cards.size
  let (defenseState, defenseAmount) := pumpCombat defender.game cards opposing defenseTarget 0 0
  let combat := fight ready battlefield defender.game.permanents defender.tapped cards blocking
    attackBoost ⟨defenseTarget, defenseAmount⟩
  let defender := afterMove defender ⟨defenseState, .cast 0⟩
  let spells := { reconcile attackState combat.attacking with
    life := land.life - combat.damage - combat.defendingControllerDamage, phase := .spell, mana := {} }
  if spells.life = 0 then .won state.active else
  let defender : SpellSide :=
    { tapped := clipTaps defender.tapped combat.defending
      modifiers := markModifierTaps combat.defendingModifiers defender.tapped combat.defending
      game := { reconcile defender.game combat.defending with
        mana := {}, life := defender.game.life - combat.attackingControllerDamage } }
  if defender.game.life = 0 then .won other else
  let activeTaps := mergeTaps combat.tapped precombatTaps combat.attacking
  let castTaps := clipTaps (afterMove ⟨beforeCombat, activeTaps, []⟩ ⟨attackState, .cast 0⟩).tapped combat.attacking
  let (played, defense) := resolveSpells turn ⟨spells, castTaps, combat.attackingModifiers⟩ defender
    cards strategy opposing horizon
  if defense.game.life = 0 then .won other else
  if played.game.life = 0 then .won state.active else
  .ended played defense

inductive MatchStep where
  | continues (state : MatchState)
  | won (winner : Side)

/-- One turn. The opening player skips the draw; a later failed draw loses. -/
def takeTurn (state : MatchState) (cards : Cards) (seats : Seats) (draw : Nat) : MatchStep :=
  let active := state.seat state.active
  let defending := state.seat state.active.opponent
  let initial : State :=
    { hand := active.hand, permanents := active.permanents, life := defending.life, turn := active.turn }
  if !state.skipDraw && total active.library = 0 then .won state.active.opponent else
    let library := if state.skipDraw then active.library
      else active.library.setIfInBounds draw (count active.library draw - 1)
    let turn := if state.skipDraw then initial else addDrawn initial draw
    match turnBody state cards seats library turn with
    | .won side => .won side
    | .ended played defense =>
      let updated := state.withSeat state.active
        ⟨played.game.hand, played.game.permanents, library, defense.game.life, played.game.turn,
          played.tapped, played.game.sources⟩
      let updated := updated.withSeat state.active.opponent
        { defending with hand := defense.game.hand, permanents := defense.game.permanents,
                         tapped := zeros cards.size, life := played.game.life, readySources := [] }
      .continues { updated with active := state.active.opponent, skipDraw := false }

/-- A turn passes the game on, and changes only the library it drew from. -/
structure Passed (state next : MatchState) (draw : Nat) : Prop where
  active : next.active = state.active.opponent
  drew : next.skipDraw = false
  own : next.library state.active = if state.skipDraw then state.library state.active
    else (state.library state.active).setIfInBounds draw (count (state.library state.active) draw - 1)
  other : next.library state.active.opponent = state.library state.active.opponent
  nonempty : state.skipDraw = false → total (state.library state.active) ≠ 0

theorem takeTurn_spec (state cards seats draw next) (h : takeTurn state cards seats draw = .continues next) :
    Passed state next draw := by
  unfold takeTurn at h
  dsimp only at h
  split at h
  · cases h
  rename_i alive
  generalize turnBody .. = body at h
  cases body with
  | won side => cases h
  | ended played defense =>
    injection h with h
    subst h
    simp at alive
    refine ⟨rfl, rfl, ?_, ?_, alive⟩ <;>
      cases hs : state.active <;>
      simp [MatchState.library, MatchState.seat, MatchState.withSeat, Side.opponent]

end Mtg
