import Mtg.Turn

/-! The events the rules report (spec/events.md): what each is, what applying it does, and which
ones each part of a turn reports. Reviewed by a person.

Applying an event is bookkeeping: it asks nothing of the rules. The reporting functions below
follow `Turn.lean` function for function and are proved to agree with it (LOG-1). -/

namespace Mtg

open TurnGame

/-! ## The events

One fails where its player or card disagrees with the state. -/

/-- What deals damage: a permanent, by its number, or an instant. -/
inductive Source where
  | permanent (number : Nat)
  | spell (card : Card)

/-- The state-based action by which a player has lost. -/
inductive Loss where
  | noLife
  | emptyLibrary

/-- The state-based action by which a permanent is put into the graveyard. -/
inductive Death where
  /-- Toughness 0 (704.5f). -/
  | toughness
  /-- Lethal damage (704.5g). -/
  | damage
  /-- The legend rule (704.5j). -/
  | legend

inductive Event where
  | priority (player : Side) (passed : Bool)
  /-- A move awaited from `player` without priority. -/
  | await (player : Side) (stage : Stage)
  | step (phase : Phase)
  | turn (turn : Nat) (player : Side)
  | untap (player : Side)
  | empty (player : Side)
  | draw (player : Side) (card : Card)
  | land (player : Side) (card : Card) (permanent : Nat)
  | cast (player : Side) (card : Card) (target : Option Target)
  | spend (player : Side) (mana : List Color)
  | tap (permanent : Nat)
  | sacrifice (player : Side) (permanent : Nat) (card : Card)
  | mana (player : Side) (mana : List Color)
  | activate (player : Side) (permanent : Nat) (card : Card) (ability : Ability)
      (target : Option Target)
  | resolve
  | illegalTarget
  | enter (player : Side) (card : Card) (permanent : Nat)
  | damage (source : Source) (to : Target) (amount : Nat) (deathtouch : Bool)
  | gain (player : Side) (amount : Nat)
  /-- A damage step deals. -/
  | combatDamage
  | pump (permanent power toughness : Nat)
  | grant (permanent : Nat) (keyword : Keyword)
  | destroy (player : Side) (permanent : Nat) (card : Card)
  | graveyard (player : Side) (card : Card)
  | attack (permanent : Nat)
  | block (blocker attacker : Nat)
  | assign (blocker : Nat)
  | endCombat
  | die (player : Side) (permanent : Nat) (card : Card) (rule : Death)
  | discard (player : Side) (card : Card)
  | cleanup
  | lose (player : Side) (rule : Loss)

/-- The card leaves the player's hand, if it is there. -/
def State.fromHand (state : State) (side : Side) (card : Card)
    (change : Player → Player) : Option State :=
  if card ∈ (state.player side).hand then
    some (state.update side fun player => change { player with hand := player.hand.erase card })
  else none

/-- That player's permanent goes to their graveyard. -/
def State.leaves (state : State) (side : Side) (number : Nat) (card : Card) : Option State :=
  if (lookup (state.player side).battlefield number).any (·.card = card) then
    some (state.update side (·.bury number))
  else none

/-- Change the permanents with this number, whoever controls them. -/
def State.alter (state : State) (number : Nat) (change : Permanent → Permanent) : State :=
  state.both (·.change number change)

/-- One event. The winner is the other player's when it is `lose`. -/
def State.record (state : State) : Event → Option (Outcome State)
  | .priority side passed => some (.next { state with acting := side, stage := .priority passed })
  | .await side stage => some (.next { state with acting := side, stage })
  | .step phase => some (.next { state with phase, assigned := [] })
  | .turn turn side => some (.next { state with turn, active := side })
  | .untap side => some (.next (state.update side Player.untap))
  | .empty side => some (.next (state.update side ({ · with pool := [] })))
  | .draw side card =>
    match (state.player side).library.cards with
    | front :: _ =>
      if front = card then (state.player side).draw.map fun drawn =>
        .next (state.update side fun _ => drawn)
      else none
    | [] => none
  | .land side card permanent =>
    if permanent = state.number then
      (state.fromHand side card fun player =>
        { player.enter permanent card with landsPlayed := player.landsPlayed + 1 }).map
        fun after => .next { after with number := permanent + 1 }
    else none
  | .cast side card target =>
    (state.fromHand side card id).map fun after =>
      .next { after with stack := .spell side card target :: after.stack }
  | .spend side mana =>
    some (.next (state.update side fun player =>
      { player with pool := mana.foldl List.erase player.pool }))
  | .tap number => some (.next (state.alter number ({ · with tapped := true })))
  | .sacrifice side number card => (state.leaves side number card).map .next
  | .mana side mana =>
    some (.next (state.update side fun player =>
      { player with pool := Color.sorted (mana ++ player.pool) }))
  | .activate side number card ability target =>
    some (.next { state with
      stack := .ability side (number, card.keywords) ability.effects target :: state.stack })
  | .resolve =>
    match state.stack with
    | [] => none
    | _ :: rest => some (.next { state with stack := rest })
  | .illegalTarget => some (.next state)
  | .enter side card permanent =>
    if permanent = state.number then
      some (.next { state.update side (·.enter permanent card) with number := permanent + 1 })
    else none
  | .damage _ (.player side) amount _ =>
    some (.next (state.update side fun player => { player with life := player.life - amount }))
  | .damage _ (.permanent number) amount deathtouch =>
    some (.next (state.alter number fun permanent =>
      { permanent with
        damage := permanent.damage + amount
        touched := permanent.touched || decide (0 < amount) && deathtouch }))
  | .gain side amount =>
    some (.next (state.update side fun player => { player with life := player.life + amount }))
  | .combatDamage =>
    let struck := state.both fun player =>
      { player with battlefield := player.battlefield.map fun permanent =>
          { permanent with struckEarly := permanent.note state.phase, touched := false } }
    some (.next { struck with assigned := [] })
  | .pump number power toughness =>
    some (.next (state.alter number fun permanent =>
      { permanent with
        bonusPower := permanent.bonusPower + power
        bonusToughness := permanent.bonusToughness + toughness }))
  | .grant number trait =>
    let after := state.alter number fun p => { p with granted := trait :: p.granted }
    some (.next { after with grants := (number, trait) :: after.grants })
  | .destroy side number card => (state.leaves side number card).map .next
  | .graveyard side card =>
    some (.next (state.update side fun player =>
      { player with graveyard := player.graveyard ++ [card] }))
  | .attack number => some (.next { state with attackers := number :: state.attackers })
  | .block blocker attacker => some (.next { state with blocks := (blocker, attacker) :: state.blocks })
  | .assign blocker => some (.next { state with assigned := blocker :: state.assigned })
  | .endCombat => some (.next { state with attackers := [], blocks := [], assigned := [] })
  | .die side number card _ => (state.leaves side number card).map .next
  | .discard side card =>
    (state.fromHand side card fun player =>
      { player with graveyard := player.graveyard ++ [card] }).map .next
  | .cleanup => some (.next { state.both Player.heal with grants := [] })
  | .lose side _ => some (.won side.other)

/-- Apply the events in order. `none` if one does not fit, or follows a winner. -/
def State.replay (state : State) : List Event → Option (Outcome State)
  | [] => some (.next state)
  | event :: rest =>
    match state.record event with
    | some (.next after) => after.replay rest
    | some (.won side) => if rest.isEmpty then some (.won side) else none
    | none => none

/-! ## What replay refuses -/

/-- What replay remembers of a move to check its later events against: a permanent sacrificed to
pay for an ability, the object resolving, and whether a step has begun. -/
structure Memory where
  sacrificed : Option (Side × Nat × Card) := none
  resolving : Option Object := none
  stepped : Bool := false

noncomputable def Object.controller : Object → Side
  | .spell controller .. => controller
  | .ability controller .. => controller

/-- Whether the object resolving is this player's spell of this card. -/
def Memory.spell (memory : Memory) (side : Side) (card : Card) : Bool :=
  match memory.resolving with
  | some (.spell controller cast _) => controller = side && cast = card
  | _ => false

/-- Who receives priority, other than by a pass: the player whose turn it is after a step, a
resolution or a move awaited without priority; after a choice of legend the one it was due to; and
otherwise the player who moved. -/
def State.holder (state : State) (memory : Memory) : Side :=
  if memory.stepped then state.active
  else
    match state.stage with
    | .keeping side => side
    | .priority _ => if memory.resolving.isSome then state.active else state.acting
    | _ => state.active

/-- Whether this player's creature with lifelink is in combat. -/
def State.lifelinking (state : State) (side : Side) : Bool :=
  (state.player side).battlefield.any fun p =>
    decide (.lifelink ∈ p.keywords) &&
      if side = state.active then decide (p.number ∈ state.attackers)
      else state.blocks.any (·.1 = p.number)

/-- Whether the event's player and card agree with the state. -/
def State.fits (state : State) (memory : Memory) : Event → Bool
  | .priority side passed =>
    side = if passed then state.acting.other else state.holder memory
  | .await side stage =>
    match stage with
    | .attacking | .dividing | .discarding => side = state.active
    | .blocking => side = state.active.other
    | .keeping next => state.chooser = some side && next = state.holder memory
    | .priority _ => false
  | .turn _ side => side = state.active.other
  | .empty side => !(state.player side).pool.isEmpty
  | .gain side _ =>
    match memory.resolving with
    | some (.spell controller ..) | some (.ability controller ..) => side = controller
    | none => state.lifelinking side
  | .untap side => side = state.active
  | .draw side _ => side = state.active
  | .discard side _ => side = state.acting
  | .land side .. => side = state.acting
  | .cast side .. => side = state.acting
  | .spend side _ => side = state.acting
  | .mana side _ =>
    side = match memory.resolving with
      | some (.spell controller ..) | some (.ability controller ..) => controller
      | none => state.acting
  | .activate side number card ability _ =>
    side = state.acting
      && ((lookup (state.player side).battlefield number).any (·.card = card)
        || memory.sacrificed = some (side, number, card))
      && ability ∈ card.abilities
  | .enter side card _ => memory.spell side card
  | .graveyard side card => memory.spell side card
  | .lose side .noLife => (state.player side).life = 0
  | .lose side .emptyLibrary => side = state.active && (state.player side).library.cards.isEmpty
  | _ => true

/-- What is remembered after the event. Every move that goes on ends by saying who moves, and what
it remembered ends with it. -/
def Memory.note (memory : Memory) (state : State) : Event → Memory
  | .sacrifice side number card => { memory with sacrificed := some (side, number, card) }
  | .resolve => { memory with resolving := state.stack.head? }
  | .step _ => { memory with stepped := true }
  | .priority .. => {}
  | .await .. => {}
  | _ => memory

/-- Whether every event fits the state the ones before it lead to. -/
def State.check (state : State) (memory : Memory) : List Event → Bool
  | [] => true
  | event :: rest =>
    state.fits memory event &&
      match state.record event with
      | some (.next after) => after.check (memory.note state event) rest
      | _ => true

/-- What the events lead to, if each fits. -/
def State.rebuild (state : State) (events : List Event) : Option (Outcome State) :=
  if state.check {} events then state.replay events else none

/-! ## What the rules report -/

/-- The rule by which a creature that dies does. -/
def Permanent.death (p : Permanent) : Death := if p.toughness = 0 then .toughness else .damage

def Player.deaths (player : Player) (side : Side) : List Event :=
  (player.battlefield.filter Permanent.dies).map fun p => .die side p.number p.card p.death

/-- State-based actions, then priority or the choice of a legend. -/
def State.grantEvents (state : State) (side : Side) (passed : Bool) : List Event :=
  if state.a.life = 0 then [.lose .a .noLife]
  else if state.b.life = 0 then [.lose .b .noLife]
  else
    state.a.deaths .a ++ state.b.deaths .b ++
      [match (state.both Player.sweep).chooser with
        | some owner => .await owner (.keeping side)
        | none => .priority side passed]

/-- The mana pools that are not empty do so, and the step changes. -/
def State.enterEvents (state : State) (phase : Phase) : List Event :=
  (if state.a.pool.isEmpty then [] else [.empty .a]) ++
    (if state.b.pool.isEmpty then [] else [.empty .b]) ++ [.step phase]

def State.finishTurnEvents (state : State) : List Event :=
  let next := (state.both Player.heal).update state.active.other Player.untap
  let next := { next with turn := state.turn + 1, active := state.active.other, grants := [] }
  [.cleanup, .turn (state.turn + 1) state.active.other, .untap state.active.other]
    ++ next.enterEvents .upkeep ++ (next.enter .upkeep).grantEvents next.active false

/-- Damage of 0 is not dealt, so not reported. -/
def dealt (source : Source) (to : Target) (amount : Nat) (keywords : List Keyword) : List Event :=
  if amount = 0 then [] else [.damage source to amount (decide (.deathtouch ∈ keywords))]

def gained (side : Side) (amount : Nat) : List Event :=
  if amount = 0 then [] else [.gain side amount]

/-- What one attacker deals: to its blockers, then what is over to the player. -/
def State.attackerEvents (state : State) (attacker : Permanent) : List Event :=
  ((state.blockersOf attacker.number).flatMap fun blocker =>
      (state.toBlocker blocker).flatMap fun hit =>
        if hit.1.number = attacker.number then
          dealt (.permanent attacker.number) (.permanent blocker.number) hit.2 attacker.keywords
        else [])
    ++ dealt (.permanent attacker.number) (.player state.active.other) (state.toPlayer attacker)
      attacker.keywords

/-- What one of the defending player's creatures deals to what it blocks. -/
def State.blockerEvents (state : State) (blocker : Permanent) : List Event :=
  state.attacking.flatMap fun attacker =>
    (state.toAttacker attacker).flatMap fun hit =>
      if hit.1.number = blocker.number then
        dealt (.permanent blocker.number) (.permanent attacker.number) hit.2 hit.1.keywords
      else []

/-- A damage step: the gains, A's first, then each attacker's damage and each blocker's. -/
def State.dealEvents (state : State) : List Event :=
  let gain := fun side =>
    gained side (lifelinkGain (if side = state.active then state.attackerHits else state.blockerHits))
  [.combatDamage] ++ gain .a ++ gain .b ++ state.attacking.flatMap state.attackerEvents
    ++ (state.player state.active.other).battlefield.flatMap state.blockerEvents

/-- A damage step's deal, with the priority after it. -/
def State.strikeEvents (state : State) : List Event :=
  state.dealEvents ++ state.deal.grantEvents state.active false

def State.beginEvents (state : State) (phase : Phase) : List Event :=
  let entered := state.enter phase
  state.enterEvents phase ++
    match phase with
    | .draw =>
      if entered.turn ≤ 1 then entered.grantEvents entered.active false
      else
        match (entered.player entered.active).library.cards,
            (entered.player entered.active).draw with
        | card :: _, some drawn => .draw entered.active card ::
            (entered.update entered.active fun _ => drawn).grantEvents entered.active false
        | _, _ => [.lose entered.active .emptyLibrary]
    | .attackers => [.await entered.active .attacking]
    | .blockers => [.await entered.active.other .blocking]
    | .damage _ =>
      if entered.divisions.isEmpty then entered.strikeEvents
      else [.await entered.active .dividing]
    | .secondMain =>
      .endCombat ::
        ({ entered with attackers := [], blocks := [], assigned := [] } : State).grantEvents
          entered.active false
    | .cleanup =>
      if handSize < (entered.player entered.active).hand.length then
        [.await entered.active .discarding]
      else entered.finishTurnEvents
    | _ => entered.grantEvents entered.active false

def State.advanceEvents (state : State) : List Event :=
  if state.phase = .cleanup then state.finishTurnEvents else state.beginEvents state.following

/-- One effect that does something. `source` is what deals its damage. -/
def State.affectEvents (state : State) (controller : Side) (source : Source)
    (traits : List Keyword) : Effect → Target → List Event
  | .damage amount, target =>
    gained controller (if .lifelink ∈ traits then amount else 0)
      ++ dealt source target amount traits
  | .pump power toughness, .permanent number => [.pump number power toughness]
  | .grant trait, .permanent number => [.grant number trait]
  | .destroy .., .permanent number =>
    let owned := fun side => (lookup (state.player side).battlefield number).toList.flatMap fun p =>
      if .indestructible ∈ p.keywords then [] else [Event.destroy side number p.card]
    owned Side.a ++ owned Side.b
  | _, _ => []

def State.actEvents (state : State) (controller : Side) (source : Source)
    (traits : List Keyword) (target : Option Target) : Effect → List Event
  | .addMana colors => [.mana controller colors]
  | effect =>
    match target with
    | some target =>
      if state.present target then state.affectEvents controller source traits effect target
      else []
    | none => []

/-- The events of each effect, in the order written, from the state the ones before it leave. -/
def State.effectEvents (controller : Side) (source : Source) (traits : List Keyword)
    (target : Option Target) (state : State) : List Effect → List Event
  | [] => []
  | effect :: rest =>
    state.actEvents controller source traits target effect
      ++ (state.act controller traits target effect).effectEvents controller source traits target
        rest

def State.attemptEvents (state : State) (controller : Side) (source : Source)
    (traits : List Keyword) (effects : List Effect) (target : Option Target) : List Event :=
  if target.all (state.legalAim controller effects) then
    state.effectEvents controller source traits target effects
  else [.illegalTarget]

def State.resolveEvents (state : State) : Object → List Event
  | .spell controller card target =>
    if card.isCreature then [.enter controller card state.number]
    else
      state.attemptEvents controller (.spell card) card.keywords card.effects target
        ++ [.graveyard controller card]
  | .ability controller source effects target =>
    state.attemptEvents controller (.permanent source.1) (state.sourceTraits source) effects target

def State.passEvents (state : State) : List Event :=
  match state.stage with
  | .priority false => state.grantEvents state.acting.other true
  | .priority true =>
    match state.stack with
    | top :: rest =>
      let popped : State := { state with stack := rest }
      .resolve :: popped.resolveEvents top
        ++ (popped.resolve top).grantEvents state.active false
    | [] => state.advanceEvents
  | _ => []

def Component.isMana : Component → Bool
  | .mana _ => true
  | _ => false

/-- Paying for an ability and what it then does. -/
def State.activateEvents (state : State) (number : Nat) (permanent : Permanent)
    (ability : Ability) (spent : List Color) (target : Option Target) : List Event :=
  (if ability.cost.any Component.isMana then [.spend state.acting spent] else [])
    ++ (if .tap ∈ ability.cost then [.tap number] else [])
    ++ (if .sacrifice ∈ ability.cost then [.sacrifice state.acting number permanent.card] else [])
    ++ if ability.isMana then ability.effects.map fun effect => .mana state.acting effect.adds
      else [.activate state.acting number permanent.card ability target]

/-- The legends not kept, in the order they entered. -/
def State.keepEvents (state : State) (number : Nat) : List Event :=
  let player := state.player state.acting
  match lookup player.battlefield number with
  | none => []
  | some kept =>
    (player.battlefield.filter fun p => p.card = kept.card ∧ p.number ≠ number).map fun p =>
      .die state.acting p.number p.card .legend

/-- What a move reports. -/
def State.events (state : State) : Move → List Event
  | .land card =>
    let after : State :=
      { state.update state.acting (fun player =>
          { player.enter state.number card with
            hand := player.hand.erase card
            landsPlayed := player.landsPlayed + 1 }) with
        number := state.number + 1 }
    .land state.acting card state.number :: after.grantEvents state.acting false
  | .cast card spent target =>
    let after : State :=
      { state.update state.acting (fun player =>
          { player with
            hand := player.hand.erase card
            pool := spent.foldl List.erase player.pool }) with
        stack := .spell state.acting card target :: state.stack }
    .cast state.acting card target :: .spend state.acting spent
      :: after.grantEvents state.acting false
  | .activate number ability spent target =>
    let player := state.player state.acting
    match lookup player.battlefield number,
        useAbility player.battlefield player.pool number ability spent with
    | some permanent, some used =>
      let paid := state.update state.acting fun player =>
        { player with
          battlefield := used.battlefield
          graveyard := player.graveyard ++ used.buried
          pool := used.pool }
      let pushed := if ability.isMana then paid else
        { paid with
          stack := .ability state.acting (permanent.number, permanent.card.keywords)
            ability.effects target :: paid.stack }
      state.activateEvents number permanent ability spent target
        ++ pushed.grantEvents state.acting false
    | _, _ => []
  | .pass => state.passEvents
  | .attack number =>
    (if (state.find number).any (fun p => decide (.vigilance ∈ p.keywords)) then []
      else [.tap number]) ++ [.attack number]
  | .block blocker attacker => [.block blocker attacker]
  | .done =>
    match state.stage with
    | .attacking | .blocking => state.grantEvents state.active false
    | .dividing => state.strikeEvents
    | .discarding | .keeping _ => state.advanceEvents
    | .priority _ => []
  | .assign blocker =>
    let next : State := { state with assigned := blocker :: state.assigned }
    .assign blocker :: if next.divisions.isEmpty then next.strikeEvents else []
  | .discard card =>
    let next := state.update state.acting fun player =>
      { player with hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }
    .discard state.acting card ::
      if handSize < (next.player state.acting).hand.length then [] else next.advanceEvents
  | .keep number =>
    match state.stage with
    | .keeping side =>
      state.keepEvents number
        ++ (state.update state.acting (·.keep number)).grantEvents side false
    | _ => []

end Mtg
