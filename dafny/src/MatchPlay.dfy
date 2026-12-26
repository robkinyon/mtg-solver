include "MatchSpells.dfy"
include "MatchCombat.dfy"

module MatchPlay {
  import opened Decks
  import opened TurnEngine
  import opened Mana
  import opened Lookahead
  import MatchCombat
  import opened MatchSpells
  import Utilities

  datatype Side = A | B

  // Each player's own strategy, including how far that player looks ahead.
  // `aList` and `bList` are the decklists, which tell a graveyard from a library.
  datatype Seats = Seats(a: Strategy, b: Strategy, aList: seq<nat> := [], bList: seq<nat> := [],
    aOwn: seq<bool> := [], bOwn: seq<bool> := [])

  // Seats that know both decklists: the cards each player can draw, and what a
  // graveyard is told from.
  function Listing(seats: Seats, cards: seq<TurnEngine.EngineCard>, a: Deck, b: Deck): Seats
  {
    seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts),
      aOwn := Holds(a.counts), bOwn := Holds(b.counts))
  }

  function Holds(counts: seq<nat>): seq<bool>
  { seq(|counts|, i requires 0 <= i < |counts| => counts[i] > 0) }

  // One player's strategy, told which cards are in their own deck.
  function Playing(seats: Seats, side: Side): TurnEngine.Strategy
  { if side == A then seats.a.(own := seats.aOwn) else seats.b.(own := seats.bOwn) }

  // Give both players one forecast horizon.
  function WithLookahead(seats: Seats, lookahead: nat): Seats
  { seats.(a := seats.a.(lookahead := lookahead), b := seats.b.(lookahead := lookahead)) }

  datatype Player = Player(hand: seq<nat>, permanents: seq<nat>, library: Deck, life: nat, turn: nat, tapped: seq<nat>, readySources: seq<TapSource>)
  // `owed` counts the extra cards the active player draws before the turn.
  // `milling` counts the cards the defender mills before anything else is dealt.
  datatype MatchState = MatchState(a: Player, b: Player, active: Side, skipDraw: bool, owed: nat := 0,
    milling: nat := 0)
  datatype MatchStep = Continues(state: MatchState) | Won(winner: Side)

  // The active player refreshes tapped creatures and mana before taking any action,
  // so a turn boundary keeps neither for the active seat.
  datatype ActivePosition = ActivePosition(hand: seq<nat>, permanents: seq<nat>, library: Deck, life: nat, turn: nat)
  datatype MatchKey = MatchKey(position: ActivePosition, defender: Player, active: Side, skipDraw: bool,
    owed: nat := 0, milling: nat := 0)

  function Position(player: Player): ActivePosition
  {
    ActivePosition(player.hand, player.permanents, player.library, player.life, player.turn)
  }

  function MatchKeyOf(state: MatchState): MatchKey
  {
    MatchKey(Position(Seat(state, state.active)), Seat(state, Opponent(state.active)), state.active, state.skipDraw, state.owed, state.milling)
  }

  // Reconstruct all fields observed by the next turn. Old active mana and taps are refreshed.
  function RestoreMatchKey(key: MatchKey, untapped: seq<nat>): MatchState
    ensures MatchKeyOf(RestoreMatchKey(key, untapped)) == key
  {
    var position := key.position;
    var player := Player(position.hand, position.permanents, position.library, position.life, position.turn, untapped, []);
    if key.active == A then MatchState(player, key.defender, key.active, key.skipDraw, key.owed, key.milling)
    else MatchState(key.defender, player, key.active, key.skipDraw, key.owed, key.milling)
  }

  // Return the opponent of the supplied side.
  function Opponent(side: Side): Side { if side == A then B else A }

  // Read or replace one seat without changing the other seat.
  function Seat(state: MatchState, side: Side): Player { if side == A then state.a else state.b }
  function WithSeat(state: MatchState, side: Side, player: Player): MatchState
  {
    if side == A then state.(a := player) else state.(b := player)
  }

  // Match the player vectors to the shared card catalog.
  ghost predicate PlayerWidth(player: Player, width: nat)
  {
    |player.hand| == width && |player.permanents| == width &&
      |player.library.counts| == width && |player.tapped| == width
  }

  // Reachable turn-boundary states have no retained active taps or sources.
  ghost predicate CanonicalActive(state: MatchState)
  {
    Seat(state, state.active).tapped == ZeroCounts(|Seat(state, state.active).hand|) &&
    Seat(state, state.active).readySources == []
  }

  // The compact key is lossless on reachable states, not merely similar in mass.
  lemma RestoreCanonical(state: MatchState)
    requires CanonicalActive(state)
    ensures RestoreMatchKey(MatchKeyOf(state), ZeroCounts(|Seat(state, state.active).hand|)) == state
  {}

  // Run one turn of the match. The opening player skips the draw. A later failed draw loses
  // immediately. A successful last draw still allows its owner to play the whole turn.
  opaque function TakeMatchTurn(state: MatchState, cards: seq<EngineCard>, seats: Seats,
      draw: CardIndex): (step: MatchStep)
    requires PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|)
    requires state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0)
    ensures step.Continues? ==> PlayerWidth(step.state.a, |cards|) && PlayerWidth(step.state.b, |cards|)
    ensures step.Continues? ==> step.state.active == Opponent(state.active) && !step.state.skipDraw
    ensures step.Continues? ==> CanonicalActive(step.state)
    ensures !state.skipDraw && DeckSize(Seat(state, state.active).library) == 0 ==>
      step == Won(Opponent(state.active))
    ensures step.Continues? && state.skipDraw ==>
      Seat(step.state, state.active).library == Seat(state, state.active).library
    ensures step.Continues? && !state.skipDraw ==>
      Seat(step.state, state.active).library == RemoveAvailableCard(Seat(state, state.active).library, draw)
    ensures step.Continues? ==>
      Seat(step.state, Opponent(state.active)).library == Seat(state, Opponent(state.active)).library
    ensures step.Continues? ==>
      DeckSize(Seat(step.state, state.active).library) + (if state.skipDraw then 0 else 1) ==
        DeckSize(Seat(state, state.active).library)
  {
    var active := Position(Seat(state,state.active));
    if !state.skipDraw && DeckSize(active.library) == 0 then Won(Opponent(state.active)) else
    var library := if state.skipDraw then active.library else RemoveAvailableCard(active.library,draw);
    // What has left the library, the drawn card included, tells the graveyard.
    var seen := Seen(if state.active == A then seats.aList else seats.bList,library.counts);
    var initial := GameState(active.hand,active.permanents,EmptyMana,Seat(state,Opponent(state.active)).life,
      active.turn,0,SpellPhase).(seen := seen,regrowths := TurnEngine.SumCounts(seen));
    var turn := if state.skipDraw then initial else AddDrawnCardToHand(initial,draw);
    var strategy := Playing(seats,state.active);
    var horizon := Utilities.Min(strategy.lookahead,DeckSize(library)) as nat;
    var cycles := DeckSize(Seat(state,Opponent(state.active)).library) >= 2;
    match PlayDrawnTurn(HideLibraries(state),turn,horizon,cycles,cards,seats)
    case Won(winner) => Won(winner)
    case Continues(next) => Continues(WithLibraries(next,
      if state.active == A then library else state.a.library,
      if state.active == B then library else state.b.library))
  }

  function WithLibraries(state: MatchState, a: Deck, b: Deck): MatchState
  {
    state.(a := state.a.(library := a), b := state.b.(library := b))
  }

  // The state without either library's contents.
  function HideLibraries(state: MatchState): MatchState
  {
    WithLibraries(state,Deck(ZeroCounts(|state.a.hand|)),Deck(ZeroCounts(|state.b.hand|)))
  }

  // Play the turn once the card is drawn. It is not given the libraries, only
  // how far ahead the player taking the turn can look and whether the defender's
  // library can spare a card.
  opaque function {:isolate_assertions} PlayDrawnTurn(state: MatchState, turn: GameState, horizon: nat, cycles: bool,
      cards: seq<EngineCard>, seats: Seats): (step: MatchStep)
    requires PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|)
    requires |turn.hand| == |turn.permanents| == |cards|
    ensures step.Continues? ==> PlayerWidth(step.state.a, |cards|) && PlayerWidth(step.state.b, |cards|)
    ensures step.Continues? ==> step.state.active == Opponent(state.active) && !step.state.skipDraw
    ensures step.Continues? ==> CanonicalActive(step.state)
    ensures step.Continues? ==>
      step.state.a.library == state.a.library && step.state.b.library == state.b.library
  {
    // `strategy` belongs to the player taking the turn, `opposing` to the defender.
    var (strategy,opposing) := (Playing(seats,state.active),Playing(seats,Opponent(state.active)));
    var active := Position(Seat(state,state.active));
    var defending := Seat(state,Opponent(state.active));
    // Life to pay is judged against the creatures now on the battlefield.
    var budget := LifeBudget(strategy.payLife,active.life,
      SumAttackDamage(defending.permanents,cards,0,0),SumAttackDamage(active.permanents,cards,0,0),defending.life);
    var started := StartTurn(turn,cards,strategy).(budget := budget);
    var land := if horizon == 0 then ResolveCardBehaviors(started,cards,strategy) else PlannedPhase(turn,started,cards,strategy,horizon).end;
    if land.life == 0 then Won(state.active) else
    var paid := Utilities.Max(0,budget-land.budget);
    var life := Utilities.Max(0,active.life-paid) as nat + EnterLifeGain(turn.permanents,land.permanents,cards,0);
    var (land,damagedBoard) := ResolveDamageAbilities(land,Defense(defending.permanents,defending.tapped),cards,strategy);
    if land.life == 0 then Won(state.active) else
    var reply := GameState(defending.hand,damagedBoard.permanents,EmptyMana,life,defending.turn,0,SpellPhase,
      RemovedSources(defending.readySources,defending.permanents,damagedBoard.permanents,0));
    var defender := SpellSide(reply,damagedBoard.tapped);
    var beforeRemoval := land;
    var removal := RemovalMove(land,Board(defender),cards,strategy);
    var (land,defender) := if removal.action.Pass? then (land,defender) else
      var (afterRemoval,removed) := ApplySpellTarget(land,removal,Board(defender),cards,strategy);
      (afterRemoval,defender.(game := ReconcilePermanents(defender.game,removed.permanents),tapped := removed.tapped));
    var precombatTaps := AfterMove(SpellSide(beforeRemoval,ZeroCounts(|cards|)),PhaseMove(land,removal.action)).tapped;
    var threat := Defense(land.permanents,ZeroCounts(|cards|));
    var replies := CombatDamage(land,cards,strategy)>0 && HasReply(defender.game,cards,opposing);
    var (defender,battlefield) := if replies then
      var (response,target) := ReplyFrom(defender,threat,cards,opposing,0);
      (response,RemoveTarget(threat,target).permanents)
      else (defender,land.permanents);
    if replies && defender.game.life == 0 then Won(Opponent(state.active)) else
    var untappedDefenders := seq(|cards|, i requires 0 <= i < |cards| => Difference(defender.game.permanents[i],defender.tapped[i]));
    var available := AttackReady(turn,cards,strategy);
    // An opponent low enough to go for the face is attacked with everything.
    var ready := if defender.game.life <= strategy.goFaceAtLife then available
      else WillingAttackers(available,cards,strategy.attack,untappedDefenders);
    var readyPresent := seq(|cards|, i requires 0 <= i < |cards| => Minimum(ready[i],battlefield[i]));
    var attackers := CombatParticipants(readyPresent,cards,true);
    var beforeCombat := TapAttackers(ReconcilePermanents(land,battlefield),attackers,cards,0);
    var (attackState,attackBoost) := PumpCombat(beforeCombat,cards,strategy,0,NoBoost.(target := BoostTarget(attackers,cards,0)));
    // A defender who would otherwise die blocks with everything, unless they never block.
    var lethal := SumAttackDamage(attackers,cards,BattleCryBonus(attackers,cards,0),0)+BoostDamage(cards,attackBoost) >= defender.game.life;
    var blocking := if lethal && opposing.block != NeverFight then opposing.(block := AlwaysFight) else opposing;
    var blockers := if opposing.block != NeverFight then CombatParticipants(untappedDefenders,cards,TurnEngine.SumCounts(attackers)>=2) else ZeroCounts(|cards|);
    // Pumps go to a creature that has some attacker to block.
    var useful := seq(|cards|, i requires 0 <= i < |cards| =>
      if exists a | 0 <= a < |cards| :: attackers[a] > 0 && CanBlock(cards[i],cards[a]) then blockers[i] else 0);
    var (defenseState,defenseBoost) := PumpCombat(defender.game,cards,opposing,0,
      NoBoost.(target := if TurnEngine.SumCounts(attackers)>0 then BoostTarget(useful,cards,0) else |cards|));
    var combat := MatchCombat.FightBoosted(ready,battlefield,defender.game.permanents,defender.tapped,cards,blocking,attackBoost,defenseBoost);
    var defender := AfterMove(defender,PhaseMove(defenseState,Cast(0)));
    var spells := ReconcilePermanents(attackState,combat.attacking).(
      life := Utilities.Max(0,land.life+combat.defendingControllerGain-combat.damage-combat.defendingControllerDamage) as nat,phase := SpellPhase,mana := EmptyMana);
    if spells.life == 0 then Won(state.active) else
    var defender := defender.(tapped := ClipTaps(defender.tapped,combat.defending),
      modifiers := MarkModifierTaps(combat.defendingModifiers,defender.tapped,combat.defending),
      game := ReconcilePermanents(defender.game,combat.defending).(mana := EmptyMana,
        life := Utilities.Max(0,defender.game.life+combat.attackingControllerGain-combat.attackingControllerDamage) as nat));
    if defender.game.life == 0 then Won(Opponent(state.active)) else
    var activeTaps := MergeTaps(combat.tapped,precombatTaps,combat.attacking);
    var castTaps := ClipTaps(AfterMove(SpellSide(beforeCombat,activeTaps),PhaseMove(attackState,Cast(0))).tapped,combat.attacking);
    var (played,defense) := ResolveMatchSpells(turn,SpellSide(spells,castTaps,combat.attackingModifiers),defender,cards,strategy,opposing,horizon);
    if defense.game.life == 0 then Won(Opponent(state.active)) else
    if played.game.life == 0 then Won(state.active) else
    var ended := DeployIdleLand(played.game.(landPlaysThisTurn := land.landPlaysThisTurn),cards,0);
    var updated := WithSeat(state,state.active,Player(ended.hand,ended.permanents,active.library,defense.game.life,
      ended.turn,played.tapped,ended.sources));
    // The defender's leftover mana may buy a card; one is kept for the draw step.
    var waiting := if !cycles then defense.game else CycleLand(defense.game,cards,opposing);
    var updated := WithSeat(updated,Opponent(state.active),defending.(hand := waiting.hand,permanents := waiting.permanents,
      tapped := ZeroCounts(|cards|),life := played.game.life,readySources := []));
    Continues(updated.(active := Opponent(state.active),skipDraw := false,owed := waiting.owed,
      milling := played.game.milling))
  }
}
