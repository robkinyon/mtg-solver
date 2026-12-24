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

  datatype Player = Player(hand: seq<nat>, permanents: seq<nat>, library: Deck, life: nat, turn: nat, tapped: seq<nat>, readySources: seq<TapSource>)
  datatype MatchState = MatchState(a: Player, b: Player, active: Side, skipDraw: bool)
  datatype MatchStep = Continues(state: MatchState) | Won(winner: Side)

  // The active player refreshes tapped creatures and mana before taking any action.
  datatype ActivePosition = ActivePosition(hand: seq<nat>, permanents: seq<nat>, library: Deck, life: nat, turn: nat)
  datatype MatchKey = MatchKey(position: ActivePosition, defender: Player)

  function Position(player: Player): ActivePosition
  {
    ActivePosition(player.hand, player.permanents, player.library, player.life, player.turn)
  }

  // The side and skipped draw belong to the layer, not to each key.
  function MatchKeyOf(state: MatchState): MatchKey
  {
    MatchKey(Position(Seat(state, state.active)), Seat(state, Opponent(state.active)))
  }

  // Reconstruct all fields observed by the next turn. Old active mana and taps are refreshed.
  function RestoreMatchKey(key: MatchKey, active: Side, skipDraw: bool, untapped: seq<nat>): MatchState
    ensures MatchKeyOf(RestoreMatchKey(key, active, skipDraw, untapped)) == key
  {
    var position := key.position;
    var player := Player(position.hand, position.permanents, position.library, position.life, position.turn, untapped, []);
    if active == A then MatchState(player, key.defender, active, skipDraw)
    else MatchState(key.defender, player, active, skipDraw)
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
    ensures RestoreMatchKey(MatchKeyOf(state), state.active, state.skipDraw,
      ZeroCounts(|Seat(state, state.active).hand|)) == state
  {}

  // Move a chosen opening hand from the deck to a new player seat.
  function OpenPlayer(deck: Deck, hand: Hand, life: nat): (player: Player)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures PlayerWidth(player, |deck.counts|)
    ensures player.hand == hand.counts && player.life == life && player.turn == 0
    ensures player.tapped == ZeroCounts(|deck.counts|) && player.readySources == []
    ensures forall i | 0 <= i < |deck.counts| ::
      player.library.counts[i] + hand.counts[i] == deck.counts[i]
  {
    var library := RemoveOpeningHand(deck, hand);
    var empty := ZeroCounts(|deck.counts|);
    Player(hand.counts, empty, library, life, 0, empty, [])
  }

  // Run one turn of the match. The opening player skips the draw. A later failed draw loses
  // immediately. A successful last draw still allows its owner to play the whole turn.
  opaque function {:isolate_assertions} TakeMatchTurn(state: MatchState, cards: seq<EngineCard>, strategy: Strategy,
      draw: CardIndex, lookahead: nat): (step: MatchStep)
    requires PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|)
    requires state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0)
    ensures step.Continues? ==> PlayerWidth(step.state.a, |cards|) && PlayerWidth(step.state.b, |cards|)
    ensures step.Continues? ==> step.state.active == Opponent(state.active) && !step.state.skipDraw
    ensures step.Continues? ==> CanonicalActive(step.state)
    ensures !state.skipDraw && DeckSize(Seat(state, state.active).library) == 0 ==>
      step == Won(Opponent(state.active))
    ensures step.Continues? ==>
      Seat(step.state, Opponent(state.active)).library == Seat(state, Opponent(state.active)).library
    ensures step.Continues? ==>
      DeckSize(Seat(step.state, state.active).library) + (if state.skipDraw then 0 else 1) ==
        DeckSize(Seat(state, state.active).library)
  {
    var active := Position(Seat(state,state.active));
    var defending := Seat(state,Opponent(state.active));
    var initial := GameState(active.hand,active.permanents,EmptyMana,defending.life,active.turn,0,SpellPhase);
    if !state.skipDraw && DeckSize(active.library) == 0 then Won(Opponent(state.active)) else
    var (library,turn) := if state.skipDraw then (active.library,initial) else
      (RemoveAvailableCard(active.library,draw),AddDrawnCardToHand(initial,draw));
    var horizon := Utilities.Min(lookahead,DeckSize(library)) as nat;
    var started := StartTurn(turn,cards);
    var land := if horizon == 0 then ResolveCardBehaviors(started,cards,strategy) else PlannedPhase(turn,started,cards,strategy,horizon).end;
    if land.life == 0 then Won(state.active) else
    var (land,damagedBoard) := ResolveDamageAbilities(land,Defense(defending.permanents,defending.tapped),cards,strategy);
    if land.life == 0 then Won(state.active) else
    var reply := GameState(defending.hand,damagedBoard.permanents,EmptyMana,active.life,defending.turn,0,SpellPhase,
      RemovedSources(defending.readySources,defending.permanents,damagedBoard.permanents,0));
    var defender := SpellSide(reply,damagedBoard.tapped);
    var beforeRemoval := land;
    var removal := RemovalMove(land,Board(defender),cards,strategy);
    var (land,defender) := if removal.action.Pass? then (land,defender) else
      var (afterRemoval,removed) := ApplySpellTarget(land,removal,Board(defender),cards,strategy);
      (afterRemoval,defender.(game := ReconcilePermanents(defender.game,removed.permanents),tapped := removed.tapped));
    var precombatTaps := AfterMove(SpellSide(beforeRemoval,ZeroCounts(|cards|)),PhaseMove(land,removal.action)).tapped;
    var threat := Defense(land.permanents,ZeroCounts(|cards|));
    var replies := CombatDamage(land,cards,strategy)>0 && HasReply(defender.game,cards,strategy);
    var (defender,battlefield) := if replies then
      var (response,target) := ReplyFrom(defender,threat,cards,strategy,0);
      (response,RemoveTarget(threat,target).permanents)
      else (defender,land.permanents);
    if replies && defender.game.life == 0 then Won(Opponent(state.active)) else
    var ready := AttackReady(turn,cards,strategy);
    var readyPresent := seq(|cards|, i requires 0 <= i < |cards| => Minimum(ready[i],battlefield[i]));
    var attackers := CombatParticipants(readyPresent,cards,true);
    var beforeCombat := TapAttackers(ReconcilePermanents(land,battlefield),attackers,cards,0);
    var (attackState,attackBoost) := PumpCombat(beforeCombat,cards,strategy,BoostTarget(attackers,cards,0),0,0);
    var untappedDefenders := seq(|cards|, i requires 0 <= i < |cards| => Difference(defender.game.permanents[i],defender.tapped[i]));
    var blockers := if strategy.block then CombatParticipants(untappedDefenders,cards,TurnEngine.SumCounts(attackers)>=2) else ZeroCounts(|cards|);
    var (defenseState,defenseBoost) := PumpCombat(defender.game,cards,strategy,
      if TurnEngine.SumCounts(attackers)>0 then BoostTarget(blockers,cards,0) else |cards|,0,0);
    var combat := MatchCombat.FightBoosted(ready,battlefield,defender.game.permanents,defender.tapped,cards,strategy,attackBoost,defenseBoost);
    var defender := AfterMove(defender,PhaseMove(defenseState,Cast(0)));
    var spells := ReconcilePermanents(attackState,combat.attacking).(
      life := Utilities.Max(0,land.life-combat.damage-combat.defendingControllerDamage) as nat,phase := SpellPhase,mana := EmptyMana);
    if spells.life == 0 then Won(state.active) else
    var defender := defender.(tapped := ClipTaps(defender.tapped,combat.defending),
      modifiers := MarkModifierTaps(combat.defendingModifiers,defender.tapped,combat.defending),
      game := ReconcilePermanents(defender.game,combat.defending).(mana := EmptyMana,
        life := Utilities.Max(0,defender.game.life-combat.attackingControllerDamage) as nat));
    if defender.game.life == 0 then Won(Opponent(state.active)) else
    var activeTaps := MergeTaps(combat.tapped,precombatTaps,combat.attacking);
    var castTaps := ClipTaps(AfterMove(SpellSide(beforeCombat,activeTaps),PhaseMove(attackState,Cast(0))).tapped,combat.attacking);
    var (played,defense) := ResolveMatchSpells(turn,SpellSide(spells,castTaps,combat.attackingModifiers),defender,cards,strategy,horizon);
    if defense.game.life == 0 then Won(Opponent(state.active)) else
    if played.game.life == 0 then Won(state.active) else
    var updated := WithSeat(state,state.active,Player(played.game.hand,played.game.permanents,library,defense.game.life,
      played.game.turn,played.tapped,played.game.sources));
    var updated := WithSeat(updated,Opponent(state.active),defending.(hand := defense.game.hand,permanents := defense.game.permanents,
      tapped := ZeroCounts(|cards|),life := played.game.life,readySources := []));
    Continues(updated.(active := Opponent(state.active),skipDraw := false))
  }
}
