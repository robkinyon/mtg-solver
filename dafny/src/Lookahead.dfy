include "TurnEngine.dfy"

module Lookahead {
  import opened TurnEngine
  import opened Mana

  // Forecast two future turns unless the caller provides a horizon.
  const DefaultHorizon: nat := DefaultStrategy.lookahead

  // Track the structural guarantees shared by ordinary and forecast phase transitions.
  ghost predicate PhaseResult(start: GameState, result: GameState)
  {
    result.turn == start.turn && result.phase == start.phase && result.life <= start.life &&
    |result.hand| == |start.hand| && |result.permanents| == |start.permanents|
  }

  // A first decision either passes or takes one legal-width, terminating action.
  ghost predicate IsPhaseMove(start: GameState, move: PhaseMove, width: nat)
  {
    PhaseResult(start, move.next) &&
    (if move.action.Pass? then move.next == start
      else move.action.index < width && ActionCount(move.next) < ActionCount(start))
  }

  // Turns until the selected policy wins without further draws. Past the horizon,
  // estimate from the final board's attack power.
  function ForecastRank(state: GameState, cards: seq<CardBehavior>, horizon: nat): nat
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    decreases horizon
  {
    if state.life == 0 then 0 else
    if horizon == 0 then 1 + TurnsToKill(state.life,CombatDamage(state,cards)) else 1 + ForecastRank(RunTurn(state,cards),cards,horizon-1)
  }

  function LethalRank(beforeTurn: GameState, phaseEnd: GameState,
      cards: seq<CardBehavior>, horizon: nat): nat
    requires |phaseEnd.hand| == |phaseEnd.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |phaseEnd.hand|
  {
    var begun := if phaseEnd.phase == LandPhase then FinishLandPhase(beforeTurn,phaseEnd,cards) else phaseEnd;
    var forecast := if phaseEnd.phase == LandPhase && begun.life > 0 then ResolveCurrentPhase(begun,cards) else begun;
    ForecastRank(forecast,cards,horizon)
  }

  datatype Forecast = Forecast(end: GameState, rank: nat, first: PhaseMove)

  ghost predicate ValidForecast(start: GameState, candidate: Forecast, width: nat)
  { PhaseResult(start,candidate.end) && IsPhaseMove(start,candidate.first,width) }

  // A strictly earlier expected win replaces an earlier candidate; ties keep it.
  function CompareForecast(before: GameState, start: GameState, candidate: GameState,
      first: PhaseMove, best: Forecast, cards: seq<CardBehavior>, horizon: nat): (selected: Forecast)
    requires PhaseResult(start,candidate) && IsPhaseMove(start,first,|cards|)
    requires ValidForecast(start,best,|cards|)
    requires |start.hand| == |start.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |start.hand|
    ensures ValidForecast(start,selected,|cards|)
    ensures selected.rank <= best.rank
  {
    var rank := LethalRank(before,candidate,cards,horizon);
    if rank < best.rank then Forecast(candidate,rank,first) else best
  }

  // Test the available mana colors for one alternative activation in catalog order.
  function {:isolate_assertions} ScanActivations(before: GameState, start: GameState, current: GameState,
      normal: PhaseMove, first: PhaseMove, best: Forecast, cards: seq<CardBehavior>, i: nat,
      colors: seq<Color>, c: nat, horizon: nat): (selected: Forecast)
    requires i < |cards| && c <= |colors|
    requires PhaseResult(start,current) && IsPhaseMove(start,first,|cards|) && ValidForecast(start,best,|cards|)
    requires |start.hand| == |start.permanents|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() < |start.hand|
    ensures ValidForecast(start,selected,|cards|)
    decreases |colors|-c
  {
    if c == |colors| || best.rank == 0 then best else
    var activated := cards[i].activate(current,colors[c]);
    var chosen := if activated == current || activated == normal.next then best else
      var firstMove := if current == start then PhaseMove(activated,UseAbility(i,colors[c])) else first;
      CompareForecast(before,start,ResolveCardBehaviors(activated,cards),firstMove,best,cards,horizon);
    ScanActivations(before,start,current,normal,first,chosen,cards,i,colors,c+1,horizon)
  }

  // At one policy state, consider alternate casts and activations in the old scan order.
  function {:isolate_assertions} ScanAlternatives(before: GameState, start: GameState, current: GameState,
      normal: PhaseMove, first: PhaseMove, best: Forecast, cards: seq<CardBehavior>, i: nat, horizon: nat): (selected: Forecast)
    requires i <= |cards|
    requires PhaseResult(start,current) && IsPhaseMove(start,first,|cards|) && ValidForecast(start,best,|cards|)
    requires |start.hand| == |start.permanents|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() < |start.hand|
    ensures ValidForecast(start,selected,|cards|)
    decreases |cards|-i
  {
    if i == |cards| || best.rank == 0 then best else
    var card := cards[i];
    var castBest := if InPlayPhase(card,current) && card.canBePlayed(current) then
      var played := PlayCard(card,current);
      if played == normal.next then best else
        var move := if current == start then PhaseMove(played,Cast(i)) else first;
        CompareForecast(before,start,ResolveCardBehaviors(played,cards),move,best,cards,horizon)
      else best;
    var abilityBest := if current.phase == SpellPhase && castBest.rank > 0 then
      ScanActivations(before,start,current,normal,first,castBest,cards,i,ManaActivationChoices(card,current,cards),0,horizon)
      else castBest;
    ScanAlternatives(before,start,current,normal,first,abilityBest,cards,i+1,horizon)
  }

  // Evaluate one deviation at each state on the deterministic normal trajectory.
  function {:isolate_assertions} SearchPhase(before: GameState, start: GameState, current: GameState,
      first: PhaseMove, best: Forecast, cards: seq<CardBehavior>, horizon: nat): (result: Forecast)
    requires PhaseResult(start,current) && IsPhaseMove(start,first,|cards|) && ValidForecast(start,best,|cards|)
    requires |start.hand| == |start.permanents|
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() < |start.hand|
    ensures ValidForecast(start,result,|cards|)
    decreases ActionCount(current)
  {
    var normal := PolicyMove(current,cards);
    var firstNormal := if current == start then normal else first;
    var selected := if current.life == 0 || best.rank == 0 then best else
      var passed := if normal.next != current then
        CompareForecast(before,start,current,if current == start then PhaseMove(start,Pass) else firstNormal,best,cards,horizon)
        else best;
      ScanAlternatives(before,start,current,normal,firstNormal,passed,cards,0,horizon);
    if normal.next == current then
      // The search ends here and callers read no rank, so the default sequence is
      // forecast only when there is a rival to beat.
      if selected.rank < horizon+Unreachable+2 && selected.rank < LethalRank(before,current,cards,horizon) then selected
      else Forecast(current,selected.rank,firstNormal)
    else SearchPhase(before,start,normal.next,firstNormal,selected,cards,horizon)
  }

  function PlannedPhase(beforeTurn: GameState, state: GameState, cards: seq<CardBehavior>, horizon: nat): (result: Forecast)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures ValidForecast(state,result,|cards|)
  {
    var first := PhaseMove(state,Pass);
    // Above every rank that a forecast can return.
    SearchPhase(beforeTurn,state,state,first,Forecast(state,horizon+Unreachable+2,first),cards,horizon)
  }

  // The semantic turn transition is a pure function of the exact input.
  opaque function RunPlannedTurn(state: GameState, cards: seq<CardBehavior>, horizon: nat): (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1 && next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    var resolved := if horizon == 0 then RunTurn(state,cards) else
      var land := PlannedPhase(state,StartTurn(state,cards),cards,horizon).end;
      var begun := FinishLandPhase(state,land,cards);
      if begun.life > 0 then PlannedPhase(state,begun,cards,horizon).end else begun;
    resolved.(mana := EmptyMana,sources := [])
  }

  // Each batch coordinate has a unique sequential semantic value, including unused slots.
  opaque function RunDrawTurns(state: GameState, remaining: seq<nat>, cards: seq<CardBehavior>, horizon: nat): (turns: seq<GameState>)
    requires |state.hand| == |state.permanents| == |remaining| == |cards|
    requires IndexedCatalog(cards)
    ensures |turns| == |cards|
    ensures forall i | 0 <= i < |cards| ::
      (turns[i] == (if state.life > 0 && remaining[i] > 0 then RunPlannedTurn(AddDrawnCardToHand(state,cards,i),cards,horizon) else state))
    ensures forall i | 0 <= i < |cards| && state.life > 0 && remaining[i] > 0 ::
      turns[i].turn == state.turn + 1 && |turns[i].hand| == |turns[i].permanents| == |cards|
  {
    seq(|cards|, i requires 0 <= i < |cards| =>
      if state.life > 0 && remaining[i] > 0 then RunPlannedTurn(AddDrawnCardToHand(state,cards,i),cards,horizon) else state)
  }
}
