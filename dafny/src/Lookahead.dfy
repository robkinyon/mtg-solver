include "TurnEngine.dfy"

module Lookahead {
  import opened TurnEngine

  // Forecast two future turns unless the caller provides a horizon.
  const DefaultHorizon: nat := 2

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

  // Rank a completed phase by the first lethal turn in a default-policy rollout without draws.
  // A rank of horizon + 1 means the forecast found no lethal attack or spell.
  method LethalRank(beforeTurn: GameState, phaseEnd: GameState,
      cards: seq<CardBehavior>, horizon: nat) returns (rank: nat)
    requires |phaseEnd.hand| == |phaseEnd.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |phaseEnd.hand|
    ensures rank <= horizon + 1
  {
    var forecast := phaseEnd;
    if forecast.phase == LandPhase {
      forecast := FinishLandPhase(beforeTurn, forecast, cards);
      if forecast.life > 0 {
        forecast := ResolveCurrentPhase(forecast, cards);
      }
    }
    var elapsed: nat := 0;
    while elapsed < horizon && forecast.life > 0
      decreases horizon - elapsed
      invariant elapsed <= horizon
      invariant |forecast.hand| == |phaseEnd.hand| && |forecast.permanents| == |phaseEnd.permanents|
    {
      forecast := RunTurn(forecast, cards);
      elapsed := elapsed + 1;
    }
    rank := if forecast.life == 0 then elapsed else horizon + 1;
  }

  // Keep the candidate if it forecasts a faster kill than the best alternative so far.
  method CompareResult(beforeTurn: GameState, candidate: GameState, best: GameState,
      bestRank: nat, cards: seq<CardBehavior>, horizon: nat)
      returns (phaseEnd: GameState, rank: nat)
    requires |candidate.hand| == |candidate.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |candidate.hand|
    ensures phaseEnd == best || phaseEnd == candidate
  {
    var score := LethalRank(beforeTurn, candidate, cards, horizon);
    phaseEnd, rank := best, bestRank;
    if score < bestRank {
      phaseEnd, rank := candidate, score;
    }
  }

  // Follow the normal phase trajectory and test a different legal play, activation, or pass at
  // each decision. Keep the default result when a forecast cannot bring lethal forward.
  method {:isolate_assertions} PlanPhase(beforeTurn: GameState, state: GameState,
      cards: seq<CardBehavior>, horizon: nat) returns (best: GameState, first: PhaseMove)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures PhaseResult(state, best)
    ensures IsPhaseMove(state, first, |cards|)
  {
    var alternative := state;
    var firstNormal := PhaseMove(state, Pass);
    var firstAlternative := firstNormal;
    var bestRank := horizon + 1;
    var current := state;
    while true
      decreases ActionCount(current)
      invariant PhaseResult(state, current) && PhaseResult(state, alternative)
      invariant IsPhaseMove(state, firstNormal, |cards|) && IsPhaseMove(state, firstAlternative, |cards|)
    {
      var normal, action := NextPolicyAction(current, cards);
      if current == state {
        firstNormal := PhaseMove(normal, action);
      }
      if current.life > 0 && bestRank > 0 {
        if normal != current {
          var priorRank := bestRank;
          alternative, bestRank := CompareResult(beforeTurn, current, alternative, bestRank, cards, horizon);
          if bestRank < priorRank {
            firstAlternative := if current == state then PhaseMove(state, Pass) else firstNormal;
          }
        }
        for i: nat := 0 to |cards|
          invariant PhaseResult(state, alternative)
          invariant IsPhaseMove(state, firstAlternative, |cards|)
        {
          var card := cards[i];
          if bestRank > 0 && InPlayPhase(card, current) && card.canBePlayed(current) {
            var played := PlayCard(card, current);
            if played != normal {
              var candidate := ResolveCardBehaviors(played, cards);
              var priorRank := bestRank;
              alternative, bestRank := CompareResult(beforeTurn, candidate, alternative, bestRank, cards, horizon);
              if bestRank < priorRank {
                firstAlternative := if current == state then PhaseMove(played, Cast(i)) else firstNormal;
              }
            }
          }
          if bestRank > 0 && current.phase == SpellPhase {
            var activated := card.activate(current);
            if activated != current && activated != normal {
              var candidate := ResolveCardBehaviors(activated, cards);
              var priorRank := bestRank;
              alternative, bestRank := CompareResult(beforeTurn, candidate, alternative, bestRank, cards, horizon);
              if bestRank < priorRank {
                firstAlternative := if current == state then PhaseMove(activated, UseAbility(i)) else firstNormal;
              }
            }
          }
        }
      }
      if normal == current {
        break;
      }
      current := normal;
    }
    best, first := current, firstNormal;
    if bestRank <= horizon {
      var defaultRank := LethalRank(beforeTurn, current, cards, horizon);
      if bestRank < defaultRank {
        best, first := alternative, firstAlternative;
      }
    }
  }

  // Run a real turn using bounded forecasts. A zero horizon selects the original policy.
  method RunPlannedTurn(state: GameState, cards: seq<CardBehavior>, horizon: nat)
      returns (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    if horizon == 0 {
      next := RunTurn(state, cards);
      return;
    }
    var land, _ := PlanPhase(state, StartTurn(state, cards), cards, horizon);
    next := FinishLandPhase(state, land, cards);
    if next.life > 0 {
      var resolved, _ := PlanPhase(state, next, cards, horizon);
      next := resolved;
    }
  }
}
