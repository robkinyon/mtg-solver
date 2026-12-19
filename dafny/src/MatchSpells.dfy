include "Lookahead.dfy"

module MatchSpells {
  import opened TurnEngine
  import opened Lookahead
  import Utilities = TargetUtilities
  import Decks

  datatype Defense = Defense(permanents: seq<nat>, tapped: seq<nat>)

  // Find the strongest creature one damaging instant can remove. Ties follow catalog order.
  method {:isolate_assertions} TargetCreature(board: Defense, cards: seq<CardBehavior>, damage: nat)
      returns (target: nat)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures target <= |cards|
    ensures target < |cards| ==> board.permanents[target] > 0
  {
    target := |cards|;
    var power: nat := 0;
    for i: nat := 0 to |cards|
      invariant target <= |cards|
      invariant target < |cards| ==> board.permanents[target] > 0
    {
      var card := cards[i];
      if board.permanents[i] > 0 && 0 < card.toughness() <= damage &&
        (target == |cards| || card.power() > power) {
        target, power := i, card.power();
      }
    }
  }

  // A nonlethal damaging instant can target a creature rather than its owner.
  function CanTargetCreature(move: PhaseMove, cards: seq<CardBehavior>): bool
    requires !move.action.Pass? ==> move.action.index < |cards|
  {
    move.action.Cast? && move.next.life > 0 &&
      cards[move.action.index].cardType() == Instant && cards[move.action.index].damage() > 0
  }

  // Redirect the already-paid instant from the player to a creature when it can remove one.
  // Immediate lethal damage on the player takes precedence.
  method {:isolate_assertions} ApplySpellTarget(before: GameState, move: PhaseMove,
      board: Defense, cards: seq<CardBehavior>) returns (after: GameState, defense: Defense)
    requires IsPhaseMove(before, move, |cards|)
    requires |board.permanents| == |board.tapped| == |cards|
    ensures PhaseResult(before, after)
    ensures !move.action.Pass? ==> ActionCount(after) < ActionCount(before)
    ensures |defense.permanents| == |defense.tapped| == |cards|
  {
    after, defense := move.next, board;
    if CanTargetCreature(move, cards) {
      var target := TargetCreature(board, cards, cards[move.action.index].damage());
      if target < |cards| {
        defense := RemoveTarget(board, target);
        after := after.(life := before.life);
      }
    }
  }

  datatype SpellSide = SpellSide(game: GameState, tapped: seq<nat>, readyMana: nat)

  // Keep track of unspent permanent mana. A one-shot activation supplies temporary mana,
  // which pays costs before the player taps any remaining permanent sources.
  function AfterMove(side: SpellSide, move: PhaseMove): SpellSide
  {
    var added: nat := if move.action.Cast? && move.next.mana > side.game.mana
      then (move.next.mana - side.game.mana) as nat else 0;
    side.(game := move.next, readyMana := Utilities.Min(side.readyMana + added, move.next.mana) as nat)
  }

  // Remove a creature by catalog index, preferring an untapped copy if both kinds exist.
  function RemoveTarget(board: Defense, target: nat): (next: Defense)
    requires |board.permanents| == |board.tapped|
    ensures |next.permanents| == |next.tapped| == |board.permanents|
    ensures SumCounts(next.permanents) <= SumCounts(board.permanents)
  {
    if target >= |board.permanents| || board.permanents[target] == 0 then board else
      var left := (board.permanents[target] - 1) as nat;
      Decks.SumCountsUpdate(board.permanents, 0, target, left);
      Defense(board.permanents[target := left],
        board.tapped[target := Utilities.Min(board.tapped[target], left) as nat])
  }

  // A player may use one available mana ability to pay for an instant reply.
  method {:isolate_assertions} FundReply(side: SpellSide, card: CardBehavior,
      cards: seq<CardBehavior>) returns (funded: SpellSide)
    ensures PhaseResult(side.game, funded.game)
    ensures |funded.tapped| == |side.tapped|
  {
    funded := side;
    if !card.canBePlayed(side.game) {
      for i: nat := 0 to |cards| {
        var charged := cards[i].activate(side.game);
        if charged.mana > side.game.mana && card.canBePlayed(charged) {
          return side.(game := charged);
        }
      }
    }
  }

  // A reply is possible only when the defending hand contains a damaging instant.
  function HasReply(hand: seq<nat>, cards: seq<CardBehavior>): bool
    requires |hand| == |cards|
  {
    exists i: nat | i < |cards| :: hand[i] > 0 && cards[i].cardType() == Instant && cards[i].damage() > 0
  }

  // Before the active spell resolves, the other player can cast one damaging instant.
  // The reply aims for a lethal player hit or removes the strongest creature it can kill.
  method {:isolate_assertions} Reply(side: SpellSide, threat: Defense, cards: seq<CardBehavior>)
      returns (after: SpellSide, target: nat)
    requires |side.game.hand| == |side.game.permanents| == |side.tapped| == |cards|
    requires |threat.permanents| == |threat.tapped| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires side.game.phase == SpellPhase
    ensures PhaseResult(side.game, after.game)
    ensures |after.tapped| == |cards|
    ensures target <= |cards|
    ensures !HasReply(side.game.hand, cards) ==> after == side && target == |cards|
  {
    after, target := side, |cards|;
    if side.game.life > 0 {
      for i: nat := 0 to |cards| {
        var card := cards[i];
        if side.game.hand[i] > 0 && card.cardType() == Instant && card.damage() > 0 {
          assert HasReply(side.game.hand, cards);
          var victim := |cards|;
          if card.damage() < side.game.life {
            victim := TargetCreature(threat, cards, card.damage());
          }
          if victim < |cards| || card.damage() >= side.game.life {
            var funded := FundReply(side, card, cards);
            if card.canBePlayed(funded.game) {
              var paid := PlayCard(card, funded.game);
              after := AfterMove(funded, PhaseMove(paid, Cast(i)));
              if victim < |cards| {
                after := after.(game := paid.(life := side.game.life));
              }
              return after, victim;
            }
          }
        }
      }
    }
  }

  // Resolve one decision at a time, applying a defensive reply before each active cast.
  method {:isolate_assertions} ResolveMatchSpells(priorTurn: GameState, start: SpellSide,
      defender: SpellSide, cards: seq<CardBehavior>, horizon: nat)
      returns (after: SpellSide, defense: SpellSide)
    requires |start.game.hand| == |start.game.permanents| == |start.tapped| == |cards|
    requires |defender.game.hand| == |defender.game.permanents| == |defender.tapped| == |cards|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires start.game.phase == SpellPhase && defender.game.phase == SpellPhase
    ensures PhaseResult(start.game, after.game) && PhaseResult(defender.game, defense.game)
    ensures |after.tapped| == |defense.tapped| == |cards|
  {
    after, defense := start, defender;
    var mayReply := HasReply(defender.game.hand, cards);
    while after.game.life > 0 && defense.game.life > 0
      decreases ActionCount(after.game)
      invariant PhaseResult(start.game, after.game) && PhaseResult(defender.game, defense.game)
      invariant |after.tapped| == |defense.tapped| == |cards|
      invariant mayReply == HasReply(defense.game.hand, cards)
    {
      var move: PhaseMove;
      if horizon == 0 {
        var normal, action := NextPolicyAction(after.game, cards);
        move := PhaseMove(normal, action);
      } else {
        var _, planned := PlanPhase(priorTurn, after.game, cards, horizon);
        move := planned;
      }
      if move.action.Pass? {
        break;
      }

      var hit := |cards|;
      if move.action.Cast? && mayReply {
        var reply, victim := Reply(defense, Defense(after.game.permanents, after.tapped), cards);
        defense, hit := reply, victim;
        mayReply := HasReply(defense.game.hand, cards);
        if defense.game.life == 0 {
          break;
        }
      }

      var played := move.next;
      if CanTargetCreature(move, cards) {
        var opposing;
        played, opposing := ApplySpellTarget(after.game, move,
          Defense(defense.game.permanents, defense.tapped), cards);
        defense := defense.(game := defense.game.(permanents := opposing.permanents),
          tapped := opposing.tapped);
      }
      after := AfterMove(after, PhaseMove(played, move.action));
      if hit < |cards| {
        var own := RemoveTarget(Defense(played.permanents, after.tapped), hit);
        after := after.(game := played.(permanents := own.permanents), tapped := own.tapped);
      }
    }
  }
}
