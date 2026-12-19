include "MatchSpells.dfy"
include "MatchCombat.dfy"

module MatchPlay {
  import opened Decks
  import opened TurnEngine
  import opened Lookahead
  import MatchCombat
  import opened MatchSpells
  import Utilities = TargetUtilities

  datatype Side = A | B

  datatype Player = Player(hand: seq<nat>, permanents: seq<nat>, library: Deck, life: nat, turn: nat, tapped: seq<nat>, readyMana: nat)
  datatype MatchState = MatchState(a: Player, b: Player, active: Side, skipDraw: bool)
  datatype MatchStep = Continues(state: MatchState) | Won(winner: Side)

  // Ordinary matches store only the two relevant card coordinates. The layer
  // supplies each library's total size, so its creature count is implicit.
  // Bounded ordinary matches use native arithmetic for their state coordinates.
  // Exact deal weights remain arbitrary precision.
  newtype {:nativeType "ulong"} OrdinaryCount = n: nat | n <= 18446744073709551615
  // Two values within the 32-bit bound can be multiplied in a 64-bit count.
  const OrdinaryLimit: nat := 4294967295
  datatype OrdinaryPosition = OrdinaryPosition(libraryLands: OrdinaryCount, handLands: OrdinaryCount,
    handCreatures: OrdinaryCount, lands: OrdinaryCount, creatures: OrdinaryCount, life: OrdinaryCount)
  datatype OrdinaryMatchKey = OrdinaryMatchKey(position: OrdinaryPosition,
    defender: OrdinaryPosition, tappedDefender: OrdinaryCount)
  datatype LayerKey = FullKey(full: MatchKey) | OrdinaryKey(ordinary: OrdinaryMatchKey)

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
    var player := Player(position.hand, position.permanents, position.library, position.life, position.turn, untapped, 0);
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

  // Move a chosen opening hand from the deck to a new player seat.
  method OpenPlayer(deck: Deck, hand: Hand, life: nat) returns (player: Player)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures PlayerWidth(player, |deck.counts|)
    ensures player.hand == hand.counts && player.life == life && player.turn == 0
    ensures forall i | 0 <= i < |deck.counts| ::
      player.library.counts[i] + hand.counts[i] == deck.counts[i]
  {
    var library := RemoveOpeningHand(deck, hand);
    var empty := ZeroCounts(|deck.counts|);
    player := Player(hand.counts, empty, library, life, 0, empty, 0);
  }

  // Run one turn of the match. The opening player skips the draw. A later failed draw loses
  // immediately. A successful last draw still allows its owner to play the whole turn.
  method {:isolate_assertions} TakeMatchTurn(state: MatchState, cards: seq<CardBehavior>,
      draw: CardIndex, lookahead: nat) returns (step: MatchStep)
    requires PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0)
    ensures step.Continues? ==> PlayerWidth(step.state.a, |cards|) && PlayerWidth(step.state.b, |cards|)
    ensures step.Continues? ==> step.state.active == Opponent(state.active) && !step.state.skipDraw
    ensures !state.skipDraw && DeckSize(Seat(state, state.active).library) == 0 ==>
      step == Won(Opponent(state.active))
    ensures step.Continues? ==>
      Seat(step.state, Opponent(state.active)).library == Seat(state, Opponent(state.active)).library
    ensures step.Continues? ==>
      DeckSize(Seat(step.state, state.active).library) + (if state.skipDraw then 0 else 1) ==
        DeckSize(Seat(state, state.active).library)
  {
    var active := Position(Seat(state, state.active));
    var defending := Seat(state, Opponent(state.active));
    var turn := GameState(active.hand, active.permanents, 0, defending.life, active.turn, 0, SpellPhase);
    var library := active.library;
    if !state.skipDraw {
      if DeckSize(library) == 0 {
        return Won(Opponent(state.active));
      }
      var drew: bool;
      library, drew := DrawCard(library, draw);
      assert drew;
      turn := AddDrawnCardToHand(turn, cards, draw);
    }

    var horizon := Utilities.Min(lookahead, DeckSize(library)) as nat;
    var land := StartTurn(turn, cards);
    if horizon == 0 {
      land := ResolveCardBehaviors(land, cards);
    } else {
      var resolved, _ := PlanPhase(turn, land, cards, horizon);
      land := resolved;
    }
    if land.life == 0 {
      return Won(state.active);
    }
    var reply := GameState(defending.hand, defending.permanents, defending.readyMana,
      active.life, defending.turn, 0, SpellPhase);
    var defender := SpellSide(reply, defending.tapped, defending.readyMana);
    var battlefield := land.permanents;
    if CombatDamage(turn, cards, 0) > 0 && HasReply(defender.game.hand, cards) {
      var threat := Defense(land.permanents, ZeroCounts(|cards|));
      var response, target := Reply(defender, threat, cards);
      defender := response;
      if defender.game.life == 0 {
        return Won(Opponent(state.active));
      }
      battlefield := RemoveTarget(threat, target).permanents;
    }
    var combat := MatchCombat.Fight(turn.permanents, battlefield,
      defender.game.permanents, defender.tapped, cards);
    var spells := land.(permanents := combat.attacking,
      life := Utilities.Max(0, land.life - combat.damage) as nat, phase := SpellPhase);
    if spells.life == 0 {
      return Won(state.active);
    }
    defender := defender.(game := defender.game.(
      permanents := combat.defending, mana := defender.readyMana));
    var played, defense := ResolveMatchSpells(turn, SpellSide(spells, combat.tapped, spells.mana),
      defender, cards, horizon);
    if defense.game.life == 0 {
      return Won(Opponent(state.active));
    }
    if played.game.life == 0 {
      return Won(state.active);
    }
    var updated := WithSeat(state, state.active,
      Player(played.game.hand, played.game.permanents, library, defense.game.life,
        played.game.turn, played.tapped, played.readyMana));
    updated := WithSeat(updated, Opponent(state.active),
      defending.(hand := defense.game.hand, permanents := defense.game.permanents,
        tapped := defense.tapped, life := played.game.life, readyMana := defense.readyMana));
    step := Continues(updated.(active := Opponent(state.active), skipDraw := false));
  }
}
