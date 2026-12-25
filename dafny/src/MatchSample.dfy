include "MatchAnalysis.dfy"
include "ParallelMap.dfy"
include "Shuffle.dfy"

// Sampled games for estimating match win rates. Each game is one deal the exact
// solver counts, played through the same turn transition. Drawing the front card
// of a uniformly shuffled library takes each card type with probability
// proportional to its remaining copies, which are the solver's draw weights.
module MatchSample {
  import opened Decks
  import opened MatchPlay
  import opened Shuffle
  import opened Combinatorics
  import Deal
  import MatchGame
  import MatchAnalysis
  import ParallelMap
  import TurnEngine

  lemma TakeFront(order: seq<CardIndex>, library: Deck)
    requires Arranges(order, library) && |order| > 0
    ensures order[0] < |library.counts| && library.counts[order[0]] > 0
    ensures Arranges(order[1..], RemoveAvailableCard(library, order[0]))
  {
    assert order == [order[0]] + order[1..];
    assert multiset(order)[order[0]] > 0;
  }

  // Move the first cards of an order into the hand, one draw at a time.
  function DealHand(dealt: Deal.Opening, order: seq<CardIndex>, draws: nat): (result: (Deal.Opening, seq<CardIndex>))
    requires |dealt.hand| == |dealt.library.counts| && Arranges(order, dealt.library) && draws <= |order|
    ensures |result.0.hand| == |result.0.library.counts| == |dealt.library.counts|
    ensures Arranges(result.1, result.0.library) && |result.1| + draws == |order|
    decreases draws
  {
    if draws == 0 then (dealt, order) else
      TakeFront(order, dealt.library);
      var card := order[0];
      DealHand(Deal.Opening(dealt.hand[card := dealt.hand[card] + 1], RemoveAvailableCard(dealt.library, card)),
        order[1..], draws - 1)
  }

  function Library(key: MatchKey, side: Side): Deck
  {
    if side == key.active then key.position.library else key.defender.library
  }

  // A search shuffles what is left of the library with a stream of its own, told
  // apart by the deck's own stream and the number of cards left.
  function Reshuffled(library: Deck, seed: nat, stream: nat): (order: seq<CardIndex>)
    requires seed < 0x1_0000_0000_0000_0000 && stream < 0x2_0000_0000
    ensures Arranges(order, library)
  {
    Order(library, seed, stream + 0x2_0000_0000 * (1 + DeckSize(library) % 0x4000_0000))
  }

  // Play to the end, drawing each library from the front of its order.
  // Outcome 0 is a win for A and outcome 1 a win for B.
  function Winner(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>,
      seed: nat, game: nat): (outcome: nat)
    requires MatchGame.Valid(r, key)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures outcome < 2
    decreases MatchGame.Rank(r, key)
  {
    var order := if key.active == A then a else b;
    var draws := !key.skipDraw && |order| > 0;
    var other := if key.active == A then b else a;
    if key.milling > 0 && |other| > 0 then
      TakeFront(other, key.defender.library);
      var next := MatchGame.Milled(r, key, other[0]).state;
      Winner(r, next, if key.active == B then other[1..] else a, if key.active == A then other[1..] else b,
        seed, game)
    else if MatchGame.Searching(r, key) then
      var next := MatchGame.Searched(r, key).state;
      var shuffled := Reshuffled(next.position.library, seed, 2 * game + (if key.active == A then 0 else 1));
      Winner(r, next, if key.active == A then shuffled else a, if key.active == B then shuffled else b, seed, game)
    else if key.owed > 0 && |order| > 0 then
      TakeFront(order, key.position.library);
      var next := MatchGame.Owed(r, key, order[0]).state;
      Winner(r, next, if key.active == A then order[1..] else a, if key.active == B then order[1..] else b,
          seed, game)
    else if draws then
      TakeFront(order, key.position.library);
      match MatchGame.Turn(r, key, order[0])
      case Done(outcome, _) => outcome
      case Pending(next) =>
        Winner(r, next, if key.active == A then order[1..] else a, if key.active == B then order[1..] else b,
          seed, game)
    else
      match MatchGame.Turn(r, key, 0)
      case Done(outcome, _) => outcome
      case Pending(next) => Winner(r, next, a, b, seed, game)
  }

  // Deal both opening hands from their libraries' orders and play the game.
  function PlayDeal(r: MatchGame.Rules, a: Deck, b: Deck, requestedOpening: nat, life: nat, first: Side,
      aOrder: seq<CardIndex>, bOrder: seq<CardIndex>, seed: nat, game: nat): (outcome: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires |a.counts| == |r.cards| == |b.counts| && Arranges(aOrder, a) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    ensures outcome < 2
  {
    var (aOpening, aRest) := DealHand(Deal.Undealt(a), aOrder, OpeningDraw(a, requestedOpening));
    var (bOpening, bRest) := DealHand(Deal.Undealt(b), bOrder, OpeningDraw(b, requestedOpening));
    Winner(r, MatchAnalysis.OpeningKey(r.untapped, aOpening, bOpening, first, life), aRest, bRest, seed, game)
  }

  // Winners of consecutive sampled games. Even games have A on the play and odd
  // games B. Each game shuffles both decks from its own streams, so a result
  // depends only on the seed and the game's number.
  method PlayGames(a: Deck, b: Deck, requestedOpening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, seed: nat, from: nat, count: nat) returns (winners: seq<nat>)
    requires |a.counts| == |cards| == |b.counts|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |winners| == count && forall winner <- winners :: winner < 2
  {
    var r := MatchGame.Rules(cards, seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts)), ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    var games: seq<nat> := seq(count, i requires 0 <= i => from + i);
    winners := ParallelMap.Map(
      (game: nat) requires game < 0x1_0000_0000 =>
        PlayDeal(MatchGame.Unshared(r), a, b, requestedOpening, life, if game % 2 == 0 then A else B,
          Order(a, seed, 2 * game), Order(b, seed, 2 * game + 1), seed, game),
      games);
  }
}
