include "MatchAnalysis.dfy"
include "ParallelMap.dfy"
include "Shuffle.dfy"
include "DealAnalysis.dfy"

// Sampled games for estimating win rates. Each game is one deal the exact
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
  import GoldfishGame
  import DealAnalysis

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

  // Play to the end, drawing each library from the front of its order.
  // Outcome 0 is a win for A and outcome 1 a win for B.
  function Winner(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>): (outcome: nat)
    requires MatchGame.Valid(r, key)
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures outcome < 2
    decreases MatchGame.Rank(r, key)
  {
    var order := if key.active == A then a else b;
    var draws := !key.skipDraw && |order| > 0;
    if draws then
      TakeFront(order, key.position.library);
      match MatchGame.Turn(r, key, order[0])
      case Done(outcome, _) => outcome
      case Pending(next) =>
        Winner(r, next, if key.active == A then order[1..] else a, if key.active == B then order[1..] else b)
    else
      match MatchGame.Turn(r, key, 0)
      case Done(outcome, _) => outcome
      case Pending(next) => Winner(r, next, a, b)
  }

  // Deal both opening hands from their libraries' orders and play the game.
  function PlayDeal(r: MatchGame.Rules, a: Deck, b: Deck, requestedOpening: nat, life: nat, first: Side,
      aOrder: seq<CardIndex>, bOrder: seq<CardIndex>): (outcome: nat)
    requires |a.counts| == |r.cards| == |b.counts| && Arranges(aOrder, a) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    ensures outcome < 2
  {
    var (aOpening, aRest) := DealHand(Deal.Undealt(a), aOrder, OpeningDraw(a, requestedOpening));
    var (bOpening, bRest) := DealHand(Deal.Undealt(b), bOrder, OpeningDraw(b, requestedOpening));
    Winner(r, MatchAnalysis.OpeningKey(r.untapped, aOpening, bOpening, first, life), aRest, bRest)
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
    var r := MatchGame.Rules(cards, seats, ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    var games: seq<nat> := seq(count, i requires 0 <= i => from + i);
    winners := ParallelMap.Map(
      (game: nat) requires game < 0x1_0000_0000 =>
        PlayDeal(r, a, b, requestedOpening, life, if game % 2 == 0 then A else B,
          Order(a, seed, 2 * game), Order(b, seed, 2 * game + 1)),
      games);
  }

  // Play one deck from the front of its order against a passive opponent. The
  // outcome is the winning turn, or one past the last turn for exhaustion.
  function PlayOut(r: GoldfishGame.Rules, s: GoldfishGame.State, order: seq<CardIndex>): (outcome: nat)
    requires GoldfishGame.Valid(r, s) && Arranges(order, Deck(s.remaining))
    ensures outcome <= r.lastTurn + 1
    decreases |order|
  {
    if GoldfishGame.Finished(s) then
      if s.game.life == 0 then s.game.turn else r.lastTurn + 1
    else
      TakeFront(order, Deck(s.remaining));
      PlayOut(r, GoldfishGame.Successor(r, s, order[0]), order[1..])
  }

  // Outcomes of consecutive sampled games of one deck alone.
  method PlayGoldfish(deck: Deck, requestedOpening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      strategy: TurnEngine.Strategy, lookahead: nat, seed: nat, from: nat, count: nat) returns (outcomes: seq<nat>)
    requires |deck.counts| == |cards|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |outcomes| == count && forall outcome <- outcomes :: outcome <= DeckSize(deck) + 2
  {
    var draw := OpeningDraw(deck, requestedOpening);
    var r := GoldfishGame.Rules(cards, strategy, lookahead, DeckSize(deck) + 1,
      Factorials(DeckSize(deck) - draw));
    var games: seq<nat> := seq(count, i requires 0 <= i => from + i);
    outcomes := ParallelMap.Map(
      (game: nat) requires game < 0x1_0000_0000 => SampledOutcome(r, deck, draw, life, seed, game),
      games);
  }

  function SampledOutcome(r: GoldfishGame.Rules, deck: Deck, draw: nat, life: nat, seed: nat,
      game: nat): (outcome: nat)
    requires |deck.counts| == |r.cards| && draw <= DeckSize(deck)
    requires r.lastTurn == DeckSize(deck) + 1 && r.factorials == Factorials(DeckSize(deck) - draw)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    ensures outcome <= DeckSize(deck) + 2
  {
    var (opening, rest) := DealHand(Deal.Undealt(deck), Order(deck, seed, game), draw);
    ListedRest(opening.library, rest);
    PlayOut(r, DealAnalysis.Join(r, life)(opening), rest)
  }

  // An order of a library is as long as the library is large.
  lemma ListedRest(library: Deck, order: seq<CardIndex>)
    requires Arranges(order, library)
    ensures |order| == DeckSize(library)
  {}
}
