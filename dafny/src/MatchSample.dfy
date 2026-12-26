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
  import OpeningTurn

  lemma TakeFront(order: seq<CardIndex>, library: Deck)
    requires Arranges(order, library) && |order| > 0
    ensures order[0] < |library.counts| && library.counts[order[0]] > 0
    ensures Arranges(order[1..], RemoveAvailableCard(library, order[0]))
  {
    assert order == [order[0]] + order[1..];
    assert multiset(order)[order[0]] > 0;
  }

  function Copies(card: CardIndex, count: nat): (cards: seq<CardIndex>)
    ensures |cards| == count && multiset(cards) == multiset{}[card := count]
  {
    if count == 0 then [] else [card] + Copies(card, count - 1)
  }

  // The cards of a deck in index order, which is the catalog's priority order.
  function Listed(counts: seq<nat>, from: nat := 0): (cards: seq<CardIndex>)
    requires from <= |counts|
    ensures |cards| == SumCounts(counts, from)
    ensures forall card: nat :: multiset(cards)[card] == if from <= card < |counts| then counts[card] else 0
    decreases |counts| - from
  {
    if from == |counts| then [] else Copies(from, counts[from]) + Listed(counts, from + 1)
  }

  // A shuffle of one deck.
  function Order(deck: Deck, seed: nat, stream: nat): (order: seq<CardIndex>)
    requires seed < 0x1_0000_0000_0000_0000 && stream < 0x1_0000_0000_0000_0000
    ensures Arranges(order, deck)
  {
    var cards := Listed(deck.counts);
    var order := Shuffled(cards, seed, stream);
    assert |order| == |multiset(order)| == |multiset(cards)| == |cards|;
    order
  }

  // A shuffle to compare with `other`: the cards both decks hold are listed
  // first and the rest last, so equally large decks draw every shared card in
  // the same places. With `other` equal to `deck` this is Order.
  function PairedOrder(deck: Deck, other: Deck, seed: nat, stream: nat): (order: seq<CardIndex>)
    requires |deck.counts| == |other.counts|
    requires seed < 0x1_0000_0000_0000_0000 && stream < 0x1_0000_0000_0000_0000
    ensures Arranges(order, deck)
  {
    var shared := seq(|deck.counts|, i requires 0 <= i < |deck.counts| =>
      Utilities.Min(deck.counts[i], other.counts[i]) as nat);
    var own := seq(|deck.counts|, i requires 0 <= i < |deck.counts| => deck.counts[i] - shared[i]);
    var cards := Listed(shared) + Listed(own);
    var order := Shuffled(cards, seed, stream);
    assert |order| == |multiset(order)| == |multiset(cards)| == |cards|;
    SumCountsAdd(deck.counts, shared, own, 0);
    order
  }

  // Move the first cards of an order into the hand, one draw at a time.
  opaque function DealHand(dealt: Deal.Opening, order: seq<CardIndex>, draws: nat): (result: (Deal.Opening, seq<CardIndex>))
    requires |dealt.hand| == |dealt.library.counts| && Arranges(order, dealt.library) && draws <= |order|
    ensures |result.0.hand| == |result.0.library.counts| == |dealt.library.counts|
    ensures Arranges(result.1, result.0.library) && |result.1| + draws == |order|
    ensures result.1 == order[draws..]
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

  // Whether this turn boundary depends on everything A has left: a search by A,
  // or a turn of A's when A's decklist is read to tell the graveyard.
  predicate ReadsAllOfA(r: MatchGame.Rules, key: MatchKey)
  {
    key.active == A && (r.seats.aList != [] || (SumCounts(key.position.library.counts,0) > 1 &&
      TurnEngine.SearchLand(key.position.permanents, r.cards, 0) < |r.cards|))
  }

  // What one step of play leaves: the winner, or the next turn boundary with what
  // remains of each order. Either way, `a` is what remains of A's.
  datatype Progress = Over(winner: nat, a: seq<CardIndex>) | More(next: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>)

  // Mill, search, draw an owed card, or play a turn, drawing from the front of an order.
  opaque function Advance(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>,
      seed: nat, game: nat): (step: Progress)
    requires MatchGame.Valid(r, key)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures |step.a| <= |a|
    ensures step.Over? ==> step.winner < 2
    ensures step.More? ==> MatchGame.Valid(r, step.next) && MatchGame.Rank(r, step.next) < MatchGame.Rank(r, key)
    ensures step.More? ==> Arranges(step.a, Library(step.next, A)) && Arranges(step.b, Library(step.next, B))
  {
    var order := if key.active == A then a else b;
    var draws := !key.skipDraw && |order| > 0;
    var victim := if key.active == A then b else a;
    if key.milling > 0 && |victim| > 0 then
      TakeFront(victim, key.defender.library);
      var next := MatchGame.Milled(r, key, victim[0]).state;
      More(next, if key.active == B then victim[1..] else a, if key.active == A then victim[1..] else b)
    else if MatchGame.Searching(r, key) then
      var next := MatchGame.Searched(r, key).state;
      var shuffled := Reshuffled(next.position.library, seed, 2 * game + (if key.active == A then 0 else 1));
      More(next, if key.active == A then shuffled else a, if key.active == B then shuffled else b)
    else if key.owed > 0 && |order| > 0 then
      TakeFront(order, key.position.library);
      var next := MatchGame.Owed(r, key, order[0]).state;
      More(next, if key.active == A then order[1..] else a, if key.active == B then order[1..] else b)
    else if draws then
      TakeFront(order, key.position.library);
      var rest := if key.active == A then order[1..] else a;
      match MatchGame.Turn(r, key, order[0])
      case Done(outcome, _) => Over(outcome, rest)
      case Pending(next) => More(next, rest, if key.active == B then order[1..] else b)
    else
      match MatchGame.Turn(r, key, 0)
      case Done(outcome, _) => Over(outcome, a)
      case Pending(next) => More(next, a, b)
  }

  // Play to the end. Outcome 0 is a win for A and outcome 1 a win for B. Also
  // returns how many cards of A's order were never read: none once A has a land
  // to search with, as whether it finds one, and the shuffle after, depend on
  // the whole library, and none if a card of A's reads its graveyard.
  opaque function Winner(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>,
      seed: nat, game: nat): (end: (nat, nat))
    requires MatchGame.Valid(r, key)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures end.0 < 2 && end.1 <= |a|
    ensures ReadsAllOfA(r, key) ==> end.1 == 0
    decreases MatchGame.Rank(r, key)
  {
    var step := Advance(r, key, a, b, seed, game);
    var end := match step
      case Over(winner, rest) => (winner, |rest|)
      case More(next, restA, restB) => Winner(r, next, restA, restB, seed, game);
    (end.0, if ReadsAllOfA(r, key) then 0 else end.1)
  }

  // Deal both opening hands from their libraries' orders and play the game.
  // Also returns how many cards A drew, from the front of its order.
  function PlayDeal(r: MatchGame.Rules, a: Deck, b: Deck, requestedOpening: nat, life: nat, first: Side,
      aOrder: seq<CardIndex>, bOrder: seq<CardIndex>, seed: nat, game: nat): (end: (nat, nat))
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires |a.counts| == |r.cards| == |b.counts| && Arranges(aOrder, a) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    ensures end.0 < 2 && end.1 <= |aOrder|
  {
    var (aOpening, aRest) := DealHand(Deal.Undealt(a), aOrder, OpeningDraw(a, requestedOpening));
    var (bOpening, bRest) := DealHand(Deal.Undealt(b), bOrder, OpeningDraw(b, requestedOpening));
    var (winner, left) := Winner(r, MatchAnalysis.OpeningKey(r.untapped, aOpening, bOpening, first, life), aRest, bRest, seed, game);
    (winner, |aOrder| - left)
  }

  // The key with A's library replaced.
  function WithLibrary(key: MatchKey, library: Deck): MatchKey
  {
    if key.active == A then key.(position := key.position.(library := library))
    else key.(defender := key.defender.(library := library))
  }

  // A turn reads nothing of a library but its size and the card drawn, unless a
  // decklist tells the graveyard from it.
  lemma TurnIgnoresLibrary(r: MatchGame.Rules, key: MatchKey, library: Deck, draw: nat)
    requires MatchGame.Valid(r, key) && MatchGame.Valid(r, WithLibrary(key, library))
    requires DeckSize(library) == DeckSize(Library(key, A))
    requires key.active == A ==> r.seats.aList == []
    requires key.skipDraw || DeckSize(key.position.library) == 0 ||
      (draw < |r.cards| && key.position.library.counts[draw] > 0 &&
       (key.active == A ==> library.counts[draw] > 0))
    ensures var step := MatchGame.Turn(r, key, draw);
      var other := MatchGame.Turn(r, WithLibrary(key, library), draw);
      match step
      case Done(outcome, _) => other.Done? && other.outcome == outcome
      case Pending(next) => other == MatchGame.Pending(WithLibrary(next,
        if key.active == A && !key.skipDraw && DeckSize(library) > 0
        then RemoveAvailableCard(library, draw) else library))
  {
    var state := RestoreMatchKey(key, r.untapped);
    var other := RestoreMatchKey(WithLibrary(key, library), r.untapped);
    assert other == WithSeat(state, A, Seat(state, A).(library := library));
    assert HideLibraries(other) == HideLibraries(state);
    reveal TakeMatchTurn();
  }

  // `swapped` is `step` played with A's other library, of which `after` is left:
  // both took the same number of cards from the front of their orders.
  ghost predicate SameStep(r: MatchGame.Rules, step: Progress, swapped: Progress, a: seq<CardIndex>,
      other: seq<CardIndex>, after: Deck)
    requires |other| == |a| && |step.a| <= |a|
  {
    var used := |a| - |step.a|;
    step.a == a[used..] && swapped.a == other[used..] &&
    match step
    case Over(winner, _) => swapped == Over(winner, other[used..])
    case More(next, _, restB) =>
      swapped == More(WithLibrary(next, after), other[used..], restB) &&
      |after.counts| == |r.cards| && Arranges(other[used..], after) &&
      MatchGame.Valid(r, WithLibrary(next, after))
  }

  lemma MillIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
      returns (after: Deck)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires !ReadsAllOfA(r, key)
    requires key.milling > 0 && |if key.active == A then b else a| > 0
    requires var used := |a| - |Advance(r, key, a, b, seed, game).a|; a[..used] == other[..used]
    ensures SameStep(r, Advance(r, key, a, b, seed, game),
      Advance(r, WithLibrary(key, library), other, b, seed, game), a, other, after)
  {
    hide *;
    reveal Advance, SameStep, Library, WithLibrary, DeckSize, TurnEngine.SumCounts, MatchGame.Valid,
      MatchGame.Milled, MatchPlay.PlayerWidth,
      RemoveAvailableCard;
    assert DeckSize(library) == DeckSize(Library(key, A)) by {
      reveal Arranges;
    }
    var victim := if key.active == A then b else a;
    var swapped := WithLibrary(key, library);
    after := library;
    TakeFront(victim, key.defender.library);
    var card := victim[0];
    var next := MatchGame.Milled(r, key, card).state;
    if key.active == B {
      assert a[..1][0] == other[..1][0];
      TakeFront(other, library);
      after := RemoveAvailableCard(library, card);
    }
    assert MatchGame.Milled(r, swapped, card).state == WithLibrary(next, after);
  }

  // Only B searches when A's library is not read, and B's is the same in both games.
  lemma SearchIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
      returns (after: Deck)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0)
    requires MatchGame.Searching(r, key)
    requires var used := |a| - |Advance(r, key, a, b, seed, game).a|; a[..used] == other[..used]
    ensures SameStep(r, Advance(r, key, a, b, seed, game),
      Advance(r, WithLibrary(key, library), other, b, seed, game), a, other, after)
  {
    reveal Advance();
    after := library;
    var next := MatchGame.Searched(r, key).state;
    assert key.active == B;
    assert MatchGame.Searching(r, WithLibrary(key, library));
    assert MatchGame.Searched(r, WithLibrary(key, library)).state == WithLibrary(next, library);
  }

  // Nor does it make a land search where none did.
  lemma SwapSearchesNone(r: MatchGame.Rules, key: MatchKey, library: Deck, a: seq<CardIndex>, other: seq<CardIndex>)
    requires Arranges(a, Library(key, A)) && Arranges(other, library) && |other| == |a|
    requires !ReadsAllOfA(r, key) && !MatchGame.Searching(r, key)
    ensures !MatchGame.Searching(r, WithLibrary(key, library))
  {
    assert DeckSize(library) == DeckSize(Library(key, A));
  }

  // An owed draw from the other library leaves the other library less that card.
  lemma OwedSwaps(r: MatchGame.Rules, key: MatchKey, library: Deck, card: nat)
    requires MatchGame.Valid(r, key) && MatchGame.Valid(r, WithLibrary(key, library))
    requires card < |r.cards| && key.owed > 0
    requires key.position.library.counts[card] > 0 && DeckSize(key.position.library) > 0
    requires key.active == A ==> |library.counts| == |r.cards| && library.counts[card] > 0
    requires WithLibrary(key, library).position.library.counts[card] > 0
    requires DeckSize(WithLibrary(key, library).position.library) > 0
    ensures MatchGame.Owed(r, WithLibrary(key, library), card).state ==
      WithLibrary(MatchGame.Owed(r, key, card).state,
        if key.active == A then RemoveAvailableCard(library, card) else library)
  {
  }

  lemma OwedIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
      returns (after: Deck)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0)
    requires !MatchGame.Searching(r, key) && key.owed > 0
    requires |if key.active == A then a else b| > 0
    requires var used := |a| - |Advance(r, key, a, b, seed, game).a|; a[..used] == other[..used]
    ensures SameStep(r, Advance(r, key, a, b, seed, game),
      Advance(r, WithLibrary(key, library), other, b, seed, game), a, other, after)
  {
    // The rest of the game's rules are costly to reason with.
    hide *;
    reveal Advance, SameStep, Library, WithLibrary, DeckSize, TurnEngine.SumCounts, MatchGame.Valid, MatchGame.Owed,
      RemoveAvailableCard;
    assert DeckSize(library) == DeckSize(Library(key, A)) by {
      reveal Arranges;
    }
    var order := if key.active == A then a else b;
    var swapped := WithLibrary(key, library);
    after := library;
    SwapSearchesNone(r, key, library, a, other);
    TakeFront(order, key.position.library);
    var card := order[0];
    var next := MatchGame.Owed(r, key, card).state;
    if key.active == A {
      assert a[..1][0] == other[..1][0];
      TakeFront(other, library);
      after := RemoveAvailableCard(library, card);
    }
    OwedSwaps(r, key, library, card);
  }

  lemma PlayedTurnIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
      returns (after: Deck)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0)
    requires !MatchGame.Searching(r, key) && !(key.owed > 0 && |if key.active == A then a else b| > 0)
    requires var used := |a| - |Advance(r, key, a, b, seed, game).a|; a[..used] == other[..used]
    ensures SameStep(r, Advance(r, key, a, b, seed, game),
      Advance(r, WithLibrary(key, library), other, b, seed, game), a, other, after)
  {
    // What a turn does is left to TurnIgnoresLibrary; the rest of the rules are
    // costly to reason with.
    hide *;
    reveal Advance, SameStep, Library, WithLibrary, ReadsAllOfA, DeckSize, MatchGame.Valid, MatchGame.Searching,
      MatchGame.Searcher, TurnEngine.Searches, TurnEngine.SumCounts, MatchPlay.PlayerWidth, RemoveAvailableCard;
    assert DeckSize(library) == DeckSize(Library(key, A)) && DeckSize(Library(key, A)) == |a| &&
      DeckSize(Library(key, B)) == |b| by {
      reveal Arranges;
    }
    var order := if key.active == A then a else b;
    var swapped := WithLibrary(key, library);
    after := library;
    assert !MatchGame.Searching(r, swapped);
    var card := 0;
    if !key.skipDraw && |order| > 0 {
      TakeFront(order, key.position.library);
      card := order[0];
      if key.active == A {
        assert a[..1][0] == other[..1][0];
        TakeFront(other, library);
        after := RemoveAvailableCard(library, card);
      }
    }
    TurnIgnoresLibrary(r, key, library, card);
  }

  // Whatever the next step of play is, it does not read A's undrawn cards.
  lemma StepIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
      returns (after: Deck)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires !ReadsAllOfA(r, key)
    requires var used := |a| - |Advance(r, key, a, b, seed, game).a|; a[..used] == other[..used]
    ensures SameStep(r, Advance(r, key, a, b, seed, game),
      Advance(r, WithLibrary(key, library), other, b, seed, game), a, other, after)
  {
    // Only which kind of step this is matters here.
    hide *;
    if key.milling > 0 && |if key.active == A then b else a| > 0 {
      after := MillIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else if MatchGame.Searching(r, key) {
      after := SearchIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else if key.owed > 0 && |if key.active == A then a else b| > 0 {
      after := OwedIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else {
      after := PlayedTurnIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    }
  }

  // The game ends as it does from where one step of play leaves it.
  lemma WinnerAdvances(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures var step := Advance(r, key, a, b, seed, game);
      var end := Winner(r, key, a, b, seed, game);
      var later := if step.Over? then (step.winner, |step.a|) else Winner(r, step.next, step.a, step.b, seed, game);
      end == (later.0, if ReadsAllOfA(r, key) then 0 else later.1)
  {
    reveal Winner();
  }

  // A library with the same order as A's is A's library.
  lemma SameOrderSameKey(r: MatchGame.Rules, key: MatchKey, library: Deck, a: seq<CardIndex>)
    requires MatchGame.Valid(r, key) && MatchGame.Valid(r, WithLibrary(key, library))
    requires Arranges(a, Library(key, A)) && Arranges(a, library) && |library.counts| == |r.cards|
    ensures WithLibrary(key, library) == key
  {
    reveal MatchGame.Valid();
    SameLibrary(a, Library(key, A), library);
  }

  // Another library of the same size leaves a search as dependent on it.
  lemma SwapReadsAlike(r: MatchGame.Rules, key: MatchKey, library: Deck, a: seq<CardIndex>, other: seq<CardIndex>)
    requires Arranges(a, Library(key, A)) && Arranges(other, library) && |other| == |a|
    ensures ReadsAllOfA(r, WithLibrary(key, library)) == ReadsAllOfA(r, key)
  {
    assert DeckSize(library) == DeckSize(Library(key, A));
  }

  // Two games that differ only in A's undrawn cards end the same way.
  lemma WinnerIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a|
    requires MatchGame.Valid(r, WithLibrary(key, library))
    requires var drawn := |a| - Winner(r, key, a, b, seed, game).1; a[..drawn] == other[..drawn]
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key)
  {
    // Nothing here needs the rules of the game, which are costly to reason with.
    hide *;
    reveal SameStep, Library, WithLibrary;
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    if ReadsAllOfA(r, key) {
      // Every card was read, so the two libraries are the same.
      assert a == a[..drawn] == other[..drawn] == other;
      SameOrderSameKey(r, key, library, a);
    } else {
      WinnerAdvances(r, key, a, b, seed, game);
      var step := Advance(r, key, a, b, seed, game);
      var used := |a| - |step.a|;
      assert used <= drawn;
      assert a[..used] == a[..drawn][..used] == other[..drawn][..used] == other[..used];
      var after := StepIgnoresUndrawn(r, key, library, a, other, b, seed, game);
      WinnerAdvances(r, WithLibrary(key, library), other, b, seed, game);
      SwapReadsAlike(r, key, library, a, other);
      if step.More? {
        var rest := other[used..];
        assert step.a[..drawn - used] == a[..drawn][used..];
        assert rest[..drawn - used] == other[..drawn][used..];
        WinnerIgnoresUndrawn(r, step.next, after, step.a, rest, step.b, seed, game);
      }
    }
  }

  // Only one library has a given order.
  lemma SameLibrary(order: seq<CardIndex>, one: Deck, other: Deck)
    requires Arranges(order, one) && Arranges(order, other) && |one.counts| == |other.counts|
    ensures one == other
  {
    assert forall card | 0 <= card < |one.counts| :: one.counts[card] == multiset(order)[card] == other.counts[card];
  }

  lemma {:isolate_assertions} SameHand(dealt: Deal.Opening, library: Deck, order: seq<CardIndex>, other: seq<CardIndex>, draws: nat)
    requires |dealt.hand| == |dealt.library.counts| == |library.counts|
    requires Arranges(order, dealt.library) && Arranges(other, library)
    requires draws <= |order| && draws <= |other| && order[..draws] == other[..draws]
    ensures DealHand(Deal.Opening(dealt.hand, library), other, draws).0.hand == DealHand(dealt, order, draws).0.hand
    decreases draws
  {
    reveal DealHand();
    if draws > 0 {
      TakeFront(order, dealt.library);
      TakeFront(other, library);
      var card := order[0];
      assert order[..draws][0] == other[..draws][0];
      assert order[1..][..draws-1] == order[..draws][1..];
      assert other[1..][..draws-1] == other[..draws][1..];
      SameHand(Deal.Opening(dealt.hand[card := dealt.hand[card] + 1], RemoveAvailableCard(dealt.library, card)),
        RemoveAvailableCard(library, card), order[1..], other[1..], draws - 1);
    }
  }

  // PlayDeal's own step from the game Winner plays to its result, proved where
  // nothing about how that game was reached is in scope.
  lemma PlayDealEnds(r: MatchGame.Rules, a: Deck, b: Deck, requestedOpening: nat, life: nat, first: Side,
      aOrder: seq<CardIndex>, bOrder: seq<CardIndex>, seed: nat, game: nat, winner: nat, left: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires |a.counts| == |r.cards| == |b.counts| && Arranges(aOrder, a) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires var (aOpening, aRest) := DealHand(Deal.Undealt(a), aOrder, OpeningDraw(a, requestedOpening));
      var (bOpening, bRest) := DealHand(Deal.Undealt(b), bOrder, OpeningDraw(b, requestedOpening));
      var key := MatchAnalysis.OpeningKey(r.untapped, aOpening, bOpening, first, life);
      MatchGame.Valid(r, key) && Arranges(aRest, Library(key, A)) && Arranges(bRest, Library(key, B)) &&
      Winner(r, key, aRest, bRest, seed, game) == (winner, left)
    ensures left <= |aOrder|
    ensures PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, game) == (winner, |aOrder| - left)
  {
    // The requirements spell out PlayDeal's body; nothing else about it matters.
    hide *;
    reveal PlayDeal;
  }

  // A deal is decided by the cards A draws: another deck of the same size that
  // gives A those cards in the same places gives the same game.
  lemma {:isolate_assertions} UndrawnCardsAreUnread(r: MatchGame.Rules, a: Deck, other: Deck, b: Deck, requestedOpening: nat, life: nat,
      first: Side, aOrder: seq<CardIndex>, otherOrder: seq<CardIndex>, bOrder: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires |a.counts| == |other.counts| == |b.counts| == |r.cards| && DeckSize(a) == DeckSize(other)
    requires Arranges(aOrder, a) && Arranges(otherOrder, other) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires Listing(r.seats, r.cards, other, b) == r.seats
    requires var drawn := PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, game).1;
      aOrder[..drawn] == otherOrder[..drawn]
    ensures r == MatchAnalysis.MatchRules(other, b, requestedOpening, r.cards, r.seats)
    ensures PlayDeal(r, other, b, requestedOpening, life, first, otherOrder, bOrder, seed, game) ==
      PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, game)
  {
    var draw := OpeningDraw(a, requestedOpening);
    var drawn := PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, game).1;
    var (aOpening, aRest) := DealHand(Deal.Undealt(a), aOrder, draw);
    var (otherOpening, otherRest) := DealHand(Deal.Undealt(other), otherOrder, draw);
    var (bOpening, bRest) := DealHand(Deal.Undealt(b), bOrder, OpeningDraw(b, requestedOpening));
    var key := MatchAnalysis.OpeningKey(r.untapped, aOpening, bOpening, first, life);
    var left := Winner(r, key, aRest, bRest, seed, game).1;
    assert drawn == |aOrder| - left >= draw;
    assert aOrder[..draw] == aOrder[..drawn][..draw] == otherOrder[..drawn][..draw] == otherOrder[..draw];
    SameHand(Deal.Undealt(a), other, aOrder, otherOrder, draw);
    assert aRest[..drawn - draw] == aOrder[..drawn][draw..];
    assert otherRest[..drawn - draw] == otherOrder[..drawn][draw..];
    assert MatchAnalysis.OpeningKey(r.untapped, otherOpening, bOpening, first, life) ==
      WithLibrary(key, otherOpening.library);
    var swapped := WithLibrary(key, otherOpening.library);
    assert MatchGame.Valid(r, key) && MatchGame.Valid(r, swapped);
    var read := |aRest| - Winner(r, key, aRest, bRest, seed, game).1;
    assert read == drawn - draw;
    assert aRest[..read] == otherRest[..read];
    WinnerIgnoresUndrawn(r, key, otherOpening.library, aRest, otherRest, bRest, seed, game);
    assert |aOrder| == DeckSize(a) == |otherOrder|;
    var winner := Winner(r, key, aRest, bRest, seed, game).0;
    assert Winner(r, swapped, otherRest, bRest, seed, game) == (winner, left);
    PlayDealEnds(r, other, b, requestedOpening, life, first, otherOrder, bOrder, seed, game, winner, left);
    PlayDealEnds(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, game, winner, left);
  }

  // Winners of consecutive sampled games. Even games have A on the play and odd
  // games B. Each game shuffles both decks from its own streams, so a result
  // depends only on the seed and the game's number.
  method {:isolate_assertions} PlayGames(a: Deck, b: Deck, requestedOpening: nat, life: nat, cards: seq<TurnEngine.EngineCard>,
      seats: Seats, seed: nat, from: nat, count: nat) returns (winners: seq<nat>)
    requires |a.counts| == |cards| == |b.counts|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |winners| == count && forall winner <- winners :: winner < 2
    ensures forall i | 0 <= i < count :: (winners[i] == SampledWinner(
      MatchAnalysis.MatchRules(a, b, requestedOpening, cards, seats), a, b, requestedOpening, life, seed, from + i))
  {
    var r := MatchGame.Rules(cards, Listing(seats, cards, a, b), ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    assert r == MatchAnalysis.MatchRules(a, b, requestedOpening, cards, seats);
    var games: seq<nat> := seq(count, i requires 0 <= i => from + i);
    winners := ParallelMap.Map(
      (game: nat) requires game < 0x1_0000_0000 => SampledWinner(r, a, b, requestedOpening, life, seed, game),
      games);
  }

  function SampledWinner(r: MatchGame.Rules, a: Deck, b: Deck, requestedOpening: nat, life: nat, seed: nat,
      game: nat): (winner: nat)
    requires |a.counts| == |r.cards| == |b.counts|
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    ensures winner < 2
  {
    PlayDeal(MatchGame.Unshared(r), a, b, requestedOpening, life, if game % 2 == 0 then A else B,
      Order(a, seed, 2 * game), Order(b, seed, 2 * game + 1), seed, game).0
  }

  // Play one deck from the front of its order against a passive opponent. The
  // outcome is the winning turn, or one past the last turn for exhaustion.
  function PlayOut(r: GoldfishGame.Rules, s: GoldfishGame.State, order: seq<CardIndex>, seed: nat, game: nat):
      (outcome: nat)
    requires GoldfishGame.Valid(r, s) && Arranges(order, Deck(s.remaining))
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    ensures outcome <= r.lastTurn + 1
    decreases |order|
  {
    if GoldfishGame.Finished(s) then
      if s.game.life == 0 then s.game.turn else r.lastTurn + 1
    else if s.game.milling > 0 then
      TakeFront(order, Deck(s.remaining));
      PlayOut(r, GoldfishGame.Milled(r, s, order[0]), order[1..], seed, game)
    else if TurnEngine.Searches(s.game, r.cards, s.remaining) then
      var next := GoldfishGame.Searched(r, s);
      var shuffled := Reshuffled(Deck(next.remaining), seed, game);
      ListedRest(Deck(next.remaining), shuffled);
      ListedRest(Deck(s.remaining), order);
      PlayOut(r, next, shuffled, seed, game)
    else
      TakeFront(order, Deck(s.remaining));
      var next := if s.game.owed > 0 then GoldfishGame.Owed(r, s, order[0])
        else GoldfishGame.Successor(r, s, order[0]);
      PlayOut(r, next, order[1..], seed, game)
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
      Factorials(DeckSize(deck) - draw), TurnEngine.Decklist(cards, deck.counts));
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
    var rules := GoldfishGame.Unshared(r);
    PlayOut(rules, DealAnalysis.Join(rules, life)(opening), rest, seed, game)
  }

  // An order of a library is as long as the library is large.
  lemma ListedRest(library: Deck, order: seq<CardIndex>)
    requires Arranges(order, library)
    ensures |order| == DeckSize(library)
  {}

  // One game of each arrangement being compared. `replayed` is false when the
  // second game was provably the same as the first and so was not played.
  datatype Paired = Paired(original: nat, variant: nat, replayed: bool)

  // Both games use B's order. The second is skipped only if the two differ in
  // nothing but A's library and every card A drew is the same.
  function PlayPair(r: MatchGame.Rules, s: MatchGame.Rules, a: Deck, other: Deck, b: Deck,
      requestedOpening: nat, life: nat, first: Side, aOrder: seq<CardIndex>, otherOrder: seq<CardIndex>,
      bOrder: seq<CardIndex>, alike: bool, seed: nat, number: nat): (game: Paired)
    requires seed < 0x1_0000_0000_0000_0000 && number < 0x1_0000_0000
    requires |a.counts| == |other.counts| == |b.counts| == |r.cards| == |s.cards|
    requires Arranges(aOrder, a) && Arranges(otherOrder, other) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires s == MatchAnalysis.MatchRules(other, b, requestedOpening, s.cards, s.seats)
    requires alike ==> r.cards == s.cards && r.seats == s.seats && DeckSize(a) == DeckSize(other)
    requires alike ==> Listing(r.seats, r.cards, other, b) == r.seats
    ensures game.original < 2 && game.variant < 2
    ensures game.original == PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, number).0
    ensures game.variant == PlayDeal(s, other, b, requestedOpening, life, first, otherOrder, bOrder, seed, number).0
  {
    var (winner, drawn) := PlayDeal(r, a, b, requestedOpening, life, first, aOrder, bOrder, seed, number);
    if alike && aOrder[..drawn] == otherOrder[..drawn] then
      UndrawnCardsAreUnread(r, a, other, b, requestedOpening, life, first, aOrder, otherOrder, bOrder, seed, number);
      Paired(winner, winner, false)
    else
      Paired(winner, PlayDeal(s, other, b, requestedOpening, life, first, otherOrder, bOrder, seed, number).0, true)
  }

  // Consecutive paired games: deck `a` under `seats` and deck `other` under
  // `variant`, each against `b`. The cards the two decks share take the same
  // places in their shuffles, so both games draw them identically.
  method PlayPairedGames(a: Deck, other: Deck, b: Deck, requestedOpening: nat, life: nat,
      cards: seq<TurnEngine.EngineCard>, seats: Seats, variant: Seats, seed: nat, from: nat, count: nat)
      returns (games: seq<Paired>)
    requires |a.counts| == |other.counts| == |cards| == |b.counts|
    requires seed < 0x1_0000_0000_0000_0000 && from + count <= 0x1_0000_0000
    ensures |games| == count
    ensures forall game <- games :: game.original < 2 && game.variant < 2
  {
    var r := MatchGame.Rules(cards, Listing(seats, cards, a, b), ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    var s := MatchGame.Rules(cards, Listing(variant, cards, other, b), ZeroCounts(|cards|),
      Factorials(DeckSize(other) - OpeningDraw(other, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
    var alike := r.seats == s.seats && DeckSize(a) == DeckSize(other);
    if alike {
      assert Holds(other.counts) == s.seats.a.own == r.seats.a.own;
      assert Listing(r.seats, cards, other, b) == r.seats;
    }
    var numbers: seq<nat> := seq(count, i requires 0 <= i => from + i);
    games := ParallelMap.Map(
      (game: nat) requires game < 0x1_0000_0000 =>
        SampledPair(r, s, a, other, b, requestedOpening, life, seed, game, alike),
      numbers);
  }

  function SampledPair(r: MatchGame.Rules, s: MatchGame.Rules, a: Deck, other: Deck, b: Deck,
      requestedOpening: nat, life: nat, seed: nat, game: nat, alike: bool): (paired: Paired)
    requires |a.counts| == |other.counts| == |b.counts| == |r.cards| == |s.cards|
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires s == MatchAnalysis.MatchRules(other, b, requestedOpening, s.cards, s.seats)
    requires alike ==> r.cards == s.cards && r.seats == s.seats && DeckSize(a) == DeckSize(other)
    requires alike ==> Listing(r.seats, r.cards, other, b) == r.seats
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    ensures paired.original < 2 && paired.variant < 2
  {
    PlayPair(MatchGame.Unshared(r), MatchGame.Unshared(s), a, other, b, requestedOpening, life, if game % 2 == 0 then A else B,
      PairedOrder(a, other, seed, 2 * game), PairedOrder(other, a, seed, 2 * game),
      Order(b, seed, 2 * game + 1), alike, seed, game)
  }
}
