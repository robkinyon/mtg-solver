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
    ListedSum(deck.counts, shared, own, 0);
    order
  }

  lemma ListedSum(counts: seq<nat>, left: seq<nat>, right: seq<nat>, from: nat)
    requires |counts| == |left| == |right| && from <= |counts|
    requires forall i | 0 <= i < |counts| :: counts[i] == left[i] + right[i]
    ensures SumCounts(counts, from) == SumCounts(left, from) + SumCounts(right, from)
    decreases |counts| - from
  {
    if from < |counts| {
      ListedSum(counts, left, right, from + 1);
    }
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

  // Play to the end, drawing each library from the front of its order.
  // Outcome 0 is a win for A and outcome 1 a win for B. Also returns how many
  // cards of A's order were never read: none once A has a land to search with,
  // as whether it finds one, and the shuffle after, depend on the whole library,
  // and none if a card of A's reads its graveyard.
  opaque function {:isolate_assertions} Winner(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>,
      seed: nat, game: nat): (end: (nat, nat))
    requires MatchGame.Valid(r, key)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    ensures end.0 < 2 && end.1 <= |a|
    ensures ReadsAllOfA(r, key) ==> end.1 == 0
    decreases MatchGame.Rank(r, key)
  {
    var order := if key.active == A then a else b;
    var draws := !key.skipDraw && |order| > 0;
    var other := if key.active == A then b else a;
    var aLeft := if draws && key.active == A then |a| - 1 else |a|;
    var end: (nat, nat) := (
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
        case Done(outcome, _) => (outcome, aLeft)
        case Pending(next) =>
          Winner(r, next, if key.active == A then order[1..] else a, if key.active == B then order[1..] else b,
            seed, game)
      else
        match MatchGame.Turn(r, key, 0)
        case Done(outcome, _) => (outcome, aLeft)
        case Pending(next) => Winner(r, next, a, b, seed, game));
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

  lemma SharedFront(a: seq<CardIndex>, other: seq<CardIndex>, drawn: nat)
    requires 0 < drawn <= |a| == |other| && a[..drawn] == other[..drawn]
    ensures a[0] == other[0] && a[1..][..drawn-1] == other[1..][..drawn-1]
  {
    assert a[..drawn][0] == other[..drawn][0];
    assert a[..drawn][1..] == a[1..][..drawn-1];
    assert other[..drawn][1..] == other[1..][..drawn-1];
  }

  // One owed draw, unfolded where nothing else is in scope.
  lemma WinnerDrawsOwed(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000 && MatchGame.Valid(r, key)
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B)) && !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0) && !MatchGame.Searching(r, key)
    requires key.owed > 0 && |if key.active == A then a else b| > 0
    ensures var order := if key.active == A then a else b;
      order[0] < |r.cards| && key.position.library.counts[order[0]] > 0 &&
      var next := MatchGame.Owed(r, key, order[0]).state;
      var mine := if key.active == A then order[1..] else a;
      var theirs := if key.active == B then order[1..] else b;
      Arranges(mine, Library(next, A)) && Arranges(theirs, Library(next, B)) &&
      Winner(r, key, a, b, seed, game) == Winner(r, next, mine, theirs, seed, game)
  {
    reveal Winner();
    TakeFront(if key.active == A then a else b, key.position.library);
  }

  // A search by B leaves A's library alone.
  lemma SearchIgnoresLibrary(r: MatchGame.Rules, key: MatchKey, library: Deck)
    requires MatchGame.Valid(r, key) && MatchGame.Valid(r, WithLibrary(key, library))
    requires key.active == B && MatchGame.Searching(r, key)
    ensures MatchGame.Searching(r, WithLibrary(key, library))
    ensures MatchGame.Searched(r, WithLibrary(key, library)).state ==
      WithLibrary(MatchGame.Searched(r, key).state, library)
  {}

  // One search by B, unfolded where nothing else is in scope.
  lemma WinnerSearchesForB(r: MatchGame.Rules, key: MatchKey, a: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000 && MatchGame.Valid(r, key)
    requires Arranges(a, Library(key, A)) && Arranges(b, Library(key, B))
    requires key.active == B && !(key.milling > 0 && |a| > 0) && MatchGame.Searching(r, key)
    ensures var next := MatchGame.Searched(r, key).state;
      var shuffled := Reshuffled(next.position.library, seed, 2 * game + 1);
      Arranges(a, Library(next, A)) && Arranges(shuffled, Library(next, B)) &&
      Winner(r, key, a, b, seed, game) == Winner(r, next, a, shuffled, seed, game)
  {
    reveal Winner();
  }

  // An owed draw changes A's library only by the card it takes from it.
  lemma OwedIgnoresLibrary(r: MatchGame.Rules, key: MatchKey, library: Deck, card: nat)
    requires MatchGame.Valid(r, key) && MatchGame.Valid(r, WithLibrary(key, library)) && card < |r.cards|
    requires key.owed > 0 && key.position.library.counts[card] > 0 && DeckSize(key.position.library) > 0
    requires key.active == A ==> library.counts[card] > 0 && DeckSize(library) > 0
    ensures MatchGame.Owed(r, WithLibrary(key, library), card).state ==
      WithLibrary(MatchGame.Owed(r, key, card).state,
        if key.active == A then RemoveAvailableCard(library, card) else library)
  {}

  // Two games that differ only in A's library, and give A the same cards for as
  // far as the first one reads them. Each kind of boundary has a lemma below.
  ghost predicate SameReads(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
  {
    seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000 &&
    MatchGame.Valid(r, key) && Arranges(a, Library(key, A)) && Arranges(b, Library(key, B)) &&
    |library.counts| == |r.cards| && Arranges(other, library) && |other| == |a| &&
    MatchGame.Valid(r, WithLibrary(key, library)) &&
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    a[..drawn] == other[..drawn]
  }

  // Two games that differ only in A's undrawn cards end the same way.
  lemma WinnerIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game)
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 1
  {
    if ReadsAllOfA(r, key) {
      // Every card was read, so the two libraries are the same.
      reveal Winner();
      var drawn := |a| - Winner(r, key, a, b, seed, game).1;
      assert a == a[..drawn] == other[..drawn] == other;
      SameLibrary(a, Library(key, A), library);
      assert WithLibrary(key, library) == key;
    } else if key.milling > 0 && |if key.active == A then b else a| > 0 {
      MillIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else if MatchGame.Searching(r, key) {
      SearchIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else if key.owed > 0 && key.active == A && |a| > 0 {
      OwedByAIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else if key.owed > 0 && key.active == B && |b| > 0 {
      OwedByBIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    } else {
      TurnEndIgnoresUndrawn(r, key, library, a, other, b, seed, game);
    }
  }

  lemma MillIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game) && !ReadsAllOfA(r, key)
    requires key.milling > 0 && |if key.active == A then b else a| > 0
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 0
  {
    reveal Winner();
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    var swapped := WithLibrary(key, library);
    var opposing := if key.active == A then b else a;
    TakeFront(opposing, key.defender.library);
    var card := opposing[0];
    var next := MatchGame.Milled(r, key, card).state;
    if key.active == B {
      // B mills A's library.
      assert drawn > 0;
      assert a[..drawn][0] == other[..drawn][0];
      TakeFront(other, library);
      var after := RemoveAvailableCard(library, card);
      var left := |a[1..]| - Winner(r, next, a[1..], b, seed, game).1;
      assert a[..drawn][1..] == a[1..][..left];
      assert other[..drawn][1..] == other[1..][..left];
      assert MatchGame.Milled(r, swapped, card).state == WithLibrary(next, after);
      WinnerIgnoresUndrawn(r, next, after, a[1..], other[1..], b, seed, game);
    } else {
      assert MatchGame.Milled(r, swapped, card).state == WithLibrary(next, library);
      assert Winner(r, key, a, b, seed, game) == Winner(r, next, a, b[1..], seed, game);
      assert Library(next, A) == Library(key, A);
      assert MatchGame.Valid(r, WithLibrary(next, library));
      WinnerIgnoresUndrawn(r, next, library, a, other, b[1..], seed, game);
    }
  }

  lemma SearchIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game) && !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0) && MatchGame.Searching(r, key)
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 0
  {
    // Only B searches here, and B's library is the same in both games.
    assert key.active == B;
    WinnerSearchesForB(r, key, a, b, seed, game);
    var swapped := WithLibrary(key, library);
    var next := MatchGame.Searched(r, key).state;
    var shuffled := Reshuffled(next.position.library, seed, 2 * game + 1);
    SearchIgnoresLibrary(r, key, library);
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    assert MatchGame.Valid(r, WithLibrary(next, library));
    assert a[..|a| - Winner(r, next, a, shuffled, seed, game).1] == other[..drawn];
    WinnerIgnoresUndrawn(r, next, library, a, other, shuffled, seed, game);
    WinnerSearchesForB(r, swapped, other, b, seed, game);
  }

  lemma OwedByAIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game) && !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |b| > 0) && !MatchGame.Searching(r, key)
    requires key.active == A && key.owed > 0 && |a| > 0
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 0
  {
    WinnerDrawsOwed(r, key, a, b, seed, game);
    var swapped := WithLibrary(key, library);
    var card := a[0];
    var next := MatchGame.Owed(r, key, card).state;
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    assert a[..drawn] == other[..drawn];
    SharedFront(a, other, drawn);
    TakeFront(other, library);
    var after := RemoveAvailableCard(library, card);
    OwedIgnoresLibrary(r, key, library, card);
    assert |a[1..]| - Winner(r, next, a[1..], b, seed, game).1 == drawn - 1;
    assert MatchGame.Valid(r, WithLibrary(next, after));
    WinnerIgnoresUndrawn(r, next, after, a[1..], other[1..], b, seed, game);
    WinnerDrawsOwed(r, swapped, other, b, seed, game);
  }

  lemma OwedByBIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game) && !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |a| > 0) && !MatchGame.Searching(r, key)
    requires key.active == B && key.owed > 0 && |b| > 0
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 0
  {
    WinnerDrawsOwed(r, key, a, b, seed, game);
    var swapped := WithLibrary(key, library);
    var next := MatchGame.Owed(r, key, b[0]).state;
    OwedIgnoresLibrary(r, key, library, b[0]);
    assert Winner(r, key, a, b, seed, game) == Winner(r, next, a, b[1..], seed, game);
    assert MatchGame.Valid(r, WithLibrary(next, library));
    var drawn := |a| - Winner(r, next, a, b[1..], seed, game).1;
    assert a[..drawn] == other[..drawn];
    WinnerIgnoresUndrawn(r, next, library, a, other, b[1..], seed, game);
    WinnerDrawsOwed(r, swapped, other, b, seed, game);
  }

  lemma TurnEndIgnoresUndrawn(r: MatchGame.Rules, key: MatchKey, library: Deck,
      a: seq<CardIndex>, other: seq<CardIndex>, b: seq<CardIndex>, seed: nat, game: nat)
    requires SameReads(r, key, library, a, other, b, seed, game) && !ReadsAllOfA(r, key)
    requires !(key.milling > 0 && |if key.active == A then b else a| > 0) && !MatchGame.Searching(r, key)
    requires !(key.owed > 0 && |if key.active == A then a else b| > 0)
    ensures Winner(r, WithLibrary(key, library), other, b, seed, game) == Winner(r, key, a, b, seed, game)
    decreases MatchGame.Rank(r, key), 0
  {
    reveal Winner();
    var order := if key.active == A then a else b;
    var draws := !key.skipDraw && |order| > 0;
    var drawn := |a| - Winner(r, key, a, b, seed, game).1;
    var swapped := WithLibrary(key, library);
    var otherOrder := if key.active == A then other else b;
    assert !MatchGame.Searching(r, swapped);
    var card := 0;
    if draws {
      TakeFront(order, key.position.library);
      card := order[0];
      if key.active == A {
        assert drawn > 0;
        assert a[..drawn][0] == other[..drawn][0];
        TakeFront(other, library);
      }
    }
    TurnIgnoresLibrary(r, key, library, card);
    assert draws ==> otherOrder[0] == card;
    assert (!key.skipDraw && |otherOrder| > 0) == draws;
    match MatchGame.Turn(r, key, card)
    case Done(_, _) =>
      assert MatchGame.Turn(r, swapped, card).Done?;
    case Pending(next) =>
      var rest := if draws && key.active == A then a[1..] else a;
      var otherRest := if draws && key.active == A then other[1..] else other;
      var opposing := if draws && key.active == B then b[1..] else b;
      var after := if draws && key.active == A then RemoveAvailableCard(library, card) else library;
      var left := |rest| - Winner(r, next, rest, opposing, seed, game).1;
      if draws && key.active == A {
        assert a[..drawn][1..] == rest[..left];
        assert other[..drawn][1..] == otherRest[..left];
      }
      assert MatchGame.Turn(r, swapped, card) == MatchGame.Pending(WithLibrary(next, after));
      WinnerIgnoresUndrawn(r, next, after, rest, otherRest, opposing, seed, game);
      assert Winner(r, swapped, other, b, seed, game) == Winner(r, WithLibrary(next, after), otherRest, opposing, seed, game);
      assert Winner(r, key, a, b, seed, game) == Winner(r, next, rest, opposing, seed, game);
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

  // A deal is decided by the cards A draws: another deck of the same size that
  // gives A those cards in the same places gives the same game.
  lemma {:isolate_assertions} UndrawnCardsAreUnread(r: MatchGame.Rules, a: Deck, other: Deck, b: Deck, requestedOpening: nat, life: nat,
      first: Side, aOrder: seq<CardIndex>, otherOrder: seq<CardIndex>, bOrder: seq<CardIndex>, seed: nat, game: nat)
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    requires |a.counts| == |other.counts| == |b.counts| == |r.cards| && DeckSize(a) == DeckSize(other)
    requires Arranges(aOrder, a) && Arranges(otherOrder, other) && Arranges(bOrder, b)
    requires r == MatchAnalysis.MatchRules(a, b, requestedOpening, r.cards, r.seats)
    requires TurnEngine.Decklist(r.cards, other.counts) == r.seats.aList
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
    assert PlayDeal(r, other, b, requestedOpening, life, first, otherOrder, bOrder, seed, game) == (winner, |otherOrder| - left);
  }

  // Seats that know the decklists a graveyard is told from.
  function Listing(seats: Seats, cards: seq<TurnEngine.EngineCard>, a: Deck, b: Deck): Seats
  {
    seats.(aList := TurnEngine.Decklist(cards, a.counts), bList := TurnEngine.Decklist(cards, b.counts))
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
    var r := MatchGame.Rules(cards, Listing(seats, cards, a, b), ZeroCounts(|cards|),
      Factorials(DeckSize(a) - OpeningDraw(a, requestedOpening) + DeckSize(b) - OpeningDraw(b, requestedOpening)));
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
    requires seed < 0x1_0000_0000_0000_0000 && game < 0x1_0000_0000
    ensures paired.original < 2 && paired.variant < 2
  {
    PlayPair(MatchGame.Unshared(r), MatchGame.Unshared(s), a, other, b, requestedOpening, life, if game % 2 == 0 then A else B,
      PairedOrder(a, other, seed, 2 * game), PairedOrder(other, a, seed, 2 * game),
      Order(b, seed, 2 * game + 1), alike, seed, game)
  }
}
