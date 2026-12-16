module DeckKernel {
  // Cards are stable numeric indexes into the shared card catalog. Deck and
  // hand vectors use that same order, and can therefore grow with the catalog.
  type Card = nat

  datatype Deck = Deck(counts: seq<nat>)
  datatype Hand = Hand(counts: seq<nat>)

  // Return the catalog index represented by the card identifier.
  function CardIndex(card: Card): nat { card }

  // Read the in-range count for a card in a catalog-ordered vector.
  function Count(counts: seq<nat>, card: Card): nat
    requires CardIndex(card) < |counts|
  {
    counts[CardIndex(card)]
  }

  // Sum the suffix beginning at index, with zero at the end of the vector.
  function SumCounts(counts: seq<nat>, index: nat): nat
    requires index <= |counts|
    decreases |counts| - index
  {
    if index == |counts| then 0
    else counts[index] + SumCounts(counts, index + 1)
  }

  // Sum the first length coordinates for enumeration prefix accounting.
  function SumPrefix(counts: seq<nat>, length: nat): nat
    requires length <= |counts|
    decreases length
  {
    if length == 0 then 0 else counts[length - 1] + SumPrefix(counts, length - 1)
  }

  // Split the total into a chosen prefix and the remaining suffix.
  lemma SumCountsDecompose(counts: seq<nat>, length: nat)
    requires length <= |counts|
    ensures SumCounts(counts, 0) == SumPrefix(counts, length) + SumCounts(counts, length)
    decreases length
  {
    if length > 0 {
      SumCountsDecompose(counts, length - 1);
      assert SumCounts(counts, length - 1) == counts[length - 1] + SumCounts(counts, length);
    }
  }

  // Relate the old and new suffix sums after replacing one coordinate within the suffix.
  lemma SumCountsUpdate(counts: seq<nat>, start: nat, target: nat, value: nat)
    requires start <= target < |counts|
    ensures SumCounts(counts[target := value], start) + counts[target] ==
      SumCounts(counts, start) + value
    decreases |counts| - start
  {
    if start < target {
      assert counts[start] == counts[target := value][start];
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        counts[target := value][start] + SumCounts(counts[target := value], start + 1);
      SumCountsUpdate(counts, start + 1, target, value);
    } else {
      assert start == target;
      assert SumCounts(counts, start) == counts[start] + SumCounts(counts, start + 1);
      assert SumCounts(counts[target := value], start) ==
        value + SumCounts(counts[target := value], start + 1);
      SumCountsSuffixUnchanged(counts, start + 1, target, value);
      assert SumCounts(counts[target := value], start + 1) == SumCounts(counts, start + 1);
    }
  }

  // Show that replacing a coordinate before the suffix leaves its sum unchanged.
  lemma SumCountsSuffixUnchanged(counts: seq<nat>, start: nat, target: nat, value: nat)
    requires target < start <= |counts|
    ensures SumCounts(counts[target := value], start) == SumCounts(counts, start)
    decreases |counts| - start
  {
    if start < |counts| {
      assert counts[start] == counts[target := value][start];
      SumCountsSuffixUnchanged(counts, start + 1, target, value);
    }
  }

  // Establish a zero suffix sum from the per-coordinate zero hypothesis.
  lemma AllZeroSum(counts: seq<nat>, index: nat)
    requires index <= |counts|
    requires forall i | index <= i < |counts| :: counts[i] == 0
    ensures SumCounts(counts, index) == 0
    decreases |counts| - index
  {
    if index < |counts| {
      AllZeroSum(counts, index + 1);
    }
  }

  // Each coordinate in a zero-sum suffix is zero because the counts are nonnegative.
  lemma ZeroSumEntries(counts: seq<nat>, index: nat)
    requires index <= |counts|
    requires SumCounts(counts, index) == 0
    ensures forall i | index <= i < |counts| :: counts[i] == 0
    decreases |counts| - index
  {
    if index < |counts| {
      ZeroSumEntries(counts, index + 1);
    }
  }

  // Count physical cards across all entries of the deck vector.
  function DeckSize(deck: Deck): nat { SumCounts(deck.counts, 0) }

  // Build an all-zero vector with one slot per catalog position.
  function ZeroCounts(length: nat): seq<nat>
    decreases length
    ensures |ZeroCounts(length)| == length
    ensures forall i | 0 <= i < length :: ZeroCounts(length)[i] == 0
  {
    if length == 0 then [] else [0] + ZeroCounts(length - 1)
  }

  // Clamp the requested opening draw to the available physical deck size.
  function OpeningDraw(deck: Deck, requested: nat): nat
  {
    if requested <= DeckSize(deck) then requested else DeckSize(deck)
  }

  // Remove one copy of the requested card when present; report a miss and leave the deck unchanged
  // otherwise.
  method DrawCard(deck: Deck, card: Card)
      returns (remaining: Deck, drew: bool)
    requires CardIndex(card) < |deck.counts|
    ensures |remaining.counts| == |deck.counts|
    ensures !drew ==> remaining == deck
    ensures drew <==> Count(deck.counts, card) > 0
    ensures drew ==> Count(remaining.counts, card) + 1 == Count(deck.counts, card)
    ensures drew ==> DeckSize(remaining) + 1 == DeckSize(deck)
    ensures drew ==> forall i | 0 <= i < |deck.counts| && i != CardIndex(card) ::
      remaining.counts[i] == deck.counts[i]
  {
    var index := CardIndex(card);
    if deck.counts[index] == 0 {
      remaining := deck;
      drew := false;
    } else {
      SumCountsUpdate(deck.counts, 0, index, deck.counts[index] - 1);
      remaining := Deck(deck.counts[index := deck.counts[index] - 1]);
      drew := true;
    }
  }

  // Subtract an admissible opening hand coordinate by coordinate and retain catalog order.
  method RemoveOpeningHand(deck: Deck, hand: Hand)
      returns (remaining: Deck)
    requires |hand.counts| == |deck.counts|
    requires forall i | 0 <= i < |deck.counts| :: hand.counts[i] <= deck.counts[i]
    ensures |remaining.counts| == |deck.counts|
    ensures forall i | 0 <= i < |deck.counts| ::
      remaining.counts[i] + hand.counts[i] == deck.counts[i]
  {
    var result: seq<nat> := [];
    var i: nat := 0;
    while i < |deck.counts|
      decreases |deck.counts| - i
      invariant i <= |deck.counts|
      invariant |result| == i
      invariant forall j | 0 <= j < i :: result[j] + hand.counts[j] == deck.counts[j]
    {
      result := result + [deck.counts[i] - hand.counts[i]];
      i := i + 1;
    }
    remaining := Deck(result);
  }


}
