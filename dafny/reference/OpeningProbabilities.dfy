include "DeckEnumeration.dfy"
include "../src/Probability.dfy"

module ReferenceOpeningProbabilities {
  import opened DeckKernel
  import opened ProbabilityKernel
  import opened ReferenceDeckEnumeration

  // Enumerate clamped opening compositions and return their exact weights in matching order.
  method OpeningHandWeights(deck: Deck, requested: nat)
      returns (weights: seq<Fraction>)
  {
    var hands := StartingHands(deck, requested);
    weights := [];

    var index: nat := 0;
    while index < |hands|
      decreases |hands| - index
      invariant index <= |hands|
      invariant |weights| == index
    {
      var weight := OpeningHandFraction(deck, hands[index], requested);
      weights := weights + [weight];
      index := index + 1;
    }
  }
}
