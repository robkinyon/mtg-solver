include "../src/DealAnalysis.dfy"
include "OpeningHandProbabilities.dfy"
include "ScriptedDeals.dfy"

module VerificationExamples {
  import opened DealAnalysis
  import opened Combinatorics
  import opened Decks
  import opened DealOutcomes
  import opened ExactFractions
  import opened OpeningHandProbabilities
  import opened DeckEnumeration

  // Check that an oversized request draws the whole two-card deck.
  method TwoCardDeckTest()
  {
    var deck := Deck([1, 1]);
    var hands := StartingHands(deck, 7);
    assert OpeningDraw(deck, 7) == 2;
    assert forall hand <- hands :: SumCounts(hand.counts, 0) == 2;
  }

  // Check that a deck with repeated copies produces unique opening compositions.
  method TwoCategoryDeckTest()
  {
    var deck := Deck([2, 1]);
    var hands := StartingHands(deck, 2);
    assert UniqueHands(hands);
  }

  // Check coordinate-wise removal on a hand containing both card types.
  method OpeningHandRemovalTest()
  {
    var deck := Deck([2, 1]);
    var remaining := RemoveOpeningHand(deck, Hand([1, 1]));
    assert remaining.counts[0] == 1;
    assert remaining.counts[1] == 0;
  }

  // Check that a successful draw removes one requested copy and preserves the other coordinate.
  method CardConservationTest()
  {
    var deck := Deck([1, 1]);
    var remaining, drew := DrawCard(deck, 0);
    assert drew;
    assert remaining.counts[0] + 1 == deck.counts[0];
    assert remaining.counts[1] == deck.counts[1];
  }

  // Check that the two possible one-card openers sum to one as an unreduced fraction.
  method {:isolate_assertions} OpeningHandNormalizationTest()
  {
    var deck := Deck([1, 1]);
    var firstTypeHand := Hand([1, 0]);
    var secondTypeHand := Hand([0, 1]);

    assert DeckSize(deck) == 2;
    assert OpeningDraw(deck, 1) == 1;
    assert SumCounts(firstTypeHand.counts, 0) == 1;
    assert SumCounts(secondTypeHand.counts, 0) == 1;
    var firstTypeWeight := OpeningHandProbability(deck, firstTypeHand, 1);
    var secondTypeWeight := OpeningHandProbability(deck, secondTypeHand, 1);
    var sum := Add(firstTypeWeight, secondTypeWeight);

    assert firstTypeWeight.numerator == 1;
    assert firstTypeWeight.denominator == 2;
    assert secondTypeWeight.numerator == 1;
    assert secondTypeWeight.denominator == 2;
    assert sum.numerator == 4;
    assert sum.denominator == 4;
  }

  // Check unreduced addition and multiplication of simple exact fractions.
  method FractionTest()
  {
    var half := Fraction(1, ToPositive(2));
    var quarter := Fraction(1, ToPositive(4));

    var sum := Add(half, quarter);
    assert sum.numerator == 6;
    assert sum.denominator == 8;

    var product := Multiply(half, quarter);
    assert product.numerator == 1;
    assert product.denominator == 8;
  }

  // Verify a small histogram with one win and one exhaustion, including exact bucket probabilities.
  method OutcomeCountsTest()
  {
    var distribution := EmptyOutcomeCounts(3);
    distribution := AddWeightedOutcome(distribution, Win(2), 1);
    distribution := AddWeightedOutcome(distribution, Exhausted, 1);

    var buckets := BucketsSumToProcessed(distribution);
    assert distribution.turnCounts[2] == 1;
    assert distribution.exhausted == 1;
    assert distribution.processed == 2;
    assert buckets == 2;

    var probabilities := NormalizeOutcomeCounts(distribution);
    assert probabilities.denominator == 2;
    assert probabilities.turnNumerators[2] == 1;
    assert probabilities.exhaustedNumerator == 1;
    var winProbability := ProbabilityForBucket(probabilities, 2);
    var exhaustedProbability := ProbabilityForBucket(probabilities, 4);
    assert winProbability.numerator == 1;
    assert exhaustedProbability.numerator == 1;
    assert winProbability.denominator == 2;
    assert exhaustedProbability.denominator == 2;
  }

  // Illustrate physical multiplicities for both a mixed remaining draw order and identical copies.
  method SmallDeckWeightingExample()
  {
    var deck := Deck([2, 1]);
    var openingTypeAMultiplicity := Binomial(2, 1) * Binomial(1, 0);
    var openingTypeBMultiplicity := Binomial(2, 0) * Binomial(1, 1);
    var mixedDrawOrderMultiplicity := Factorial(1) * Factorial(1);
    var typeADrawOrderMultiplicity := Factorial(2) * Factorial(0);
    assert openingTypeAMultiplicity == 2;
    assert openingTypeBMultiplicity == 1;
    assert mixedDrawOrderMultiplicity == 1;
    assert typeADrawOrderMultiplicity == 2;

    var distribution := EmptyOutcomeCounts(DeckSize(deck) + 1);
    distribution := AddWeightedOutcome(
      distribution, Exhausted, openingTypeAMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedOutcome(
      distribution, Exhausted, openingTypeAMultiplicity * mixedDrawOrderMultiplicity
    );
    distribution := AddWeightedOutcome(
      distribution, Exhausted, openingTypeBMultiplicity * typeADrawOrderMultiplicity
    );

    assert distribution.processed == Binomial(3, 1) * Factorial(2);
    assert distribution.processed == 6;
    assert distribution.exhausted == 6;
  }

  // Check the empty product and a small permutation count.
  method FactorialTest()
  {
    assert Factorial(0) == 1;
    assert Factorial(5) == 120;
  }

  // Check two small Pascal coefficients.
  method BinomialTest()
  {
    assert Binomial(5, 2) == 10;
    assert Binomial(6, 3) == 20;
  }
}

module CardVerificationExamples {
  import opened CardCatalog
  import opened TurnEngine
  import Decks

  // Check that the generic resolver preserves the turn and phase and cannot increase hand size or
  // opponent life.
  method CatalogResolverContractProof()
  {
    var cards := BuiltInCardCatalog();
    var initial := GameState(
      Decks.ZeroCounts(|cards|),
      Decks.ZeroCounts(|cards|),
      0,
      20,
      0,
      0,
      LandPhase
    );
    var resolved := ResolveCardBehaviors(initial, cards);

    assert resolved.turn == initial.turn;
    assert resolved.phase == initial.phase;
    assert SumCounts(resolved.hand) <= SumCounts(initial.hand);
    assert resolved.life <= initial.life;
  }

  // Check immediate mana from playing a Mox and recurring mana on the following turn.
  method MoxRubyBehaviorProof()
  {
    var mox: MoxRuby := new MoxRuby();
    var state := GameState([0, 0, 1], [0, 0, 0], 0, 20, 1, 0, SpellPhase);

    assert mox.cardType() == "Artifact";
    assert mox.castingCost() == 0;
    assert mox.canBePlayed(state) && mox.shouldBePlayed(state);
    var played := mox.play(state);
    assert played.mana == 1;
    assert SumCounts(played.permanents) == 1;

    var mountain: CardBehavior := new Mountain();
    var bolt: CardBehavior := new LightningBolt();
    var moxCard: CardBehavior := mox;
    var cards: seq<CardBehavior> := [mountain, bolt, moxCard];
    assert played.permanents == [0, 0, 1];
    assert RecurringMana(played, cards, 2) == 1;
    assert RecurringMana(played, cards, 1) == 1;
    assert RecurringMana(played, cards, 0) == 1;
    var nextTurn := BeginTurn(played, cards);
    assert nextTurn.mana == RecurringMana(played, cards, 0);
    assert nextTurn.permanents == played.permanents;
    assert SumCounts(nextTurn.permanents) == 1;
    assert nextTurn.mana == 1;
  }

  // Check that two Pups deal no casting damage and attack on each subsequent turn.
  method {:isolate_assertions} JackalPupCombatProof()
  {
    var pup: JackalPup := new JackalPup();
    var cards: seq<CardBehavior> := [pup];
    var state := GameState([0, 0, 0, 0, 2], [0, 0, 0, 0, 0], 2, 7, 1, 0, SpellPhase);

    assert pup.cardType() == "Creature";
    assert pup.castingCost() == 1 && pup.power() == 2 && pup.toughness() == 1;
    var first := pup.play(state);
    var played := pup.play(first);
    assert played.life == 7 && played.mana == 0;
    assert played.hand == [0, 0, 0, 0, 0];
    Decks.AllZeroSum(played.hand, 0);
    assert CombatDamage(played, cards, 0) == 4;

    var secondTurn := BeginTurn(played, cards);
    assert secondTurn.turn == 2 && secondTurn.life == 3;
    assert SumCounts(secondTurn.hand) <= SumCounts(played.hand);
    assert CombatDamage(secondTurn, cards, 0) == 4;
    var thirdTurn := BeginTurn(secondTurn, cards);
    assert thirdTurn.turn == 3 && thirdTurn.life == 0;
  }

  // Check the spell resolver’s turn, phase, life, and vector width guarantees with the built-in
  // catalog.
  method CurrentPhaseResolverContractProof()
  {
    var cards := BuiltInCardCatalog();
    var state := GameState(
      Decks.ZeroCounts(|cards|),
      Decks.ZeroCounts(|cards|),
      0,
      20,
      1,
      0,
      SpellPhase
    );
    var resolved := ResolveCurrentPhase(state, cards);

    assert resolved.turn == state.turn;
    assert resolved.phase == state.phase;
    assert resolved.life <= state.life;
    assert |resolved.hand| == |state.hand|;
    assert |resolved.permanents| == |state.permanents|;
  }
}
