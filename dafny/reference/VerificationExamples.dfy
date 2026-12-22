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
  import opened Mana
  import Decks

  // Colored symbols cannot be paid with other colors, while generic costs can.
  method {:isolate_assertions} ColoredPaymentProof()
  {
    var pool := ManaPool(0, 0, 1, 0, 1, 0);
    var mixed := ManaCost(1, ManaPool(0, 0, 0, 0, 1, 0));
    assert CanPay(pool, mixed);
    assert !CanPay(pool, ManaCost(0, ManaOf(Green, 2)));
    assert TotalMana(PayMana(pool, mixed)) == 0;
  }

  // A fixed-color sacrifice supplies its declared mana, independent of the requested color.
  method FixedManaSacrificeProof()
  {
    var pet: DefinedCard := new DefinedCard(CardDefinition("Test Pet", Creature,
      ManaCost(0, ManaOf(Black, 1)), [], 0, SacrificeForFixedMana(ManaOf(Black, 1)),
      1, 1, 0, false, false), 0);
    var state := GameState([0], [1], EmptyMana, 20, 1, 0, SpellPhase);
    var activated := pet.activate(state, Green);
    assert activated.permanents == [0] && activated.mana == ManaOf(Black, 1);
  }

  // Check that the generic resolver preserves the turn and phase and cannot increase hand size or
  // opponent life.
  method CatalogResolverContractProof(cards: seq<CardBehavior>)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
  {
    var initial := GameState(
      Decks.ZeroCounts(|cards|),
      Decks.ZeroCounts(|cards|),
      EmptyMana,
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

  // Check that a mana permanent untaps on the next turn.
  method {:isolate_assertions} TapManaProof()
  {
    var source: DefinedCard := new DefinedCard(CardDefinition("Test Mana", Artifact,
      EmptyCost, [Red], 0, NoActivation, 0, 0, 0, false, false), 0);
    var cards: seq<CardBehavior> := [source];
    var state := GameState([0], [1], EmptyMana, 20, 1, 0, SpellPhase);
    assert ReadySources(state, cards, 0) == [TapSource(0, [Red], 1)];
    var refreshed := StartTurn(state, cards);
    assert refreshed.mana == EmptyMana && refreshed.sources == [TapSource(0, [Red], 1)] && refreshed.permanents == [1];
  }

  // A dual land pays one colored symbol, preserving the total available mana.
  method {:isolate_assertions} DualLandPaymentProof()
  {
    var sources := [TapSource(0, [Red, Green], 1)];
    var cost := ManaCost(0, ManaOf(Green, 1));
    var payment := FundCost(EmptyMana, sources, cost);
    assert payment.ok;
    assert SourceCount(payment.sources) == 0;
    assert TotalMana(PayMana(payment.pool, cost)) == 0;
  }

  // Check the repeated damage of two ready two-power creatures.
  method {:isolate_assertions} CreatureCombatProof()
  {
    var creature: DefinedCard := new DefinedCard(CardDefinition("Test Creature", Creature,
      ManaCost(0, ManaOf(Red, 1)), [], 0, NoActivation, 2, 1, 0, false, true), 0);
    var cards: seq<CardBehavior> := [creature];
    var played := GameState([0], [2], EmptyMana, 7, 1, 0, SpellPhase);
    assert seq(|cards|, i requires 0 <= i < |cards| => CountAt(played.permanents, cards[i].cardIndex())) == [2];
    assert creature.tapColors() == [];
    assert AttackReady(played, cards) == [2];
    assert CombatParticipants([2], cards, true) == [2];
    assert BattleCryBonus([2], cards, 0) == 0;
    assert SumAttackDamage([2], cards, 0, 0) == 4;
    assert CombatDamage(played, cards) == 4;
    var secondTurn := FinishLandPhase(played, played.(turn := 2, phase := LandPhase), cards);
    assert secondTurn.turn == 2 && secondTurn.life == 3 && secondTurn.permanents == [2];
    assert AttackReady(secondTurn, cards) == [2];
    assert CombatDamage(secondTurn, cards) == 4;
    var thirdTurn := FinishLandPhase(secondTurn, secondTurn.(turn := 3, phase := LandPhase), cards);
    assert thirdTurn.turn == 3 && thirdTurn.life == 0;
  }

  // Check the spell resolver’s turn, phase, life, and vector width guarantees with the built-in
  // catalog.
  method CurrentPhaseResolverContractProof(cards: seq<CardBehavior>)
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
  {
    var state := GameState(
      Decks.ZeroCounts(|cards|),
      Decks.ZeroCounts(|cards|),
      EmptyMana,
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
