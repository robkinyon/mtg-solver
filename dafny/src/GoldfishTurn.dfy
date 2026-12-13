include "Deck.dfy"

module GoldfishTurnKernel {
  import DeckKernel

  datatype PlayPhase = LandPhase | SpellPhase
  type CardType = string

  datatype State = State(
    hand: seq<nat>,
    permanents: seq<nat>,
    mana: nat,
    life: nat,
    turn: nat,
    landPlaysThisTurn: nat,
    phase: PlayPhase
  )

  function CountAt(counts: seq<nat>, index: nat): nat
  {
    if index < |counts| then counts[index] else 0
  }

  function SumCounts(counts: seq<nat>): nat
    decreases |counts|
  {
    if |counts| == 0 then 0 else counts[0] + SumCounts(counts[1..])
  }

  lemma SumCountsZeroEntries(counts: seq<nat>)
    requires SumCounts(counts) == 0
    ensures forall i | 0 <= i < |counts| :: counts[i] == 0
    decreases |counts|
  {
    if |counts| > 0 {
      assert counts[0] == 0;
      assert SumCounts(counts[1..]) == 0;
      SumCountsZeroEntries(counts[1..]);
      forall i | 0 <= i < |counts|
        ensures counts[i] == 0
      {
        if i == 0 {
          assert counts[i] == 0;
        } else {
          assert counts[i] == counts[1..][i - 1];
          assert counts[i] == 0;
        }
      }
    }
  }

  lemma SumCountsAtZeroIndex(counts: seq<nat>, index: nat)
    requires SumCounts(counts) == 0
    requires index < |counts|
    ensures counts[index] == 0
  {
    SumCountsZeroEntries(counts);
    assert counts[index] == 0;
  }

  lemma SumCountsAfterUpdate(counts: seq<nat>, index: nat, value: nat)
    requires index < |counts|
    ensures SumCounts(counts[index := value]) + counts[index] ==
      SumCounts(counts) + value
    decreases |counts|
  {
    if index == 0 {
      assert counts[index := value] == [value] + counts[1..];
      assert SumCounts(counts) == counts[0] + SumCounts(counts[1..]);
      assert SumCounts(counts[index := value]) == value + SumCounts(counts[1..]);
    } else {
      SumCountsAfterUpdate(counts[1..], index - 1, value);
      assert counts[index := value] == [counts[0]] + counts[1..][index - 1 := value];
      assert SumCounts(counts) == counts[0] + SumCounts(counts[1..]);
      assert SumCounts(counts[index := value]) ==
        counts[0] + SumCounts(counts[1..][index - 1 := value]);
    }
  }

  function ZeroCounts(length: nat): seq<nat>
    decreases length
    ensures |ZeroCounts(length)| == length
  {
    if length == 0 then [] else [0] + ZeroCounts(length - 1)
  }

  lemma ZeroCountsLength(length: nat)
    ensures |ZeroCounts(length)| == length
    decreases length
  {
    if length > 0 { ZeroCountsLength(length - 1); }
  }

  function ActionCount(state: State): nat {
    2 * SumCounts(state.hand) + SumCounts(state.permanents)
  }

  trait {:termination false} CardBehavior {
    function cardType(): CardType
    function cardIndex(): nat
    function cliOption(): string
    function castingCost(): nat
    function recurringMana(): nat
    function damage(): nat

    function activate(state: State, cards: seq<CardBehavior>): (next: State)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    function canBePlayed(state: State): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    function shouldBePlayed(state: State): bool

    method play(state: State) returns (next: State)
      requires cardIndex() < |state.hand| && cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn
      ensures next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures SumCounts(next.hand) < SumCounts(state.hand)
      ensures ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    method addToHand(state: State) returns (next: State)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures next.permanents == state.permanents
      ensures next.mana == state.mana && next.life == state.life && next.turn == state.turn
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
      ensures next.phase == state.phase
  }

  function InPlayPhase(card: CardBehavior, state: State): bool
  {
    (card.cardType() == "Land" && state.phase == LandPhase && state.landPlaysThisTurn < 1) ||
    (card.cardType() != "Land" && state.phase == SpellPhase)
  }

  function HasPlayable(cards: seq<CardBehavior>, index: nat, state: State): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      (InPlayPhase(cards[index], state) && cards[index].canBePlayed(state) &&
        cards[index].shouldBePlayed(state)) || HasPlayable(cards, index + 1, state)
  }

  lemma NoPlayableWithEmptyHand(cards: seq<CardBehavior>, index: nat, state: State)
    requires index <= |cards|
    requires SumCounts(state.hand) == 0
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures !HasPlayable(cards, index, state)
    decreases |cards| - index
  {
    if index < |cards| {
      var card := cards[index];
      SumCountsAtZeroIndex(state.hand, card.cardIndex());
      assert CountAt(state.hand, card.cardIndex()) == 0;
      if card.canBePlayed(state) {
        assert CountAt(state.hand, card.cardIndex()) > 0;
        assert false;
      }
      NoPlayableWithEmptyHand(cards, index + 1, state);
      assert !HasPlayable(cards, index, state);
    }
  }

  function RecurringMana(state: State, cards: seq<CardBehavior>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      CountAt(state.permanents, cards[index].cardIndex()) * cards[index].recurringMana()
        + RecurringMana(state, cards, index + 1)
  }

  function HasActivation(cards: seq<CardBehavior>, index: nat, state: State): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      cards[index].activate(state, cards) != state || HasActivation(cards, index + 1, state)
  }

  method ResolveCardBehaviors(state: State, cards: seq<CardBehavior>)
      returns (next: State)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures next.life <= state.life
    ensures (!HasPlayable(cards, 0, state) &&
      (state.phase != SpellPhase || !HasActivation(cards, 0, state))) ==> next == state
  {
    var current := state;
    while HasPlayable(cards, 0, current) ||
      (current.phase == SpellPhase && HasActivation(cards, 0, current))
      decreases ActionCount(current)
      invariant current.turn == state.turn && current.phase == state.phase
      invariant |current.hand| == |state.hand| && |current.permanents| == |state.permanents|
      invariant SumCounts(current.hand) <= SumCounts(state.hand)
      invariant current.life <= state.life
      invariant (!HasPlayable(cards, 0, state) &&
        (state.phase != SpellPhase || !HasActivation(cards, 0, state))) ==> current == state
    {
      var startCount := ActionCount(current);
      var playFromHand := HasPlayable(cards, 0, current);
      var index: nat := 0;
      var acted := false;
      while index < |cards| && !acted
        decreases |cards| - index
        invariant index <= |cards|
        invariant current.turn == state.turn && current.phase == state.phase
        invariant |current.hand| == |state.hand| && |current.permanents| == |state.permanents|
        invariant SumCounts(current.hand) <= SumCounts(state.hand)
        invariant current.life <= state.life
        invariant acted ==> ActionCount(current) < startCount
        invariant !acted ==> ActionCount(current) == startCount
        invariant acted || (if playFromHand then HasPlayable(cards, index, current)
                            else HasActivation(cards, index, current))
      {
        var card := cards[index];
        if playFromHand {
          if InPlayPhase(card, current) && card.canBePlayed(current) && card.shouldBePlayed(current) {
            current := card.play(current);
            acted := true;
          }
        } else {
          var activated := card.activate(current, cards);
          if activated != current {
            current := activated;
            acted := true;
          }
        }
        index := index + 1;
      }
      assert acted;
    }
    next := current;
  }

  method AddDrawnCardToHand(state: State, cards: seq<CardBehavior>, cardIndex: nat)
      returns (next: State)
    requires |state.hand| == |state.permanents|
    requires |cards| <= |state.hand|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    requires cardIndex < |cards|
    ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures next.turn == state.turn && next.phase == state.phase
  {
    assert cards[cardIndex].cardIndex() < |state.hand|;
    next := cards[cardIndex].addToHand(state);
  }

  method BeginTurn(state: State, cards: seq<CardBehavior>) returns (next: State)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures next.phase == SpellPhase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(state.hand) == 0 ==> next.mana == RecurringMana(state, cards, 0)
    ensures SumCounts(state.hand) == 0 ==> next.permanents == state.permanents
  {
    var refreshed := State(state.hand, state.permanents, RecurringMana(state, cards, 0),
      state.life, state.turn + 1, 0, LandPhase);
    ZeroCountsLength(|state.hand|);
    var afterCards := ResolveCardBehaviors(refreshed, cards);
    next := State(afterCards.hand, afterCards.permanents, afterCards.mana,
      afterCards.life, afterCards.turn, afterCards.landPlaysThisTurn, SpellPhase);
    if SumCounts(state.hand) == 0 {
      SumCountsZeroEntries(state.hand);
      assert SumCounts(afterCards.hand) <= SumCounts(refreshed.hand);
      assert SumCounts(refreshed.hand) == 0;
      assert SumCounts(afterCards.hand) == 0;
      NoPlayableWithEmptyHand(cards, 0, refreshed);
      assert !HasPlayable(cards, 0, refreshed);
      assert afterCards == refreshed;
      assert SumCounts(next.permanents) == SumCounts(state.permanents);
      assert next.mana == RecurringMana(state, cards, 0);
    }
  }

  method ResolveCurrentPhase(state: State, cards: seq<CardBehavior>) returns (next: State)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    requires state.phase == SpellPhase
    ensures next.turn == state.turn && next.phase == state.phase
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    next := ResolveCardBehaviors(state, cards);
  }

  method RunTurn(state: State, cards: seq<CardBehavior>) returns (next: State)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    var afterBeginning := BeginTurn(state, cards);
    next := ResolveCurrentPhase(afterBeginning, cards);
  }
}
