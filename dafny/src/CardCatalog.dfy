include "GoldfishTurn.dfy"

module CardCatalog {
  import opened GoldfishTurnKernel

  class Mountain extends CardBehavior {
    constructor() {}
    function cardType(): CardType { "Land" }
    function cardIndex(): nat { 0 }
    function cliOption(): string { "mountain" }
    function castingCost(): nat { 0 }
    function recurringMana(): nat { 1 }
    function damage(): nat { 0 }

    function activate(state: State, cards: seq<CardBehavior>): (next: State)
      ensures next == state
    { state }

    function canBePlayed(state: State): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.hand| && cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0
    }

    function shouldBePlayed(state: State): bool
    {
      state.phase == LandPhase
    }

    method play(state: State) returns (next: State)
      requires cardIndex() < |state.hand| && cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures ActionCount(next) < ActionCount(state)
      ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
      ensures SumCounts(next.permanents) == SumCounts(state.permanents) + 1
      ensures next.mana == state.mana + 1
      ensures next.life == state.life
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn + 1
    {
      next := State(
        state.hand[cardIndex() := state.hand[cardIndex()] - 1],
        state.permanents[cardIndex() := state.permanents[cardIndex()] + 1],
        state.mana + 1, state.life, state.turn,
        state.landPlaysThisTurn + 1, state.phase
      );
    }

    method addToHand(state: State) returns (next: State)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures next.permanents == state.permanents
      ensures next.mana == state.mana && next.life == state.life && next.turn == state.turn
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn && next.phase == state.phase
    {
      next := State(state.hand[cardIndex() := state.hand[cardIndex()] + 1],
        state.permanents, state.mana, state.life, state.turn,
        state.landPlaysThisTurn, state.phase);
    }
  }

  class LightningBolt extends CardBehavior {
    constructor() {}
    function cardType(): CardType { "Instant" }
    function cardIndex(): nat { 1 }
    function cliOption(): string { "lightning-bolt" }
    function castingCost(): nat { 1 }
    function recurringMana(): nat { 0 }
    function damage(): nat { 3 }

    function activate(state: State, cards: seq<CardBehavior>): (next: State)
      ensures next == state
    { state }

    function canBePlayed(state: State): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.hand| && cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()
    }

    function shouldBePlayed(state: State): bool
    {
      state.phase == SpellPhase
    }

    method play(state: State) returns (next: State)
      requires cardIndex() < |state.hand| && cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures ActionCount(next) < ActionCount(state)
      ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
      ensures next.permanents == state.permanents
      ensures next.mana + 1 == state.mana
      ensures next.life == (if state.life <= damage() then 0 else state.life - damage())
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
    {
      SumCountsAfterUpdate(state.hand, cardIndex(), state.hand[cardIndex()] - 1);
      next := State(
        state.hand[cardIndex() := state.hand[cardIndex()] - 1],
        state.permanents, state.mana - castingCost(),
        if state.life <= damage() then 0 else state.life - damage(),
        state.turn, state.landPlaysThisTurn, state.phase
      );
    }

    method addToHand(state: State) returns (next: State)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures next.permanents == state.permanents
      ensures next.mana == state.mana && next.life == state.life && next.turn == state.turn
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn && next.phase == state.phase
    {
      next := State(state.hand[cardIndex() := state.hand[cardIndex()] + 1],
        state.permanents, state.mana, state.life, state.turn,
        state.landPlaysThisTurn, state.phase);
    }
  }

  class MoxRuby extends CardBehavior {
    constructor() {}
    function cardType(): CardType { "Artifact" }
    function cardIndex(): nat { 2 }
    function cliOption(): string { "mox-ruby" }
    function castingCost(): nat { 0 }
    function recurringMana(): nat { 1 }
    function damage(): nat { 0 }

    function activate(state: State, cards: seq<CardBehavior>): (next: State)
      ensures next == state
    { state }

    function canBePlayed(state: State): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.hand| && cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()
    }

    function shouldBePlayed(state: State): bool
    {
      state.phase == SpellPhase
    }

    method play(state: State) returns (next: State)
      requires cardIndex() < |state.hand| && cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures ActionCount(next) < ActionCount(state)
      ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
      ensures next.permanents == state.permanents[cardIndex() := state.permanents[cardIndex()] + 1]
      ensures SumCounts(next.permanents) == SumCounts(state.permanents) + 1
      ensures next.mana == state.mana + 1
      ensures next.life == state.life
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
    {
      SumCountsAfterUpdate(state.hand, cardIndex(), state.hand[cardIndex()] - 1);
      SumCountsAfterUpdate(state.permanents, cardIndex(), state.permanents[cardIndex()] + 1);
      next := State(
        state.hand[cardIndex() := state.hand[cardIndex()] - 1],
        state.permanents[cardIndex() := state.permanents[cardIndex()] + 1],
        state.mana + 1, state.life, state.turn,
        state.landPlaysThisTurn, state.phase
      );
    }

    method addToHand(state: State) returns (next: State)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures next.permanents == state.permanents
      ensures next.mana == state.mana && next.life == state.life && next.turn == state.turn
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn && next.phase == state.phase
    {
      SumCountsAfterUpdate(state.hand, cardIndex(), state.hand[cardIndex()] + 1);
      next := State(state.hand[cardIndex() := state.hand[cardIndex()] + 1],
        state.permanents, state.mana, state.life, state.turn,
        state.landPlaysThisTurn, state.phase);
    }
  }

  function PendingSpells(state: State, cards: seq<CardBehavior>, index: nat): (nat, nat)
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then (0, 0) else
      var (cost, damage) := PendingSpells(state, cards, index + 1);
      var card := cards[index];
      var count := CountAt(state.hand, card.cardIndex());
      if card.castingCost() == 0 || !card.shouldBePlayed(state) then (cost, damage) else
        (cost + count * card.castingCost(), damage + count * card.damage())
  }

  class BlackLotus extends CardBehavior {
    constructor() {}
    function cardType(): CardType { "Artifact" }
    function cardIndex(): nat { 3 }
    function cliOption(): string { "black-lotus" }
    function castingCost(): nat { 0 }
    function recurringMana(): nat { 0 }
    function damage(): nat { 0 }

    function canBePlayed(state: State): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.hand| && cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()
    }

    function shouldBePlayed(state: State): bool
    {
      state.phase == SpellPhase
    }

    method play(state: State) returns (next: State)
      requires cardIndex() < |state.hand| && cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures ActionCount(next) < ActionCount(state)
      ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
      ensures SumCounts(next.permanents) == SumCounts(state.permanents) + 1
      ensures next.mana == state.mana
      ensures next.life == state.life
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
    {
      SumCountsAfterUpdate(state.hand, cardIndex(), state.hand[cardIndex()] - 1);
      SumCountsAfterUpdate(state.permanents, cardIndex(), state.permanents[cardIndex()] + 1);
      next := State(
        state.hand[cardIndex() := state.hand[cardIndex()] - 1],
        state.permanents[cardIndex() := state.permanents[cardIndex()] + 1],
        state.mana, state.life, state.turn,
        state.landPlaysThisTurn, state.phase
      );
    }

    function sacrificeMana(): nat { 3 }

    function shouldActivate(state: State, cards: seq<CardBehavior>): bool
    {
      if state.life == 0 || CountAt(state.permanents, cardIndex()) == 0 then false else
        var (cost, damage) := PendingSpells(state, cards, 0);
        cost >= state.mana + sacrificeMana() ||
          (cost > state.mana && cost <= state.mana + sacrificeMana() && damage >= state.life)
    }

    function activate(state: State, cards: seq<CardBehavior>): (next: State)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life
    {
      if !shouldActivate(state, cards) then state else
        assert cardIndex() < |state.permanents|;
        var remaining := state.permanents[cardIndex()] - 1;
        SumCountsAfterUpdate(state.permanents, cardIndex(), remaining);
        state.(permanents := state.permanents[cardIndex() := remaining],
               mana := state.mana + sacrificeMana())
    }

    method addToHand(state: State) returns (next: State)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures next.permanents == state.permanents
      ensures next.mana == state.mana && next.life == state.life && next.turn == state.turn
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn && next.phase == state.phase
    {
      SumCountsAfterUpdate(state.hand, cardIndex(), state.hand[cardIndex()] + 1);
      next := State(state.hand[cardIndex() := state.hand[cardIndex()] + 1],
        state.permanents, state.mana, state.life, state.turn,
        state.landPlaysThisTurn, state.phase);
    }
  }

  method BuiltInCardCatalog() returns (cards: seq<CardBehavior>)
    ensures forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
  {
    var mountain: CardBehavior := new Mountain();
    var bolt: CardBehavior := new LightningBolt();
    var moxRuby: CardBehavior := new MoxRuby();
    var lotus: CardBehavior := new BlackLotus();
    cards := [mountain, bolt, moxRuby, lotus];
  }

  method CatalogResolverContractProof()
  {
    var cards := BuiltInCardCatalog();
    var initial := State(
      ZeroCounts(|cards|),
      ZeroCounts(|cards|),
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

  method MoxRubyBehaviorProof()
  {
    var mox: MoxRuby := new MoxRuby();
    var state := State([0, 0, 1], [0, 0, 0], 0, 20, 1, 0, SpellPhase);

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

  method CurrentPhaseResolverContractProof()
  {
    var cards := BuiltInCardCatalog();
    var state := State(
      ZeroCounts(|cards|),
      ZeroCounts(|cards|),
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
