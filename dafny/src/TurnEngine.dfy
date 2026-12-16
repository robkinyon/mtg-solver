include "Decks.dfy"

module TurnEngine {
  import Decks
  import Utilities = TargetUtilities

  datatype PlayPhase = LandPhase | SpellPhase
  type CardType = string

  datatype GameState = GameState(
    hand: seq<nat>,
    permanents: seq<nat>,
    mana: nat,
    life: nat,
    turn: nat,
    landPlaysThisTurn: nat,
    phase: PlayPhase
  )

  // Read a count if its coordinate exists, otherwise return zero.
  function CountAt(counts: seq<nat>, index: nat): nat
  {
    if index < |counts| then counts[index] else 0
  }

  // Count physical cards across the supplied hand or permanent vector.
  function SumCounts(counts: seq<nat>): nat
  {
    Decks.SumCounts(counts, 0)
  }

  // Consume one card from the hand without making any card-specific changes.
  function RemoveFromHand(state: GameState, index: nat): (next: GameState)
    requires index < |state.hand| && state.hand[index] > 0
    ensures next == state.(hand := state.hand[index := state.hand[index] - 1])
    ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
  {
    Decks.SumCountsUpdate(state.hand, 0, index, state.hand[index] - 1);
    state.(hand := state.hand[index := state.hand[index] - 1])
  }

  // Move one card from the hand to permanents, leaving its effects to the card policy.
  function MoveToPermanents(state: GameState, index: nat): (next: GameState)
    requires index < |state.hand| && state.hand[index] > 0
    requires index < |state.permanents|
    ensures next == state.(hand := state.hand[index := state.hand[index] - 1],
                           permanents := state.permanents[index := state.permanents[index] + 1])
    ensures SumCounts(next.hand) + 1 == SumCounts(state.hand)
    ensures SumCounts(next.permanents) == SumCounts(state.permanents) + 1
  {
    var after := RemoveFromHand(state, index);
    Decks.SumCountsUpdate(state.permanents, 0, index, state.permanents[index] + 1);
    after.(permanents := state.permanents[index := state.permanents[index] + 1])
  }

  // Rank states for action-loop termination. A hand card counts twice so moving it to permanents
  // strictly decreases the rank.
  function ActionCount(state: GameState): nat {
    2 * SumCounts(state.hand) + SumCounts(state.permanents)
  }

  trait {:termination false} CardBehavior {
    // Return the classification used to choose the phase that may play this card.
    function cardType(): CardType
    // Return the stable catalog position used by the deck, hand, and permanent vectors.
    function cardIndex(): nat
    // Return the flag name without its leading double hyphen.
    function cliOption(): string
    // Report the modeled mana cost of playing one copy.
    function castingCost(): nat
    // Report the amount of mana produced each turn by one existing permanent of this type.
    function recurringMana(): nat
    // Report modeled direct damage per cast for effects that estimate pending damage.
    function damage(): nat
    // Report the attack damage of one ready permanent. Nonattackers have zero power.
    function power(): nat

    // Return the state after an applicable ability, or the unchanged state to decline activation.
    function activate(state: GameState, cards: seq<CardBehavior>): (next: GameState)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    // Check the card’s prerequisites for play, including an available copy in hand.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    // Express the deterministic solver policy for selecting this card when it can be played.
    function shouldBePlayed(state: GameState): bool

    // Apply the selected card’s state transition and decrease the size of the hand.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state) && shouldBePlayed(state)
      ensures next.turn == state.turn
      ensures next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures SumCounts(next.hand) < SumCounts(state.hand)
      ensures ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    // Place a drawn copy in hand without changing the other state fields. Behavior types may
    // override this method under the same contract.
    method addToHand(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand|
      ensures next == state.(hand := next.hand)
    {
      var index := cardIndex();
      Decks.SumCountsUpdate(state.hand, 0, index, state.hand[index] + 1);
      next := state.(hand := state.hand[index := state.hand[index] + 1]);
    }
  }

  // Apply the shared phase rule and the one-land-per-turn limit.
  function InPlayPhase(card: CardBehavior, state: GameState): bool
  {
    (card.cardType() == "Land" && state.phase == LandPhase && state.landPlaysThisTurn < 1) ||
    (card.cardType() != "Land" && state.phase == SpellPhase)
  }

  // Search the remaining catalog for a card that is legal in this phase and selected by policy.
  function HasPlayable(cards: seq<CardBehavior>, index: nat, state: GameState): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      (InPlayPhase(cards[index], state) && cards[index].canBePlayed(state) &&
        cards[index].shouldBePlayed(state)) || HasPlayable(cards, index + 1, state)
  }

  // Prove that no catalog entry can be played when every hand count is zero.
  lemma NoPlayableWithEmptyHand(cards: seq<CardBehavior>, index: nat, state: GameState)
    requires index <= |cards|
    requires SumCounts(state.hand) == 0
    ensures !HasPlayable(cards, index, state)
    decreases |cards| - index
  {
    if index < |cards| {
      var card := cards[index];
      Decks.ZeroSumEntries(state.hand, 0);
      assert CountAt(state.hand, card.cardIndex()) == 0;
      assert !card.canBePlayed(state);
      NoPlayableWithEmptyHand(cards, index + 1, state);
    }
  }

  // Sum the per-copy recurring mana from permanents for the remaining catalog entries.
  function RecurringMana(state: GameState, cards: seq<CardBehavior>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      CountAt(state.permanents, cards[index].cardIndex()) * cards[index].recurringMana()
        + RecurringMana(state, cards, index + 1)
  }

  // Sum attack damage from permanents that were already in play when the turn began.
  function CombatDamage(state: GameState, cards: seq<CardBehavior>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      CountAt(state.permanents, cards[index].cardIndex()) * cards[index].power()
        + CombatDamage(state, cards, index + 1)
  }

  // Search the remaining catalog for an ability that would change the state.
  function HasActivation(cards: seq<CardBehavior>, index: nat, state: GameState): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      cards[index].activate(state, cards) != state || HasActivation(cards, index + 1, state)
  }

  // Resolve the first eligible action in catalog order until no action remains. Prefer cards in
  // hand to activated abilities, which are considered in the spell phase.
  method ResolveCardBehaviors(state: GameState, cards: seq<CardBehavior>)
      returns (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures next.life <= state.life
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> next.landPlaysThisTurn <= 1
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
      invariant state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> current.landPlaysThisTurn <= 1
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
        invariant state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> current.landPlaysThisTurn <= 1
        invariant acted ==> ActionCount(current) < startCount
        invariant !acted ==> ActionCount(current) == startCount
        invariant acted || (if playFromHand then HasPlayable(cards, index, current)
                            else HasActivation(cards, index, current))
      {
        var card := cards[index];
        // The engine owns the land allowance. Preserve it across nonland actions.
        var landPlays := current.landPlaysThisTurn;
        if playFromHand {
          if InPlayPhase(card, current) && card.canBePlayed(current) && card.shouldBePlayed(current) {
            if card.cardType() == "Land" {
              landPlays := landPlays + 1;
            }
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
        if acted && current.landPlaysThisTurn != landPlays {
          current := current.(landPlaysThisTurn := landPlays);
        }
        index := index + 1;
      }
      assert acted;
    }
    next := current;
  }

  // Dispatch a drawn catalog index to that card’s hand update.
  method AddDrawnCardToHand(state: GameState, cards: seq<CardBehavior>, cardIndex: nat)
      returns (next: GameState)
    requires cardIndex < |cards|
    requires cards[cardIndex].cardIndex() < |state.hand|
    ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures next.turn == state.turn && next.phase == state.phase
  {
    next := cards[cardIndex].addToHand(state);
  }

  // Refresh mana, resolve the land phase, and attack with the permanents from the previous turn
  // before entering the spell phase.
  method {:isolate_assertions} BeginTurn(state: GameState, cards: seq<CardBehavior>) returns (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures next.phase == SpellPhase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures SumCounts(state.hand) == 0 ==> next.mana == RecurringMana(state, cards, 0)
    ensures SumCounts(state.hand) == 0 ==> next.permanents == state.permanents
    ensures SumCounts(state.hand) == 0 ==>
      next.life == Utilities.Max(0, state.life - CombatDamage(state, cards, 0))
  {
    var refreshed := GameState(state.hand, state.permanents, RecurringMana(state, cards, 0),
      state.life, state.turn + 1, 0, LandPhase);
    var afterCards := ResolveCardBehaviors(refreshed, cards);
    next := afterCards.(
      life := Utilities.Max(0, afterCards.life - CombatDamage(state, cards, 0)) as nat,
      phase := SpellPhase);
    if SumCounts(state.hand) == 0 {
      NoPlayableWithEmptyHand(cards, 0, refreshed);
    }
  }

  // Resolve the spell phase of a turn that has already begun.
  method ResolveCurrentPhase(state: GameState, cards: seq<CardBehavior>) returns (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    requires state.phase == SpellPhase
    ensures next.turn == state.turn && next.phase == state.phase
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    next := ResolveCardBehaviors(state, cards);
  }

  // Refresh the turn and resolve both phases after the caller has applied any draw.
  method RunTurn(state: GameState, cards: seq<CardBehavior>) returns (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    var afterBeginning := BeginTurn(state, cards);
    next := afterBeginning;
    if afterBeginning.life > 0 {
      next := ResolveCurrentPhase(afterBeginning, cards);
    }
  }
}
