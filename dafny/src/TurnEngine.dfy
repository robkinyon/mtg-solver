include "Decks.dfy"

module TurnEngine {
  import Decks
  import Utilities = TargetUtilities

  datatype PlayPhase = LandPhase | SpellPhase
  datatype PolicyAction = Pass | Cast(index: nat) | UseAbility(index: nat)
  datatype PhaseMove = PhaseMove(next: GameState, action: PolicyAction)
  datatype CardType = Land | Instant | Artifact | Creature
  datatype MatchCardMode = Unrestricted | InactiveWhenAbsent | ManaLand | VanillaCreature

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
    // Report a creature’s toughness, or zero for other permanents.
    function toughness(): nat

    // Opt into the compact deterministic match transition only for these ordinary permanents.
    // Cards with other effects use the general turn engine. Absent-only cards cannot activate
    // when no copy is on the battlefield.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == ManaLand ==> (cardType() == Land && castingCost() == 0 &&
        recurringMana() > 0 && power() == 0 && toughness() == 0 && damage() == 0)
      ensures matchCardMode() == VanillaCreature ==> (cardType() == Creature && castingCost() > 0 &&
        recurringMana() == 0 && power() > 0 && toughness() > 0 && damage() == 0)

    // Express the default policy for using an available ability.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures matchCardMode() == ManaLand || matchCardMode() == VanillaCreature ==> !shouldActivate(state, cards)
      ensures matchCardMode() == InactiveWhenAbsent && CountAt(state.permanents, cardIndex()) == 0 ==> !shouldActivate(state, cards)

    // Apply an available ability, or preserve the state if it is unavailable.
    function activate(state: GameState): (next: GameState)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    // Check the card’s prerequisites for play, including an available copy in hand.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
      ensures matchCardMode() == ManaLand ==> (canBePlayed(state) ==
        (cardIndex() < |state.permanents| && CountAt(state.hand, cardIndex()) > 0))
      ensures matchCardMode() == VanillaCreature ==> (canBePlayed(state) ==
        (cardIndex() < |state.permanents| && CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()))
    // Express the deterministic solver policy for selecting this card when it can be played.
    function shouldBePlayed(state: GameState): bool
      ensures matchCardMode() == ManaLand ==> shouldBePlayed(state) == (state.phase == LandPhase)
      ensures matchCardMode() == VanillaCreature ==> shouldBePlayed(state) == (state.phase == SpellPhase)

    // Apply the selected card’s state transition and decrease the size of the hand.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next.turn == state.turn
      ensures next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures SumCounts(next.hand) < SumCounts(state.hand)
      ensures ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life
      ensures matchCardMode() == ManaLand ==> (next ==
        MoveToPermanents(state, cardIndex()).(mana := state.mana + recurringMana()))
      ensures matchCardMode() == VanillaCreature ==> (next ==
        MoveToPermanents(state, cardIndex()).(mana := state.mana - castingCost()))

    // Place a drawn copy in hand without changing the other state fields. Behavior types may
    // override this method under the same contract.
    method addToHand(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand|
      ensures next == state.(hand := next.hand)
      ensures matchCardMode() == ManaLand || matchCardMode() == VanillaCreature ==>
        next == state.(hand := state.hand[cardIndex() := state.hand[cardIndex()] + 1])
    {
      var index := cardIndex();
      Decks.SumCountsUpdate(state.hand, 0, index, state.hand[index] + 1);
      next := state.(hand := state.hand[index := state.hand[index] + 1]);
    }
  }

  // Apply the shared phase rule and the one-land-per-turn limit.
  function InPlayPhase(card: CardBehavior, state: GameState): bool
  {
    (card.cardType() == Land && state.phase == LandPhase && state.landPlaysThisTurn < 1) ||
    (card.cardType() != Land && state.phase == SpellPhase)
  }

  // Search the remaining catalog for a card that is legal in this phase and selected by policy.
  ghost function HasPlayable(cards: seq<CardBehavior>, index: nat, state: GameState): bool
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
      var count := CountAt(state.permanents, cards[index].cardIndex());
      (if count == 0 then 0 else count * cards[index].recurringMana())
        + RecurringMana(state, cards, index + 1)
  }

  // Sum attack damage from permanents that were already in play when the turn began.
  function CombatDamage(state: GameState, cards: seq<CardBehavior>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      var count := CountAt(state.permanents, cards[index].cardIndex());
      (if count == 0 then 0 else count * cards[index].power())
        + CombatDamage(state, cards, index + 1)
  }

  // Search the remaining catalog for an ability that would change the state.
  ghost function HasActivation(cards: seq<CardBehavior>, index: nat, state: GameState): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      (cards[index].shouldActivate(state, cards) && cards[index].activate(state) != state) ||
      HasActivation(cards, index + 1, state)
  }

  // Play a legal card and account for its use of the shared land allowance.
  method PlayCard(card: CardBehavior, state: GameState) returns (next: GameState)
    requires card.cardIndex() < |state.permanents|
    requires InPlayPhase(card, state) && card.canBePlayed(state)
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) < SumCounts(state.hand)
    ensures ActionCount(next) < ActionCount(state)
    ensures next.life <= state.life
    ensures next.landPlaysThisTurn == state.landPlaysThisTurn + (if card.cardType() == Land then 1 else 0)
  {
    next := card.play(state);
    next := next.(landPlaysThisTurn := state.landPlaysThisTurn + (if card.cardType() == Land then 1 else 0));
  }

  // Take one default action in catalog order, prioritizing plays over activations.
  method {:isolate_assertions} NextPolicyAction(state: GameState, cards: seq<CardBehavior>)
      returns (next: GameState, action: PolicyAction)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures next.life <= state.life
    ensures action.Pass? <==> next == state
    ensures !action.Pass? ==> action.index < |cards|
    ensures next != state ==> ActionCount(next) < ActionCount(state)
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> next.landPlaysThisTurn <= 1
    ensures next == state <==> (!HasPlayable(cards, 0, state) &&
      (state.phase != SpellPhase || !HasActivation(cards, 0, state)))
  {
    for i: nat := 0 to |cards|
      invariant HasPlayable(cards, 0, state) == HasPlayable(cards, i, state)
    {
      var card := cards[i];
      if card.canBePlayed(state) && InPlayPhase(card, state) && card.shouldBePlayed(state) {
        next := PlayCard(card, state);
        action := Cast(i);
        return;
      }
    }
    if state.phase == SpellPhase {
      for i: nat := 0 to |cards|
        invariant HasActivation(cards, 0, state) == HasActivation(cards, i, state)
      {
        var card := cards[i];
        if card.shouldActivate(state, cards) {
          var acted := card.activate(state);
          if acted != state {
            return acted, UseAbility(i);
          }
        }
      }
    }
    return state, Pass;
  }

  // Resolve each default action until the phase reaches a state with no action.
  method {:isolate_assertions} ResolveCardBehaviors(state: GameState, cards: seq<CardBehavior>)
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
    if state.phase == LandPhase {
      var resolved, _ := NextPolicyAction(state, cards);
      next := resolved;
      return;
    }
    next := state;
    while true
      decreases ActionCount(next)
      invariant next.turn == state.turn && next.phase == state.phase
      invariant |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      invariant SumCounts(next.hand) <= SumCounts(state.hand)
      invariant next.life <= state.life
      invariant state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> next.landPlaysThisTurn <= 1
      invariant (!HasPlayable(cards, 0, state) &&
        (state.phase != SpellPhase || !HasActivation(cards, 0, state))) ==> next == state
    {
      var after, action := NextPolicyAction(next, cards);
      if action.Pass? {
        break;
      }
      next := after;
    }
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

  // Refresh resources from the prior turn and reset the shared land allowance.
  function StartTurn(state: GameState, cards: seq<CardBehavior>): GameState
  {
    state.(mana := RecurringMana(state, cards, 0), turn := state.turn + 1,
      landPlaysThisTurn := 0, phase := LandPhase)
  }

  // Apply combat from creatures already in play before this turn.
  function FinishLandPhase(before: GameState, afterLand: GameState, cards: seq<CardBehavior>): (next: GameState)
    ensures next.turn == afterLand.turn && next.phase == SpellPhase
    ensures next.life <= afterLand.life
    ensures next.hand == afterLand.hand && next.permanents == afterLand.permanents
  {
    afterLand.(life := Utilities.Max(0, afterLand.life - CombatDamage(before, cards, 0)) as nat,
      phase := SpellPhase)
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
    var refreshed := StartTurn(state, cards);
    var afterCards := ResolveCardBehaviors(refreshed, cards);
    next := FinishLandPhase(state, afterCards, cards);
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
