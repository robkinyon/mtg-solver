include "TurnEngine.dfy"

module CardCatalog {
  import opened TurnEngine
  import Decks
  import Utilities = TargetUtilities

  class Mountain extends CardBehavior {
    // Construct the stateless Mountain behavior used by the catalog.
    constructor() {}
    // Classify Mountain as a land for phase and land-limit checks.
    function cardType(): CardType { Land }
    // Declare the ordinary match behavior supported by this card.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == ManaLand
    { ManaLand }
    // Use the Mountain coordinate at the start of the catalog.
    function cardIndex(): nat { 0 }
    // Name the flag that supplies Mountain copies.
    function cliOption(): string { "mountain" }
    // Report zero mana cost for a land play.
    function castingCost(): nat { 0 }
    // Supply one red mana each turn for each Mountain in play.
    function recurringMana(): nat { 1 }
    // Report no direct damage from playing a Mountain.
    function damage(): nat { 0 }
    // This card does not attack.
    function power(): nat { 0 }
    // This card is not a creature.
    function toughness(): nat { 0 }

    // Keep the state unchanged because recurring land mana is handled at turn start.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures !shouldActivate(state, cards)
    { false }

    function activate(state: GameState): (next: GameState)
      ensures next == state
    { state }

    // Check that the Mountain slots are present and the hand contains a copy.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
      ensures canBePlayed(state) == (cardIndex() < |state.permanents| && CountAt(state.hand, cardIndex()) > 0)
    {
      cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0
    }

    // Select Mountain in the land phase. The resolver checks the land allowance separately.
    function shouldBePlayed(state: GameState): bool
      ensures shouldBePlayed(state) == (state.phase == LandPhase)
    {
      state.phase == LandPhase
    }

    // Move a Mountain to the battlefield and produce one mana now. The engine uses the land play.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next == MoveToPermanents(state, cardIndex()).(mana := state.mana + 1)
    {
      next := MoveToPermanents(state, cardIndex()).(mana := state.mana + 1);
    }

  }

  class LightningBolt extends CardBehavior {
    // Construct the stateless LightningBolt behavior used by the catalog.
    constructor() {}
    // Classify Lightning Bolt as an instant handled in the spell phase.
    function cardType(): CardType { Instant }
    // Declare the ordinary match behavior supported by this card.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == InactiveWhenAbsent
    { InactiveWhenAbsent }
    // Use the Lightning Bolt coordinate in the catalog.
    function cardIndex(): nat { 1 }
    // Name the flag that supplies Lightning Bolt copies.
    function cliOption(): string { "lightning-bolt" }
    // Charge one red mana to cast Lightning Bolt.
    function castingCost(): nat { 1 }
    // Report no recurring mana because Lightning Bolt does not become a permanent.
    function recurringMana(): nat { 0 }
    // Report three damage per Lightning Bolt for spell and Lotus policy calculations.
    function damage(): nat { 3 }
    // This card does not attack.
    function power(): nat { 0 }
    // This card is not a creature.
    function toughness(): nat { 0 }

    // Keep the state unchanged because Lightning Bolt has no permanent ability.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures !shouldActivate(state, cards)
    { false }

    function activate(state: GameState): (next: GameState)
      ensures next == state
    { state }

    // Check vector bounds, the presence of a Bolt in hand, and sufficient mana.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()
    }

    // Favor casting Lightning Bolt in the spell phase. canBePlayed checks affordability.
    function shouldBePlayed(state: GameState): bool
    {
      state.phase == SpellPhase
    }

    // Spend the mana, remove the Bolt from hand, and subtract its damage with life floored at zero.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next == RemoveFromHand(state, cardIndex()).(
        mana := state.mana - castingCost(),
        life := Utilities.Max(0, state.life - damage()) as nat)
    {
      next := RemoveFromHand(state, cardIndex()).(
        mana := state.mana - castingCost(),
        life := Utilities.Max(0, state.life - damage()) as nat);
    }

  }

  class MoxRuby extends CardBehavior {
    // Construct the stateless MoxRuby behavior used by the catalog.
    constructor() {}
    // Classify Mox Ruby as an artifact played in the spell phase.
    function cardType(): CardType { Artifact }
    // Declare the ordinary match behavior supported by this card.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == InactiveWhenAbsent
    { InactiveWhenAbsent }
    // Use the Mox Ruby coordinate in the catalog.
    function cardIndex(): nat { 2 }
    // Name the flag that supplies Mox Ruby copies.
    function cliOption(): string { "mox-ruby" }
    // Report zero mana cost for casting Mox Ruby.
    function castingCost(): nat { 0 }
    // Supply one red mana each turn for each Mox Ruby in play.
    function recurringMana(): nat { 1 }
    // Report no direct damage from casting Mox Ruby.
    function damage(): nat { 0 }
    // This card does not attack.
    function power(): nat { 0 }
    // This card is not a creature.
    function toughness(): nat { 0 }

    // Keep the state unchanged because recurring artifact mana is handled at turn start.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures !shouldActivate(state, cards)
    { false }

    function activate(state: GameState): (next: GameState)
      ensures next == state
    { state }

    // Check vector bounds and the presence of a Mox in hand. It costs no mana.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0
    }

    // Select Mox Ruby during the spell phase.
    function shouldBePlayed(state: GameState): bool
    {
      state.phase == SpellPhase
    }

    // Move a Mox to the battlefield and produce one mana immediately without using a land play.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next == MoveToPermanents(state, cardIndex()).(mana := state.mana + 1)
    {
      next := MoveToPermanents(state, cardIndex()).(mana := state.mana + 1);
    }

  }

  // Sum the casting cost and direct damage of pending nonfree cards selected by policy. The
  // estimate includes unaffordable spells for the Lotus decision.
  function PendingSpells(state: GameState, cards: seq<CardBehavior>, index: nat): (nat, nat)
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
    // Construct the stateless BlackLotus behavior used by the catalog.
    constructor() {}
    // Classify Black Lotus as an artifact played in the spell phase.
    function cardType(): CardType { Artifact }
    // Declare the ordinary match behavior supported by this card.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == InactiveWhenAbsent
    { InactiveWhenAbsent }
    // Use the Black Lotus coordinate in the catalog.
    function cardIndex(): nat { 3 }
    // Name the flag that supplies Black Lotus copies.
    function cliOption(): string { "black-lotus" }
    // Report zero mana cost for casting Black Lotus.
    function castingCost(): nat { 0 }
    // Report no recurring mana. A Lotus produces mana only when sacrificed.
    function recurringMana(): nat { 0 }
    // Report no direct damage from casting Black Lotus.
    function damage(): nat { 0 }
    // This card does not attack.
    function power(): nat { 0 }
    // This card is not a creature.
    function toughness(): nat { 0 }

    // Check vector bounds and the presence of a Lotus in hand. It costs no mana.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0
    }

    // Select Black Lotus for casting in the spell phase, independently of the sacrifice decision.
    function shouldBePlayed(state: GameState): bool
    {
      state.phase == SpellPhase
    }

    // Move one Black Lotus to the battlefield without producing mana yet.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next == MoveToPermanents(state, cardIndex())
    {
      next := MoveToPermanents(state, cardIndex());
    }

    // Report the one-time mana produced by sacrificing one Black Lotus.
    function sacrificeMana(): nat { 3 }

    // Preserve a Lotus until pending spells need all three extra mana or can use the extra mana to
    // deliver lethal damage.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures CountAt(state.permanents, cardIndex()) == 0 ==> !shouldActivate(state, cards)
    {
      if state.life == 0 || CountAt(state.permanents, cardIndex()) == 0 then false else
        var (cost, damage) := PendingSpells(state, cards, 0);
        cost >= state.mana + sacrificeMana() ||
          (cost > state.mana && cost <= state.mana + sacrificeMana() && damage >= state.life)
    }

    // Sacrifice one available Black Lotus permanent and add three mana.
    function activate(state: GameState): (next: GameState)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life
    {
      if state.life == 0 || CountAt(state.permanents, cardIndex()) == 0 then state else
        assert cardIndex() < |state.permanents|;
        var remaining := state.permanents[cardIndex()] - 1;
        Decks.SumCountsUpdate(state.permanents, 0, cardIndex(), remaining);
        state.(permanents := state.permanents[cardIndex() := remaining],
               mana := state.mana + sacrificeMana())
    }

  }

  class JackalPup extends CardBehavior {
    // Construct the stateless Jackal Pup behavior used by the catalog.
    constructor() {}
    // Classify Jackal Pup as a creature played in the spell phase.
    function cardType(): CardType { Creature }
    // Declare the ordinary match behavior supported by this card.
    function matchCardMode(): MatchCardMode
      ensures matchCardMode() == VanillaCreature
    { VanillaCreature }
    // Use the Jackal Pup coordinate in the catalog.
    function cardIndex(): nat { 4 }
    // Name the flag that supplies Jackal Pup copies.
    function cliOption(): string { "jackal-pup" }
    // Spend one mana to cast Jackal Pup.
    function castingCost(): nat { 1 }
    // Jackal Pup produces no mana.
    function recurringMana(): nat { 0 }
    // Casting Jackal Pup deals no immediate damage.
    function damage(): nat { 0 }
    // Report the damage dealt by one attacking Jackal Pup.
    function power(): nat { 2 }
    // Report the creature's toughness.
    function toughness(): nat { 1 }

    // Jackal Pup has no activated ability in the simulator.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
      ensures !shouldActivate(state, cards)
    { false }

    function activate(state: GameState): (next: GameState)
      ensures next == state
    { state }

    // Require an available copy and enough mana to cast it.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
      ensures canBePlayed(state) == (cardIndex() < |state.permanents| && CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost())
    {
      cardIndex() < |state.permanents| &&
        CountAt(state.hand, cardIndex()) > 0 && state.mana >= castingCost()
    }

    // Cast an affordable Jackal Pup during the spell phase.
    function shouldBePlayed(state: GameState): bool
      ensures shouldBePlayed(state) == (state.phase == SpellPhase)
    {
      state.phase == SpellPhase
    }

    // Move Jackal Pup to the battlefield. Combat sees it starting on the following turn.
    method play(state: GameState) returns (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next == MoveToPermanents(state, cardIndex()).(mana := state.mana - castingCost())
    {
      next := MoveToPermanents(state, cardIndex()).(mana := state.mana - castingCost());
    }
  }

  // Keep CLI names unambiguous and reserve --help for usage.
  ghost predicate CatalogFlagsAreUsable(cards: seq<CardBehavior>)
  {
    (forall i | 0 <= i < |cards| :: cards[i].cliOption() != "" && cards[i].cliOption() != "help" && cards[i].cliOption() != "lookahead") &&
    (forall i, j | 0 <= i < j < |cards| :: cards[i].cliOption() != cards[j].cliOption())
  }

  // Construct the card behaviors in the stable order shared by all count vectors and CLI flags.
  method BuiltInCardCatalog() returns (cards: seq<CardBehavior>)
    ensures forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
    ensures CatalogFlagsAreUsable(cards)
  {
    var mountain: CardBehavior := new Mountain();
    var bolt: CardBehavior := new LightningBolt();
    var moxRuby: CardBehavior := new MoxRuby();
    var lotus: CardBehavior := new BlackLotus();
    var jackalPup: CardBehavior := new JackalPup();
    cards := [mountain, bolt, moxRuby, lotus, jackalPup];
  }
}
