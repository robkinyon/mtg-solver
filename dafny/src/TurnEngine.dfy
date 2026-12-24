include "Decks.dfy"
include "Mana.dfy"
include "CatalogOrder.dfy"

module TurnEngine {
  import Decks
  import opened Mana
  import CatalogOrder
  import Utilities = TargetUtilities

  datatype PlayPhase = LandPhase | SpellPhase
  datatype PolicyAction = Pass | Cast(index: nat) | UseAbility(index: nat, color: Color)
  datatype PhaseMove = PhaseMove(next: GameState, action: PolicyAction)
  datatype CardType = Land | Instant | Artifact | Creature

  // Immutable policy parameters, shared by all cards in an analysis.
  datatype Strategy = Strategy(lookahead: nat, preferCreatures: bool,
    preferAffordableLands: bool, reserveManaCreatures: bool, conserveSacrificeMana: bool,
    attack: bool, block: bool, pumpCombat: bool, preferStrongestTarget: bool,
    redirectDamage: bool, defensiveReplies: bool)

  const DefaultStrategy := Strategy(2, true, true, true, true, true, true, true, true, true, true)

  function StrategyOf(cards: seq<CardBehavior>): Strategy
  { if |cards| == 0 then DefaultStrategy else cards[0].strategy() }

  datatype GameState = GameState(
    hand: seq<nat>,
    permanents: seq<nat>,
    mana: ManaPool,
    life: nat,
    turn: nat,
    landPlaysThisTurn: nat,
    phase: PlayPhase,
    sources: seq<TapSource> := []
  )

  // Every card's index is its coordinate in deck, hand, and permanent counts.
  ghost predicate IndexedCatalog(cards: seq<CardBehavior>)
  {
    forall i | 0 <= i < |cards| :: cards[i].cardIndex() == i
  }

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
    function strategy(): Strategy
    // Return the classification used to choose the phase that may play this card.
    function cardType(): CardType
    // Return the stable catalog position used by the deck, hand, and permanent vectors.
    function cardIndex(): nat
    // Return the printed card name.
    function cardName(): string
    // Report the modeled mana cost of playing one copy.
    function castingCost(): ManaCost
    // Report the colors of the mana ability activated by tapping this permanent.
    function tapColors(): seq<Color>
    // Report modeled direct damage per cast for effects that estimate pending damage.
    function damage(): nat
    function boost(): nat
    function destroysNonblack(): bool
    function isBlack(): bool
    function isArtifact(): bool
    // Report damage dealt by an activated ability.
    function activationDamage(): nat
    // Amount of mana supplied by a sacrifice ability, if any.
    function activationMana(): nat
    function choosesManaColor(): bool
    // Report the attack damage of one ready permanent. Nonattackers have zero power.
    function power(): nat
    // Report a creature’s toughness, or zero for other permanents.
    function toughness(): nat
    // Report the power granted to each other attacking creature by this attacker.
    function battleCry(): nat
    // Require another participant when attacking or blocking.
    function requiresCompanion(): bool
    // Report damage triggered on the controller by a hit to this permanent.
    function damageToController(amount: nat): nat

    // Express the default policy for using an available ability.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool

    // Apply an available ability, or preserve the state if it is unavailable.
    function activate(state: GameState, color: Color): (next: GameState)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    // Check the card’s prerequisites for play, including an available copy in hand.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    // Express the deterministic solver policy for selecting this card when it can be played.
    function shouldBePlayed(state: GameState): bool

    // Apply the selected card’s state transition and decrease the size of the hand.
    function play(state: GameState): (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next.turn == state.turn
      ensures next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures SumCounts(next.hand) < SumCounts(state.hand)
      ensures ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life

    // Place a drawn copy in hand without changing the other state fields. Behavior types may
    // override this method under the same contract.
    function addToHand(state: GameState): (next: GameState)
      requires cardIndex() < |state.hand|
      ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
      ensures |next.hand| == |state.hand|
      ensures next == state.(hand := next.hand)
    {
      var index := cardIndex();
      Decks.SumCountsUpdate(state.hand, 0, index, state.hand[index] + 1);
      state.(hand := state.hand[index := state.hand[index] + 1])
    }
  }

  // Targeted instants are selected by combat and interaction policies with a legal target.
  function CanCastTargeted(card: CardBehavior, state: GameState): bool
  { CountAt(state.hand, card.cardIndex()) > 0 && CanFund(state, card.castingCost()) }

  function CastTargeted(card: CardBehavior, state: GameState): (next: GameState)
    requires CanCastTargeted(card, state)
    ensures next == state.(hand := next.hand, mana := next.mana, sources := next.sources)
    ensures |next.hand| == |state.hand| && ActionCount(next) < ActionCount(state)
    ensures SumCounts(next.hand) < SumCounts(state.hand)
  {
    RemoveFromHand(PayCost(state, card.castingCost()), card.cardIndex())
  }

  // Apply the shared phase rule and the one-land-per-turn limit.
  function InPlayPhase(card: CardBehavior, state: GameState): bool
  {
    (card.cardType() == Land && state.phase == LandPhase && state.landPlaysThisTurn < 1) ||
    (card.cardType() != Land && state.phase == SpellPhase)
  }

  predicate IsManaSource(card: CardBehavior)
  { card.cardType() == Land || (card.cardType() == Artifact && (|card.tapColors()| > 0 || card.activationMana() > 0)) }

  // The combined cost of every spell in hand.
  function HandCost(state: GameState, cards: seq<CardBehavior>, i: nat): ManaCost
    requires i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then EmptyCost else
      var rest := HandCost(state, cards, i+1);
      var count := CountAt(state.hand, cards[i].cardIndex());
      if count == 0 || IsManaSource(cards[i]) then rest else
        var cost := cards[i].castingCost();
        ManaCost(rest.generic + cost.generic * count, AddMana(rest.colored, ScaleMana(cost.colored, count)))
  }

  // Mana still obtainable by sacrificing permanents already on the battlefield.
  function SacrificeMana(state: GameState, cards: seq<CardBehavior>, i: nat): nat
    requires i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then 0 else
      CountAt(state.permanents, cards[i].cardIndex()) * cards[i].activationMana() + SacrificeMana(state, cards, i+1)
  }

  // Whether any spell in either deck costs more than the current sources can pay.
  predicate UnpayableSpell(state: GameState, cards: seq<CardBehavior>, i: nat)
    requires i <= |cards|
    decreases |cards| - i
  {
    i < |cards| && ((!IsManaSource(cards[i]) && !CanFund(state, cards[i].castingCost())) || UnpayableSpell(state, cards, i+1))
  }

  // Whether the spells in hand cost more than the available mana.
  predicate HandShort(state: GameState, cards: seq<CardBehavior>)
  {
    var cost := HandCost(state, cards, 0);
    var sacrifice := SacrificeMana(state, cards, 0);
    TotalCost(cost) > AvailableMana(state.mana, state.sources) + sacrifice ||
      (sacrifice == 0 && !CanFund(state, cost))
  }

  // Play a mana source for the spells in hand. Lands, limited to one a turn, are
  // also played ahead of need while a spell that could be drawn is unpayable.
  predicate NeedsSource(card: CardBehavior, state: GameState, cards: seq<CardBehavior>)
  { (card.cardType() == Land && UnpayableSpell(state, cards, 0)) || HandShort(state, cards) }

  predicate Recommended(card: CardBehavior, state: GameState, cards: seq<CardBehavior>)
  { card.shouldBePlayed(state) && (!IsManaSource(card) || NeedsSource(card, state, cards)) }

  // Search the remaining catalog for a card that is legal in this phase and selected by policy.
  ghost function HasPlayable(cards: seq<CardBehavior>, index: nat, state: GameState): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      (InPlayPhase(cards[index], state) && cards[index].canBePlayed(state) &&
        Recommended(cards[index], state, cards)) || HasPlayable(cards, index + 1, state)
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

  // Untap all permanents at the start of their controller's turn.
  function ReadySources(state: GameState, cards: seq<CardBehavior>, index: nat): seq<TapSource>
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then [] else
      var card := cards[index];
      var count := CountAt(state.permanents, card.cardIndex());
      if count == 0 || |card.tapColors()| == 0 then ReadySources(state, cards, index + 1) else
        [TapSource(card.cardIndex(), card.tapColors(), count)] + ReadySources(state, cards, index + 1)
  }

  // Test affordability by tapping available sources, without modifying the current state.
  function CanFund(state: GameState, cost: ManaCost): bool
  { FundCost(state.mana, state.sources, cost).ok }

  // Pay the cost and record the exact sources tapped.
  function PayCost(state: GameState, cost: ManaCost): GameState
    requires CanFund(state, cost)
    ensures PayCost(state, cost) == state.(mana := PayCost(state, cost).mana, sources := PayCost(state, cost).sources)
    ensures AvailableMana(PayCost(state, cost).mana, PayCost(state, cost).sources) + TotalCost(cost) == AvailableMana(state.mana, state.sources)
  {
    var paid := FundCost(state.mana, state.sources, cost);
    state.(mana := PayMana(paid.pool, cost), sources := paid.sources)
  }

  // Count the colored mana symbols still needed by the spells in hand.
  function ManaDemand(state: GameState, cards: seq<CardBehavior>, index: nat): ManaPool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then EmptyMana else
      var card := cards[index];
      var count := CountAt(state.hand, card.cardIndex());
      if count == 0 || card.cardType() == Land then ManaDemand(state, cards, index + 1) else
        AddMana(ScaleMana(card.castingCost().colored, count), ManaDemand(state, cards, index + 1))
  }

  // Count the spells that the available pool could pay for individually.
  function AffordableCards(state: GameState, pool: ManaPool, cards: seq<CardBehavior>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      var card := cards[index];
      var count := CountAt(state.hand, card.cardIndex());
      (if count > 0 && card.cardType() != Land && FundCost(pool, state.sources, card.castingCost()).ok then count else 0) +
        AffordableCards(state, pool, cards, index + 1)
  }

  // Prefer enabling more spells now, then satisfying more colored symbols in hand.
  function ManaPreference(state: GameState, pool: ManaPool, cards: seq<CardBehavior>, demand: ManaPool): nat
  {
    AffordableCards(state, pool, cards, 0) * (TotalMana(demand) + 1) + TotalMana(MinMana(AddMana(pool, SourcePotential(state.sources)), demand))
  }

  // Color coverage is only a heuristic; actual payment taps each copy at most once.
  function SourcePotential(sources: seq<TapSource>): ManaPool
    decreases |sources|
  {
    if |sources| == 0 then EmptyMana else
      AddMana(ColorPotential(sources[0].colors, sources[0].copies), SourcePotential(sources[1..]))
  }

  function ColorPotential(colors: seq<Color>, copies: nat): ManaPool
    decreases |colors|
  { if |colors| == 0 then EmptyMana else AddMana(ManaOf(colors[0], copies), ColorPotential(colors[1..], copies)) }

  function LandPreference(state: GameState, land: CardBehavior, cards: seq<CardBehavior>): nat
  {
    var candidate := state.(sources := AddSource(state.sources, land.cardIndex(), land.tapColors()));
    ManaPreference(candidate, candidate.mana, cards, ManaDemand(state, cards, 0))
  }

  // Find the preferred color for an ability that produces mana of any one color.
  function BestManaColor(state: GameState, cards: seq<CardBehavior>, amount: nat, demand: ManaPool,
      best: Color, remaining: seq<Color>): Color
    decreases |remaining|
  {
    if |remaining| == 0 then best else
      var candidate := remaining[0];
      var preferred := if ManaPreference(state, AddMana(state.mana, ManaOf(candidate, amount)), cards, demand) >
        ManaPreference(state, AddMana(state.mana, ManaOf(best, amount)), cards, demand) then candidate else best;
      BestManaColor(state, cards, amount, demand, preferred, remaining[1..])
  }

  function PreferredManaColor(state: GameState, cards: seq<CardBehavior>, amount: nat): Color
  {
    var demand := ManaDemand(state, cards, 0);
    if TotalMana(demand) == demand.red then Red else
      BestManaColor(state, cards, amount, demand, Red, Colors[1..])
  }

  function ActivationColor(card: CardBehavior, state: GameState, cards: seq<CardBehavior>): Color
  { if card.choosesManaColor() then PreferredManaColor(state, cards, card.activationMana()) else Red }

  // Other colors are only useful to a forecast when its known hand has non-red requirements.
  function ManaActivationChoices(card: CardBehavior, state: GameState, cards: seq<CardBehavior>): seq<Color>
  {
    if !card.choosesManaColor() then [Red] else
      var demand := ManaDemand(state, cards, 0);
      if TotalMana(demand) == demand.red then [Red] else Colors
  }

  // Select available creatures, excluding those that cannot participate alone when
  // only one creature can attack or block under the match policy.
  function CombatParticipants(available: seq<nat>, cards: seq<CardBehavior>, allowMultiple: bool): (participants: seq<nat>)
    requires |available| == |cards|
    ensures |participants| == |cards|
    ensures forall i | 0 <= i < |cards| :: participants[i] <= available[i]
  {
    var creatures := seq(|cards|, i requires 0 <= i < |cards| =>
      if cards[i].cardType() == Creature then available[i] else 0);
    if allowMultiple && SumCounts(creatures) >= 2 then creatures else
      seq(|cards|, i requires 0 <= i < |cards| =>
        if cards[i].requiresCompanion() then 0 else creatures[i])
  }

  // Each attacking creature contributes its battle cry bonus once per copy.
  function BattleCryBonus(attackers: seq<nat>, cards: seq<CardBehavior>, index: nat): nat
    requires |attackers| == |cards| && index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      (if attackers[index] == 0 then 0 else attackers[index] * cards[index].battleCry()) +
        BattleCryBonus(attackers, cards, index + 1)
  }

  // An attacker receives every other attacker's bonus, excluding its own trigger.
  function AttackPower(card: CardBehavior, bonus: nat): nat
  {
    card.power() + (Utilities.Max(0, (bonus as int) - card.battleCry()) as nat)
  }

  // Sum the damage of the declared attackers with the shared attack bonus.
  function SumAttackDamage(attackers: seq<nat>, cards: seq<CardBehavior>, bonus: nat, index: nat): nat
    requires |attackers| == |cards| && index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      (if attackers[index] == 0 then 0 else attackers[index] * AttackPower(cards[index], bonus)) +
        SumAttackDamage(attackers, cards, bonus, index + 1)
  }

  // An aggressive mana creature stays available for casting spells when the hand needs mana.
  function AttackReady(state: GameState, cards: seq<CardBehavior>): seq<nat>
  {
    seq(|cards|, i requires 0 <= i < |cards| =>
      if !StrategyOf(cards).attack || (StrategyOf(cards).reserveManaCreatures && cards[i].cardType() == Creature && |cards[i].tapColors()| > 0 && TotalMana(ManaDemand(state, cards, 0)) > 0) then 0
      else CountAt(state.permanents, cards[i].cardIndex()))
  }

  function TapAttackers(state: GameState, attackers: seq<nat>, cards: seq<CardBehavior>, i: nat): (next: GameState)
    ensures next == state.(sources := next.sources)
    requires i <= |cards| && |attackers| == |cards|
    decreases |cards| - i
  {
    if i == |cards| || |state.sources| == 0 then state else
      var next := if attackers[i] == 0 || |cards[i].tapColors()| == 0 then state else
        state.(sources := RemoveSourceCopies(state.sources, cards[i].cardIndex(), attackers[i]));
      TapAttackers(next, attackers, cards, i+1)
  }

  // Remove mana sources whose permanents left the battlefield.
  function RemovedSources(sources: seq<TapSource>, before: seq<nat>, after: seq<nat>, i: nat): seq<TapSource>
    requires i <= |before|
    decreases |before| - i
  {
    if i == |before| || |sources| == 0 then sources else
      RemovedSources(RemoveSourceCopies(sources, i, Difference(before[i], CountAt(after, i))), before, after, i+1)
  }

  function ReconcilePermanents(state: GameState, permanents: seq<nat>): GameState
  {
    state.(permanents := permanents, sources := RemovedSources(state.sources, state.permanents, permanents, 0))
  }

  datatype CombatBoost = CombatBoost(target: nat, amount: nat)
  const NoBoost: CombatBoost := CombatBoost(0, 0)

  // Identical surviving copies with the same temporary power and toughness adjustments.
  datatype CreatureModifier = CreatureModifier(index: nat, powerBonus: nat, toughnessBonus: nat, copies: nat, tapped: bool)

  // Choose a participating creature and cast available pump spells on that one copy.
  function BoostTarget(participants: seq<nat>, cards: seq<CardBehavior>, i: nat): nat
    requires |participants| == |cards| && i <= |cards|
    decreases |cards| - i
  { if i == |cards| || participants[i] > 0 then i else BoostTarget(participants, cards, i+1) }

  function {:isolate_assertions} PumpCombat(state: GameState, cards: seq<CardBehavior>, target: nat, i: nat, amount: nat): (result: (GameState, CombatBoost))
    requires i <= |cards|
    ensures result.0 == state.(hand := result.0.hand, mana := result.0.mana, sources := result.0.sources)
    ensures |result.0.hand| == |state.hand|
    ensures SumCounts(result.0.hand) <= SumCounts(state.hand)
    ensures SumCounts(state.hand) == 0 ==> result.0 == state && result.1.amount == amount
    decreases ActionCount(state), |cards| - i
  {
    if i == |cards| || target >= |cards| || !StrategyOf(cards).pumpCombat then (state, CombatBoost(target, amount)) else
      var card := cards[i];
      if card.boost() > 0 && CanCastTargeted(card, state) then
        assert SumCounts(state.hand) > 0 by {
          if SumCounts(state.hand) == 0 { Decks.ZeroSumEntries(state.hand, 0); }
        }
        PumpCombat(CastTargeted(card, state), cards, target, i, amount + card.boost())
      else PumpCombat(state, cards, target, i+1, amount)
  }

  // Sum attack damage from permanents that were already in play when the turn began.
  function CombatDamage(state: GameState, cards: seq<CardBehavior>): nat
  {
    var ready := AttackReady(state, cards);
    var attackers := CombatParticipants(ready, cards, true);
    var bonus := BattleCryBonus(attackers, cards, 0);
    SumAttackDamage(attackers, cards, bonus, 0)
  }

  // Search the remaining catalog for an ability that would change the state.
  ghost function HasActivation(cards: seq<CardBehavior>, index: nat, state: GameState): bool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then false else
      (cards[index].shouldActivate(state, cards) && cards[index].activate(state, ActivationColor(cards[index], state, cards)) != state) ||
      HasActivation(cards, index + 1, state)
  }

  // Play a legal card and account for its use of the shared land allowance.
  function PlayCard(card: CardBehavior, state: GameState): (next: GameState)
    requires card.cardIndex() < |state.permanents|
    requires InPlayPhase(card, state) && card.canBePlayed(state)
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) < SumCounts(state.hand)
    ensures ActionCount(next) < ActionCount(state)
    ensures next.life <= state.life
    ensures next.landPlaysThisTurn == state.landPlaysThisTurn + (if card.cardType() == Land then 1 else 0)
  {
    card.play(state).(landPlaysThisTurn := state.landPlaysThisTurn + (if card.cardType() == Land then 1 else 0))
  }

  // Find the first legal recommended card.
  function FirstPlayable(state: GameState, cards: seq<CardBehavior>, i: nat): (index: nat)
    requires i <= |cards|
    ensures i <= index <= |cards|
    ensures index == |cards| <==> !HasPlayable(cards, i, state)
    ensures index < |cards| ==> InPlayPhase(cards[index], state) && cards[index].canBePlayed(state) && Recommended(cards[index], state, cards)
    decreases |cards| - i
  {
    if i == |cards| then i else
    if InPlayPhase(cards[i], state) && cards[i].canBePlayed(state) && Recommended(cards[i], state, cards) then i
    else FirstPlayable(state, cards, i+1)
  }

  // Scan the remaining cards for an alternative land with a strictly better score.
  function PreferredLand(state: GameState, cards: seq<CardBehavior>, best: nat, i: nat): (index: nat)
    requires best < |cards| && i <= |cards|
    requires InPlayPhase(cards[best], state) && cards[best].canBePlayed(state)
    ensures index < |cards| && InPlayPhase(cards[index], state) && cards[index].canBePlayed(state)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var candidate := cards[i];
    var selected := if candidate.cardType() == Land && InPlayPhase(candidate, state) && candidate.canBePlayed(state) &&
        Recommended(candidate, state, cards) && LandPreference(state, candidate, cards) > LandPreference(state, cards[best], cards)
      then i else best;
    PreferredLand(state, cards, selected, i+1)
  }

  // Stands for a board that cannot attack. It is the same at every life total, so
  // that damage alone never counts as an earlier projected win.
  const Unreachable: nat := 1_000_000

  // Turns of combat needed to win at the given damage per turn.
  function TurnsToKill(life: nat, damage: nat): nat
  { if life == 0 then 0 else if damage == 0 then Unreachable else 1 + (life - 1) / damage }

  // Smaller is better: an immediate win, then creatures if preferred, then the
  // earliest projected win, the most damage, the most mana left over, then a
  // creature that attacks alone and has the larger battle cry.
  function PlayKey(card: CardBehavior, state: GameState, cards: seq<CardBehavior>): seq<int>
    requires card.cardIndex() < |state.permanents|
    requires InPlayPhase(card, state) && card.canBePlayed(state)
  {
    var after := PlayCard(card, state);
    var damage := CombatDamage(after, cards);
    [if after.life == 0 then 0 else 1,
      if StrategyOf(cards).preferCreatures && card.cardType() != Creature then 1 else 0,
      TurnsToKill(after.life, damage),
      after.life - damage,
      -(AvailableMana(after.mana, after.sources) as int),
      // Equal now: favor what is worth more beside later creatures.
      if card.requiresCompanion() then 1 else 0,
      -(card.battleCry() as int)]
  }

  // Scan for a spell whose resulting board is strictly better; ties keep the earlier
  // card. The best key stays empty until there is a second spell to compare.
  function BestPlay(state: GameState, cards: seq<CardBehavior>, best: nat, i: nat, bestKey: seq<int> := []): (index: nat)
    requires forall j | 0 <= j < |cards| :: cards[j].cardIndex() < |state.permanents|
    requires best < |cards| && i <= |cards|
    requires InPlayPhase(cards[best], state) && cards[best].canBePlayed(state)
    ensures index < |cards| && InPlayPhase(cards[index], state) && cards[index].canBePlayed(state)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var candidate := cards[i];
    if InPlayPhase(candidate, state) && candidate.canBePlayed(state) && Recommended(candidate, state, cards) then
      var incumbent := if |bestKey| == 0 then PlayKey(cards[best], state, cards) else bestKey;
      var key := PlayKey(candidate, state, cards);
      if CatalogOrder.Before(key, incumbent) then BestPlay(state, cards, i, i+1, key)
      else BestPlay(state, cards, best, i+1, incumbent)
    else BestPlay(state, cards, best, i+1, bestKey)
  }

  function FirstAbility(state: GameState, cards: seq<CardBehavior>, i: nat): (move: PhaseMove)
    requires i <= |cards|
    ensures move.next.turn == state.turn && move.next.phase == state.phase && move.next.landPlaysThisTurn == state.landPlaysThisTurn
    ensures move.next.hand == state.hand && |move.next.permanents| == |state.permanents|
    ensures move.next.life <= state.life
    ensures move.action.Pass? <==> move.next == state
    ensures !move.action.Pass? ==> move.action.index < |cards| && ActionCount(move.next) < ActionCount(state)
    ensures move.next == state <==> !HasActivation(cards, i, state)
    decreases |cards| - i
  {
    if i == |cards| then PhaseMove(state, Pass) else
    var card := cards[i];
    if card.shouldActivate(state, cards) then
      var color := ActivationColor(card, state, cards);
      var acted := card.activate(state, color);
      if acted != state then PhaseMove(acted, UseAbility(i,color)) else FirstAbility(state,cards,i+1)
    else FirstAbility(state,cards,i+1)
  }

  // Pure default action, including the selected strategy preferences.
  function {:isolate_assertions} PolicyMove(state: GameState, cards: seq<CardBehavior>): (move: PhaseMove)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures move.next.turn == state.turn && move.next.phase == state.phase
    ensures |move.next.hand| == |state.hand| && |move.next.permanents| == |state.permanents|
    ensures SumCounts(move.next.hand) <= SumCounts(state.hand) && move.next.life <= state.life
    ensures move.action.Pass? <==> move.next == state
    ensures !move.action.Pass? ==> move.action.index < |cards| && ActionCount(move.next) < ActionCount(state)
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> move.next.landPlaysThisTurn <= 1
    ensures move.next == state <==> (!HasPlayable(cards,0,state) && (state.phase != SpellPhase || !HasActivation(cards,0,state)))
  {
    var i := FirstPlayable(state,cards,0);
    if i < |cards| then
      var selected := if cards[i].cardType() != Land then BestPlay(state,cards,i,i+1)
        else if StrategyOf(cards).preferAffordableLands then PreferredLand(state,cards,i,i+1)
        else i;
      PhaseMove(PlayCard(cards[selected],state), Cast(selected))
    else if state.phase == SpellPhase then FirstAbility(state,cards,0)
    else PhaseMove(state,Pass)
  }

  method NextPolicyAction(state: GameState, cards: seq<CardBehavior>) returns (next: GameState, action: PolicyAction)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next == PolicyMove(state,cards).next && action == PolicyMove(state,cards).action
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
    var move := PolicyMove(state,cards);
    next, action := move.next, move.action;
  }

  // Resolve the default policy to the end of the phase, a pure semantic transition.
  function {:isolate_assertions} ResolveCardBehaviors(state: GameState, cards: seq<CardBehavior>): (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures next.life <= state.life
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> next.landPlaysThisTurn <= 1
    ensures (!HasPlayable(cards, 0, state) &&
      (state.phase != SpellPhase || !HasActivation(cards, 0, state))) ==> next == state
    decreases ActionCount(state)
  {
    var move := PolicyMove(state,cards);
    if state.phase == LandPhase || move.action.Pass? then move.next
    else ResolveCardBehaviors(move.next,cards)
  } by method {
    if state.phase == LandPhase { return PolicyMove(state,cards).next; }
    next := state;
    while true
      decreases ActionCount(next)
      invariant |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      invariant next.phase == state.phase
      invariant ResolveCardBehaviors(next,cards) == ResolveCardBehaviors(state,cards)
    {
      var move := PolicyMove(next,cards);
      if move.action.Pass? { return next; }
      next := move.next;
    }
  }

  // Dispatch a drawn catalog index to that card’s hand update.
  function AddDrawnCardToHand(state: GameState, cards: seq<CardBehavior>, cardIndex: nat): (next: GameState)
    requires cardIndex < |cards|
    requires cards[cardIndex].cardIndex() < |state.hand|
    ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures next.turn == state.turn && next.phase == state.phase
  {
    cards[cardIndex].addToHand(state)
  }

  // Refresh resources from the prior turn and reset the shared land allowance.
  function StartTurn(state: GameState, cards: seq<CardBehavior>): GameState
  {
    state.(mana := EmptyMana, sources := ReadySources(state, cards, 0), turn := state.turn + 1,
      landPlaysThisTurn := 0, phase := LandPhase)
  }

  // Apply combat from creatures already in play before this turn.
  function FinishLandPhase(before: GameState, afterLand: GameState, cards: seq<CardBehavior>): (next: GameState)
    ensures next.turn == afterLand.turn && next.phase == SpellPhase
    ensures next.life <= afterLand.life
    ensures |next.hand| == |afterLand.hand| && next.permanents == afterLand.permanents
    ensures SumCounts(next.hand) <= SumCounts(afterLand.hand)
    ensures SumCounts(afterLand.hand) == 0 ==> next.life == Utilities.Max(0, afterLand.life - CombatDamage(before, cards)) && next.mana == EmptyMana
  {
    var attackers := CombatParticipants(AttackReady(before, cards), cards, true);
    var tapped := TapAttackers(afterLand, attackers, cards, 0);
    var (pumped, boost) := PumpCombat(tapped, cards, BoostTarget(attackers, cards, 0), 0, 0);
    pumped.(life := Utilities.Max(0, afterLand.life - CombatDamage(before, cards) - boost.amount) as nat, phase := SpellPhase, mana := EmptyMana)
  }

  // Refresh mana, resolve the land phase, and attack with the permanents from the previous turn
  // before entering the spell phase.
  function {:isolate_assertions} BeginTurn(state: GameState, cards: seq<CardBehavior>): (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures next.phase == SpellPhase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures SumCounts(next.hand) <= SumCounts(state.hand)
    ensures SumCounts(state.hand) == 0 ==> next.mana == EmptyMana
    ensures SumCounts(state.hand) == 0 ==> next.permanents == state.permanents
    ensures SumCounts(state.hand) == 0 ==>
      next.life == Utilities.Max(0, state.life - CombatDamage(state, cards))
  {
    var refreshed := StartTurn(state, cards);
    var afterCards := ResolveCardBehaviors(refreshed, cards);
    if SumCounts(state.hand) == 0 then NoPlayableWithEmptyHand(cards,0,refreshed); FinishLandPhase(state,afterCards,cards)
    else FinishLandPhase(state,afterCards,cards)
  }

  // Resolve the spell phase of a turn that has already begun.
  function ResolveCurrentPhase(state: GameState, cards: seq<CardBehavior>): (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    requires state.phase == SpellPhase
    ensures next.turn == state.turn && next.phase == state.phase
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    ResolveCardBehaviors(state, cards)
  }

  // Refresh the turn and resolve both phases after the caller has applied any draw.
  function RunTurn(state: GameState, cards: seq<CardBehavior>): (next: GameState)
    requires |state.hand| == |state.permanents|
    requires forall i | 0 <= i < |cards| :: cards[i].cardIndex() < |state.hand|
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    var afterBeginning := BeginTurn(state, cards);
    if afterBeginning.life > 0 then ResolveCurrentPhase(afterBeginning,cards) else afterBeginning
  }
}
