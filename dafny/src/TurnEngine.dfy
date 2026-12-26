include "Decks.dfy"
include "Mana.dfy"
include "CatalogOrder.dfy"

module TurnEngine {
  import Decks
  import opened Mana
  import CatalogOrder
  import Utilities

  datatype PlayPhase = LandPhase | SpellPhase
  datatype PolicyAction = Pass | Cast(index: nat) | UseAbility(index: nat, color: Color) | Recover(index: nat)
  datatype PhaseMove = PhaseMove(next: GameState, action: PolicyAction)
  datatype CardType = Land | Instant | Artifact | Creature

  // What a creature is willing to lose when attacking or blocking.
  datatype CombatStyle = AlwaysFight | TradeOrBetter | SurviveOnly | NeverFight

  // Whether a player takes a fight in which their creature dies or the other one does.
  predicate WillFight(style: CombatStyle, dies: bool, kills: bool)
  {
    match style
    case AlwaysFight => true
    case TradeOrBetter => !dies || kills
    case SurviveOnly => !dies
    case NeverFight => false
  }

  // The damage from this dealer that destroys a creature: any with deathtouch.
  function LethalDamage(dealer: EngineCard, toughness: nat): nat
  { if dealer.traits.deathtouch && toughness > 0 then 1 else toughness }

  // The damage an attacker and its blocker deal each other, and which of them die.
  datatype Clash = Clash(toAttacker: nat, toBlocker: nat, attackerDies: bool, blockerDies: bool, through: nat)

  // The times an unblocked creature deals its combat damage.
  function Strikes(card: EngineCard): nat { if card.traits.doubleStrike then 2 else 1 }

  // A trampling attacker assigns lethal damage to its blocker and the rest to the player.
  // A creature that kills as it strikes first takes no damage from one that strikes
  // later, and a blocker killed by the first strike leaves nothing for a second one.
  function Fight(attacker: EngineCard, power: nat, toughness: nat,
      blocker: EngineCard, blockerPower: nat, blockerToughness: nat): Clash
  {
    var attackerLethal := LethalDamage(blocker, toughness);
    var blockerLethal := LethalDamage(attacker, blockerToughness);
    var attackerEarly := attacker.traits.firstStrike || attacker.traits.doubleStrike;
    var blockerEarly := blocker.traits.firstStrike || blocker.traits.doubleStrike;
    var attackerFalls := !attacker.traits.indestructible && blockerEarly && !attackerEarly && blockerPower >= attackerLethal;
    var blockerFalls := !blocker.traits.indestructible && attackerEarly && !blockerEarly && power >= blockerLethal;
    // Early strikes are dealt first, so a creature that survives them may strike later.
    var attackerFirst: nat := if attackerEarly then power else 0;
    var blockerFirst: nat := if blockerEarly then blockerPower else 0;
    var attackerLater := !attackerFalls && (attacker.traits.indestructible || blockerFirst < attackerLethal) &&
      (!attackerEarly || (attacker.traits.doubleStrike && (attacker.traits.trample || blocker.traits.indestructible || attackerFirst < blockerLethal)));
    var blockerLater := !blockerFalls && (blocker.traits.indestructible || attackerFirst < blockerLethal) &&
      (!blockerEarly || (blocker.traits.doubleStrike && (attacker.traits.indestructible || blockerFirst < attackerLethal)));
    var toBlocker: nat := attackerFirst + (if attackerLater then power else 0);
    var toAttacker: nat := blockerFirst + (if blockerLater then blockerPower else 0);
    var through: nat := if attacker.traits.trample && toBlocker > blockerLethal then toBlocker - blockerLethal else 0;
    Clash(toAttacker, toBlocker - through, !attacker.traits.indestructible && toAttacker >= attackerLethal,
      !blocker.traits.indestructible && toBlocker >= blockerLethal, through)
  }

  // When to pay life for an advantage: only when it costs no turn of the race, whenever
  // the payment leaves the player alive, or never.
  datatype PayStyle = PaySafely | PayAlways | PayNever

  // Immutable policy parameters of one player.
  datatype Strategy = Strategy(lookahead: nat, preferCreatures: bool,
    preferAffordableLands: bool, reserveManaCreatures: bool, conserveSacrificeMana: bool,
    attack: CombatStyle, block: CombatStyle, pumpCombat: bool, preferStrongestTarget: bool,
    redirectDamage: bool, defensiveReplies: bool, goFaceAtLife: nat := 0, killMinPower: nat := 0,
    payLife: PayStyle := PaySafely, cycleLandsAbove: nat := 4,
    // The player's own decklist, by card; empty counts every card as theirs.
    own: seq<bool> := [])

  const DefaultStrategy := Strategy(2, true, true, true, true, AlwaysFight, AlwaysFight, true, true, true, true)

  datatype GameState = GameState(
    hand: seq<nat>,
    permanents: seq<nat>,
    mana: ManaPool,
    life: nat,
    turn: nat,
    landPlaysThisTurn: nat,
    phase: PlayPhase,
    sources: seq<TapSource> := [],
    // The life the player is still willing to pay for advantages this turn.
    budget: nat := 0
  ,
    // Cards to draw before the next turn, beyond its usual draw.
    owed: nat := 0,
    // Cards to mill from the library before anything else is dealt.
    milling: nat := 0,
    // Copies of each card no longer in the library, or none where no card reads
    // the graveyard, and how many more cards may come back from it this turn.
    seen: seq<nat> := [], regrowths: nat := 0)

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

  // Cards in hand, or still able to come back to it.
  function Held(state: GameState): nat { SumCounts(state.hand) + state.regrowths }

  // The decklist if any card reads the graveyard, so that other decks do not derive it.
  function Decklist(cards: seq<EngineCard>, counts: seq<nat>): seq<nat>
  {
    if exists card <- cards :: card.traits.returnCreature > 0 || card.traits.returnPermanent > 0 ||
        card.traits.returnInstant > 0 || card.traits.returnAny > 0 || TotalCost(card.traits.recur) > 0 || TotalCost(card.traits.reanimate) > 0
    then counts else []
  }

  // What each card has left the library for, when anything reads the graveyard.
  function Seen(deck: seq<nat>, library: seq<nat>): seq<nat>
  { seq(|deck|, i requires 0 <= i < |deck| => Difference(deck[i], if i < |library| then library[i] else 0)) }

  // Rank states for action-loop termination. A hand card counts twice so moving it to permanents
  // strictly decreases the rank.
  function ActionCount(state: GameState): nat {
    2 * SumCounts(state.hand) + SumCounts(state.permanents) + 3 * state.regrowths
  }

  datatype Activation = NoActivation | SacrificeForMana(amount: nat) | SacrificeForFixedMana(fixed: ManaPool) | SacrificeForDamage(amount: nat)

  // Keywords a creature can gain until end of turn.
  datatype Keywords = Keywords(firstStrike: bool := false, trample: bool := false, indestructible: bool := false,
    hexproof: bool := false, deathtouch: bool := false, lifelink: bool := false, vigilance: bool := false)
  const NoKeywords: Keywords := Keywords()

  // Abilities beyond the numeric effects. Each is absent by default.
  datatype Traits = Traits(entersTapped: bool := false, gainLife: nat := 0,
    unlessLands: nat := 0,
    legendary: bool := false,
    flying: bool := false,
    reach: bool := false,
    discard: bool := false,
    destroyCreature: bool := false,
    maxToughness: nat := 0,
    allyGainLife: nat := 0,
    payLife: nat := 0,
    deathtouch: bool := false,
    vigilance: bool := false,
    firstStrike: bool := false,
    doubleStrike: bool := false,
    trample: bool := false,
    lifelink: bool := false,
    defender: bool := false,
    indestructible: bool := false,
    hexproof: bool := false,
    drawCost: nat := 0,
    basic: bool := false,
    fetchBasic: bool := false,
    drain: nat := 0,
    mill: nat := 0,
    returnCreature: nat := 0,
    returnPermanent: nat := 0,
    returnInstant: nat := 0,
    returnAny: nat := 0,
    // Paid to return this card from the graveyard to hand; nothing means it cannot.
    recur: ManaCost := ManaCost(0, EmptyMana),
    // Paid to discard this card from hand and draw another; nothing means it cannot.
    cycling: ManaCost := ManaCost(0, EmptyMana),
    bounce: bool := false,
    pumpPower: nat := 0,
    pumpToughness: nat := 0,
    grants: Keywords := NoKeywords,
    tappedDiscount: nat := 0,
    // Paid to return this card from the graveyard to the battlefield, tapped.
    reanimate: ManaCost := ManaCost(0, EmptyMana))
  const NoTraits: Traits := Traits()

  // Everything the rules read about a card. A card's position in the catalog is its
  // coordinate in deck, hand, and permanent counts.
  datatype EngineCard = EngineCard(kind: CardType, cost: ManaCost, tap: seq<Color>, castDamage: nat,
    ability: Activation, power: nat, toughness: nat, battleCry: nat, requiresCompanion: bool, reflect: bool,
    pump: nat := 0, destroy: bool := false, destroyable: bool := true,
    traits: Traits := NoTraits)
  {
    function ActivationDamage(): nat
    { if ability.SacrificeForDamage? then ability.amount else 0 }

    // Mana supplied by a sacrifice ability, if any.
    function ActivationMana(): nat
    { if ability.SacrificeForMana? then ability.amount else if ability.SacrificeForFixedMana? then TotalMana(ability.fixed) else 0 }

    // Damage triggered on the controller by a hit to this permanent.
    function DamageToController(amount: nat): nat { if reflect then amount else 0 }

    // The default policy for casting this card. Pumps and removal are cast by their own policies.
    predicate ShouldBePlayed(state: GameState)
    { if kind == Land then state.phase == LandPhase else state.phase == SpellPhase && !IsPump() && !destroy }

    // Cast on a creature in combat, not by the default policy.
    predicate IsPump()
    {
      pump > 0 || traits.pumpPower > 0 || traits.pumpToughness > 0 || traits.grants != NoKeywords
    }
  }

  // Equal cards rebuilt as new values.
  function CopyCards(cards: seq<EngineCard>): (copy: seq<EngineCard>)
    ensures copy == cards
  { seq(|cards|, i requires 0 <= i < |cards| => cards[i].(kind := cards[i].kind)) }

  // Targeted instants are selected by combat and interaction policies with a legal target.
  predicate CanCastTargeted(cards: seq<EngineCard>, i: nat, state: GameState)
    requires i < |cards|
  { CountAt(state.hand, i) > 0 && CanFund(state, cards[i].cost) }

  function CastTargeted(cards: seq<EngineCard>, i: nat, state: GameState): (next: GameState)
    requires i < |cards| && CanCastTargeted(cards, i, state)
    ensures next == state.(hand := next.hand, mana := next.mana, sources := next.sources)
    ensures |next.hand| == |state.hand| && ActionCount(next) < ActionCount(state)
    ensures Held(next) < Held(state)
  {
    RemoveFromHand(PayCost(state, cards[i].cost), i)
  }

  // Apply the shared phase rule and the one-land-per-turn limit.
  predicate InPlayPhase(card: EngineCard, state: GameState)
  {
    (card.kind == Land && state.phase == LandPhase && state.landPlaysThisTurn < 1) ||
    (card.kind != Land && state.phase == SpellPhase)
  }

  predicate IsManaSource(card: EngineCard)
  { card.kind == Land || (card.kind == Artifact && (|card.tap| > 0 || card.ActivationMana() > 0)) }

  function AddCost(left: ManaCost, right: ManaCost): ManaCost
  { ManaCost(left.generic + right.generic, AddMana(left.colored, right.colored)) }

  // The combined cost of every spell in hand.
  function HandCost(state: GameState, cards: seq<EngineCard>, i: nat): ManaCost
    requires i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then EmptyCost else
      var rest := HandCost(state, cards, i+1);
      var count := CountAt(state.hand, i);
      if count == 0 || IsManaSource(cards[i]) then rest else
        var cost := cards[i].cost;
        AddCost(rest, ManaCost(cost.generic * count, ScaleMana(cost.colored, count)))
  }

  // Mana still obtainable by sacrificing permanents already on the battlefield.
  function SacrificeMana(state: GameState, cards: seq<EngineCard>, i: nat): nat
    requires i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then 0 else
      CountAt(state.permanents, i) * cards[i].ActivationMana() + SacrificeMana(state, cards, i+1)
  }

  // Whether any spell in the player's deck costs more than the current sources can pay.
  predicate UnpayableSpell(state: GameState, cards: seq<EngineCard>, own: seq<bool>, i: nat)
    requires i <= |cards|
    decreases |cards| - i
  {
    i < |cards| && (((|own| == 0 || (i < |own| && own[i])) && !IsManaSource(cards[i]) && !CanFund(state, cards[i].cost)) ||
      UnpayableSpell(state, cards, own, i+1))
  }

  // Whether the spells in hand cost more than the available mana.
  predicate HandShort(state: GameState, cards: seq<EngineCard>)
  {
    var cost := HandCost(state, cards, 0);
    var sacrifice := SacrificeMana(state, cards, 0);
    TotalCost(cost) > AvailableMana(state.mana, state.sources) + sacrifice ||
      (sacrifice == 0 && !CanFund(state, cost))
  }

  // Play a mana source for the spells in hand. Lands, limited to one a turn, are
  // also played ahead of need while a spell that could be drawn is unpayable.
  predicate NeedsSource(card: EngineCard, state: GameState, cards: seq<EngineCard>, own: seq<bool>)
  { (card.kind == Land && UnpayableSpell(state, cards, own, 0)) || HandShort(state, cards) }

  predicate Recommended(card: EngineCard, state: GameState, cards: seq<EngineCard>, own: seq<bool>)
  {
    // A land that neither makes nor fetches mana would waste the land drop.
    card.ShouldBePlayed(state) && HasReturn(state, cards, card) &&
    (card.kind == Land ==> |card.tap| > 0 || card.traits.fetchBasic) &&
    (!IsManaSource(card) || NeedsSource(card, state, cards, own))
  }

  // Untap all permanents at the start of their controller's turn.
  function ReadySources(state: GameState, cards: seq<EngineCard>, index: nat): seq<TapSource>
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then [] else
      var card := cards[index];
      var count := CountAt(state.permanents, index);
      if count == 0 || |card.tap| == 0 then ReadySources(state, cards, index + 1) else
        [TapSource(index, card.tap, count)] + ReadySources(state, cards, index + 1)
  }

  // Test affordability by tapping available sources, without modifying the current state.
  function CanFund(state: GameState, cost: ManaCost): bool
  { FundCost(state.mana, state.sources, cost).ok }

  // Pay the cost and record the exact sources tapped, keeping `held` payable where possible.
  function PayCost(state: GameState, cost: ManaCost, held: ManaCost := EmptyCost): GameState
    requires CanFund(state, cost)
    ensures PayCost(state, cost, held) == state.(mana := PayCost(state, cost, held).mana, sources := PayCost(state, cost, held).sources)
    ensures AvailableMana(PayCost(state, cost, held).mana, PayCost(state, cost, held).sources) + TotalCost(cost) == AvailableMana(state.mana, state.sources)
  {
    var kept := FundCost(state.mana, state.sources, cost, held);
    var paid := if kept.ok then kept else FundCost(state.mana, state.sources, cost);
    state.(mana := PayMana(paid.pool, cost), sources := paid.sources)
  }

  // Count the colored mana symbols still needed by the spells in hand.
  function ManaDemand(state: GameState, cards: seq<EngineCard>, index: nat): ManaPool
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then EmptyMana else
      var card := cards[index];
      var count := CountAt(state.hand, index);
      if count == 0 || card.kind == Land then ManaDemand(state, cards, index + 1) else
        AddMana(ScaleMana(card.cost.colored, count), ManaDemand(state, cards, index + 1))
  }

  // Count the spells that the available pool could pay for individually.
  function AffordableCards(state: GameState, pool: ManaPool, cards: seq<EngineCard>, index: nat): nat
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      var card := cards[index];
      var count := CountAt(state.hand, index);
      (if count > 0 && card.kind != Land && FundCost(pool, state.sources, card.cost).ok then count else 0) +
        AffordableCards(state, pool, cards, index + 1)
  }

  // Prefer enabling more spells now, then satisfying more colored symbols in hand.
  function ManaPreference(state: GameState, pool: ManaPool, cards: seq<EngineCard>, demand: ManaPool): nat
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

  function LandPreference(state: GameState, i: nat, cards: seq<EngineCard>): nat
    requires i < |cards|
  {
    var tapped := EntersTapped(cards, i, state);
    var candidate := if tapped then state else state.(sources := AddSource(state.sources, i, cards[i].tap));
    // On equal mana now, play the land that enters tapped while that costs nothing, and
    // an untapped land that is free before one that is paid for.
    4 * ManaPreference(candidate, candidate.mana, cards, ManaDemand(state, cards, 0)) +
      (if tapped then 2 else if PaysLife(cards, i, state) then 0 else 1)
  }

  // Find the preferred color for an ability that produces mana of any one color.
  function BestManaColor(state: GameState, cards: seq<EngineCard>, amount: nat, demand: ManaPool,
      best: Color, remaining: seq<Color>): Color
    decreases |remaining|
  {
    if |remaining| == 0 then best else
      var candidate := remaining[0];
      var preferred := if ManaPreference(state, AddMana(state.mana, ManaOf(candidate, amount)), cards, demand) >
        ManaPreference(state, AddMana(state.mana, ManaOf(best, amount)), cards, demand) then candidate else best;
      BestManaColor(state, cards, amount, demand, preferred, remaining[1..])
  }

  function PreferredManaColor(state: GameState, cards: seq<EngineCard>, amount: nat): Color
  {
    var demand := ManaDemand(state, cards, 0);
    if TotalMana(demand) == demand.red then Red else
      BestManaColor(state, cards, amount, demand, Red, Colors[1..])
  }

  function ActivationColor(card: EngineCard, state: GameState, cards: seq<EngineCard>): Color
  { if card.ability.SacrificeForMana? then PreferredManaColor(state, cards, card.ActivationMana()) else Red }

  // Other colors are only useful to a forecast when its known hand has non-red requirements.
  function ManaActivationChoices(card: EngineCard, state: GameState, cards: seq<EngineCard>): seq<Color>
  {
    if !card.ability.SacrificeForMana? then [Red] else
      var demand := ManaDemand(state, cards, 0);
      if TotalMana(demand) == demand.red then [Red] else Colors
  }

  // Select available creatures, excluding those that cannot participate alone when
  // only one creature can attack or block under the match policy.
  function CombatParticipants(available: seq<nat>, cards: seq<EngineCard>, allowMultiple: bool): (participants: seq<nat>)
    requires |available| == |cards|
    ensures |participants| == |cards|
    ensures forall i | 0 <= i < |cards| :: participants[i] <= available[i]
  {
    var creatures := seq(|cards|, i requires 0 <= i < |cards| =>
      if cards[i].kind == Creature then available[i] else 0);
    if allowMultiple && SumCounts(creatures) >= 2 then creatures else
      seq(|cards|, i requires 0 <= i < |cards| =>
        if cards[i].requiresCompanion then 0 else creatures[i])
  }

  // Each attacking creature contributes its battle cry bonus once per copy.
  function BattleCryBonus(attackers: seq<nat>, cards: seq<EngineCard>, index: nat): nat
    requires |attackers| == |cards| && index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      (if attackers[index] == 0 then 0 else attackers[index] * cards[index].battleCry) +
        BattleCryBonus(attackers, cards, index + 1)
  }

  // An attacker receives every other attacker's bonus, excluding its own trigger.
  function AttackPower(card: EngineCard, bonus: nat): nat
  {
    card.power + (Utilities.Max(0, (bonus as int) - card.battleCry) as nat)
  }

  // Sum the damage of the declared attackers with the shared attack bonus.
  function SumAttackDamage(attackers: seq<nat>, cards: seq<EngineCard>, bonus: nat, index: nat): nat
    requires |attackers| == |cards| && index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then 0 else
      (if attackers[index] == 0 then 0 else attackers[index] * AttackPower(cards[index], bonus) * Strikes(cards[index])) +
        SumAttackDamage(attackers, cards, bonus, index + 1)
  }

  // An aggressive mana creature stays available for casting spells when the hand needs mana.
  function AttackReady(state: GameState, cards: seq<EngineCard>, strategy: Strategy): seq<nat>
  {
    seq(|cards|, i requires 0 <= i < |cards| =>
      if strategy.attack == NeverFight || cards[i].traits.defender || (strategy.reserveManaCreatures && cards[i].kind == Creature && |cards[i].tap| > 0 && !cards[i].traits.vigilance && TotalMana(ManaDemand(state, cards, 0)) > 0) then 0
      else CountAt(state.permanents, i))
  }

  // Hold back each creature that will not fight one of the possible blockers,
  // judged by printed power and toughness.
  function WillingAttackers(ready: seq<nat>, cards: seq<EngineCard>, style: CombatStyle, blockers: seq<nat>): (willing: seq<nat>)
    requires |ready| == |blockers| == |cards|
    ensures |willing| == |cards|
  {
    seq(|cards|, i requires 0 <= i < |cards| =>
      if forall j | 0 <= j < |cards| :: blockers[j] > 0 && cards[j].kind == Creature && CanBlock(cards[j], cards[i]) ==>
        var clash := Fight(cards[i], cards[i].power, cards[i].toughness, cards[j], cards[j].power, cards[j].toughness);
        WillFight(style, clash.attackerDies, clash.blockerDies)
      then ready[i] else 0)
  }

  function TapAttackers(state: GameState, attackers: seq<nat>, cards: seq<EngineCard>, i: nat): (next: GameState)
    ensures next == state.(sources := next.sources)
    requires i <= |cards| && |attackers| == |cards|
    decreases |cards| - i
  {
    if i == |cards| || |state.sources| == 0 then state else
      var next := if attackers[i] == 0 || |cards[i].tap| == 0 || cards[i].traits.vigilance then state else
        state.(sources := RemoveSourceCopies(state.sources, i, attackers[i]));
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

  // `grants` holds the keywords gained, in the fields a printed keyword uses.
  datatype CombatBoost = CombatBoost(target: nat, power: nat, toughness: nat, grants: Keywords := NoKeywords)
  const NoBoost: CombatBoost := CombatBoost(0, 0, 0)

  predicate Boosting(boost: CombatBoost)
  { boost.power > 0 || boost.toughness > 0 || boost.grants != NoKeywords }

  // A creature with the keywords it has gained until end of turn.
  function Granted(card: EngineCard, grants: Keywords): EngineCard
  {
    card.(traits := card.traits.(firstStrike := card.traits.firstStrike || grants.firstStrike,
      trample := card.traits.trample || grants.trample,
      indestructible := card.traits.indestructible || grants.indestructible,
      hexproof := card.traits.hexproof || grants.hexproof,
      deathtouch := card.traits.deathtouch || grants.deathtouch,
      lifelink := card.traits.lifelink || grants.lifelink,
      vigilance := card.traits.vigilance || grants.vigilance))
  }

  // Add one pump spell to a boost.
  function AddPump(boost: CombatBoost, card: EngineCard): CombatBoost
  {
    CombatBoost(boost.target, boost.power + card.pump + card.traits.pumpPower,
      boost.toughness + card.pump + card.traits.pumpToughness,
      Keywords(boost.grants.firstStrike || card.traits.grants.firstStrike,
        boost.grants.trample || card.traits.grants.trample,
        boost.grants.indestructible || card.traits.grants.indestructible,
        boost.grants.hexproof || card.traits.grants.hexproof,
        boost.grants.deathtouch || card.traits.grants.deathtouch,
        boost.grants.lifelink || card.traits.grants.lifelink,
        boost.grants.vigilance || card.traits.grants.vigilance))
  }

  // Identical surviving copies with the same temporary power and toughness adjustments.
  datatype CreatureModifier = CreatureModifier(index: nat, powerBonus: nat, toughnessBonus: nat, copies: nat, tapped: bool,
    grants: Keywords := NoKeywords)

  // What a boost adds to the damage of its creature when that goes unblocked.
  function BoostDamage(cards: seq<EngineCard>, boost: CombatBoost): nat
  {
    if boost.target < |cards| then boost.power * Strikes(Granted(cards[boost.target], boost.grants)) else boost.power
  }

  // Choose a participating creature and cast available pump spells on that one copy.
  function BoostTarget(participants: seq<nat>, cards: seq<EngineCard>, i: nat): nat
    requires |participants| == |cards| && i <= |cards|
    decreases |cards| - i
  { if i == |cards| || participants[i] > 0 then i else BoostTarget(participants, cards, i+1) }

  function {:isolate_assertions} PumpCombat(state: GameState, cards: seq<EngineCard>, strategy: Strategy, i: nat, boost: CombatBoost): (result: (GameState, CombatBoost))
    requires i <= |cards|
    ensures result.0 == state.(hand := result.0.hand, mana := result.0.mana, sources := result.0.sources)
    ensures |result.0.hand| == |state.hand|
    ensures Held(result.0) <= Held(state)
    decreases ActionCount(state), |cards| - i
  {
    if i == |cards| || boost.target >= |cards| || !strategy.pumpCombat then (state, boost) else
      var card := cards[i];
      if card.IsPump() && CanCastTargeted(cards, i, state) then
        assert SumCounts(state.hand) > 0 by {
          if SumCounts(state.hand) == 0 { Decks.ZeroSumEntries(state.hand, 0); }
        }
        PumpCombat(CastTargeted(cards, i, state), cards, strategy, i, AddPump(boost, card))
      else PumpCombat(state, cards, strategy, i+1, boost)
  }

  // Sum attack damage from permanents that were already in play when the turn began.
  function CombatDamage(state: GameState, cards: seq<EngineCard>, strategy: Strategy): nat
  {
    var ready := AttackReady(state, cards, strategy);
    var attackers := CombatParticipants(ready, cards, true);
    var bonus := BattleCryBonus(attackers, cards, 0);
    SumAttackDamage(attackers, cards, bonus, 0)
  }

  // Check presence and affordability of any card, independent of the phase rule.
  predicate CanBePlayed(cards: seq<EngineCard>, i: nat, state: GameState)
    requires i < |cards|
  {
    var card := cards[i];
    !card.IsPump() && !card.destroy && i < |state.permanents| && CountAt(state.hand, i) > 0 && CanFund(state, card.cost) &&
    // The legend rule would leave one copy, so a second is never cast.
    !(card.traits.legendary && state.permanents[i] > 0)
  }

  // Play a legal card: pay by tapping sources, make new noncreature mana sources available
  // immediately unless they enter tapped, and account for its use of the shared land allowance.
  // A permanent arriving from hand, with what it does to the cards and the opponent.
  function Enter(state: GameState, cards: seq<EngineCard>, i: nat): (next: GameState)
    requires i < |cards| && i < |state.hand| && i < |state.permanents| && state.hand[i] > 0
    ensures next == state.(hand := next.hand, permanents := next.permanents, regrowths := next.regrowths,
      life := next.life, milling := next.milling)
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures Held(next) + 1 == Held(state) && ActionCount(next) < ActionCount(state)
    ensures next.life <= state.life
  {
    var traits := cards[i].traits;
    var entered := Returned(MoveToPermanents(state, i), cards, traits);
    entered.(life := Utilities.Max(0, entered.life - traits.drain) as nat, milling := entered.milling + traits.mill)
  }

  function PlayCard(cards: seq<EngineCard>, i: nat, state: GameState, held: ManaCost := EmptyCost): (next: GameState)
    requires i < |cards| && InPlayPhase(cards[i], state) && CanBePlayed(cards, i, state)
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures Held(next) < Held(state)
    ensures ActionCount(next) < ActionCount(state)
    ensures next.life <= state.life
    ensures next.landPlaysThisTurn == state.landPlaysThisTurn + (if cards[i].kind == Land then 1 else 0)
  {
    var card := cards[i];
    var paid := PayCost(state, card.cost, held).(landPlaysThisTurn := state.landPlaysThisTurn + (if card.kind == Land then 1 else 0));
    var paid := if PaysLife(cards, i, state) then paid.(budget := state.budget - card.traits.payLife) else paid;
    // A resolving instant is not yet in the graveyard it reads.
    if card.kind == Instant then RemoveFromHand(Returned(paid, cards, card.traits), i).(life := Utilities.Max(0, state.life - card.castDamage) as nat)
    else
      var moved := Enter(paid, cards, i);
      if card.kind == Creature || EntersTapped(cards, i, state) then moved else moved.(sources := AddSource(moved.sources, i, card.tap))
  }

  // Delay sacrificing a mana source until the mana can be used; spend damage abilities on lethal.
  predicate ShouldActivate(cards: seq<EngineCard>, i: nat, state: GameState, strategy: Strategy)
    requires i < |cards|
  {
    if state.life == 0 || CountAt(state.permanents, i) == 0 then false else
      match cards[i].ability
      case NoActivation => false
      case SacrificeForDamage(amount) => state.life <= CountAt(state.permanents, i) * amount
      case SacrificeForMana(amount) => !strategy.conserveSacrificeMana || WantsMana(state, cards, ManaOf(PreferredManaColor(state, cards, amount), amount))
      case SacrificeForFixedMana(fixed) => !strategy.conserveSacrificeMana || WantsMana(state, cards, fixed)
  }

  // Interpret an activated sacrifice effect, removing exactly one permanent when it is used.
  function Activate(cards: seq<EngineCard>, i: nat, state: GameState, color: Color): (next: GameState)
    requires i < |cards|
    ensures next.turn == state.turn && next.phase == state.phase
    ensures next.landPlaysThisTurn == state.landPlaysThisTurn
    ensures next.hand == state.hand && |next.permanents| == |state.permanents|
    ensures next != state ==> ActionCount(next) < ActionCount(state)
    ensures next.life <= state.life
  {
    var ability := cards[i].ability;
    if ability.NoActivation? || state.life == 0 || CountAt(state.permanents, i) == 0 then state else
      var remaining := state.permanents[i] - 1;
      Decks.SumCountsUpdate(state.permanents, 0, i, remaining);
      var sacrificed := state.(permanents := state.permanents[i := remaining], sources := RemoveSourceCopies(state.sources, i, 1));
      match ability
      case SacrificeForMana(amount) => if color == Colorless then state else sacrificed.(mana := AddMana(state.mana, ManaOf(color, amount)))
      case SacrificeForFixedMana(fixed) => sacrificed.(mana := AddMana(state.mana, fixed))
      case SacrificeForDamage(amount) => sacrificed.(life := Utilities.Max(0, state.life - amount) as nat)
  }

  // Sum the casting cost and direct damage of pending nonfree cards selected by policy.
  function PendingSpells(state: GameState, cards: seq<EngineCard>, index: nat): (nat, nat)
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then (0, 0) else
      var (cost, damage) := PendingSpells(state, cards, index + 1);
      var card := cards[index];
      var count := CountAt(state.hand, index);
      if TotalCost(card.cost) == 0 || !card.ShouldBePlayed(state) then (cost, damage) else
        (cost + count * TotalCost(card.cost), damage + count * card.castDamage)
  }

  // The default mana-activation policy waits for useful mana or a lethal spell sequence.
  predicate WantsMana(state: GameState, cards: seq<EngineCard>, production: ManaPool)
  {
    var (cost, damage) := PendingSpells(state, cards, 0);
    var total := AvailableMana(state.mana, state.sources);
    var amount := TotalMana(production);
    var charged := AddMana(state.mana, production);
    cost >= total + amount ||
      (cost > total && cost <= total + amount && damage >= state.life) ||
      (cost <= total && AffordableCards(state, charged, cards, 0) > AffordableCards(state, state.mana, cards, 0))
  }

  // Find the first legal recommended card.
  function FirstPlayable(state: GameState, cards: seq<EngineCard>, own: seq<bool>, i: nat): (index: nat)
    requires i <= |cards|
    ensures i <= index <= |cards|
    ensures index < |cards| ==> InPlayPhase(cards[index], state) && CanBePlayed(cards, index, state) && Recommended(cards[index], state, cards, own)
    decreases |cards| - i
  {
    if i == |cards| then i else
    if InPlayPhase(cards[i], state) && CanBePlayed(cards, i, state) && Recommended(cards[i], state, cards, own) then i
    else FirstPlayable(state, cards, own, i+1)
  }

  // Scan the remaining cards for an alternative land with a strictly better score.
  function PreferredLand(state: GameState, cards: seq<EngineCard>, own: seq<bool>, best: nat, i: nat): (index: nat)
    requires best < |cards| && i <= |cards|
    requires InPlayPhase(cards[best], state) && CanBePlayed(cards, best, state)
    ensures index < |cards| && InPlayPhase(cards[index], state) && CanBePlayed(cards, index, state)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var candidate := cards[i];
    var selected := if candidate.kind == Land && InPlayPhase(candidate, state) && CanBePlayed(cards, i, state) &&
        Recommended(candidate, state, cards, own) && LandPreference(state, i, cards) > LandPreference(state, best, cards)
      then i else best;
    PreferredLand(state, cards, own, selected, i+1)
  }

  // Life the controller gains as the permanents added to a board enter.
  function EnterLifeGain(before: seq<nat>, after: seq<nat>, cards: seq<EngineCard>, i: nat): nat
    requires |before| == |after| == |cards| && i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then 0 else
      ScaleAmount(Difference(after[i], before[i]), cards[i].traits.gainLife + cards[i].traits.drain) + EnterLifeGain(before, after, cards, i+1)
  }

  // Life from the other permanents that watch this creature enter.
  function AllyLifeGain(permanents: seq<nat>, cards: seq<EngineCard>, entering: nat, i: nat): nat
    requires |permanents| == |cards| && i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then 0 else
      ScaleAmount(Difference(permanents[i], if i == entering then 1 else 0), cards[i].traits.allyGainLife) +
      AllyLifeGain(permanents, cards, entering, i+1)
  }

  // Only flying and reach stop a flying creature.
  predicate CanBlock(blocker: EngineCard, attacker: EngineCard)
  { !attacker.traits.flying || blocker.traits.flying || blocker.traits.reach }

  // Whether an opposing removal or damage effect may kill a creature of this current toughness.
  // A removal spell spares black and artifact creatures unless it says otherwise.
  predicate Kills(spell: Traits, destroy: bool, damage: nat, creature: EngineCard, toughness: nat)
  {
    !creature.traits.hexproof && (spell.bounce || (!creature.traits.indestructible && (destroy || 0 < toughness <= damage) &&
    (spell.maxToughness == 0 || toughness <= spell.maxToughness) &&
    (!destroy || creature.destroyable || spell.destroyCreature || spell.maxToughness > 0)))
  }

  // The lands among a controller's permanents.
  function LandCount(permanents: seq<nat>, cards: seq<EngineCard>, i: nat): nat
    decreases |cards| - i
  {
    if i >= |cards| then 0 else
      (if cards[i].kind == Land then CountAt(permanents, i) else 0) + LandCount(permanents, cards, i+1)
  }

  // The untapped mana sources, counting identical ones.
  function SourceCopies(sources: seq<TapSource>): nat
  { if |sources| == 0 then 0 else sources[0].copies + SourceCopies(sources[1..]) }

  // The first untapped land its controller will sacrifice for a card, or the number
  // of cards. The sacrificed land cannot help pay for its own draw.
  function CycledLand(permanents: seq<nat>, sources: seq<TapSource>, cards: seq<EngineCard>,
      strategy: Strategy, i: nat): (land: nat)
    requires i <= |cards|
    ensures land <= |cards| && (land < |cards| ==> land < |permanents| && permanents[land] > 0)
    decreases |cards| - i
  {
    if i == |cards| then i else
    if cards[i].kind == Land && cards[i].traits.drawCost > 0 && CountAt(permanents, i) > 0 &&
        UntappedCopies(sources, i) > 0 && SourceCopies(sources) > cards[i].traits.drawCost &&
        LandCount(permanents, cards, 0) > strategy.cycleLandsAbove then i
    else CycledLand(permanents, sources, cards, strategy, i+1)
  }

  // A turn that made no land drop ends by playing a held land that can be
  // sacrificed later, for a card or for a basic land.
  function DeployIdleLand(state: GameState, cards: seq<EngineCard>, i: nat): (next: GameState)
    requires i <= |cards|
    ensures next == state.(hand := next.hand, permanents := next.permanents, sources := next.sources,
      landPlaysThisTurn := next.landPlaysThisTurn)
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures Held(next) <= Held(state)
    decreases |cards| - i
  {
    if i == |cards| || state.landPlaysThisTurn > 0 then state else
    if cards[i].kind != Land || (cards[i].traits.drawCost == 0 && !cards[i].traits.fetchBasic) || CountAt(state.hand, i) == 0 ||
        i >= |state.permanents| then DeployIdleLand(state, cards, i+1)
    else
      var moved := MoveToPermanents(state, i).(landPlaysThisTurn := 1);
      if EntersTapped(cards, i, state) then moved else moved.(sources := AddSource(moved.sources, i, cards[i].tap))
  }

  // The first held card to discard for another: a spell too expensive to cast even
  // next turn, or a land beyond those kept, or the number of cards.
  function CycledCard(state: GameState, cards: seq<EngineCard>, strategy: Strategy, i: nat): (card: nat)
    requires i <= |cards|
    ensures card <= |cards|
    ensures card < |cards| ==> card < |state.hand| && state.hand[card] > 0 && CanFund(state, cards[card].traits.cycling)
    decreases |cards| - i
  {
    if i == |cards| then i else
    if TotalCost(cards[i].traits.cycling) == 0 || i >= |state.hand| || state.hand[i] == 0 ||
        !CanFund(state, cards[i].traits.cycling) then CycledCard(state, cards, strategy, i+1)
    else
      var lands := LandCount(state.permanents, cards, 0);
      var spare := if cards[i].kind == Land then lands > strategy.cycleLandsAbove else TotalCost(cards[i].cost) > lands + 1;
      if spare then i else CycledCard(state, cards, strategy, i+1)
  }

  // With mana left at the end of the opponent's turn, sacrifice such a land or
  // cycle such a card, and owe its controller a card.
  function CycleLand(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    ensures next == state.(hand := next.hand, permanents := next.permanents, mana := next.mana,
      sources := next.sources, owed := next.owed)
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents| && Held(next) <= Held(state)
  {
    var i := CycledLand(state.permanents, state.sources, cards, strategy, 0);
    if i < |cards| then state.(permanents := state.permanents[i := state.permanents[i] - 1], owed := state.owed + 1)
    else
      var held := CycledCard(state, cards, strategy, 0);
      if held == |cards| then state else
        var discarded := RemoveFromHand(PayCost(state, cards[held].traits.cycling), held);
        discarded.(owed := discarded.owed + 1)
  }

  // The first land on the battlefield that can be sacrificed to find a basic land.
  function SearchLand(permanents: seq<nat>, cards: seq<EngineCard>, i: nat): (land: nat)
    requires i <= |cards|
    ensures land <= |cards| && (land < |cards| ==> land < |permanents| && permanents[land] > 0)
    decreases |cards| - i
  {
    if i == |cards| then i else
    if cards[i].kind == Land && cards[i].traits.fetchBasic && CountAt(permanents, i) > 0 then i
    else SearchLand(permanents, cards, i+1)
  }

  // The mana preference of a turn that also has this land.
  function BasicPreference(state: GameState, cards: seq<EngineCard>, i: nat): nat
    requires i < |cards|
  {
    var candidate := state.(mana := EmptyMana, sources := AddSource(ReadySources(state, cards, 0), i, cards[i].tap));
    ManaPreference(candidate, EmptyMana, cards, ManaDemand(state, cards, 0))
  }

  // The basic land in the library that gives the best mana, ties going to the
  // first. `best` is |cards| while none has been seen.
  function WantedBasic(state: GameState, cards: seq<EngineCard>, library: seq<nat>, i: nat, best: nat): (land: nat)
    requires i <= |cards| && best <= |cards|
    requires best < |cards| ==> CountAt(library, best) > 0
    ensures land <= |cards| && (land < |cards| ==> CountAt(library, land) > 0)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var better := cards[i].traits.basic && CountAt(library, i) > 0 &&
      (best == |cards| || BasicPreference(state, cards, i) > BasicPreference(state, cards, best));
    WantedBasic(state, cards, library, i+1, if better then i else best)
  }

  // Whether a land already on the battlefield finds a basic land before the next
  // draw. The last card of a library is left there to be drawn.
  predicate Searches(state: GameState, cards: seq<EngineCard>, library: seq<nat>)
  {
    SumCounts(library) > 1 && SearchLand(state.permanents, cards, 0) < |cards| &&
      WantedBasic(state, cards, library, 0, |cards|) < |cards|
  }

  // Sacrifice the searching land and put the found one in its place. It enters
  // tapped at the end of the turn before, so it is untapped from this one on.
  function Search(state: GameState, cards: seq<EngineCard>, found: nat): (next: GameState)
    requires SearchLand(state.permanents, cards, 0) < |cards| && found < |state.permanents|
    ensures next == state.(permanents := next.permanents)
    ensures |next.permanents| == |state.permanents|
  {
    var land := SearchLand(state.permanents, cards, 0);
    var sacrificed := state.permanents[land := state.permanents[land] - 1];
    state.(permanents := sacrificed[found := sacrificed[found] + 1])
  }

  function Graveyard(state: GameState, i: nat): nat
  { Difference(CountAt(state.seen, i), CountAt(state.hand, i) + CountAt(state.permanents, i)) }

  datatype CardFilter = AnyCard | CreatureCard | PermanentCard | InstantCard

  predicate Matches(card: EngineCard, filter: CardFilter)
  {
    match filter
    case AnyCard => true
    case CreatureCard => card.kind == Creature
    case PermanentCard => card.kind != Instant
    case InstantCard => card.kind == Instant
  }

  // Return up to `count` matching cards from the graveyard to hand, taking the
  // first of them in card order.
  function ReturnCards(state: GameState, cards: seq<EngineCard>, filter: CardFilter, count: nat, i: nat): (next: GameState)
    requires i <= |cards|
    ensures next == state.(hand := next.hand, regrowths := next.regrowths)
    ensures |next.hand| == |state.hand| && Held(next) == Held(state) && ActionCount(next) <= ActionCount(state)
    ensures forall j | 0 <= j < |state.hand| :: next.hand[j] >= state.hand[j]
    decreases |cards| - i, count
  {
    if i == |cards| || count == 0 || state.regrowths == 0 || i >= |state.hand| then state else
    if Graveyard(state, i) == 0 || !Matches(cards[i], filter) then ReturnCards(state, cards, filter, count, i+1)
    else
      Decks.SumCountsUpdate(state.hand, 0, i, state.hand[i] + 1);
      var returned := state.(hand := state.hand[i := state.hand[i] + 1], regrowths := state.regrowths - 1);
      ReturnCards(returned, cards, filter, count - 1, i)
  }

  // Everything a card brings back as it resolves.
  function Returned(state: GameState, cards: seq<EngineCard>, traits: Traits): (next: GameState)
    ensures next == state.(hand := next.hand, regrowths := next.regrowths)
    ensures |next.hand| == |state.hand| && Held(next) == Held(state) && ActionCount(next) <= ActionCount(state)
    ensures forall j | 0 <= j < |state.hand| :: next.hand[j] >= state.hand[j]
  {
    var creatures := ReturnCards(state, cards, CreatureCard, traits.returnCreature, 0);
    var permanents := ReturnCards(creatures, cards, PermanentCard, traits.returnPermanent, 0);
    var instants := ReturnCards(permanents, cards, InstantCard, traits.returnInstant, 0);
    ReturnCards(instants, cards, AnyCard, traits.returnAny, 0)
  }

  // Whether an instant has something to do: one that only returns cards waits for one.
  predicate HasReturn(state: GameState, cards: seq<EngineCard>, card: EngineCard)
  {
    card.kind != Instant || card.castDamage > 0 ||
      (card.traits.returnCreature == 0 && card.traits.returnPermanent == 0 &&
        card.traits.returnInstant == 0 && card.traits.returnAny == 0) ||
      Returned(state, cards, card.traits).hand != state.hand
  }

  // Whether a card would enter tapped, including one whose controller will not pay life.
  predicate EntersTapped(cards: seq<EngineCard>, i: nat, state: GameState)
    requires i < |cards|
  {
    var traits := cards[i].traits;
    (traits.entersTapped && (traits.unlessLands == 0 || LandCount(state.permanents, cards, 0) < traits.unlessLands)) ||
      (traits.payLife > 0 && !PaysLife(cards, i, state))
  }

  // Pay a land's life cost when the player can spare the life and the untapped mana
  // casts something this turn that would otherwise wait.
  predicate PaysLife(cards: seq<EngineCard>, i: nat, state: GameState)
    requires i < |cards|
  {
    var cost := cards[i].traits.payLife;
    0 < cost <= state.budget &&
      Spendable(state.(sources := AddSource(state.sources, i, cards[i].tap)), cards, 0, CountAt(state.hand, 0)) >
        Spendable(state, cards, 0, CountAt(state.hand, 0))
  }

  // The mana spent by casting the nonland cards in hand in catalog order while the
  // resources last. `copies` counts those of card k still to try.
  function Spendable(state: GameState, cards: seq<EngineCard>, k: nat, copies: nat): nat
    requires k <= |cards|
    decreases |cards| - k, copies
  {
    if k == |cards| then 0
    else if copies == 0 || cards[k].kind == Land || !CanFund(state, cards[k].cost) then
      Spendable(state, cards, k+1, CountAt(state.hand, k+1))
    else
      var paid := PayCost(state, cards[k].cost);
      assert paid.hand == state.hand;
      TotalCost(cards[k].cost) + Spendable(paid, cards, k, copies-1)
  }

  // The life a player starts with.
  const StartingLife: nat := 20

  // The life worth risking on this turn's advantages, judged from the battlefield: the
  // player's life, the power opposing it, its own power and the opponent's life. A safe
  // payment costs no turn of survival, unless the player still expects to win first.
  function LifeBudget(style: PayStyle, life: nat, threat: nat, power: nat, opposingLife: nat): nat
  {
    if life == 0 || style == PayNever then 0
    else if style == PayAlways || threat == 0 then life - 1
    else
      var survives := (life + threat - 1) / threat;
      // Turns of attacks that must be survived to win, at most those now survived.
      var needed := if power == 0 then survives else Utilities.Min(survives, (opposingLife + power - 1) / power);
      Utilities.Max(0, life - 1 - (needed - 1) * threat) as nat
  }

  // Against no opponent, only life already paid counts: assume every permanent with a
  // life cost was paid for.
  function UnopposedBudget(permanents: seq<nat>, cards: seq<EngineCard>, style: PayStyle): nat
  {
    LifeBudget(style, Utilities.Max(0, StartingLife - LifeCosts(permanents, cards, 0)) as nat, 0, 0, 0)
  }

  function LifeCosts(permanents: seq<nat>, cards: seq<EngineCard>, i: nat): nat
    requires i <= |cards|
    decreases |cards| - i
  {
    if i == |cards| then 0 else
      ScaleAmount(CountAt(permanents, i), cards[i].traits.payLife) + LifeCosts(permanents, cards, i+1)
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
  function PlayKey(i: nat, state: GameState, cards: seq<EngineCard>, strategy: Strategy): seq<int>
    requires i < |cards| && InPlayPhase(cards[i], state) && CanBePlayed(cards, i, state)
  {
    var card := cards[i];
    var after := PlayCard(cards, i, state);
    var damage := CombatDamage(after, cards, strategy);
    [if after.life == 0 then 0 else 1,
      if strategy.preferCreatures && card.kind != Creature then 1 else 0,
      TurnsToKill(after.life, damage),
      after.life - damage,
      -(AvailableMana(after.mana, after.sources) as int),
      // Equal now: favor what is worth more beside later creatures.
      if card.requiresCompanion then 1 else 0,
      -(card.battleCry as int)]
  }

  // The creature in `hand` to cast next alongside `cost`: the most powerful that
  // can still be paid, then the cheapest, then the earliest.
  function NextCreature(state: GameState, cards: seq<EngineCard>, hand: seq<nat>, cost: ManaCost, best: nat, i: nat): (index: nat)
    requires best <= |cards| && i <= |cards| && (best < |cards| ==> CountAt(hand, best) > 0)
    ensures index <= |cards| && (index < |cards| ==> CountAt(hand, index) > 0)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var card := cards[i];
    var better := card.kind == Creature && CountAt(hand, i) > 0 && !card.IsPump() && !card.destroy &&
      !(card.traits.legendary && CountAt(state.permanents, i) > 0) &&
      (best == |cards| || card.power > cards[best].power ||
        (card.power == cards[best].power && TotalCost(card.cost) < TotalCost(cards[best].cost))) &&
      CanFund(state, AddCost(cost, card.cost));
    NextCreature(state, cards, hand, cost, if better then i else best, i+1)
  }

  // The cost of the other creatures to be cast after `cost`, which paying it keeps payable.
  function OtherCreatures(state: GameState, cards: seq<EngineCard>, hand: seq<nat>, cost: ManaCost): ManaCost
    decreases SumCounts(hand)
  {
    var i := NextCreature(state, cards, hand, cost, |cards|, 0);
    if i == |cards| then EmptyCost else
      var left := if cards[i].traits.legendary then 0 else hand[i] - 1;
      Decks.SumCountsUpdate(hand, 0, i, left);
      var rest := hand[i := left];
      AddCost(cards[i].cost, OtherCreatures(state, cards, rest, AddCost(cost, cards[i].cost)))
  }

  function Reserved(state: GameState, cards: seq<EngineCard>, i: nat): ManaCost
    requires i < |cards|
  {
    if CountAt(state.hand, i) == 0 then EmptyCost else
      OtherCreatures(state, cards, state.hand[i := state.hand[i] - 1], cards[i].cost)
  }

  // Scan for a spell whose resulting board is strictly better; ties keep the earlier
  // card. The best key stays empty until there is a second spell to compare.
  function BestPlay(state: GameState, cards: seq<EngineCard>, strategy: Strategy, best: nat, i: nat, bestKey: seq<int> := []): (index: nat)
    requires best < |cards| && i <= |cards|
    requires InPlayPhase(cards[best], state) && CanBePlayed(cards, best, state)
    ensures index < |cards| && InPlayPhase(cards[index], state) && CanBePlayed(cards, index, state)
    decreases |cards| - i
  {
    if i == |cards| then best else
    var candidate := cards[i];
    if InPlayPhase(candidate, state) && CanBePlayed(cards, i, state) && Recommended(candidate, state, cards, strategy.own) then
      var incumbent := if |bestKey| == 0 then PlayKey(best, state, cards, strategy) else bestKey;
      var key := PlayKey(i, state, cards, strategy);
      if CatalogOrder.Before(key, incumbent) then BestPlay(state, cards, strategy, i, i+1, key)
      else BestPlay(state, cards, strategy, best, i+1, incumbent)
    else BestPlay(state, cards, strategy, best, i+1, bestKey)
  }

  function FirstAbility(state: GameState, cards: seq<EngineCard>, strategy: Strategy, i: nat): (move: PhaseMove)
    requires i <= |cards|
    ensures move.next.turn == state.turn && move.next.phase == state.phase && move.next.landPlaysThisTurn == state.landPlaysThisTurn
    ensures move.next.hand == state.hand && |move.next.permanents| == |state.permanents| && move.next.regrowths == state.regrowths
    ensures move.next.life <= state.life
    ensures move.action.Pass? <==> move.next == state
    ensures !move.action.Pass? ==> move.action.index < |cards| && ActionCount(move.next) < ActionCount(state)
    decreases |cards| - i
  {
    if i == |cards| then PhaseMove(state, Pass) else
    var card := cards[i];
    if ShouldActivate(cards, i, state, strategy) then
      var color := ActivationColor(card, state, cards);
      var acted := Activate(cards, i, state, color);
      if acted != state then PhaseMove(acted, UseAbility(i,color)) else FirstAbility(state,cards,strategy,i+1)
    else FirstAbility(state,cards,strategy,i+1)
  }

  // Pay to return a card that can come back from the graveyard on its own.
  function FirstRecursion(state: GameState, cards: seq<EngineCard>, i: nat): (move: PhaseMove)
    requires i <= |cards|
    ensures move.next == state.(hand := move.next.hand, permanents := move.next.permanents, mana := move.next.mana,
      sources := move.next.sources, regrowths := move.next.regrowths, life := move.next.life, milling := move.next.milling)
    ensures |move.next.hand| == |state.hand| && |move.next.permanents| == |state.permanents|
    ensures Held(move.next) <= Held(state) && move.next.life <= state.life
    ensures move.action.Pass? <==> move.next == state
    ensures !move.action.Pass? ==> move.action.index < |cards| && ActionCount(move.next) < ActionCount(state)
    decreases |cards| - i
  {
    if i == |cards| || state.regrowths == 0 then PhaseMove(state, Pass) else
    // No card returns both to hand and to the battlefield.
    var toHand := TotalCost(cards[i].traits.recur) > 0;
    var cost := if toHand then cards[i].traits.recur else cards[i].traits.reanimate;
    if TotalCost(cost) == 0 || Graveyard(state, i) == 0 || i >= |state.hand| || i >= |state.permanents| ||
        !CanFund(state, cost) then FirstRecursion(state, cards, i+1)
    else
      var paid := PayCost(state, cost);
      Decks.SumCountsUpdate(paid.hand, 0, i, paid.hand[i] + 1);
      var recovered := paid.(hand := paid.hand[i := paid.hand[i] + 1], regrowths := paid.regrowths - 1);
      assert recovered.regrowths != state.regrowths;
      var next := if toHand then recovered else Enter(recovered, cards, i);
      assert next.regrowths < state.regrowths;
      PhaseMove(next, Recover(i))
  }

  // Pure default action, including the selected strategy preferences.
  function {:isolate_assertions} PolicyMove(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (move: PhaseMove)
    ensures move.next.turn == state.turn && move.next.phase == state.phase
    ensures |move.next.hand| == |state.hand| && |move.next.permanents| == |state.permanents|
    ensures Held(move.next) <= Held(state) && move.next.life <= state.life
    ensures move.action.Pass? <==> move.next == state
    ensures !move.action.Pass? ==> move.action.index < |cards| && ActionCount(move.next) < ActionCount(state)
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> move.next.landPlaysThisTurn <= 1
  {
    var i := FirstPlayable(state,cards,strategy.own,0);
    if i < |cards| then
      var selected := if cards[i].kind != Land then BestPlay(state,cards,strategy,i,i+1)
        else if strategy.preferAffordableLands then PreferredLand(state,cards,strategy.own,i,i+1)
        else i;
      PhaseMove(PlayCard(cards,selected,state,Reserved(state,cards,selected)), Cast(selected))
    else if state.phase == SpellPhase then
      var recovery := FirstRecursion(state,cards,0);
      if recovery.action.Pass? then FirstAbility(state,cards,strategy,0) else recovery
    else PhaseMove(state,Pass)
  }

  // Resolve the default policy to the end of the phase, a pure semantic transition.
  function {:isolate_assertions} ResolveCardBehaviors(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    ensures next.turn == state.turn && next.phase == state.phase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures Held(next) <= Held(state)
    ensures next.life <= state.life
    ensures state.phase == LandPhase && state.landPlaysThisTurn <= 1 ==> next.landPlaysThisTurn <= 1
    decreases ActionCount(state)
  {
    var move := PolicyMove(state,cards,strategy);
    if state.phase == LandPhase || move.action.Pass? then move.next
    else ResolveCardBehaviors(move.next,cards,strategy)
  } by method {
    if state.phase == LandPhase { return PolicyMove(state,cards,strategy).next; }
    next := state;
    while true
      decreases ActionCount(next)
      invariant |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      invariant next.phase == state.phase
      invariant ResolveCardBehaviors(next,cards,strategy) == ResolveCardBehaviors(state,cards,strategy)
    {
      var move := PolicyMove(next,cards,strategy);
      if move.action.Pass? { return next; }
      next := move.next;
    }
  }

  // Place a drawn copy in hand without changing the other state fields.
  function AddDrawnCardToHand(state: GameState, i: nat): (next: GameState)
    requires i < |state.hand|
    ensures SumCounts(next.hand) == SumCounts(state.hand) + 1
    ensures |next.hand| == |state.hand|
    ensures next == state.(hand := next.hand)
  {
    Decks.SumCountsUpdate(state.hand, 0, i, state.hand[i] + 1);
    state.(hand := state.hand[i := state.hand[i] + 1])
  }

  // Refresh resources from the prior turn and reset the shared land allowance.
  function StartTurn(state: GameState, cards: seq<EngineCard>, strategy: Strategy): GameState
  {
    state.(mana := EmptyMana, sources := ReadySources(state, cards, 0), turn := state.turn + 1,
      landPlaysThisTurn := 0, phase := LandPhase,
      budget := UnopposedBudget(state.permanents, cards, strategy.payLife))
  }

  // Apply combat from creatures already in play before this turn.
  function FinishLandPhase(before: GameState, afterLand: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    ensures next.turn == afterLand.turn && next.phase == SpellPhase
    ensures next.life <= afterLand.life
    ensures |next.hand| == |afterLand.hand| && next.permanents == afterLand.permanents
    ensures Held(next) <= Held(afterLand)
  {
    var attackers := CombatParticipants(AttackReady(before, cards, strategy), cards, true);
    var tapped := TapAttackers(afterLand, attackers, cards, 0);
    var (pumped, boost) := PumpCombat(tapped, cards, strategy, 0, NoBoost.(target := BoostTarget(attackers, cards, 0)));
    pumped.(life := Utilities.Max(0, afterLand.life - CombatDamage(before, cards, strategy) - BoostDamage(cards, boost)) as nat, phase := SpellPhase, mana := EmptyMana)
  }

  // Refresh mana, resolve the land phase, and attack with the permanents from the previous turn
  // before entering the spell phase.
  function {:isolate_assertions} BeginTurn(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures next.phase == SpellPhase
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
    ensures Held(next) <= Held(state)
  {
    var refreshed := StartTurn(state, cards, strategy);
    var afterCards := ResolveCardBehaviors(refreshed, cards, strategy);
    FinishLandPhase(state,afterCards,cards,strategy)
  }

  // Resolve the spell phase of a turn that has already begun.
  function ResolveCurrentPhase(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    requires state.phase == SpellPhase
    ensures next.turn == state.turn && next.phase == state.phase
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    ResolveCardBehaviors(state, cards, strategy)
  }

  // Refresh the turn and resolve both phases after the caller has applied any draw.
  function RunTurn(state: GameState, cards: seq<EngineCard>, strategy: Strategy): (next: GameState)
    ensures next.turn == state.turn + 1
    ensures next.life <= state.life
    ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
  {
    var afterBeginning := BeginTurn(state, cards, strategy);
    if afterBeginning.life > 0 then ResolveCurrentPhase(afterBeginning,cards,strategy) else afterBeginning
  }
}
