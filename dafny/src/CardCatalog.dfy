include "TurnEngine.dfy"
include "NativeMap.dfy"
include "CatalogOrder.dfy"

module CardCatalog {
  import opened TurnEngine
  import opened Mana
  import Decks
  import NativeMap
  import CatalogOrder
  import Utilities = TargetUtilities

  datatype Activation = NoActivation | SacrificeForMana(amount: nat) | SacrificeForFixedMana(fixed: ManaPool) | SacrificeForDamage(amount: nat)

  // The supported card mechanics are parameters of one verified implementation.
  datatype CardDefinition = CardDefinition(name: string, kind: CardType,
    cost: ManaCost, tap: seq<Color>, castDamage: nat, ability: Activation, attack: nat, defense: nat,
    cry: nat, companion: bool, reflect: bool, pump: nat := 0, destroy: bool := false, colors: seq<Color> := [], artifactCreature: bool := false)

  // Catalog identity is a nonempty, unique printed name. Card mechanics may combine
  // independently; type-specific rules belong in the simulator.
  ghost predicate ValidDefinitions(definitions: seq<CardDefinition>)
  {
    (forall i | 0 <= i < |definitions| :: definitions[i].name != "") &&
    (forall i, j | 0 <= i < j < |definitions| :: definitions[i].name != definitions[j].name)
  }

  // Color lists are kept in one fixed order, so the order they were written in cannot matter.
  const AllColors: seq<Color> := [White, Blue, Black, Red, Green, Colorless]

  function InOrder(colors: seq<Color>, order: seq<Color> := AllColors): seq<Color>
    decreases |order|
  {
    if |order| == 0 then [] else
      (if order[0] in colors then [order[0]] else []) + InOrder(colors, order[1..])
  }

  function Flag(value: bool): int { if value then 1 else 0 }

  function ColorKey(colors: seq<Color>): seq<int>
  { [Flag(White in colors), Flag(Blue in colors), Flag(Black in colors), Flag(Red in colors), Flag(Green in colors), Flag(Colorless in colors)] }

  function PoolKey(pool: ManaPool): seq<int>
  { [pool.white, pool.blue, pool.black, pool.red, pool.green, pool.colorless] }

  // The strategy scans cards in this order, so it decides every tie: higher mana cost first, then
  // higher power, then higher toughness, then fewer mana colors. The remaining mechanics only make
  // the order total. The name separates cards with identical mechanics and nothing else.
  function PriorityKey(card: CardDefinition): seq<int>
  {
    [-(TotalCost(card.cost) as int), -(card.attack as int), -(card.defense as int), |card.tap|,
      match card.kind case Land => 0 case Artifact => 1 case Creature => 2 case Instant => 3,
      card.cost.generic] + PoolKey(card.cost.colored) + ColorKey(card.tap) +
    [-(card.castDamage as int)] +
    (match card.ability
      case NoActivation => [0, 0] + PoolKey(EmptyMana)
      case SacrificeForMana(amount) => [1, -(amount as int)] + PoolKey(EmptyMana)
      case SacrificeForFixedMana(fixed) => [2, 0] + PoolKey(fixed)
      case SacrificeForDamage(amount) => [3, -(amount as int)] + PoolKey(EmptyMana)) +
    [-(card.cry as int), Flag(card.companion), Flag(card.reflect), -(card.pump as int), Flag(card.destroy)] +
    ColorKey(card.colors) + [Flag(card.artifactCreature)] +
    seq(|card.name|, i requires 0 <= i < |card.name| => card.name[i] as int)
  }

  // Equal keys mean equal names, so catalog entries are identified by their keys.
  lemma KeyIdentifiesName(a: CardDefinition, b: CardDefinition)
    requires PriorityKey(a) == PriorityKey(b)
    ensures a.name == b.name
  {
    var ka, kb := PriorityKey(a), PriorityKey(b);
    var head := |ka| - |a.name|;
    assert head == |kb| - |b.name|;
    assert forall i | 0 <= i < |a.name| :: ka[head+i] == a.name[i] as int && kb[head+i] == b.name[i] as int;
  }

  // Put a validated catalog into priority order.
  method Canonical(definitions: seq<CardDefinition>) returns (ordered: seq<CardDefinition>)
    requires ValidDefinitions(definitions)
    ensures ordered == CatalogOrder.Sort(definitions, PriorityKey)
    ensures ValidDefinitions(ordered)
  {
    ordered := CatalogOrder.Sort(definitions, PriorityKey);
    CatalogOrder.SortSorted(definitions, PriorityKey);
    DistinctNames(definitions, ordered);
  }

  lemma DistinctNames(definitions: seq<CardDefinition>, ordered: seq<CardDefinition>)
    requires ValidDefinitions(definitions) && multiset(ordered) == multiset(definitions)
    ensures ValidDefinitions(ordered)
  {
    forall i | 0 <= i < |ordered| ensures ordered[i].name != "" {
      assert ordered[i] in multiset(definitions);
    }
    forall i, j | 0 <= i < j < |ordered| ensures ordered[i].name != ordered[j].name {
      var x, y := ordered[i], ordered[j];
      assert x in multiset(definitions) && y in multiset(definitions);
      if x.name == y.name {
        var m :| 0 <= m < |definitions| && definitions[m] == x;
        var n :| 0 <= n < |definitions| && definitions[n] == y;
        assert m == n;
        Once(definitions, m);
        assert ordered == ordered[..i] + [x] + ordered[i+1..j] + [y] + ordered[j+1..];
        assert false;
      }
    }
  }

  // A catalog holds each definition once.
  lemma Once(definitions: seq<CardDefinition>, m: nat)
    requires ValidDefinitions(definitions) && m < |definitions|
    ensures multiset(definitions)[definitions[m]] == 1
  {
    var x := definitions[m];
    assert definitions == definitions[..m] + [x] + definitions[m+1..];
    assert x !in definitions[..m] && x !in definitions[m+1..];
  }

  // Reordering a catalog's records cannot change what the solver sees.
  lemma CatalogOrderIrrelevant(a: seq<CardDefinition>, b: seq<CardDefinition>)
    requires ValidDefinitions(a) && multiset(a) == multiset(b)
    ensures CatalogOrder.Sort(a, PriorityKey) == CatalogOrder.Sort(b, PriorityKey)
  {
    forall x, y | x in multiset(a) && y in multiset(a) && PriorityKey(x) == PriorityKey(y) ensures x == y {
      KeyIdentifiesName(x, y);
      var m :| 0 <= m < |a| && a[m] == x;
      var n :| 0 <= n < |a| && a[n] == y;
      assert m == n;
    }
    CatalogOrder.SortIgnoresOrder(a, b, PriorityKey);
  }

  // Sum the casting cost and direct damage of pending nonfree cards selected by policy.
  function PendingSpells(state: GameState, cards: seq<CardBehavior>, index: nat): (nat, nat)
    requires index <= |cards|
    decreases |cards| - index
  {
    if index == |cards| then (0, 0) else
      var (cost, damage) := PendingSpells(state, cards, index + 1);
      var card := cards[index];
      var count := CountAt(state.hand, card.cardIndex());
      if TotalCost(card.castingCost()) == 0 || !card.shouldBePlayed(state) then (cost, damage) else
        (cost + count * TotalCost(card.castingCost()), damage + count * card.damage())
  }

  // The default mana-activation policy waits for useful mana or a lethal spell sequence.
  function WantsMana(state: GameState, cards: seq<CardBehavior>, production: ManaPool): bool
  {
    var (cost, damage) := PendingSpells(state, cards, 0);
    var total := AvailableMana(state.mana, state.sources);
    var amount := TotalMana(production);
    var charged := AddMana(state.mana, production);
    cost >= total + amount ||
      (cost > total && cost <= total + amount && damage >= state.life) ||
      (cost <= total && AffordableCards(state, charged, cards, 0) > AffordableCards(state, state.mana, cards, 0))
  }

  class DefinedCard extends CardBehavior {
    const definition: CardDefinition
    const index: nat
    const policy: Strategy

    constructor(card: CardDefinition, position: nat, settings: Strategy := DefaultStrategy)
      ensures definition == card && index == position && policy == settings
    {
      definition := card;
      index := position;
      policy := settings;
    }

    function strategy(): Strategy { policy }
    function cardType(): CardType { definition.kind }
    function cardIndex(): nat { index }
    function cardName(): string { definition.name }
    function castingCost(): ManaCost { definition.cost }
    function tapColors(): seq<Color> { definition.tap }
    function damage(): nat { definition.castDamage }
    function boost(): nat { definition.pump }
    function destroysNonblack(): bool { definition.destroy }
    function isBlack(): bool { Black in definition.colors }
    function isArtifact(): bool { cardType() == Artifact || definition.artifactCreature }
    function activationDamage(): nat
    { if definition.ability.SacrificeForDamage? then definition.ability.amount else 0 }
    function activationMana(): nat
    { if definition.ability.SacrificeForMana? then definition.ability.amount
      else if definition.ability.SacrificeForFixedMana? then TotalMana(definition.ability.fixed) else 0 }
    function choosesManaColor(): bool { definition.ability.SacrificeForMana? }
    function power(): nat { definition.attack }
    function toughness(): nat { definition.defense }
    function battleCry(): nat { definition.cry }
    function requiresCompanion(): bool { definition.companion }
    function damageToController(amount: nat): nat { if definition.reflect then amount else 0 }

    // Check presence and affordability of any card, independent of the phase rule.
    function canBePlayed(state: GameState): bool
      ensures canBePlayed(state) ==> CountAt(state.hand, cardIndex()) > 0
    {
      definition.pump == 0 && !definition.destroy && index < |state.permanents| && CountAt(state.hand, index) > 0 && CanFund(state, castingCost())
    }

    function shouldBePlayed(state: GameState): bool
    { if cardType() == Land then state.phase == LandPhase else state.phase == SpellPhase && definition.pump == 0 && !definition.destroy }

    // Pay by tapping sources, and make new noncreature mana sources available immediately.
    function play(state: GameState): (next: GameState)
      requires cardIndex() < |state.permanents|
      requires canBePlayed(state)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures |next.hand| == |state.hand| && |next.permanents| == |state.permanents|
      ensures SumCounts(next.hand) < SumCounts(state.hand) && ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life
    {
      var paid := PayCost(state, castingCost());
      if cardType() == Instant then RemoveFromHand(paid, index).(life := Utilities.Max(0, state.life - damage()) as nat)
      else
        var moved := MoveToPermanents(paid, index);
        if cardType() == Creature then moved else moved.(sources := AddSource(moved.sources,index,tapColors()))
    }

    // Delay sacrificing a mana source until the mana can be used; spend damage abilities on lethal.
    function shouldActivate(state: GameState, cards: seq<CardBehavior>): bool
    {
      if state.life == 0 || CountAt(state.permanents, index) == 0 then false else
        match definition.ability
        case NoActivation => false
        case SacrificeForDamage(amount) => state.life <= CountAt(state.permanents, index) * amount
        case SacrificeForMana(amount) => !policy.conserveSacrificeMana || WantsMana(state, cards, ManaOf(PreferredManaColor(state, cards, amount), amount))
        case SacrificeForFixedMana(fixed) => !policy.conserveSacrificeMana || WantsMana(state, cards, fixed)
    }

    // Interpret an activated sacrifice effect, removing exactly one permanent when it is used.
    function activate(state: GameState, color: Color): (next: GameState)
      ensures next.turn == state.turn && next.phase == state.phase
      ensures next.landPlaysThisTurn == state.landPlaysThisTurn
      ensures next.hand == state.hand && |next.permanents| == |state.permanents|
      ensures next != state ==> ActionCount(next) < ActionCount(state)
      ensures next.life <= state.life
    {
      if definition.ability.NoActivation? || state.life == 0 || CountAt(state.permanents, index) == 0 then state else
        assert index < |state.permanents|;
        var remaining := state.permanents[index] - 1;
        Decks.SumCountsUpdate(state.permanents, 0, index, remaining);
        var sacrificed := state.(permanents := state.permanents[index := remaining], sources := RemoveSourceCopies(state.sources, index, 1));
        match definition.ability
        case NoActivation => state
        case SacrificeForMana(amount) => if color == Colorless then state else sacrificed.(mana := AddMana(state.mana, ManaOf(color, amount)))
        case SacrificeForFixedMana(fixed) => sacrificed.(mana := AddMana(state.mana, fixed))
        case SacrificeForDamage(amount) => sacrificed.(life := Utilities.Max(0, state.life - amount) as nat)
    }
  }

  // Construct indexed behavior objects from the selected definitions; their order is the deck order.
  method BuildCatalog(definitions: seq<CardDefinition>) returns (cards: seq<CardBehavior>)
    ensures |cards| == |definitions|
    ensures IndexedCatalog(cards)
  {
    cards := BuildCatalogWithStrategy(definitions, DefaultStrategy);
  }

  method BuildCatalogWithStrategy(definitions: seq<CardDefinition>, policy: Strategy) returns (cards: seq<CardBehavior>)
    ensures |cards| == |definitions|
    ensures IndexedCatalog(cards)
    ensures forall i | 0 <= i < |cards| :: cards[i].strategy() == policy
  {
    cards := [];
    for i: nat := 0 to |definitions|
      invariant |cards| == i
      invariant IndexedCatalog(cards)
      invariant forall j | 0 <= j < |cards| :: cards[j].strategy() == policy
    {
      var card: CardBehavior := new DefinedCard(definitions[i], i, policy);
      cards := cards + [card];
    }
  }
  datatype CatalogKey = CatalogKey(value: string)

  datatype ParsedDefinition = Defined(card: CardDefinition) | InvalidDefinition(reason: string)
  datatype ParsedCatalog = Catalog(definitions: seq<CardDefinition>) | InvalidCatalog(line: nat, reason: string)

  const CatalogHeader: string := "name\ttype\tcost\ttap_mana\tdamage\tsacrifice_mana\tsacrifice_damage\tpower\ttoughness\tbattle_cry\trequires_companion\treflect_damage\tpump\tdestroy_nonblack\tcolors"

  // Split the catalog's unquoted tab-separated records and newline-separated rows.
  method Split(text: string, separator: char) returns (parts: seq<string>)
    ensures |parts| > 0
  {
    parts := [];
    var start: nat := 0;
    for i: nat := 0 to |text|
      invariant start <= i
    {
      if text[i] == separator {
        parts := parts + [text[start..i]];
        start := i + 1;
      }
    }
    parts := parts + [text[start..]];
  }

  // Parse a nonnegative base-ten integer using Dafny's exact naturals.
  method ParseNumber(text: string) returns (ok: bool, value: nat)
  {
    value := 0;
    if |text| == 0 { return false, 0; }
    for i: nat := 0 to |text| {
      var c := text[i];
      if c < '0' || c > '9' { return false, 0; }
      value := value * 10 + ((c as int) - ('0' as int)) as nat;
    }
    ok := true;
  }

  // Translate a mana symbol into its typed color, rejecting unsupported symbols.
  method ParseSymbol(symbol: char) returns (ok: bool, color: Color)
  {
    if symbol == 'W' { return true, White; }
    if symbol == 'U' { return true, Blue; }
    if symbol == 'B' { return true, Black; }
    if symbol == 'R' { return true, Red; }
    if symbol == 'G' { return true, Green; }
    if symbol == 'C' { return true, Colorless; }
    return false, Red;
  }

  datatype ParsedStrategy = ValidStrategy(policy: Strategy) | InvalidStrategy(line: nat, reason: string)

  // Trim the whitespace allowed around a strategy key or value.
  function TrimStrategy(text: string): string
    decreases |text|
  {
    if |text| == 0 then text else
    if text[0] in [' ', '\t', '\r'] then TrimStrategy(text[1..]) else
    if text[|text|-1] in [' ', '\t', '\r'] then TrimStrategy(text[..|text|-1]) else text
  }

  // Accept the flat TOML subset used by strategies: integer and boolean keys,
  // comments and whitespace. Reject unknown keys, duplicates and invalid values.
  method ParseStrategy(lines: seq<string>) returns (result: ParsedStrategy)
  {
    var policy := DefaultStrategy;
    var seen: set<string> := {};
    for i: nat := 0 to |lines| {
      var comments := Split(lines[i], '#');

      var line := TrimStrategy(comments[0]);
      if line == "" { continue; }
      var fields := Split(line, '=');
      if |fields| != 2 { return InvalidStrategy(i+1, "expected key = value"); }
      var key, value := TrimStrategy(fields[0]), TrimStrategy(fields[1]);
      if key in seen { return InvalidStrategy(i+1, "duplicate strategy key"); }
      seen := seen + {key};
      if key == "lookahead" {
        var ok, horizon := ParseNumber(value);
        if !ok { return InvalidStrategy(i+1, "lookahead must be a natural number"); }
        policy := policy.(lookahead := horizon);
      } else {
        if value != "true" && value != "false" { return InvalidStrategy(i+1, "expected boolean"); }
        var enabled := value == "true";
        if key == "prefer_creatures" { policy := policy.(preferCreatures := enabled); }
        else if key == "prefer_affordable_lands" { policy := policy.(preferAffordableLands := enabled); }
        else if key == "reserve_mana_creatures" { policy := policy.(reserveManaCreatures := enabled); }
        else if key == "conserve_sacrifice_mana" { policy := policy.(conserveSacrificeMana := enabled); }
        else if key == "attack" { policy := policy.(attack := enabled); }
        else if key == "block" { policy := policy.(block := enabled); }
        else if key == "pump_combat" { policy := policy.(pumpCombat := enabled); }
        else if key == "prefer_strongest_target" { policy := policy.(preferStrongestTarget := enabled); }
        else if key == "redirect_damage" { policy := policy.(redirectDamage := enabled); }
        else if key == "defensive_replies" { policy := policy.(defensiveReplies := enabled); }
        else { return InvalidStrategy(i+1, "unknown strategy key"); }
      }
    }
    return ValidStrategy(policy);
  }

  // Parse a list of distinct colors. A tap ability chooses one; a card can possess several.
  method ParseColors(text: string) returns (ok: bool, colors: seq<Color>)
  {
    colors := [];
    if text == "0" { return true, colors; }
    if |text| == 0 { return false, colors; }
    for i: nat := 0 to |text| {
      var valid, color := ParseSymbol(text[i]);
      if !valid || color in colors { return false, []; }
      colors := colors + [color];
    }
    colors := InOrder(colors);
    ok := true;
  }

  // Parse a fixed pool of mana symbols, with zero denoting no production.
  method ParseProduction(text: string) returns (ok: bool, pool: ManaPool)
  {
    pool := EmptyMana;
    if text == "0" { return true, pool; }
    if |text| == 0 { return false, pool; }
    for i: nat := 0 to |text| {
      var valid, color := ParseSymbol(text[i]);
      if !valid { return false, EmptyMana; }
      pool := AddMana(pool, ManaOf(color, 1));
    }
    ok := true;
  }

  // Parse optional leading generic mana followed by colored or colorless symbols.
  method ParseCost(text: string) returns (ok: bool, cost: ManaCost)
  {
    if |text| == 0 { return false, EmptyCost; }
    var prefix: nat := 0;
    while prefix < |text| && '0' <= text[prefix] <= '9'
      decreases |text| - prefix
      invariant prefix <= |text|
    {
      prefix := prefix + 1;
    }
    var generic: nat := 0;
    if prefix > 0 {
      ok, generic := ParseNumber(text[..prefix]);
      if !ok { return false, EmptyCost; }
    }
    var colored := EmptyMana;
    for i: nat := prefix to |text| {
      var valid, color := ParseSymbol(text[i]);
      if !valid { return false, EmptyCost; }
      colored := AddMana(colored, ManaOf(color, 1));
    }
    return true, ManaCost(generic, colored);
  }

  // Parse one record into a typed definition and validate the supported effect combinations.
  method ParseDefinition(fields: seq<string>) returns (result: ParsedDefinition)
    ensures result.Defined? ==> result.card.name != ""
  {
    if |fields| != 15 { return InvalidDefinition("expected 15 tab-separated fields"); }
    var kind := if fields[1] == "Land" then Land else if fields[1] == "Instant" then Instant
      else if fields[1] == "Artifact" then Artifact else Creature;
    if fields[1] !in {"Land", "Instant", "Artifact", "Creature", "Artifact Creature"} {
      return InvalidDefinition("unsupported card type");
    }
    var costOk, cost := ParseCost(fields[2]);
    if !costOk { return InvalidDefinition("invalid mana cost"); }
    var manaOk, mana := ParseColors(fields[3]);
    if !manaOk { return InvalidDefinition("invalid tap mana ability"); }
    var flexibleOk, flexible := ParseNumber(fields[5]);
    var fixed := EmptyMana;
    if !flexibleOk {
      var fixedOk: bool;
      fixedOk, fixed := ParseProduction(fields[5]);
      if !fixedOk { return InvalidDefinition("invalid sacrifice mana production"); }
    }
    var colorsOk, colors := ParseColors(fields[14]);
    if !colorsOk { return InvalidDefinition("invalid card colors"); }
    var values: seq<nat> := [];
    for i: nat := 4 to |fields| - 1
      invariant |values| == i - 4
    {
      if i == 5 {
        values := values + [flexible];
      } else {
        var ok, value := ParseNumber(fields[i]);
        if !ok { return InvalidDefinition("expected a nonnegative integer for card effect or statistic"); }
        values := values + [value];
      }
    }
    if (values[1] > 0 || fixed != EmptyMana) && values[2] > 0 { return InvalidDefinition("only one sacrifice ability is supported"); }
    if values[6] > 1 || values[7] > 1 || values[9] > 1 { return InvalidDefinition("boolean fields must be 0 or 1"); }
    var ability := if values[1] > 0 then SacrificeForMana(values[1])
      else if fixed != EmptyMana then SacrificeForFixedMana(fixed)
      else if values[2] > 0 then SacrificeForDamage(values[2]) else NoActivation;
    var card := CardDefinition(fields[0], kind, cost, mana, values[0], ability,
      values[3], values[4], values[5], values[6] == 1, values[7] == 1, values[8], values[9] == 1, colors, fields[1] == "Artifact Creature");
    if card.name == "" { return InvalidDefinition("missing printed card name"); }
    return Defined(card);
  }

  // Validate every catalog record and reject duplicate printed names.
  method ParseCatalog(lines: seq<string>) returns (result: ParsedCatalog)
    ensures result.Catalog? ==> ValidDefinitions(result.definitions)
  {
    if |lines| == 0 { return InvalidCatalog(1, "missing catalog header"); }
    var header := lines[0];
    if |header| > 0 && header[|header|-1] == '\r' { header := header[..|header|-1]; }
    if header != CatalogHeader { return InvalidCatalog(1, "invalid card catalog header"); }
    var placeholder := CardDefinition("", Land, EmptyCost, [], 0, NoActivation, 0, 0, 0, false, false);
    var definitions := new CardDefinition[|lines| - 1](i => placeholder);
    var count: nat := 0;
    var names := new NativeMap.MutableMap<CatalogKey, bool>();
    for i: nat := 1 to |lines|
      invariant count < i && count <= definitions.Length
      invariant ValidDefinitions(definitions[..count])
      invariant forall j | 0 <= j < count :: CatalogKey(definitions[j].name) in names.entries
    {
      var line := lines[i];
      if |line| > 0 && line[|line|-1] == '\r' { line := line[..|line|-1]; }
      if line != "" {
        var fields := Split(line, '\t');
        var parsed := ParseDefinition(fields);
        if parsed.InvalidDefinition? { return InvalidCatalog(i + 1, parsed.reason); }
        var card := parsed.card;
        var nameKey := CatalogKey(card.name);
        var seenName, _ := names.Get(nameKey, false);
        if seenName { return InvalidCatalog(i + 1, "duplicate card name"); }
        ghost var prior := definitions[..count];
        definitions[count] := card;
        count := count + 1;
        names.Put(nameKey, true);
      }
    }
    var ordered := Canonical(definitions[..count]);
    return Catalog(ordered);
  }
}
