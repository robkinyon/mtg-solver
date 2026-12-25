include "TurnEngine.dfy"
include "CatalogOrder.dfy"

module CardCatalog {
  import opened TurnEngine
  import opened Mana
  import CatalogOrder

  // The supported card mechanics are parameters of one verified implementation.
  datatype CardDefinition = CardDefinition(name: string, kind: CardType,
    cost: ManaCost, tap: seq<Color>, castDamage: nat, ability: Activation, attack: nat, defense: nat,
    cry: nat, companion: bool, reflect: bool, pump: nat := 0, destroy: bool := false, colors: seq<Color> := [], artifactCreature: bool := false, traits: Traits := NoTraits)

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

  function TraitKey(traits: Traits): seq<int>
  { [Flag(traits.entersTapped), -(traits.gainLife as int),
      -(traits.unlessLands as int),
      Flag(traits.legendary),
      Flag(traits.flying),
      Flag(traits.reach),
      Flag(traits.discard),
      Flag(traits.destroyCreature),
      -(traits.maxToughness as int),
      -(traits.allyGainLife as int),
      -(traits.payLife as int),
      Flag(traits.deathtouch),
      Flag(traits.vigilance),
      Flag(traits.firstStrike),
      Flag(traits.doubleStrike),
      Flag(traits.trample),
      Flag(traits.lifelink),
      Flag(traits.defender),
      Flag(traits.indestructible),
      Flag(traits.hexproof),
      -(traits.drawCost as int),
      Flag(traits.basic),
      Flag(traits.fetchBasic),
      -(traits.drain as int),
      -(traits.mill as int),
      -(traits.returnCreature as int),
      -(traits.returnPermanent as int),
      -(traits.returnInstant as int),
      -(traits.returnAny as int)] + [-(TotalCost(traits.recur) as int), -(traits.recur.colored.white as int),
      -(traits.recur.colored.blue as int), -(traits.recur.colored.black as int),
      -(traits.recur.colored.red as int), -(traits.recur.colored.green as int) ] +
      [-(TotalCost(traits.cycling) as int), -(traits.cycling.colored.white as int),
      -(traits.cycling.colored.blue as int), -(traits.cycling.colored.black as int),
      -(traits.cycling.colored.red as int), -(traits.cycling.colored.green as int),
      Flag(traits.bounce),
      -(traits.pumpPower as int),
      -(traits.pumpToughness as int),
      Flag(traits.grants.firstStrike),
      Flag(traits.grants.trample),
      Flag(traits.grants.indestructible),
      Flag(traits.grants.hexproof),
      Flag(traits.grants.deathtouch),
      Flag(traits.grants.lifelink),
      Flag(traits.grants.vigilance),
      -(traits.tappedDiscount as int),
      -(TotalCost(traits.reanimate) as int), -(traits.reanimate.colored.white as int),
      -(traits.reanimate.colored.blue as int), -(traits.reanimate.colored.black as int),
      -(traits.reanimate.colored.red as int), -(traits.reanimate.colored.green as int)] }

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
    ColorKey(card.colors) + [Flag(card.artifactCreature)] + TraitKey(card.traits) +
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

  // Drop what the rules never read; a card's position in the result is its deck coordinate.
  function Compile(card: CardDefinition): EngineCard
  {
    EngineCard(card.kind, card.cost, card.tap, card.castDamage, card.ability, card.attack, card.defense,
      card.cry, card.companion, card.reflect, card.pump,
      card.destroy || card.traits.destroyCreature || card.traits.maxToughness > 0,
      Black !in card.colors && card.kind != Artifact && !card.artifactCreature,
      card.traits)
  }

  // Compile the selected definitions for the rules engine; their order is the deck order.
  function BuildCatalog(definitions: seq<CardDefinition>): (cards: seq<EngineCard>)
    ensures |cards| == |definitions|
  {
    seq(|definitions|, i requires 0 <= i < |definitions| => Compile(definitions[i]))
  }

  // Records with their color lists in the fixed order.
  function Normalized(definitions: seq<CardDefinition>): seq<CardDefinition>
  {
    seq(|definitions|, i requires 0 <= i < |definitions| =>
      definitions[i].(tap := InOrder(definitions[i].tap), colors := InOrder(definitions[i].colors)))
  }

  // The boundary with the native parsers, which own the file syntax and reject bad rows and
  // names: each record's fields mean what the file says. Records arrive in file order with
  // colors as written, and may be any selection of the file's rows.
  method LoadCatalog(definitions: seq<CardDefinition>) returns (ordered: seq<CardDefinition>)
    requires ValidDefinitions(definitions)
    ensures ValidDefinitions(ordered)
    ensures ordered == CatalogOrder.Sort(Normalized(definitions), PriorityKey)
  {
    ordered := Canonical(Normalized(definitions));
  }
}
