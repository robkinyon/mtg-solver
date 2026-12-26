module Mana {
  datatype Color = White | Blue | Black | Red | Green | Colorless
  datatype ManaPool = ManaPool(white: nat, blue: nat, black: nat, red: nat, green: nat, colorless: nat)
  datatype ManaCost = ManaCost(generic: nat, colored: ManaPool)

  const EmptyMana: ManaPool := ManaPool(0, 0, 0, 0, 0, 0)
  const EmptyCost: ManaCost := ManaCost(0, EmptyMana)
  const Colors: seq<Color> := [Red, White, Blue, Black, Green]

  function ManaOf(color: Color, amount: nat): ManaPool
  {
    match color
    case White => EmptyMana.(white := amount)
    case Blue => EmptyMana.(blue := amount)
    case Black => EmptyMana.(black := amount)
    case Red => EmptyMana.(red := amount)
    case Green => EmptyMana.(green := amount)
    case Colorless => EmptyMana.(colorless := amount)
  }

  // Avoid allocating sums and products for unused mana coordinates.
  function AddAmount(left: nat, right: nat): (sum: nat)
    ensures sum == left + right
  { if left == 0 then right else if right == 0 then left else left + right }

  function ScaleAmount(value: nat, amount: nat): (product: nat)
    ensures product == value * amount
  { if value == 0 || amount == 0 then 0 else if amount == 1 then value else value * amount }

  function TotalMana(pool: ManaPool): (total: nat)
    ensures total == pool.white + pool.blue + pool.black + pool.red + pool.green + pool.colorless
  { AddAmount(AddAmount(AddAmount(AddAmount(AddAmount(pool.white, pool.blue), pool.black), pool.red), pool.green), pool.colorless) }

  function TotalCost(cost: ManaCost): nat
  { cost.generic + TotalMana(cost.colored) }

  function AddMana(left: ManaPool, right: ManaPool): ManaPool
  {
    if right == EmptyMana then left else if left == EmptyMana then right else
      ManaPool(AddAmount(left.white, right.white), AddAmount(left.blue, right.blue), AddAmount(left.black, right.black),
      AddAmount(left.red, right.red), AddAmount(left.green, right.green), AddAmount(left.colorless, right.colorless))
  }

  function ScaleMana(pool: ManaPool, amount: nat): ManaPool
  {
    if amount == 0 || pool == EmptyMana then EmptyMana else if amount == 1 then pool else
      ManaPool(ScaleAmount(pool.white, amount), ScaleAmount(pool.blue, amount), ScaleAmount(pool.black, amount),
      ScaleAmount(pool.red, amount), ScaleAmount(pool.green, amount), ScaleAmount(pool.colorless, amount))
  }

  function Minimum(a: nat, b: nat): nat { if a <= b then a else b }
  function Difference(a: nat, b: nat): nat { if b == 0 then a else if a >= b then a - b else 0 }

  function MinMana(left: ManaPool, right: ManaPool): ManaPool
  {
    ManaPool(Minimum(left.white, right.white), Minimum(left.blue, right.blue), Minimum(left.black, right.black),
      Minimum(left.red, right.red), Minimum(left.green, right.green), Minimum(left.colorless, right.colorless))
  }

  function SubtractMana(left: ManaPool, right: ManaPool): (remaining: ManaPool)
    ensures Covers(left, remaining)
    ensures Covers(left, right) ==> TotalMana(remaining) + TotalMana(right) == TotalMana(left)
  {
    if right == EmptyMana then left else
      ManaPool(Difference(left.white, right.white), Difference(left.blue, right.blue), Difference(left.black, right.black),
      Difference(left.red, right.red), Difference(left.green, right.green), Difference(left.colorless, right.colorless))
  }

  predicate Covers(pool: ManaPool, required: ManaPool)
  {
    pool.white >= required.white && pool.blue >= required.blue && pool.black >= required.black &&
    pool.red >= required.red && pool.green >= required.green && pool.colorless >= required.colorless
  }

  predicate CanPay(pool: ManaPool, cost: ManaCost)
  { Covers(pool, cost.colored) && (cost.generic == 0 || TotalMana(pool) >= TotalCost(cost)) }

  // Generic payment uses colorless first, then a fixed deterministic order of colored sources.
  opaque function PayGeneric(pool: ManaPool, amount: nat): (remaining: ManaPool)
    requires TotalMana(pool) >= amount
    ensures TotalMana(remaining) + amount == TotalMana(pool)
    ensures Covers(pool, remaining)
  {
    var c := Minimum(pool.colorless, amount);
    var w := Minimum(pool.white, amount - c);
    var u := Minimum(pool.blue, amount - c - w);
    var b := Minimum(pool.black, amount - c - w - u);
    var r := Minimum(pool.red, amount - c - w - u - b);
    var g := Minimum(pool.green, amount - c - w - u - b - r);
    assert c + w + u + b + r + g == amount;
    ManaPool(pool.white - w, pool.blue - u, pool.black - b,
      pool.red - r, pool.green - g, pool.colorless - c)
  }

  // Reserve every required colored or colorless symbol before spending any generic mana.
  opaque function PayMana(pool: ManaPool, cost: ManaCost): (remaining: ManaPool)
    requires CanPay(pool, cost)
    ensures TotalMana(remaining) + TotalCost(cost) == TotalMana(pool)
    ensures Covers(pool, remaining)
    ensures cost.generic == 0 ==> remaining == SubtractMana(pool, cost.colored)
  {
    var reserved := SubtractMana(pool, cost.colored);
    if cost.generic == 0 then reserved else PayGeneric(reserved, cost.generic)
  }
  // Each entry counts untapped copies of a permanent that can produce one mana.
  datatype TapSource = TapSource(index: nat, colors: seq<Color>, copies: nat)
  datatype Payment = Payment(ok: bool, pool: ManaPool, sources: seq<TapSource>)

  function SourceCount(sources: seq<TapSource>): nat
    decreases |sources|
  { if |sources| == 0 then 0 else sources[0].copies + SourceCount(sources[1..]) }

  function AvailableMana(pool: ManaPool, sources: seq<TapSource>): nat
  { TotalMana(pool) + SourceCount(sources) }

  function MissingColor(pool: ManaPool, required: ManaPool): Color
  {
    if pool.white < required.white then White else if pool.blue < required.blue then Blue
    else if pool.black < required.black then Black else if pool.red < required.red then Red
    else if pool.green < required.green then Green else Colorless
  }

  function SpendSource(sources: seq<TapSource>, i: nat): (remaining: seq<TapSource>)
    requires i < |sources| && sources[i].copies > 0
    ensures SourceCount(remaining) + 1 == SourceCount(sources)
    decreases i
  {
    if i == 0 then
      if sources[0].copies == 1 then sources[1..] else [sources[0].(copies := sources[0].copies - 1)] + sources[1..]
    else [sources[0]] + SpendSource(sources[1..], i-1)
  }

  // Tap only enough sources to pay for a spell, leaving `held` still payable.
  function FundCost(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost := EmptyCost): (payment: Payment)
    ensures payment.ok ==> CanPay(payment.pool, cost)
    ensures AvailableMana(payment.pool, payment.sources) == AvailableMana(pool, sources)
    decreases SourceCount(sources), held != EmptyCost, 2
  {
    if CanPay(pool, cost) then
      Payment(held == EmptyCost || FundCost(PayMana(pool, cost), sources, held).ok, pool, sources)
    else if AvailableMana(pool, sources) < TotalCost(cost) + TotalCost(held) then Payment(false, pool, sources)
    else TapFor(pool, sources, cost, held, true, 0)
  }

  // Try each source that makes the mana wanted until one lets the rest be paid.
  // Fixed-color sources go first, retaining flexible ones for later spells.
  function TapFor(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost, fixed: bool, i: nat): (payment: Payment)
    requires i <= |sources|
    ensures payment.ok ==> CanPay(payment.pool, cost)
    ensures AvailableMana(payment.pool, payment.sources) == AvailableMana(pool, sources)
    decreases SourceCount(sources), held != EmptyCost, if fixed then 1 else 0, |sources| - i
  {
    if i == |sources| then
      if fixed then TapFor(pool, sources, cost, held, false, 0) else Payment(false, pool, sources)
    else
      var generic := Covers(pool, cost.colored);
      var color := MissingColor(pool, cost.colored);
      var source := sources[i];
      if source.copies > 0 && |source.colors| > 0 && (|source.colors| == 1) == fixed && (generic || color in source.colors) then
        var charged := AddMana(pool, ManaOf(if generic then source.colors[0] else color, 1));
        assert TotalMana(charged) == TotalMana(pool) + 1;
        var paid := FundCost(charged, SpendSource(sources, i), cost, held);
        if paid.ok then paid else TapFor(pool, sources, cost, held, fixed, i + 1)
      else TapFor(pool, sources, cost, held, fixed, i + 1)
  }

  function AddSource(sources: seq<TapSource>, index: nat, colors: seq<Color>): seq<TapSource>
    decreases |sources|
  {
    if |colors| == 0 then sources else
      if |sources| == 0 || index < sources[0].index then [TapSource(index, colors, 1)] + sources
      else if index == sources[0].index then [sources[0].(copies := sources[0].copies + 1)] + sources[1..]
      else [sources[0]] + AddSource(sources[1..], index, colors)
  }

  function UntappedCopies(sources: seq<TapSource>, index: nat): nat
    decreases |sources|
  { if |sources| == 0 then 0 else (if sources[0].index == index then sources[0].copies else 0) + UntappedCopies(sources[1..], index) }

  function RemoveSourceCopies(sources: seq<TapSource>, index: nat, amount: nat): seq<TapSource>
    decreases |sources|
  {
    if |sources| == 0 || amount == 0 then sources else
      var source := sources[0];
      if source.index != index then [source] + RemoveSourceCopies(sources[1..], index, amount)
      else var removed := Minimum(source.copies, amount);
        (if source.copies == removed then [] else [source.(copies := source.copies - removed)]) + RemoveSourceCopies(sources[1..], index, amount - removed)
  }
}
