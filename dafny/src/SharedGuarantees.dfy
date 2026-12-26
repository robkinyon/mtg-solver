// The proofs of the statements in SharedStatements.dfy.
include "SharedStatements.dfy"

module SharedGuarantees refines SharedStatements {
  // Spec: DECK-1.1, "a draw takes one copy of the card drawn; every other card keeps its count".
  // Why: a draw that lost or copied a card would change every later draw.
  lemma DECK_1_1... {}

  // Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
  // Why: DECK-1.1 covers the library; this covers where the card goes.
  lemma DECK_1_2... {}

  // Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
  // Why: without it a player could take two turns running.
  lemma GAME_1_1... {}

  // Spec: GAME-1.2, "no turn after the first is a first turn".
  // Why: only a first turn skips the draw.
  lemma GAME_1_2... {}

  // Spec: GAME-1.3, "the first turn takes no card from a library".
  // Why: the player who opens must not gain a card.
  lemma GAME_1_3... {}

  // Spec: GAME-1.4, "every later turn takes one card from the mover's library".
  // Why: the library the next turn sees must be the smaller one.
  lemma GAME_1_4... {}

  // Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
  // Why: it is how a game with no damage still ends.
  lemma GAME_2_1... {}

  // Spec: MANA-1.1 and MANA-1.2, the tapped lands.
  // Why: every payment claim is about which sources a pool came from.
  ghost predicate Under(pool: ManaPool, cost: ManaCost)
  {
    Covers(cost.colored, pool) || (Covers(pool, cost.colored) && TotalMana(pool) <= TotalCost(cost))
  }

  // Spec: MANA-2.1, "the lands a payment does not tap stay untapped".
  // Why: spending a source removes exactly one of its units.
  lemma Spent(sources: seq<TapSource>, i: nat)
    requires i < |sources| && sources[i].copies > 0
    ensures multiset(Units(SpendSource(sources, i))) + multiset{(sources[i].index, sources[i].colors)} ==
      multiset(Units(sources))
    decreases i
  {
    var unit := (sources[0].index, sources[0].colors);
    var rest := sources[1..];
    if i == 0 {
      var copies := sources[0].copies;
      assert seq(copies, _ => unit) == [unit] + seq(copies - 1, _ => unit);
      if copies > 1 {
        assert SpendSource(sources, i)[1..] == rest;
      }
    } else {
      Spent(rest, i - 1);
      assert SpendSource(sources, i)[1..] == SpendSource(rest, i - 1);
    }
  }

  // Spec: MANA-1.1, "as many lands as the cost's total".
  // Why: the search stops at the first pool that pays, so it taps nothing extra.
  lemma Exact(pool: ManaPool, cost: ManaCost)
    requires Under(pool, cost) && CanPay(pool, cost)
    ensures TotalMana(pool) == TotalCost(cost)
  {}

  // Spec: MANA-1.1, MANA-1.2 and MANA-2.1.
  // Why: one witness, the sources a payment tapped, answers all three.
  lemma Funded(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost)
      returns (picks: seq<Pick>)
    requires Under(pool, cost) && FundCost(pool, sources, cost, held).ok
    ensures var paid := FundCost(pool, sources, cost, held);
      Taps(sources, picks, paid.sources) && paid.pool == AddMana(pool, Yield(picks)) &&
      TotalMana(paid.pool) == TotalCost(cost)
    decreases SourceCount(sources), 2
  {
    if CanPay(pool, cost) {
      Exact(pool, cost);
      picks := [];
    } else {
      picks := Tried(pool, sources, cost, held, true, 0);
    }
  }

  // Spec: MANA-1.1, MANA-1.2 and MANA-2.1.
  // Why: the backtracking half of Funded.
  lemma Tried(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost, fixed: bool, i: nat)
      returns (picks: seq<Pick>)
    requires i <= |sources| && Under(pool, cost) && !CanPay(pool, cost)
    requires TapFor(pool, sources, cost, held, fixed, i).ok
    ensures var paid := TapFor(pool, sources, cost, held, fixed, i);
      Taps(sources, picks, paid.sources) && paid.pool == AddMana(pool, Yield(picks)) &&
      TotalMana(paid.pool) == TotalCost(cost)
    decreases SourceCount(sources), 1, if fixed then 1 else 0, |sources| - i
  {
    if i == |sources| {
      picks := Tried(pool, sources, cost, held, false, 0);
      return;
    }
    var generic := Covers(pool, cost.colored);
    var color := MissingColor(pool, cost.colored);
    var source := sources[i];
    if source.copies > 0 && |source.colors| > 0 && (|source.colors| == 1) == fixed &&
        (generic || color in source.colors) {
      var made := if generic then source.colors[0] else color;
      var charged := AddMana(pool, ManaOf(made, 1));
      if FundCost(charged, SpendSource(sources, i), cost, held).ok {
        assert Under(charged, cost);
        var rest := Funded(charged, SpendSource(sources, i), cost, held);
        var pick: Pick := ((source.index, source.colors), made);
        picks := [pick] + rest;
        assert picks[1..] == rest;
        Spent(sources, i);
        return;
      }
    }
    picks := Tried(pool, sources, cost, held, fixed, i + 1);
  }

  // Spec: TURN-6.2, "with exactly the sets of untapped lands that pay its cost".
  // Why: a pick can be taken out of a payment to leave a smaller one.
  lemma Without(picks: seq<Pick>, k: nat)
    requires k < |picks|
    ensures var rest := picks[..k] + picks[k+1..];
      multiset(Tapped(rest)) + multiset{picks[k].0} == multiset(Tapped(picks)) &&
      Yield(picks) == AddMana(ManaOf(picks[k].1, 1), Yield(rest))
  {
    if k == 0 {
      assert picks[..k] + picks[k+1..] == picks[1..];
    } else {
      Without(picks[1..], k - 1);
      var rest := picks[..k] + picks[k+1..];
      assert rest[0] == picks[0] && rest[1..] == picks[1..][..k-1] + picks[1..][k..];
    }
  }

  // Spec: TURN-6.2.
  // Why: an untapped unit belongs to some source the search looks at.
  lemma Holder(sources: seq<TapSource>, unit: (nat, seq<Color>)) returns (i: nat)
    requires unit in Units(sources)
    ensures i < |sources| && sources[i].copies > 0 && (sources[i].index, sources[i].colors) == unit
  {
    if unit in seq(sources[0].copies, _ => (sources[0].index, sources[0].colors)) {
      i := 0;
    } else {
      var j := Holder(sources[1..], unit);
      i := j + 1;
    }
  }

  // Spec: TURN-6.2.
  // Why: the units left to count are the ones the search prunes by.
  lemma Counted(sources: seq<TapSource>)
    ensures |Units(sources)| == SourceCount(sources)
  {
    if |sources| > 0 {
      Counted(sources[1..]);
    }
  }

  // Spec: TURN-6.2.
  // Why: a payment found through one source is found whatever is tried before it.
  lemma Reached(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, i: nat, fixed: bool, j: nat)
    requires i < |sources| && j <= |sources| && sources[i].copies > 0 && |sources[i].colors| > 0
    requires Covers(pool, cost.colored) || MissingColor(pool, cost.colored) in sources[i].colors
    requires FundCost(AddMana(pool, ManaOf(if Covers(pool, cost.colored) then sources[i].colors[0]
      else MissingColor(pool, cost.colored), 1)), SpendSource(sources, i), cost).ok
    requires ((|sources[i].colors| == 1) == fixed && j <= i) || (fixed && |sources[i].colors| != 1)
    ensures TapFor(pool, sources, cost, EmptyCost, fixed, j).ok
    decreases if fixed then 1 else 0, |sources| - j
  {
    if j == |sources| {
      Reached(pool, sources, cost, i, false, 0);
    } else {
      if j != i || (|sources[i].colors| == 1) != fixed {
        Reached(pool, sources, cost, i, fixed, j + 1);
      }
    }
  }

  // Spec: TURN-6.2, "a pick can be taken out to leave a smaller payment".
  // Why: the search spends one source and looks for the rest among the others.
  lemma Smaller(sources: seq<TapSource>, picks: seq<Pick>, k: nat) returns (i: nat, rest: seq<Pick>)
    requires Available(sources, picks) && k < |picks|
    ensures i < |sources| && sources[i].copies > 0 && (sources[i].index, sources[i].colors) == picks[k].0
    ensures |rest| < |picks| && Available(SpendSource(sources, i), rest)
    ensures Yield(picks) == AddMana(ManaOf(picks[k].1, 1), Yield(rest))
  {
    var unit := picks[k].0;
    Without(picks, k);
    rest := picks[..k] + picks[k+1..];
    assert unit in multiset(Tapped(picks));
    i := Holder(sources, unit);
    Spent(sources, i);
    assert forall p | p in rest :: p in picks;
    assert forall x :: multiset(Tapped(rest))[x] <= multiset(Units(SpendSource(sources, i)))[x] by {
      forall x ensures multiset(Tapped(rest))[x] <= multiset(Units(SpendSource(sources, i)))[x] {
        assert multiset(Tapped(picks))[x] <= multiset(Units(sources))[x];
      }
    }
  }

  // Spec: TURN-6.2, every set of lands that pays is found.
  // Why: the search may not report a payable creature as unpayable.
  lemma {:isolate_assertions} Found(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, picks: seq<Pick>)
    requires Available(sources, picks) && CanPay(AddMana(pool, Yield(picks)), cost)
    ensures FundCost(pool, sources, cost).ok
    decreases |picks|
  {
    if CanPay(pool, cost) {
      return;
    }
    Counted(sources);
    Sizes(picks);
    assert multiset(Units(sources)) ==
      multiset(Tapped(picks)) + (multiset(Units(sources)) - multiset(Tapped(picks)));
    var generic := Covers(pool, cost.colored);
    var color := MissingColor(pool, cost.colored);
    var k: nat := 0;
    if !generic {
      k := Making(pool, picks, color, cost);
    }
    assert picks[k] in picks;
    var i, rest := Smaller(sources, picks, k);
    var made := if generic then sources[i].colors[0] else color;
    var charged := AddMana(pool, ManaOf(made, 1));
    assert CanPay(AddMana(charged, Yield(rest)), cost);
    Found(charged, SpendSource(sources, i), cost, rest);
    Reached(pool, sources, cost, i, true, 0);
  }

  // Spec: TURN-6.2.
  // Why: a missing color is made by one of the picks.
  lemma Making(pool: ManaPool, picks: seq<Pick>, color: Color, cost: ManaCost) returns (k: nat)
    requires !Covers(pool, cost.colored) && color == MissingColor(pool, cost.colored)
    requires Covers(AddMana(pool, Yield(picks)), cost.colored)
    ensures k < |picks| && picks[k].1 == color
  {
    Yields(picks, color);
    k :| k < |picks| && picks[k].1 == color;
  }

  // Spec: TURN-6.2.
  // Why: a pool holds a color only if some pick made it.
  lemma Yields(picks: seq<Pick>, color: Color)
    ensures (forall k | 0 <= k < |picks| :: picks[k].1 != color) ==> Amount(Yield(picks), color) == 0
  {
    if |picks| > 0 {
      Yields(picks[1..], color);
    }
  }

  // Spec: TURN-6.2.
  // Why: names one color's share of a pool.
  ghost function Amount(pool: ManaPool, color: Color): nat
  {
    match color
    case White => pool.white case Blue => pool.blue case Black => pool.black
    case Red => pool.red case Green => pool.green case Colorless => pool.colorless
  }

  // Spec: TURN-6.2.
  // Why: a payment has one unit for each pick.
  lemma Sizes(picks: seq<Pick>)
    ensures |Tapped(picks)| == |picks| && TotalMana(Yield(picks)) == |picks|
  {
    if |picks| > 0 {
      Sizes(picks[1..]);
    }
  }

  // Spec: TURN-3.1 and TURN-5.1.
  // Why: a plain card returns nothing as it enters, so only it leaves the hand.
  lemma LeavesHand(cards: seq<TurnEngine.EngineCard>, i: nat, state: TurnEngine.GameState)
    requires Legal(cards, i, state) && Plain(cards[i])
    ensures TurnEngine.PlayCard(cards, i, state).hand == state.hand[i := state.hand[i] - 1]
  {}

  // Spec: MANA-1.3, "no payment of its leaves a later one unpayable".
  // Why: the search accepts a payment only after checking what is held.
  lemma Keeps(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost)
    requires FundCost(pool, sources, cost, held).ok && held != EmptyCost
    ensures var paid := FundCost(pool, sources, cost, held);
      FundCost(PayMana(paid.pool, cost), paid.sources, held).ok
    decreases SourceCount(sources), 2
  {
    if !CanPay(pool, cost) {
      KeepsFrom(pool, sources, cost, held, true, 0);
    }
  }

  // Spec: MANA-1.3.
  // Why: the backtracking half of Keeps.
  lemma KeepsFrom(pool: ManaPool, sources: seq<TapSource>, cost: ManaCost, held: ManaCost, fixed: bool, i: nat)
    requires i <= |sources| && held != EmptyCost && TapFor(pool, sources, cost, held, fixed, i).ok
    ensures var paid := TapFor(pool, sources, cost, held, fixed, i);
      FundCost(PayMana(paid.pool, cost), paid.sources, held).ok
    decreases SourceCount(sources), 1, if fixed then 1 else 0, |sources| - i
  {
    if i == |sources| {
      KeepsFrom(pool, sources, cost, held, false, 0);
      return;
    }
    var generic := Covers(pool, cost.colored);
    var color := MissingColor(pool, cost.colored);
    var source := sources[i];
    if source.copies > 0 && |source.colors| > 0 && (|source.colors| == 1) == fixed &&
        (generic || color in source.colors) {
      var charged := AddMana(pool, ManaOf(if generic then source.colors[0] else color, 1));
      if FundCost(charged, SpendSource(sources, i), cost, held).ok {
        Keeps(charged, SpendSource(sources, i), cost, held);
        return;
      }
    }
    KeepsFrom(pool, sources, cost, held, fixed, i + 1);
  }

  // Spec: CARDS-1.1, "an accepted card file gives non-empty names, no two alike".
  // Why: names identify cards everywhere else; the native parser does the refusing.
  lemma CARDS_1_1... {
    var normal := CardCatalog.Normalized(definitions);
    var ordered := CatalogOrder.Sort(normal, CardCatalog.PriorityKey);
    CatalogOrder.SortSorted(normal, CardCatalog.PriorityKey);
    CardCatalog.DistinctNames(normal, ordered);
  }

  // Spec: CARDS-2.1.
  // Why: normalizing keeps the same records whatever their order.
  lemma Mapped(a: seq<CardCatalog.CardDefinition>, b: seq<CardCatalog.CardDefinition>)
    requires multiset(a) == multiset(b)
    ensures multiset(CardCatalog.Normalized(a)) == multiset(CardCatalog.Normalized(b))
    decreases |a|
  {
    if |a| == 0 {
      assert |b| == |multiset(b)| == 0;
    } else {
      assert a[0] in multiset(b);
      var k :| 0 <= k < |b| && b[k] == a[0];
      var rest := b[..k] + b[k+1..];
      assert a == [a[0]] + a[1..];
      assert b == b[..k] + [b[k]] + b[k+1..];
      assert multiset(a) == multiset{a[0]} + multiset(a[1..]);
      assert multiset(b) == multiset{b[k]} + multiset(rest);
      assert multiset(a[1..]) == multiset(a) - multiset{a[0]};
      assert multiset(rest) == multiset(b) - multiset{b[k]};
      Mapped(a[1..], rest);
      var normal := CardCatalog.Normalized(b);
      assert CardCatalog.Normalized(a) == [CardCatalog.Normalized(a)[0]] + CardCatalog.Normalized(a[1..]);
      assert normal == normal[..k] + [normal[k]] + normal[k+1..];
      assert CardCatalog.Normalized(rest) == normal[..k] + normal[k+1..];
    }
  }

  // Spec: CARDS-2.1.
  // Why: reordering rows can neither hide nor make a repeated name.
  lemma StaysValid(a: seq<CardCatalog.CardDefinition>, b: seq<CardCatalog.CardDefinition>)
    requires multiset(a) == multiset(b) && CardCatalog.ValidDefinitions(a)
    ensures CardCatalog.ValidDefinitions(b)
  {
    CardCatalog.DistinctNames(a, b);
  }

  // Spec: CARDS-2.1, "reordering a card file's rows changes nothing".
  // Why: the file's order must never decide a tie.
  lemma CARDS_2_1... {
    if CardCatalog.ValidDefinitions(a) {
      StaysValid(a, b);
      Mapped(a, b);
      var x, y := CardCatalog.Normalized(a), CardCatalog.Normalized(b);
      assert CardCatalog.ValidDefinitions(x);
      CardCatalog.CatalogOrderIrrelevant(x, y);
    }
    if CardCatalog.ValidDefinitions(b) {
      StaysValid(b, a);
    }
  }

  // Spec: CARDS-3.1.
  // Why: a color list in the fixed order depends only on which colors it holds.
  lemma SameOrder(a: seq<Color>, b: seq<Color>, order: seq<Color>)
    requires forall c: Color :: c in a <==> c in b
    ensures CardCatalog.InOrder(a, order) == CardCatalog.InOrder(b, order)
    decreases |order|
  {
    if |order| > 0 {
      SameOrder(a, b, order[1..]);
    }
  }

  // Spec: CARDS-3.1, "reordering the colour letters changes nothing read".
  // Why: a card written two ways must be one card.
  lemma CARDS_3_1... {
    forall i | 0 <= i < |a| ensures CardCatalog.Normalized(a)[i] == CardCatalog.Normalized(b)[i] {
      SameOrder(a[i].tap, b[i].tap, CardCatalog.AllColors);
      SameOrder(a[i].colors, b[i].colors, CardCatalog.AllColors);
    }
  }

  // Spec: DECK-2.1.
  // Why: dealing moves cards from the library to the hand one at a time.
  lemma Dealt(dealt: Deal.Opening, order: seq<CardIndex>, draws: nat)
    requires |dealt.hand| == |dealt.library.counts|
    requires Shuffle.Arranges(order, dealt.library) && draws <= |order|
    ensures var after := MatchSample.DealHand(dealt, order, draws).0;
      forall c | 0 <= c < |dealt.hand| ::
        after.hand[c] + after.library.counts[c] == dealt.hand[c] + dealt.library.counts[c]
    decreases draws
  {
    reveal MatchSample.DealHand();
    if draws > 0 {
      MatchSample.TakeFront(order, dealt.library);
      var card := order[0];
      Dealt(Deal.Opening(dealt.hand[card := dealt.hand[card] + 1], RemoveAvailableCard(dealt.library, card)),
        order[1..], draws - 1);
    }
  }

  // Spec: DECK-2.1, "hand and library together hold each card as often as the deck".
  // Why: a deal may not lose or invent a card.
  lemma DECK_2_1... {
    Dealt(Deal.Undealt(deck), order, draws);
  }

  // Spec: MANA-1.1, "a legal cast spends from the pool as much mana as the cost's total".
  // Why: a creature costs what is printed.
  lemma MANA_1_1... {}

  // Spec: MANA-1.2, "each colour letter is paid with its own mana of that colour".
  // Why: colored costs are what make lands differ.
  lemma MANA_1_2... {
    reveal PayMana();
  }

  // Spec: MANA-1.3, "no payment of its leaves a later one unpayable".
  // Why: the strategy casts every creature it chose.
  lemma MANA_1_3... {
    if held != EmptyCost {
      Keeps(state.mana, state.sources, cost, held);
    }
    var picks := Funded(state.mana, state.sources, cost, held);
    Found(state.mana, state.sources, cost, picks);
  }

  // Spec: MANA-2.1, "mana a cast does not spend stays in the pool, and a cast taps nothing".
  // Why: the pool may hold mana between moves.
  lemma MANA_2_1... {}

  // Spec: MANA-3.1, "the pool is empty after the phase changes".
  // Why: mana cannot be saved for a later turn.
  lemma MANA_3_1... {}

  // Spec: MANA-4.1, "a land's ability taps that land and adds one mana of its colour".
  // Why: mana comes only from untapped lands, one each.
  lemma MANA_4_1...
  {
    var picks := Funded(EmptyMana, sources, cost, EmptyCost);
    assert Taps(sources, picks, FundCost(EmptyMana, sources, cost).sources);
    assert AddMana(EmptyMana, Yield(picks)) == Yield(picks);
  }

  // Spec: TURN-1.1, "ending a turn raises the turn number by one; no other move changes it".
  // Why: the reported turn of a win counts these.
  lemma TURN_1_1... {}

  // Spec: TURN-2.1, "no move raises a life total".
  // Why: a game without life gain must end.
  lemma TURN_2_1... {}

  // Spec: TURN-3.1, "playing a card adds no card to a hand".
  // Why: only draws fill a hand.
  lemma TURN_3_1... {
    LeavesHand(cards, i, state);
  }

  // Spec: TURN-4.1, "a land play is legal only while fewer lands have been played than the allowance".
  // Why: one land a turn is the pace of the game.
  lemma TURN_4_1... {}

  // Spec: TURN-5.1, "every play takes a card from the mover's hand".
  // Why: it is why a turn ends.
  lemma TURN_5_1... {
    LeavesHand(cards, i, state);
  }

  // Spec: TURN-6.1, "a legal play is of a card the mover holds".
  // Why: nothing is played from nowhere.
  lemma TURN_6_1... {}

  // Spec: TURN-6.2, "with exactly the sets of untapped lands that pay its cost", one way.
  // Why: what the search funds, some lands really make.
  lemma FundedIsPayable(sources: seq<TapSource>, cost: ManaCost)
    requires FundCost(EmptyMana, sources, cost).ok
    ensures Payable(sources, cost)
  {
    var picks := Funded(EmptyMana, sources, cost, EmptyCost);
    assert Available(sources, picks) && CanPay(Yield(picks), cost);
  }

  // Spec: TURN-6.2, the other way.
  // Why: what some lands make, the search funds.
  lemma PayableIsFunded(sources: seq<TapSource>, cost: ManaCost)
    requires Payable(sources, cost)
    ensures FundCost(EmptyMana, sources, cost).ok
  {
    var picks: seq<Pick> :| Available(sources, picks) && CanPay(Yield(picks), cost);
    assert AddMana(EmptyMana, Yield(picks)) == Yield(picks);
    Found(EmptyMana, sources, cost, picks);
  }

  // Spec: TURN-6.2, "when the pool can pay its cost".
  // Why: with nothing left to tap, the pool alone decides.
  lemma Unfunded(pool: ManaPool, cost: ManaCost)
    ensures FundCost(pool, [], cost).ok <==> CanPay(pool, cost)
  {}

  // Spec: TURN-6.2, "a creature held may be cast exactly when the pool can pay its cost".
  // Why: legality is the rules', not the search's.
  lemma TURN_6_2... {
    if |state.sources| == 0 {
      Unfunded(state.mana, cards[i].cost);
    }
    if state.mana == EmptyMana {
      if FundCost(EmptyMana, state.sources, cards[i].cost).ok {
        FundedIsPayable(state.sources, cards[i].cost);
      }
      if Payable(state.sources, cards[i].cost) {
        PayableIsFunded(state.sources, cards[i].cost);
      }
    }
  }

  // Spec: PLAY-3.2, "two games that agree on what a player knows give the same choice".
  // Why: a strategy that read the opponent's deck would not be one a player could follow.
  lemma PLAY_3_2... {}
}
