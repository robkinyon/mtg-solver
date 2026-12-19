include "MatchPlay.dfy"

module SimpleMatch {
  import opened MatchPlay
  import opened Decks
  import opened TurnEngine

  type OrdinaryStat = n: OrdinaryCount | 0 < n && n as nat <= OrdinaryLimit witness 1
  datatype MatchRules = GeneralRules | OrdinaryRules(land: nat, creature: nat,
    manaYield: OrdinaryStat, cost: OrdinaryStat, power: OrdinaryStat, toughness: OrdinaryStat)

  // An ordinary match has one mana-producing land and one vanilla creature type.
  // An unrestricted catalog behavior disables this optimization.
  method SelectRules(cards: seq<CardBehavior>, lookahead: nat) returns (rules: MatchRules)
    ensures rules.OrdinaryRules? ==> (rules.land < |cards| && rules.creature < |cards| && rules.land != rules.creature)
  {
    rules := GeneralRules;
    if lookahead != 0 { return; }
    var land: nat := |cards|;
    var creature: nat := |cards|;
    for i: nat := 0 to |cards|
      invariant land <= |cards| && creature <= |cards|
      invariant land < |cards| ==> cards[land].matchCardMode() == ManaLand
      invariant creature < |cards| ==> cards[creature].matchCardMode() == VanillaCreature
    {
      var mode := cards[i].matchCardMode();
      if mode == Unrestricted { return; }
      if mode == ManaLand {
        if land < |cards| { return; }
        land := i;
      } else if mode == VanillaCreature {
        if creature < |cards| { return; }
        creature := i;
      }
    }
    if land < |cards| && creature < |cards| {
      var mana := cards[land].recurringMana();
      var cost := cards[creature].castingCost();
      var power := cards[creature].power();
      var toughness := cards[creature].toughness();
      if mana <= OrdinaryLimit && cost <= OrdinaryLimit && power <= OrdinaryLimit && toughness <= OrdinaryLimit {
        rules := OrdinaryRules(land, creature, mana as OrdinaryCount,
          cost as OrdinaryCount, power as OrdinaryCount, toughness as OrdinaryCount);
      }
    }
  }

  // Only the two declared kinds may be present in any of the player's card zones.
  predicate Supports(player: Player, rules: MatchRules)
  {
    rules.OrdinaryRules? &&
    |player.hand| == |player.permanents| == |player.library.counts| == |player.tapped| &&
    rules.land < |player.hand| && rules.creature < |player.hand| && rules.land != rules.creature &&
    player.tapped[rules.creature] <= player.permanents[rules.creature] &&
    player.life <= OrdinaryLimit &&
    DeckSize(player.library) + Decks.SumCounts(player.hand, 0) + Decks.SumCounts(player.permanents, 0) <= OrdinaryLimit &&
    (forall i | 0 <= i < |player.hand| && i != rules.land && i != rules.creature ::
      player.hand[i] == 0 && player.permanents[i] == 0 && player.library.counts[i] == 0)
  }

  // In these zones only the land and creature coordinates may be nonzero.
  lemma TwoTypeSum(counts: seq<nat>, land: nat, creature: nat)
    requires land < |counts| && creature < |counts| && land != creature
    requires forall i | 0 <= i < |counts| && i != land && i != creature :: counts[i] == 0
    ensures Decks.SumCounts(counts, 0) == counts[land] + counts[creature]
  {
    var withoutLand := counts[land := 0];
    var empty := withoutLand[creature := 0];
    SumCountsUpdate(counts, 0, land, 0);
    SumCountsUpdate(withoutLand, 0, creature, 0);
    assert forall i | 0 <= i < |empty| :: empty[i] == 0;
    AllZeroSum(empty, 0);
  }

  // The total of the player's cards cannot grow in an ordinary match.
  ghost predicate OrdinaryBounds(position: OrdinaryPosition, remaining: nat)
  {
    position.libraryLands as nat <= remaining &&
    remaining + position.handLands as nat + position.handCreatures as nat +
      position.lands as nat + position.creatures as nat <= OrdinaryLimit &&
    position.life as nat <= OrdinaryLimit
  }

  // Retain only the counts that can affect an ordinary match. The caller already
  // knows both remaining library sizes and the active seat.
  function Project(player: Player, rules: MatchRules): (position: OrdinaryPosition)
    requires Supports(player, rules)
    ensures OrdinaryBounds(position, DeckSize(player.library))
    ensures position.creatures as nat == player.permanents[rules.creature]
  {
    TwoTypeSum(player.library.counts, rules.land, rules.creature);
    TwoTypeSum(player.hand, rules.land, rules.creature);
    TwoTypeSum(player.permanents, rules.land, rules.creature);
    OrdinaryPosition(player.library.counts[rules.land] as OrdinaryCount, player.hand[rules.land] as OrdinaryCount,
      player.hand[rules.creature] as OrdinaryCount, player.permanents[rules.land] as OrdinaryCount,
      player.permanents[rules.creature] as OrdinaryCount, player.life as OrdinaryCount)
  }

  function OrdinaryKeyOf(state: MatchState, rules: MatchRules): (key: OrdinaryMatchKey)
    requires Supports(state.a, rules) && Supports(state.b, rules)
    ensures OrdinaryBounds(key.position, DeckSize(Seat(state, state.active).library))
    ensures OrdinaryBounds(key.defender, DeckSize(Seat(state, Opponent(state.active)).library))
    ensures key.tappedDefender <= key.defender.creatures
  {
    var active := Seat(state, state.active);
    var defending := Seat(state, Opponent(state.active));
    var position := Project(active, rules);
    var defender := Project(defending, rules);
    OrdinaryMatchKey(position, defender, defending.tapped[rules.creature] as OrdinaryCount)
  }

  // Multiplication of two bounded ordinary counts fits the native representation.
  lemma ProductFits(a: OrdinaryCount, b: OrdinaryStat)
    requires a as nat <= OrdinaryLimit
    ensures (a as nat) * (b as nat) <= 18446744073709551615
  {
    calc {
      (a as nat) * (b as nat);
    <= OrdinaryLimit * (b as nat);
    <= OrdinaryLimit * OrdinaryLimit;
    <= 18446744073709551615;
    }
  }

  datatype OrdinaryStep = OrdinaryContinues(key: OrdinaryMatchKey) | OrdinaryWon(winner: Side)

  // Advance the same land, combat and vanilla creature rules on scalar counts.
  // The active player's previous mana and taps refresh; the defender's taps remain relevant.
  method {:isolate_assertions} TakeOrdinaryTurn(key: OrdinaryMatchKey, rules: MatchRules,
      active: Side, skipDraw: bool, n: nat, other: nat, drawLand: bool) returns (step: OrdinaryStep)
    requires rules.OrdinaryRules?
    requires OrdinaryBounds(key.position, n) && OrdinaryBounds(key.defender, other)
    requires key.tappedDefender <= key.defender.creatures
    requires skipDraw || n == 0 || (if drawLand then key.position.libraryLands > 0 else key.position.libraryLands as nat < n)
    ensures !skipDraw && n == 0 ==> step == OrdinaryWon(Opponent(active))
    ensures step.OrdinaryContinues? ==> (OrdinaryBounds(step.key.position, other) &&
      (skipDraw || n > 0) && OrdinaryBounds(step.key.defender, if skipDraw then n else n - 1) &&
      step.key.tappedDefender <= step.key.defender.creatures)
  {
    if !skipDraw && n == 0 {
      return OrdinaryWon(Opponent(active));
    }
    var player := key.position;
    var defending := key.defender;
    var landDraw: OrdinaryCount := if !skipDraw && drawLand then 1 else 0;
    var creatureDraw: OrdinaryCount := if !skipDraw && !drawLand then 1 else 0;
    var handLands := player.handLands + landDraw;
    var handCreatures := player.handCreatures + creatureDraw;

    var played: OrdinaryCount := if handLands > 0 then 1 else 0;
    var lands := player.lands + played;

    var available := defending.creatures - key.tappedDefender;
    var paired := if player.creatures <= available then player.creatures else available;
    var killed: OrdinaryCount := if rules.power >= rules.toughness then paired else 0;
    var unblocked := player.creatures - paired;
    ProductFits(unblocked, rules.power);
    var damage := unblocked * rules.power;
    if damage >= defending.life {
      return OrdinaryWon(active);
    }
    if player.life == 0 {
      return OrdinaryWon(Opponent(active));
    }

    ProductFits(lands, rules.manaYield);
    var mana := lands * rules.manaYield;
    var affordable := mana / rules.cost;
    var casts := if handCreatures <= affordable then handCreatures else affordable;
    var updated := OrdinaryPosition(player.libraryLands - landDraw, handLands - played,
      handCreatures - casts, lands, player.creatures - killed + casts, player.life);
    var opponent := defending.(creatures := defending.creatures - killed, life := defending.life - damage);
    step := OrdinaryContinues(OrdinaryMatchKey(opponent, updated, player.creatures - killed));
  }
}
