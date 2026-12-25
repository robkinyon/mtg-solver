include "TurnEngine.dfy"

module MatchCombat {
  import opened TurnEngine
  import Decks
  import Utilities

  datatype CombatResult = CombatResult(attacking: seq<nat>, defending: seq<nat>,
    tapped: seq<nat>, damage: nat, attackingControllerDamage: nat, defendingControllerDamage: nat,
    attackingControllerGain: nat, defendingControllerGain: nat,
    attackingModifiers: seq<CreatureModifier>, defendingModifiers: seq<CreatureModifier>)

  // Split one boosted copy from identical creatures for combat damage accounting.
  function SplitCounts(counts: seq<nat>, boost: CombatBoost, stride: nat): (groups: seq<nat>)
    requires stride == 1 || stride == 2
    ensures |groups| == stride * |counts|
  {
    if stride == 1 then counts else
      seq(2 * |counts|, i requires 0 <= i < 2 * |counts| =>
        var extra := if Boosting(boost) && i/2 == boost.target && counts[i/2] > 0 then 1 else 0;
        if i % 2 == 0 then counts[i/2] - extra else extra)
  }

  // Splitting keeps one set of copies within another.
  lemma SplitWithin(some: seq<nat>, all: seq<nat>, boost: CombatBoost, stride: nat)
    requires (stride == 1 || stride == 2) && |some| == |all|
    requires forall i | 0 <= i < |all| :: some[i] <= all[i]
    ensures forall j | 0 <= j < stride * |all| :: SplitCounts(some,boost,stride)[j] <= SplitCounts(all,boost,stride)[j]
  {}

  function CollapseCounts(groups: seq<nat>, width: nat, stride: nat): (counts: seq<nat>)
    requires stride == 1 || stride == 2
    requires |groups| == stride * width
    ensures |counts| == width
  { if stride == 1 then groups else seq(width, i requires 0 <= i < width => groups[2*i] + groups[2*i+1]) }

  // Intermediate result of pairing one attacking group with defenders.
  datatype BlockResolution = BlockResolution(blockers: seq<nat>, available: seq<nat>,
    killed: nat, unblocked: nat, attackingDamage: nat, defendingDamage: nat, through: nat,
    attackingGain: nat, defendingGain: nat)

  function PairBlockers(cards: seq<EngineCard>, stride: nat, attacker: EngineCard, power: nat,
      attackerToughness: nat, defenseBoost: CombatBoost, style: CombatStyle, j: nat, current: BlockResolution): (result: BlockResolution)
    requires stride == 1 || stride == 2
    requires |current.blockers| == |current.available| == stride*|cards| && j <= |current.blockers|
    requires forall k | 0 <= k < |current.available| :: current.available[k] <= current.blockers[k]
    ensures |result.blockers| == |result.available| == |current.blockers|
    ensures forall k | 0 <= k < |result.available| :: result.available[k] <= result.blockers[k]
    ensures result.killed+result.unblocked <= current.killed+current.unblocked
    decreases |current.blockers|-j
  {
    if j == |current.blockers| then current else
    var boosted := stride == 2 && j%2 == 1;
    var blocker := if boosted then Granted(cards[j/stride],defenseBoost.grants) else cards[j/stride];
    var blockerPower := blocker.power + if boosted then defenseBoost.power else 0;
    var clash := Fight(attacker,power,attacker.toughness+attackerToughness,blocker,blockerPower,
      blocker.toughness + if boosted then defenseBoost.toughness else 0);
    var paired := if CanBlock(blocker,attacker) && WillFight(style,clash.blockerDies,clash.attackerDies)
      then Utilities.Min(current.unblocked,current.available[j]) as nat else 0;
    var next := if paired == 0 then current else current.(
      unblocked := current.unblocked-paired,
      available := current.available[j := current.available[j]-paired],
      attackingDamage := current.attackingDamage+paired*attacker.DamageToController(clash.toAttacker),
      defendingDamage := current.defendingDamage+paired*blocker.DamageToController(clash.toBlocker),
      blockers := if clash.blockerDies then current.blockers[j := current.blockers[j]-paired] else current.blockers,
      through := current.through+paired*clash.through,
      attackingGain := current.attackingGain+
        paired*(if attacker.traits.lifelink then clash.toBlocker+clash.through else 0),
      defendingGain := current.defendingGain+paired*(if blocker.traits.lifelink then clash.toAttacker else 0),
      killed := if clash.attackerDies then current.killed+paired else current.killed);
    PairBlockers(cards,stride,attacker,power,attackerToughness,defenseBoost,style,j+1,next)
  }

  datatype CombatGroups = CombatGroups(survivors: seq<nat>, blockers: seq<nat>, available: seq<nat>, tapped: seq<nat>,
    damage: nat, attackingDamage: nat, defendingDamage: nat, modifiers: seq<CreatureModifier>,
    attackingGain: nat, defendingGain: nat)

  // Pair each declared attacking group in catalog order and retain surviving modifiers.
  function {:isolate_assertions} FightGroups(cards: seq<EngineCard>, stride: nat, attacking: seq<nat>,
      declared: seq<nat>, bonus: nat, attackBoost: CombatBoost, defenseBoost: CombatBoost, style: CombatStyle,
      i: nat, current: CombatGroups): (result: CombatGroups)
    requires stride == 1 || stride == 2
    requires |attacking| == |declared| == |current.survivors| == |current.blockers| == |current.available| == |current.tapped| == stride*|cards|
    requires i <= |attacking|
    requires forall j | 0 <= j < |declared| :: declared[j] <= attacking[j] && current.available[j] <= current.blockers[j]
    ensures |result.survivors| == |result.blockers| == |result.tapped| == |attacking|
    decreases |attacking|-i
  {
    if i == |attacking| then current else
    if declared[i] == 0 then FightGroups(cards,stride,attacking,declared,bonus,attackBoost,defenseBoost,style,i+1,current) else
    var boosted := stride == 2 && i%2 == 1;
    var attacker := if boosted then Granted(cards[i/stride],attackBoost.grants) else cards[i/stride];
    var toughness := if boosted then attackBoost.toughness else 0;
    var power := AttackPower(attacker,bonus) + if boosted then attackBoost.power else 0;
    var blocks := PairBlockers(cards,stride,attacker,power,toughness,defenseBoost,style,0,
      BlockResolution(current.blockers,current.available,0,declared[i],current.attackingDamage,current.defendingDamage,0,current.attackingGain,current.defendingGain));
    var powerBonus := Utilities.Max(0,power-attacker.power) as nat;
    var next := CombatGroups(current.survivors[i := attacking[i]-blocks.killed],blocks.blockers,blocks.available,
      current.tapped[i := if attacker.traits.vigilance then 0 else declared[i]-blocks.killed], current.damage+blocks.unblocked*power*Strikes(attacker)+blocks.through,
      blocks.attackingDamage,blocks.defendingDamage,
      if declared[i]>blocks.killed && (powerBonus>0 || (boosted && Boosting(attackBoost))) then
        current.modifiers+[CreatureModifier(i/stride,powerBonus,toughness,declared[i]-blocks.killed,true,
          if boosted then attackBoost.grants else NoKeywords)] else current.modifiers,
      blocks.attackingGain+(if attacker.traits.lifelink then blocks.unblocked*power*Strikes(attacker) else 0),
      blocks.defendingGain);
    FightGroups(cards,stride,attacking,declared,bonus,attackBoost,defenseBoost,style,i+1,next)
  }

  // Pair ready attackers with untapped defenders in catalog order, one blocker per attacker.
  // Identical copies fight in groups; retain controller damage and temporary modifications.
  opaque function {:isolate_assertions} FightBoosted(ready: seq<nat>, attacking: seq<nat>, defending: seq<nat>,
      tappedDefenders: seq<nat>, cards: seq<EngineCard>, strategy: Strategy, attackBoost: CombatBoost, defenseBoost: CombatBoost): (result: CombatResult)
    requires |ready| == |attacking| == |defending| == |tappedDefenders| == |cards|
    ensures |result.attacking| == |result.defending| == |result.tapped| == |cards|
  {
    var readyAttackers := seq(|cards|, i requires 0 <= i < |cards| => Utilities.Min(ready[i],attacking[i]) as nat);
    var declared := CombatParticipants(readyAttackers,cards,true);
    var bonus := BattleCryBonus(declared,cards,0);
    var untappedDefenders := seq(|cards|, i requires 0 <= i < |cards| => if defending[i]>=tappedDefenders[i] then defending[i]-tappedDefenders[i] else 0);
    var eligible := if strategy.block != NeverFight then CombatParticipants(untappedDefenders,cards,SumCounts(declared)>=2) else Decks.ZeroCounts(|cards|);
    var stride: nat := if !Boosting(attackBoost) && !Boosting(defenseBoost) then 1 else 2;
    var width := stride*|cards|;
    var attackingGroups := SplitCounts(attacking,attackBoost,stride);
    var defendingGroups := SplitCounts(defending,defenseBoost,stride);
    var declaredGroups := SplitCounts(declared,attackBoost,stride);
    var available := SplitCounts(eligible,defenseBoost,stride);
    assert forall i | 0 <= i < |cards| :: eligible[i] <= defending[i] by {
      forall i | 0 <= i < |cards| ensures eligible[i] <= defending[i] {
        assert eligible[i] <= untappedDefenders[i] <= defending[i];
      }
    }
    assert forall i | 0 <= i < |cards| :: declared[i] <= attacking[i] by {
      forall i | 0 <= i < |cards| ensures declared[i] <= attacking[i] {
        assert declared[i] <= readyAttackers[i] <= attacking[i];
      }
    }
    SplitWithin(eligible,defending,defenseBoost,stride);
    SplitWithin(declared,attacking,attackBoost,stride);
    var groups := FightGroups(cards,stride,attackingGroups,declaredGroups,bonus,attackBoost,defenseBoost,strategy.block,0,
      CombatGroups(attackingGroups,defendingGroups,available,Decks.ZeroCounts(width),0,0,0,[],0,0));
    var defenseModifiers := if stride == 2 && Boosting(defenseBoost) && defenseBoost.target<|cards| && groups.blockers[2*defenseBoost.target+1]>0
      then [CreatureModifier(defenseBoost.target,defenseBoost.power,defenseBoost.toughness,1,false,defenseBoost.grants)] else [];
    CombatResult(CollapseCounts(groups.survivors,|cards|,stride),CollapseCounts(groups.blockers,|cards|,stride),
      CollapseCounts(groups.tapped,|cards|,stride),groups.damage,groups.attackingDamage,groups.defendingDamage,
      groups.attackingGain,groups.defendingGain,groups.modifiers,defenseModifiers)
  }
}
