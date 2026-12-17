include "TurnEngine.dfy"

module MatchCombat {
  import opened TurnEngine
  import Decks
  import Utilities = TargetUtilities

  datatype CombatResult = CombatResult(attacking: seq<nat>, defending: seq<nat>,
    tapped: seq<nat>, damage: nat)

  // Pair ready attackers with untapped defenders in catalog order, one blocker per attacker.
  // Identical copies fight in groups. Combat damage is simultaneous and only unblocked power
  // reaches the defending player.
  method {:isolate_assertions} Fight(ready: seq<nat>, attacking: seq<nat>, defending: seq<nat>,
      tappedDefenders: seq<nat>, cards: seq<CardBehavior>) returns (result: CombatResult)
    requires |ready| == |attacking| == |defending| == |tappedDefenders| == |cards|
    ensures |result.attacking| == |result.defending| == |result.tapped| == |cards|
  {
    var available: seq<nat> := seq(|cards|, i requires 0 <= i < |cards| =>
      if defending[i] >= tappedDefenders[i] then defending[i] - tappedDefenders[i] else 0);
    var survivors: seq<nat> := attacking;
    var blockers: seq<nat> := defending;
    var tapped: seq<nat> := Decks.ZeroCounts(|cards|);
    var damage: nat := 0;
    for i: nat := 0 to |cards|
      invariant |survivors| == |blockers| == |available| == |tapped| == |cards|
      invariant forall j | 0 <= j < |cards| :: available[j] <= blockers[j]
      invariant forall j | i <= j < |cards| :: survivors[j] == attacking[j]
    {
      var attacker := cards[i];
      var attackers := Utilities.Min(ready[i], attacking[i]) as nat;
      if attacker.toughness() > 0 && attacker.power() > 0 && attackers > 0 {
        var unblocked: nat := attackers;
        var killed: nat := 0;
        for j: nat := 0 to |cards|
          invariant |blockers| == |available| == |cards|
          invariant forall k | 0 <= k < |cards| :: available[k] <= blockers[k]
          invariant killed + unblocked <= attackers
        {
          var blocker := cards[j];
          if blocker.toughness() > 0 && available[j] > 0 && unblocked > 0 {
            var paired: nat := Utilities.Min(unblocked, available[j]) as nat;
            unblocked := unblocked - paired;
            available := available[j := available[j] - paired];
            if attacker.power() >= blocker.toughness() {
              blockers := blockers[j := blockers[j] - paired];
            }
            if blocker.power() >= attacker.toughness() {
              killed := killed + paired;
            }
          }
        }
        damage := damage + unblocked * attacker.power();
        survivors := survivors[i := attacking[i] - killed];
        tapped := tapped[i := attackers - killed];
      }
    }
    result := CombatResult(survivors, blockers, tapped, damage);
  }
}
