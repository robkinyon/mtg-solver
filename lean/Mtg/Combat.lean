import Mtg.Spells

/-! One blocker per attacker, in catalog order, with identical copies fighting in groups. -/
namespace Mtg

structure CombatResult where
  attacking : Array Nat
  defending : Array Nat
  tapped : Array Nat
  damage : Nat
  attackingControllerDamage : Nat
  defendingControllerDamage : Nat
  attackingModifiers : List Modifier
  defendingModifiers : List Modifier

/-- The creature holding the pumps, and the power and toughness added. -/
structure Boost where
  target : Nat
  amount : Nat

/-- With a stride of two, one boosted copy is split from each identical group. -/
def splitCounts (counts : Array Nat) (boost : Boost) (stride : Nat) : Array Nat :=
  if stride = 1 then counts else
    Array.ofFn (n := 2 * counts.size) fun i =>
      let n := count counts (i.val / 2)
      let extra := if boost.amount > 0 && i.val / 2 = boost.target && n > 0 then 1 else 0
      if i.val % 2 = 0 then n - extra else extra

def collapseCounts (groups : Array Nat) (width stride : Nat) : Array Nat :=
  if stride = 1 then groups
  else Array.ofFn (n := width) fun i => count groups (2 * i.val) + count groups (2 * i.val + 1)

structure Blocks where
  blockers : Array Nat
  available : Array Nat
  killed : Nat
  unblocked : Nat
  attackingDamage : Nat
  defendingDamage : Nat

def pairBlockers (cards : Cards) (stride : Nat) (attacker : Card) (power attackerBoost : Nat)
    (defenseBoost : Boost) (style : Combat) (start : Blocks) : Blocks :=
  (List.range start.blockers.size).foldl (fun current j =>
    let blocker := card cards (j / stride)
    let boost := if stride = 2 && j % 2 = 1 then defenseBoost.amount else 0
    let blockerPower := blocker.power + boost
    let paired := if willFight style blockerPower (blocker.toughness + boost) power
        (attacker.toughness + attackerBoost) then min current.unblocked (count current.available j) else 0
    if paired = 0 then current else
      { current with
        unblocked := current.unblocked - paired
        available := current.available.setIfInBounds j (count current.available j - paired)
        attackingDamage := current.attackingDamage + paired * (if attacker.reflect then blockerPower else 0)
        defendingDamage := current.defendingDamage + paired * (if blocker.reflect then power else 0)
        blockers := if power ≥ blocker.toughness + boost
          then current.blockers.setIfInBounds j (count current.blockers j - paired) else current.blockers
        killed := if blockerPower ≥ attacker.toughness + attackerBoost
          then current.killed + paired else current.killed }) start

structure Groups where
  survivors : Array Nat
  blockers : Array Nat
  available : Array Nat
  tapped : Array Nat
  damage : Nat
  attackingDamage : Nat
  defendingDamage : Nat
  modifiers : List Modifier

def fightGroups (cards : Cards) (stride : Nat) (attacking declared : Array Nat) (bonus : Nat)
    (attackBoost defenseBoost : Boost) (style : Combat) (start : Groups) : Groups :=
  (List.range attacking.size).foldl (fun current i =>
    let n := count declared i
    if n = 0 then current else
      let attacker := card cards (i / stride)
      let boost := if stride = 2 && i % 2 = 1 then attackBoost.amount else 0
      let power := attackPower attacker bonus + boost
      let blocks := pairBlockers cards stride attacker power boost defenseBoost style
        ⟨current.blockers, current.available, 0, n, current.attackingDamage, current.defendingDamage⟩
      let powerBonus := power - attacker.power
      { survivors := current.survivors.setIfInBounds i (count attacking i - blocks.killed)
        blockers := blocks.blockers
        available := blocks.available
        tapped := current.tapped.setIfInBounds i (n - blocks.killed)
        damage := current.damage + blocks.unblocked * power
        attackingDamage := blocks.attackingDamage
        defendingDamage := blocks.defendingDamage
        modifiers := if n > blocks.killed && (powerBonus > 0 || boost > 0)
          then current.modifiers ++ [⟨i / stride, powerBonus, boost, n - blocks.killed, true⟩]
          else current.modifiers }) start

def zeros (width : Nat) : Array Nat := Array.replicate width 0

def fight (ready attacking defending tappedDefenders : Array Nat) (cards : Cards) (block : Combat)
    (attackBoost defenseBoost : Boost) : CombatResult :=
  let readyAttackers := Array.ofFn (n := cards.size) fun i => min (count ready i.val) (count attacking i.val)
  let declared := combatParticipants readyAttackers cards true
  let bonus := battleCryBonus declared cards
  let untapped := Array.ofFn (n := cards.size) fun i => count defending i.val - count tappedDefenders i.val
  let eligible := if block ≠ .never then combatParticipants untapped cards (total declared ≥ 2)
    else zeros cards.size
  let stride := if attackBoost.amount = 0 && defenseBoost.amount = 0 then 1 else 2
  let width := stride * cards.size
  let attackingGroups := splitCounts attacking attackBoost stride
  let groups := fightGroups cards stride attackingGroups (splitCounts declared attackBoost stride) bonus
    attackBoost defenseBoost block
    ⟨attackingGroups, splitCounts defending defenseBoost stride, splitCounts eligible defenseBoost stride,
      zeros width, 0, 0, 0, []⟩
  let pumped := stride = 2 && defenseBoost.amount > 0 && defenseBoost.target < cards.size &&
    count groups.blockers (2 * defenseBoost.target + 1) > 0
  { attacking := collapseCounts groups.survivors cards.size stride
    defending := collapseCounts groups.blockers cards.size stride
    tapped := collapseCounts groups.tapped cards.size stride
    damage := groups.damage
    attackingControllerDamage := groups.attackingDamage
    defendingControllerDamage := groups.defendingDamage
    attackingModifiers := groups.modifiers
    defendingModifiers := if pumped
      then [⟨defenseBoost.target, defenseBoost.amount, defenseBoost.amount, 1, false⟩] else [] }

end Mtg
