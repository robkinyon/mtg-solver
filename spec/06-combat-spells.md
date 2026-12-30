# Milestone 6: combat and spells

Creatures can be blocked and can die, and instant spells and abilities can be
used on either player's turn. **The legal moves follow the game's real rules.**
The strategy makes the choices the Dafny solver's default player makes, as far
as those rules allow; where the two part, this chapter wins, so from here the
winners need not match Dafny's. Rule numbers, such as 509.1, are those of the
Comprehensive Rules of 2026-11-06.

Guarantees from this milestone: COMBAT-1 to COMBAT-3, SPELL-1 to SPELL-4, DECK-3
and HOLD-1 of [guarantees.md](guarantees.md), with those of earlier milestones.
This chapter replaces the turns, costs and strategy of
[milestone 5](05-cards-mana-turns.md); the rest of it stands.

## The card file

A [TOML](https://toml.io/en/v1.0.0) file replaces the tab-separated one of
milestone 5. Each card is a `[[card]]` table. Every card states its `name`,
`mana_cost` and `type`; what else it may state depends on its type. What a card
does is written as **abilities**, each a list of costs and a list of effects, so
that a new ability needs no new column.

    [[card]]
    name = "Mountain"
    type = "Land"
    mana_cost = "0"

    [[card.ability]]
    cost = [{ tap = true }]
    effect = [{ add_mana = "R" }]

    [[card]]
    name = "Mogg Fanatic"
    type = "Creature"
    mana_cost = "R"
    power = 1
    toughness = 1

    [[card.ability]]
    cost = [{ sacrifice = true }]
    effect = [{ damage = 1, target = "any" }]

    [[card]]
    name = "Lightning Bolt"
    type = "Instant"
    mana_cost = "R"
    effect = [{ damage = 3, target = "any" }]

### Every card

| Key | Value |
|---|---|
| `name` | non-empty, unique, holding no `,` or `=` |
| `type` | `"Land"`, `"Creature"` or `"Instant"` |
| `mana_cost` | `"0"`, or an optional number then colour letters, such as `"2"`, `"1R"`, `"GG"`; a land's is `"0"` |
| `colors` | colour letters or `""`; optional, and by default the letters of `mana_cost` |

The total of each mana cost, including its colour letters, is at most 10000.

### By type

| Type | Keys |
|---|---|
| Land | any number of `[[card.ability]]` |
| Creature | `power` and `toughness`, each 0 to 20; any number of `[[card.ability]]` |
| Instant | `effect`: here exactly one effect |

### Costs and effects

| Cost | Meaning |
|---|---|
| `{ mana = "1R" }` | pay that mana |
| `{ tap = true }` | tap this permanent |
| `{ sacrifice = true }` | put this permanent into its owner's graveyard |

| Effect | Meaning |
|---|---|
| `{ add_mana = "R" }` | add one mana per letter, 1 to 20 letters |
| `{ damage = N, target = "any" }` | N damage, 1 to 20, to a player or creature |
| `{ pump = [P, T], target = "creature" }` | +P/+T until end of turn, each 0 to 20 |
| `{ destroy = true, target = "creature", nonblack = true }` | destroy it; `nonblack` is optional and spares black creatures |

An ability has a non-empty `cost` and exactly one effect in this milestone. Its
cost must include `tap` or `sacrifice`, so that a turn ends. One whose effect is
`add_mana` is a mana ability.

The order of the cards, of a card's abilities, of the items in a cost and of the
keys changes nothing. Effects happen in the order written. Where abilities must
be put in order, they are compared by their cost items and then their effects,
in the order of the two tables above, smaller numbers first and colour letters in
the order `W`, `U`, `B`, `R`, `G`.

The file is refused if it is not TOML, or has an unknown key, a key its type does
not allow, a missing key or a value out of range.

[Card order](05-cards-mana-turns.md#card-order) stands, reading the colours a
card makes from its mana abilities and, for an instant, its effect; its fifth rule becomes: lands, then
creatures, then instants.

## Mana

Mana comes from abilities and spells, not from lands as such. Any permanent may
have mana abilities, one permanent may have several, each is activated on its
own, and one may add several mana at once. A spell may add mana too. Mana stays
in its player's pool until it is spent or the step or phase ends.

## Zones

Every card is in exactly one place: its owner's library, hand, battlefield or
**graveyard**, or on the **stack**. A graveyard is a list, in the order cards
arrived. Nothing reads it yet.

A permanent now also has a **number**, never used before in the game, given when
it enters the battlefield, and the **damage** marked on it. Moves and targets
name a permanent by its number, not by its place. A card that leaves the
battlefield is no longer tapped, damaged, attacking or blocking, and one that
returns is a new permanent (400.7).

## The stack and priority

Casting a spell or activating an ability that is not a mana ability puts it on
the **stack**: pay its cost, and name its **target** if it has one (601.2,
602.2). A creature is a spell while there. A mana ability does not use the
stack (405.6c), and playing a land does not either.

At any moment at most one player has **priority**, and only that player moves.

- At the start of every step and phase that has moves, the player whose turn it
  is receives priority (117.3a).
- A player who casts, activates or plays a land keeps priority (117.3c).
- A player who **passes** gives priority to the other (117.3d).
- When both pass one after the other with something on the stack, the object
  put there last **resolves**, and the player whose turn it is receives
  priority (117.3b, 405.5).
- When both pass one after the other with the stack empty, the step or phase
  ends.

Resolving:

- A creature spell becomes a permanent, untapped, under its caster's control.
- A spell or ability with a target that is no longer legal does nothing. A
  creature that has left the battlefield is not legal, nor is a black creature
  for a `nonblack` effect (608.2b).
- `damage`: a player loses that much life; a creature has
  that much damage marked on it (120.3).
- `pump`: the creature gets the bonus until end of turn.
- `destroy`: the creature goes to its owner's graveyard (701.8).
- `add_mana`: the mana goes into the caster's pool.
- An instant spell then goes to its owner's graveyard. An ability ceases to
  exist.

## State-based actions

Each time a player would receive priority, first, and repeatedly until nothing
more happens (704.3):

- a player with 0 life or less loses; the game ends;
- every creature with toughness 0 or less, or with damage at least its
  toughness, goes to its owner's graveyard, all at once.

Nothing in this milestone can make both players lose at once.

## Turns

1. **Untap.** As before. No priority.
2. **Upkeep.**
3. **Draw.**
4. **First main.**
5. **Beginning of combat.**
6. **Declare attackers.** First, the player whose turn it is declares attackers.
7. **Declare blockers.** First, the other player declares blockers.
8. **Combat damage.** First, combat damage is assigned and dealt.
9. **End of combat.** Then no creature is attacking or blocking.
10. **Second main.**
11. **End.**
12. **Cleanup.** The player whose turn it is discards down to seven cards
    (514.1). Then all marked damage is removed and "until end of turn" bonuses
    end (514.2). No priority.

Steps 7 and 8 are skipped when no creature was declared as an attacker (508.8).
If every attacker has since left the battlefield, the steps still happen, and
there is nothing to block. Every mana pool empties
at the end of every step and phase (500.5).

### Declarations

A declaration is one action under the rules. It is made here as a run of moves
with nothing in between them, ended by a **done** move:

- **Attacks:** each move adds one attacker: an untapped creature the player has
  had since their turn began. It becomes tapped (508.1).
- **Blocks:** each move makes one untapped creature of the defending player,
  not already blocking, block one attacker (509.1a). Several may block the same
  attacker. An attacker that was blocked stays blocked, even if its blockers
  leave.

### Combat damage

Each attacking and blocking creature deals damage equal to its power, all at the
same time (510.1, 510.2). An unblocked attacker damages the defending player; a
blocker damages the attacker it blocks; a blocked attacker with one blocker left
damages that blocker, and with none damages nothing. A blocked attacker with
several blockers has its damage **divided among them as its controller likes**
(510.1c): one move gives one point to one blocker, until all is given.

## Legal moves

With priority:

- **Play a land**: as before, and only on the player's own turn with the stack
  empty.
- **Cast a creature**: in a main phase of the player's own turn with the stack
  empty.
- **Cast an instant**: at any time and, if its effect takes a target, only with a
  legal one.
- **Activate an ability** of a permanent the player controls, if its cost can be
  paid. A cost may now also be **sacrificing** the permanent that has it. A
  creature its player has not had since their turn began can neither attack
  nor use an ability whose cost includes tapping it (302.6).
- **Pass.**

The only moves outside priority are those of declarations, damage division and
discarding (one move discards one card).

Every move but a pass or done uses up something: a card, an untapped permanent,
a permanent, a point of damage, or a blocker. So every step ends.

## The strategy

A strategy still sees only what its player can, which now includes the stack,
both graveyards, permanents' damage and bonuses, and who attacks and blocks what.

**Strongest** means highest power, then card order, then lowest number. A damage
spell or ability **can kill** a creature when its damage is at least the
creature's toughness less the damage marked on it.

A **source** is an untapped permanent of the player with a mana ability whose
one cost is tapping, and which may be used now. A cost is **payable** when the
pool, with one such ability of each of some sources, holds enough for it.

Mana is made for a spell or ability when it is to be used and not before, and
nothing else is done between making it and using it. Take each colour letter of
the cost, in the order `W`, `U`, `B`, `R`, `G`, and then its generic mana. Mana
in the pool that fits is set aside for it: for generic mana, the first colour in
that order which leaves the rest payable. When none fits, activate the first
ability that adds a fitting mana and leaves everything still to be paid, for
this cost and the other chosen ones, payable: sources in card order, then the
one that entered first, then a source's abilities in their order. All it adds
goes into the pool, and what is not spent stays there.

### Playable lands

A land held is **playable** when its player is in their own main phase with
priority and the stack empty, has a land play left, and the land has a mana
ability whose one cost is tapping. A spell or ability **counts** when its cost is
payable from the sources together with as many playable lands as there are land
plays left. Every step below considers what counts, not only what is payable
now.

When what a step chooses needs lands, it first plays them: as few as will pay;
among equal numbers, those with which the most other spells held are payable,
each taken alone; then the earliest in card order. They are played one move at a time, the earliest in
card order first, and then the spell is cast or the ability used.

With priority, the strategy makes the first move below that it can. While its
own spell or ability is on top of the stack it passes. A spell or ability that
does not count is not considered.

1. **Finish.** Damage the opponent with a spell or ability that takes their life
   to 0: the first such instant held, in card order, or else the first such
   ability, of the player's permanents in card order and then the one that
   entered first.
2. **Answer**, when the stack is not empty, or creatures of the opponent are
   attacking: take the first
   instant held, in card order, that destroys or can kill a creature of theirs,
   aimed at the strongest such creature. If none, the first of the player's
   creatures, in card order, with a sacrifice ability whose damage can kill one.
3. **Clear a blocker**, in the player's own first main, with the stack empty,
   when the player has a creature that can attack and the opponent an untapped
   creature: as in 2.
4. **Ready a pump**, in the player's own first main, when the player has a
   creature that can attack: if the first pump spell held that counts is not
   payable without them, play the lands it needs.
5. **Pump**, in the declare blockers step with the stack empty: on the player's own turn the target is
   their first attacker in card order, and otherwise their first blocker. Cast
   the first pump spell held on it.
6. **Mana spells**, in the second main with the stack empty: the first instant
   held, in card order, that adds mana, counts, and after which some
   creature held that does not count now would.
7. **Creatures**, in the second main with the stack empty: go through the
   creatures held, highest power first, then lowest total cost, then card order,
   and choose each whose cost, combined with those already chosen, counts.
   Play the lands the chosen ones need together, then cast them in that order,
   one at a time, each resolving before the next.
8. **Burn**, in the second main with the stack empty: the first damage spell
   held, at the strongest creature it can kill, otherwise at the opponent.
9. **Land**, in the player's own second main with the stack empty: while a land
   play is left and a land is wanted, play the best one held that has a mana
   ability whose one cost is tapping. A land is wanted when some spell in the
   player's own deck, or the combined cost of the spells held, could not be paid
   from the sources. The best one maximises `a × (d + 1) + m`, counted as if it
   were on the battlefield: `a` is the number of spells held that could each be
   paid for alone; `d` is the number of colour letters in the costs of the
   spells held; `m` is, summed over the colours, the smaller of the sources that
   can add the colour and the letters of that colour in those costs. Ties go to
   the earlier land in card order.
10. Otherwise pass.

**Attacks:** every creature that may attack does.

**Blocks:** as many attackers as possible are blocked, one blocker each.
Attackers in card order are paired with blockers in card order. So a blocked
attacker has no damage to divide.

**Discards:** the last card in card order, one at a time.

The default strategy **holds** nothing. A strategy that holds a cost (milestone 5)
pays for everything else only in ways that leave the held cost payable.

## The command

`--cards` names a TOML card file. The rest is unchanged.

## Record

This chapter's part of a [record](audit.md) is priority, the stack, targets,
resolving, blocks, divided damage, deaths, discards and cleanup. The first
permanent of a game is numbered 0 and each later one the next number, whoever
controls it. 
[rules.md](rules.md) lists each rule this chapter covers.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt), played with
  [vectors/cards.toml](vectors/cards.toml), is reproduced. These are recomputed for
  this milestone's rules, and between them use instants and abilities.
- Every line of play.txt, logged, passes both audits. The log is byte for byte
  the same from every version, as are the metrics but for the duration.
- The metrics equal counts made by the test from the log.
- A log that cannot be written fails the run.
- A log with a move, event or library altered is refused. One with a
  legal move the strategy would not make passes the rules audit and fails the
  strategy audit.
- `check.sh` holds milestone 6.
