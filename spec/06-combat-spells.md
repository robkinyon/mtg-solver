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

Four columns are added after `colors`:

    damage	sacrifice_damage	pump	destroy_nonblack

and `type` may also be `Instant`.

- `damage`: the card deals this much damage to any target (a player or a
  creature). From 0 to 20.
- `sacrifice_damage`: a creature with a number above 0 has the ability
  "sacrifice this creature: deal this much damage to any target". From 0 to 20.
- `pump`: target creature gets +N/+N until end of turn. From 0 to 20.
- `destroy_nonblack`: `1` means "destroy target nonblack creature", else `0`.

An instant has exactly one of `damage`, `pump` and `destroy_nonblack` above 0,
power and toughness 0, and no `tap_mana`. No other card has any of those three.
Only a creature may have `sacrifice_damage`.

## Zones

Every card is in exactly one place: its owner's library, hand, battlefield or
**graveyard**, or on the **stack**. A graveyard is a list, in the order cards
arrived. Nothing reads it yet.

A permanent now also has a **number**, never used before in the game, given when
it enters the battlefield, and the **damage** marked on it. Moves and targets
name a permanent by its number, not by its place. A card that leaves the
battlefield and returns is a new permanent (400.7).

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
  for `destroy_nonblack` (608.2b).
- `damage` and `sacrifice_damage`: a player loses that much life; a creature has
  that much damage marked on it (120.3).
- `pump`: the creature gets the bonus until end of turn.
- `destroy_nonblack`: the creature goes to its owner's graveyard (701.8).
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

Steps 7 and 8 are skipped when nothing attacks (506.1). Every mana pool empties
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
- **Cast an instant**: at any time, if it has a legal target.
- **Activate an ability** of a permanent the player controls, if its cost can be
  paid. A cost may now also be **sacrificing** the permanent that has it.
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

Mana is chosen and lands tapped as in milestone 5, for a spell or ability
when it is to be used and not before.

With priority, the strategy makes the first move below that it can. While its
own spell or ability is on top of the stack it passes.

1. **Finish.** Damage the opponent with a spell or ability that takes their life
   to 0.
2. **Answer**, when the stack is not empty, or creatures of the opponent are
   attacking: take the first
   instant held, in card order, that destroys or can kill a creature of theirs,
   aimed at the strongest such creature. If none, the first of the player's
   creatures, in card order, whose `sacrifice_damage` can kill one.
3. **Clear a blocker**, in the player's own first main, with the stack empty,
   when the player has a creature that can attack and the opponent an untapped
   creature: as in 2.
4. **Land**, in a main phase, as in milestone 5.
5. **Pump**, in the declare blockers step with the stack empty: on the player's own turn the target is
   their first attacker in card order, and otherwise their first blocker. Cast
   the first pump spell held on it.
6. **Creatures**, in the second main with the stack empty: as in milestone 5,
   one cast at a time, each resolving before the next.
7. **Burn**, in the second main with the stack empty: the first damage spell
   held, at the strongest creature it can kill, otherwise at the opponent.
8. Otherwise pass.

**Attacks:** every creature that may attack does.

**Blocks:** as many attackers as possible are blocked, one blocker each.
Attackers in card order are paired with blockers in card order. So a blocked
attacker has no damage to divide.

**Discards:** the last card in card order, one at a time.

The default strategy **holds** nothing. A strategy that holds a cost (milestone 5)
pays for everything else only in ways that leave the held cost payable.

## The command

Unchanged.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt), played with
  [vectors/cards.tsv](vectors/cards.tsv), is reproduced. These are recomputed for
  this milestone's rules.
- `check.sh` holds milestone 6.
