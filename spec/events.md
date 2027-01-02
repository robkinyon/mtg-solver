# Events

The rules say what happened as well as what the new state is. **Applying the
events of a game, in order, to its start gives every state and the winner.**
Applying one is bookkeeping: it asks nothing of the rules.

Every call that starts a game or makes a move reports the events of its whole
change, and applying them to the state it was given yields its result. Applying
a move's events gives the same state as making the move. The call that makes a
move gives back its events with the result. Sampling may ask it not to collect
them.

A player is A or B, and a permanent is its number. Each event has a name and
holds what is listed. There are no other events, and none that sets the state as
a whole.

Replay alone would not notice every mistake: some events and details change
nothing when applied. So a move reports exactly the events
[the order below](#the-order-of-events) gives, even one that changes nothing,
and applying an event whose `player` or `card` disagrees with the state fails.

| Event | Holds | What changes | Rule |
|---|---|---|---|
| `priority` | `player`, `passed` | who moves; whether the other just passed | 117.3 |
| `await` | `player`, `for` | who moves without priority: `attacks`, `blocks`, `division`, `discard` or `keep`; `keep` also holds `then`, who receives priority after the choice | 508–510, 514.1, 704.5j |
| `step` | `step` | the step | 500 |
| `turn` | `turn`, `player` | the turn number and whose turn it is | 500.1 |
| `untap` | `player` | their permanents untap and are held since the turn began; no land played | 502.3 |
| `empty` | `player` | their mana pool, which was not empty, empties | 500.5 |
| `draw` | `player`, `card` | front of library to hand | 504.1 |
| `land` | `player`, `card`, `permanent` | hand to battlefield; a land played | 305.1 |
| `cast` | `player`, `card`, `target`? | hand to stack | 601.2 |
| `spend` | `player`, `mana` | mana leaves their pool | 601.2h |
| `tap` | `permanent` | it becomes tapped | |
| `sacrifice` | `player`, `permanent`, `card` | battlefield to graveyard | 701.21 |
| `mana` | `player`, `mana` | mana joins their pool | 405.6c |
| `activate` | `player`, `permanent`, `card`, `ability`, `target` | an ability goes on the stack | 602.2 |
| `resolve` | | the top of the stack leaves it | 608 |
| `illegal_target` | | nothing: the object does nothing | 608.2b |
| `enter` | `player`, `card`, `permanent` | a creature enters | 608.3 |
| `damage` | `source`, `to`, `amount`, `deathtouch` | a player loses life, to no less than 0, or damage is marked; with `deathtouch`, marked damage is lethal | 120.3, 702.2 |
| `gain` | `player`, `amount` | they gain life | 702.15 |
| `combat_damage` | | a damage step deals: each permanent forgets earlier deathtouch damage; in the first-strike step, each notes whether it has first strike or double strike, and the note lasts until cleanup; and every division of damage is cleared | 510 |
| `pump` | `permanent`, `power`, `toughness` | a bonus until end of turn | 611 |
| `grant` | `permanent`, `keyword` | it has the keyword until end of turn; remembered for its number even once it has left | 611 |
| `destroy` | `player`, `permanent`, `card` | battlefield to graveyard | 701.8 |
| `graveyard` | `player`, `card` | a resolved instant goes there | 608.2n |
| `attack` | `permanent` | it is an attacker | 508.1 |
| `block` | `blocker`, `attacker` | it blocks; the attacker stays blocked | 509.1 |
| `assign` | `blocker` | one point of divided damage is its | 510.1c |
| `end_combat` | | nothing attacks or blocks | 511.3 |
| `die` | `player`, `permanent`, `card`, `rule` | battlefield to graveyard | `704.5f`, `704.5g` or `704.5j` |
| `discard` | `player`, `card` | hand to graveyard | 514.1 |
| `cleanup` | | damage and bonuses end | 514.2 |
| `lose` | `player`, `rule` | the other player has won | `704.5a` or `704.5b` |

A `source` is a permanent, or the name of the instant dealing the damage.
`player` on `sacrifice`, `destroy` and `die` is the owner.

The start, which no event makes, is the deal: turn 1, the upkeep, the opener
with priority and nobody having passed.

## The order of events

A move's events come in the order things happen.

- **Priority.** Wherever a player would receive it: `lose` if a player has no
  life left, and nothing after; otherwise a `die` for each creature that dies,
  A's first and each player's in the order they entered; then `await` `keep` if
  a player controls two legendary permanents of one name, the player whose turn
  it is choosing first, and otherwise `priority`.
- **Keep**: a `die` for each other permanent of the name, in the order they
  entered, then priority.
- **Land**: `land`, then priority to the same player.
- **Cast**: `cast`, `spend`, then priority.
- **Activate**: `spend`, `tap`, `sacrifice`, as the cost asks; then `mana` for a
  mana ability, one for each of its effects, and `activate` for another; then
  priority.
- **First pass**: priority to the other player, `passed` true.
- **Second pass, stack not empty**: `resolve`, then `enter`; or each effect's
  events, in the order of the list, or `illegal_target`, followed for an instant
  by `graveyard`. Then priority to the player whose turn it is.
- **Effects**: `mana`, `pump`, `grant`, `destroy`, or `damage`, preceded by
  `gain` when its source has lifelink. An effect that does nothing, such as
  destroying an indestructible creature or acting on a target that has left,
  reports nothing. A grant of a keyword already held is reported.
- **Second pass, stack empty**: the step ends: `empty` for A and then B, `step`
  for the next one, and what it begins with: `draw`, or `lose` when there is
  none; `await`; combat damage; `end_combat` on entering the second main; then
  priority, where the step has it.
- **Entering cleanup** with no discard to make, and **the last discard**:
  `cleanup`, `turn`, `untap`, `step` upkeep, then priority.
- **Attack**: `tap`, unless it has vigilance, then `attack`. **Block**: `block`. **Assign**: `assign`, and after
  the last point, combat damage and priority.
- **Done**: after attacks or blocks, priority to the player whose turn it is;
  while dividing damage, combat damage and priority.
- **Combat damage**: `combat_damage`; a `gain` for A and then B, where
  lifelink gives them any; then each attacker in the order it entered, to its
  blockers in the order they entered and then to the player; then each blocker, in the order it entered.
  No `damage` of 0.
