# Logs, audits and metrics

**The log of a run accurately and completely describes the games played.** It
holds a record of each game, and can be checked twice: once that
the rules were followed, and once that each player followed a stated strategy.

A record holds the seed, both libraries and every hand, so it is not for a
player of the game to read.

## Form

One JSON object a line, each ending in LF, in UTF-8. A game has exactly one
spelling: no spaces, keys in the order given here, numbers in plain decimal, and
strings escaping only `"`, `\` and control characters. A key shown with `?` is
left out when it has no value.

A player is `"A"` or `"B"`. A permanent is its number. Mana is a string of
colour letters in the order `W`, `U`, `B`, `R`, `G`. A target is a player or a
permanent. Steps are `untap`, `upkeep`, `draw`, `main1`, `combat_begin`,
`declare_attackers`, `declare_blockers`, `combat_damage`, `combat_end`, `main2`,
`end` and `cleanup`.

## Lines

A log is the records of a run's games, in game order, one after another. The
first line of a record is its header:

    {"record":"mtg/1","seed":"42","games":40,"game":7,"a":SIDE,"b":SIDE}

`games` is how many the run played, so a log cut short shows.

`SIDE` is `{"deck":[["Mountain",20],…],"library":["Mountain",…],"strategy":STRATEGY}`:
the deck in card order and the library as shuffled, front first, before the
deal. The seed is a string, since some JSON readers round large numbers.

`STRATEGY` is `{"name":"default","chapter":6,"hold":"0"}`: its name, the chapter
that defines it and its settings. With the player's deck these are everything it
depends on beyond what the player sees. `hold` is the cost it keeps payable.

Then one line for each move:

    {"by":"A","move":MOVE,"events":[EVENT,…]}

The last line of a record is `{"winner":"A"}`.

The log names cards. Whoever keeps a log keeps the card file with it.

## Moves

| `MOVE` |
|---|
| `{"type":"land","card":…}` |
| `{"type":"cast","card":…,"spent":…,"target"?:…}` |
| `{"type":"activate","permanent":…,"ability":…,"spent":…,"target"?:…}` |
| `{"type":"pass"}`, `{"type":"done"}` |
| `{"type":"attack","permanent":…}` |
| `{"type":"block","blocker":…,"attacker":…}` |
| `{"type":"assign","blocker":…}` |
| `{"type":"discard","card":…}` |

`ability` is the ability's place in its card's ability order, from 0.

## Events

Each event is an object whose first key, `"e"`, is its name, followed by the
keys listed. **Applying the events of a game, in order, to its start gives every
state and the winner.** Applying one is bookkeeping: it asks nothing of the
rules.

| Event | Keys | What changes | Rule |
|---|---|---|---|
| `priority` | `player`, `passed` | who moves; whether the other just passed | 117.3 |
| `await` | `player`, `for` | who moves without priority: `attacks`, `blocks`, `division` or `discard` | 508–510, 514.1 |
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
| `damage` | `source`, `to`, `amount` | a player loses life, to no less than 0, or damage is marked | 120.3 |
| `pump` | `permanent`, `power`, `toughness` | a bonus until end of turn | 611 |
| `destroy` | `player`, `permanent`, `card` | battlefield to graveyard | 701.8 |
| `graveyard` | `player`, `card` | a resolved instant goes there | 608.2n |
| `attack` | `permanent` | it is an attacker | 508.1 |
| `block` | `blocker`, `attacker` | it blocks; the attacker stays blocked | 509.1 |
| `assign` | `blocker` | one point of divided damage is its | 510.1c |
| `end_combat` | | nothing attacks or blocks | 511.3 |
| `die` | `player`, `permanent`, `card`, `rule` | battlefield to graveyard | `704.5f` or `704.5g` |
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
  A's first and each player's in the order they entered, then `priority`.
- **Land**: `land`, then priority to the same player.
- **Cast**: `cast`, `spend`, then priority.
- **Activate**: `spend`, `tap`, `sacrifice`, as the cost asks; then `mana` for a
  mana ability and `activate` for another; then priority.
- **First pass**: priority to the other player, `passed` true.
- **Second pass, stack not empty**: `resolve`, then `enter`; or the effect's
  event or `illegal_target`, followed for an instant by `graveyard`. Then
  priority to the player whose turn it is.
- **Second pass, stack empty**: the step ends: `empty` for A and then B, `step`
  for the next one, and what it begins with: `draw`, or `lose` when there is
  none; `await`; combat damage; `end_combat` on entering the second main; then
  priority, where the step has it.
- **Entering cleanup** with no discard to make, and **the last discard**:
  `cleanup`, `turn`, `untap`, `step` upkeep, then priority.
- **Attack**: `tap`, `attack`. **Block**: `block`. **Assign**: `assign`, and after
  the last point, combat damage and priority.
- **Done**: after attacks or blocks, priority to the player whose turn it is.
- **Combat damage**: each attacker in the order it entered, to the player or to
  its blockers in the order they entered; then each blocker. No `damage` of 0.

## Writing

    mtg play … --log games.jsonl --metrics mtg.prom

Both options are optional, and `play` prints the same winners with or without
them.

- The rules return events with every result. No other code describes what
  happened.
- One outer function takes those events and hands each to a writer, once, in
  order. It is written over any writer, so that the claim can be proved against
  one that only collects.
- If a file cannot be written, `play` names the problem on standard error,
  prints no winners and exits 1.

That the writer puts what it is handed into the file is not proved. The
end-to-end tests read the file back and audit it.

## Metrics

The metrics file is in the
[Prometheus text format](https://prometheus.io/docs/instrumenting/exposition_formats/),
written once, when the run ends. Every metric but the last is a count over the
events of the whole run, so it can be recomputed from the log.

| Metric | Labels | Counts |
|---|---|---|
| `mtg_games_total` | `winner` | games, by their winner |
| `mtg_turns_total` | `player` | turns begun, the first included |
| `mtg_lands_played_total` | `player` | `land` events |
| `mtg_creatures_cast_total` | `player` | `cast` events of a creature |
| `mtg_instants_cast_total` | `player` | `cast` events of an instant |
| `mtg_abilities_activated_total` | `player` | `activate` events |
| `mtg_cards_drawn_total` | `player` | `draw` events |
| `mtg_cards_discarded_total` | `player` | `discard` events |
| `mtg_creatures_died_total` | `player` | `die` events |
| `mtg_damage_total` | `to`: `A`, `B` or `creature` | the amounts of `damage` events |
| `mtg_run_duration_seconds` | | a gauge: wall-clock time of the run |

A `_total` is a counter. In the order of the table, each metric has a `# TYPE`
line and then a line for every label value, `A` before `B` before `creature`,
zeros included, such as `mtg_lands_played_total{player="A"} 12`. The duration is
a decimal number of seconds: it is measured, not proved, and is the only line
that differs between two runs of the same games.

## The rules audit

    mtg audit-rules --cards cards.toml --log games.jsonl

It accepts a log exactly when it is, byte for byte, what writing its games
gives:

- it holds games 0 to `games` - 1, with one seed, pair of decks and `games`;
- the decks are legal, and the libraries are the shuffle of the seed and game
  number in the header;
- every move is one of the legal moves where it is made, by the player named;
- every event is what that move does;
- the game ends with the winner given, and nothing follows.

It does not care who chose the moves or why.

## The strategy audit

    mtg audit-strategy --cards cards.toml --log games.jsonl

It accepts exactly when every move is the one the mover's recorded strategy
chooses from what that player could see, with the legal moves there. It replays
the log to find those, so it also fails on a move that is not legal. It does
not replace the rules audit: it does not compare events.

Both print `ok` and exit 0, or name the first failing line on standard error,
print nothing on standard output and exit 1. A bad command line or card file
exits 2.

## What an audit does not show

- That these chapters are the game's rules. [rules.md](rules.md) sets them side
  by side for a person to judge.
- That the strategy's code means what its chapter says. A person reviews it.
- Who wrote a log, or that it is the only run there was.
