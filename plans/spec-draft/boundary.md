# Libraries and hosts

A draft of `spec/boundary.md`, for review. It moves to `spec/` with the code.

The rules and each strategy are Lean libraries with C interfaces. A **host**
is a program in another language that calls them. **A host holds no rule and no
strategy**: it reads its arguments and files, runs the loop below, and writes
what the libraries give it.

## The loop

Read the card file into a catalog once. Then, for each game from 0:

1. open the game;
2. while it has no winner: take the **offer**, ask the strategy of the side it
   names for a move number, close the offer, apply the number;
3. take the record, add the game to the tally, close the game.

## Handles and answers

A catalog, game, offer, strategy or tally is a **handle**: a number other than
0, never reused in a process. One table, in a runtime library the others share,
holds them. Every call returns a **status** and accepts any input. A call whose
status is not `ok` changes nothing and gives nothing.

Any thread may use any handle. Each call takes its own hold on what the number
names, so closing a handle never pulls it from under a call. Of two moves applied
to one game at once, one is refused as `busy`.

| Status | Meaning |
|---|---|
| `ok` | done |
| `cards`, `deck_a`, `deck_b`, `settings` | that input is refused |
| `handle` | no handle of the kind asked for has this number |
| `busy` | another thread moved the game first |
| `move` | there is no move with this number |
| `over`, `not_over` | the game has, or has not, a winner |
| `definitions` | the offer was made by a library built from other definitions |
| `record` | the record does not replay |
| `not_started` | the runtime or library has not been started |

Text goes in as bytes of UTF-8 with no NUL. Text comes out owned by the library
until the host frees it.

## Calls

Start once for a process: the runtime, then each library, then `ready`. Lean's
runtime is started by the runtime library and nowhere else. Each
thread the host made says when it begins and before it ends.

| Library | Call | Takes | Gives |
|---|---|---|---|
| runtime | `start`, `ready`, `thread_begin`, `thread_end` | | |
| runtime | `close` | a handle | |
| rules | `version` | | rules version, interface version, fingerprint |
| rules | `catalog_open` | card file | a catalog |
| rules | `game_open` | catalog, deck A, deck B, seed, game number, games in the run, each side's strategy description, card file's hash | a game |
| rules | `winner` | game | none, A or B |
| rules | `offer` | game | an offer and the side to move |
| rules | `apply` | game, move number | |
| rules | `record` | finished game | text |
| rules | `replay` | catalog, record | the winner |
| rules | `tally_open`, `tally_add`, `tally_write` | tally, finished game | text |
| strategy | `version` | | name, chapter, fingerprint |
| strategy | `open` | catalog, own deck, settings | a strategy |
| strategy | `describe` | strategy | its description |
| strategy | `choose` | strategy, offer | a move number |

An offer holds what the player to move sees and the legal moves, never the game.
The strategy library reads it directly. The host cannot: it holds only the
number. A **fingerprint** identifies the sources and Lean version that define an
offer. An offer carries the fingerprint of the library that made it, and
`choose` refuses another before reading it.

A library exports only the calls above. The runtime library also exports what
the others need to use its table; a host does not call that.

## The log

`--log FILE` writes the records of the run's games, in game order. One JSON
object a line, ending in LF, UTF-8. A game has one spelling: no spaces, keys in
the order given here, numbers in plain decimal, strings escaping only `"`, `\`
and control characters.

A record is a header, a line for each move, and a winner:

    {"record":"mtg/1","rules":…,"cards":…,"seed":"42","games":40,"game":7,"a":SIDE,"b":SIDE}
    {"by":"A","move":MOVE,"events":[EVENT,…]}
    {"winner":"A"}

`cards` is the SHA-256 of the card file, as the host gives it. `SIDE` is the
deck in card order with counts, the library as shuffled, front first, and the
strategy's description. The seed is a string, as some readers round large
numbers.

A player is `"A"` or `"B"`, a permanent its number, mana a string of colour
letters in the order `W`, `U`, `B`, `R`, `G`, a target a player or a number.

`MOVE` is one of `{"land":card}`, `{"cast":card,"spent":…,"target"?:…}`,
`{"activate":permanent,"ability":…,"spent":…,"target"?:…}`, `"pass"`,
`{"attack":permanent}`, `{"block":blocker,"attacker":…}`, `"done"`,
`{"assign":blocker}`, `{"discard":card}` or `{"keep":permanent}`. `ability` is
its place in the card's ability order, from 0.

`EVENT` is an object: `"e"`, the name in [events.md](../../spec/events.md), then
the things it holds under the names and in the order given there. A record shows
hidden hands and libraries and is not for a player.

## Metrics

`--metrics FILE` writes the
[Prometheus text format](https://prometheus.io/docs/instrumenting/exposition_formats/)
when the run ends. The tally counts events of the records added; each metric has
a line for `A` then `B`, zeros included.

| Metric | Counts |
|---|---|
| `mtg_games_total{winner}` | games |
| `mtg_turns_total{player}` | `turn` events, and one for the opener of each game |
| `mtg_lands_played_total{player}` | `land` |
| `mtg_creatures_cast_total{player}`, `mtg_instants_cast_total{player}` | `cast`, by the card's type |
| `mtg_abilities_activated_total{player}` | `activate` |
| `mtg_cards_drawn_total{player}` | `draw` |
| `mtg_cards_discarded_total{player}` | `discard` |
| `mtg_creatures_died_total{player}` | `die` of a creature |
| `mtg_damage_total{to}` | the amounts of `damage`, to `A`, `B` or `creature` |

The host adds `mtg_run_duration_seconds`, which it measures.

## The host

    PROGRAM play --cards FILE --deck-a DECK --deck-b DECK --seed N --games N
                 [--log FILE] [--metrics FILE] [--progress]

- The winners printed are those of the Lean program, with or without a log or
  metrics.
- A bad command line, card file or deck exits 2, as in the other versions.
- A log or metrics file is written beside its name and renamed into place when
  complete. If it cannot be, the host says why, prints no winners and exits 1.
- A status other than `ok` that the host did not expect exits 1, naming the call.
- Messages go to standard error as time, run identifier, level and text. With
  `--progress`, a long run says how many games are done at least every 10 s.

## Checks

- Every line of [vectors/play.txt](../../spec/vectors/play.txt) gives the same
  winners, and every record replays.
- Each call is made with each status it can give.
- The host's unit tests use stand-in libraries and files, and cover the host
  without playing a game.
- The libraries' exported functions are exactly those of the header, and none
  takes a proof or a type that carries one.
- Several threads play the shared games, and several move the same games.
- The C code runs under address, undefined-behaviour and thread checkers.
