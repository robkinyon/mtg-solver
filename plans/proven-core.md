# Plan: proven libraries, thin hosts

Built on [#61](https://github.com/robkinyon/mtg-solver/pull/61) and merged after
it; done before milestone 7B. This file is for review. Each part moves into
`spec/` with the code that carries it out, and the file is then removed.

**The aim.** All business logic is proven. All external interaction is
unit-tested. The boundary between them is integration-tested.

## 1. Who does what

| Part | Does | Checked by |
|---|---|---|
| Rules library (Lean) | reads card and deck text; shuffles; holds the game; gives the view and legal moves; applies a move; records the game; counts for metrics; replays a record | proofs |
| Strategy library (Lean), one per strategy | from a view and the legal moves, picks one | proofs |
| Host (C++, then Python) | arguments, files, output, the clock, error messages, and the game loop | unit tests with fake libraries |
| Boundary | a C interface that carries only numbers, text and opaque handles | integration tests against the real libraries |

A host holds no rule and no strategy. Its loop is: ask the rules for the view
and moves, ask the strategy to pick, tell the rules, until there is a winner.

## 2. The boundary

### Rules library

| Call | Gives |
|---|---|
| version | the rules and interface versions |
| open a game: card file, both decks, seed, game number, each strategy's description | a game, or which input was refused |
| winner | none yet, A or B |
| view | what the player to move can see, as text |
| moves | the legal moves, as text |
| apply a move by its index | the game moves on, and the move and its events join the record |
| record | the finished game's log, as text |
| replay a card file and a record | the winner, or the first line that does not fit |
| tally: start, add a finished game, write out | the metrics, as text |
| close | frees a game or tally |

### Strategy library

| Call | Gives |
|---|---|
| version | the view format it reads |
| open: card file, own deck, settings | a strategy, or a refusal |
| describe | its name, chapter and settings, for the log |
| choose: view, moves | the index of one move |
| close | frees the strategy |

### Rules of the boundary

- Every call accepts any input and answers with a status code. A C++ or Python
  caller cannot be held to a proof's preconditions.
- The strategy gets the view only, never the game.
- A strategy that reads another view format than the rules write is refused
  before a game is played.
- A handle is a number the C adapter looks up, so a freed or made-up one is
  refused. One handle in use on two threads is refused too. This is tested; a
  single wrapper in each host frees handles.

### Preconditions

A C or C++ caller skips every precondition, so no exported function may have
one.

- **Lean:** the exported function tests its input and returns an error code, or
  passes what the test showed to the proven function behind it. The compiler
  rejects that call without it. A check in `check.sh` reads every exported
  function and fails if an argument is a proof, or a type that carries one:
  only numbers, text and handles.
- **Rust/Verus:** only the boundary module is public, which the compiler
  enforces, and `check.sh` fails if anything in it has a `requires`.

## 3. Logging

#61 produces events. It writes no log and no metric.

- **The library builds the log, not the host.** `apply` adds to the game's
  record in the same step that changes the game, so a host cannot drop, repeat
  or reorder an event. The host writes one finished record per game, in game
  order. A game that crashes leaves no record; the run fails.
- **Form:** one JSON object a line, as drafted on `spec-audit-later`: a header
  (seed, games, game number, both decks, libraries and strategies), a line per
  move with its events, and a winner line. The header also names the rules
  version and a hash of the card file, so old logs can be identified.
- **Command:** `play … --log FILE`. The winners printed are the same with or
  without it. A file that cannot be written prints no winners and exits 1.
- **Hidden information:** a record shows every hand and both libraries. It is not
  for a player. It holds nothing about the machine or the person running it.

## 4. Metrics and operations

- `play … --metrics FILE` writes Prometheus text: games by winner; turns; lands
  played; creatures and instants cast; abilities activated; cards drawn and
  discarded; creatures died; damage. Each by player.
- The library counts and formats these from the events. The host writes the file
  and adds the one line it measures itself, the run's duration.
- The host's own messages go to standard error with the time and a run
  identifier: why a run was refused or failed, and progress on a long run.

## 5. What is claimed

New clauses for `goals.md`:

| Claim | Kind |
|---|---|
| Playing through the boundary's calls, choosing with the strategy library, gives the same winner as the proven `game`. | proved |
| Any legal choices finish a game. | proved (it follows from PLAY-2) |
| A view's text depends only on what its player can see. | proved |
| Reading back a view, a move or an event gives what was written. | proved |
| A call that is refused changes nothing. | proved |
| A finished game's record holds its header, every move and every event, in order, and replays to its winner. | proved |
| Each count equals its count over the events of the records added. | proved |
| The same winners come out with and without logging. | tested |
| Records are written whole and in game order; a write failure fails the run. | tested |
| The compiled libraries behave as the Lean code says. | assumed, and tested on the shared games |

G7.2 in `goals.md` now says the hand-off to the writer is "proved against any
writer". No C++ or Python writer can be proved, so it becomes: the record is
proved complete, and writing it is tested.

## 6. Tests

**Unit tests**, each host, with fake libraries and fake files: the loop calls in
order; every status code becomes the right message and exit status; handles are
freed on every path; a failed write; arguments. Coverage is measured from these
alone.

**Integration tests**, each host against the real libraries:

- every call and every status code, including bad text, bad index and a call
  after the game has ended;
- every kind of move and event crosses and replays;
- the shared games give the same winners, and every record replays;
- games on several threads;
- a strategy with the wrong view format is refused;
- the header file names exactly what the libraries export;
- memory and undefined-behaviour checkers on the C adapter and C++ host.

## 7. Stages

Each is its own pull request, and CI does the heavy work.

0. **Trial, thrown away.** Two Lean libraries loaded in one process, passing a
   view as text, the cost per decision, and the check on exported functions. If it fails or is far too slow, I
   bring you other ways to split them before going on.
1. **C++ host.** The chapter in `spec/`, both libraries, the C interface, the new
   host with logging and metrics, and the tests. The old C++ version moves to
   `attic/` once the new host matches it.
2. **Python host,** Python 3.13 or later. Same interface and integration cases;
   its logs must equal the C++ host's byte for byte.
3. **Rust/Verus.** Split into a verified library and an unverified program, check
   that nothing the program calls has unchecked preconditions, and add the log
   and metrics. Its logs for the shared games should equal Lean's, which is a
   check between two independent implementations.

Performance: stage 1 measures the C++ host against the Lean program, and the
limit held in the end-to-end tests is set from that measurement.

## 8. Not in this work

- The rules and strategy audits of a log (G7.3, G7.4). Replay shows a record is
  consistent, not that its moves were legal.
- The rule-by-rule auditor table (G7.7), the SQLite card database (G8) and the
  microservice (G9).
- A log from Haskell or Dafny.
- Running games in parallel (milestone 9).

## 9. What stays trusted

Lean's compiler and runtime; a small hand-written C adapter; the host's file
writing beyond what tests show. Running out of memory inside a library kills the
host. "No business logic in the host" cannot be proved, so the adversary review
checks it.

## Decided

- The old C++ version moves to `attic/` once the new host matches it.
- The library keeps the log. This may be revisited.
- Logging covers G7.2, G7.5, G7.6, G10 and the version part of G7.8; the audits
  are left for later.

#61's latest adversary report asks for changes. This plan assumes they are fixed
there; its first finding, that a move and its events are separate calls, is one
the boundary's `apply` must not repeat.
