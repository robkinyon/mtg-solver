# Plan: proven libraries, thin hosts

Built on [#61](https://github.com/robkinyon/mtg-solver/pull/61) and merged after
it; done before milestone 7B. Approved 2027-01-01, with its drafts. Each part moves into
`spec/` with the code that carries it out, and the file is then removed.

**The aim.** All business logic is proven. All external interaction is
unit-tested. The boundary between them is integration-tested.

## 1. Who does what

| Part | Does | Checked by |
|---|---|---|
| Rules library (Lean) | reads card and deck text; shuffles; holds the game; makes the offer of view and legal moves; applies a move; records the game; counts for metrics; replays a record | proofs |
| Strategy library (Lean), one per strategy | from an offer, picks one of its moves | proofs |
| Host (C++, then Python) | arguments, files, output, the clock, error messages, and the game loop | unit tests with fake libraries |
| Boundary | a C interface that carries only numbers, text and handles | integration tests against the real libraries |

A host holds no rule and no strategy. Its loop is: ask the rules for the view
and moves as an offer, ask the strategy to pick, tell the rules, until there is a winner.

## 2. The boundary, log and metrics

The calls, handles, log, metrics and host behaviour are in
[spec-draft/boundary.md](spec-draft/boundary.md), and the claims in
[spec-draft/claims.md](spec-draft/claims.md).

#61 produces events. It writes no log and no metric. **The library builds the
log, not the host:** `apply` adds to the game's record in the same step that
changes the game, so a host cannot drop, repeat or reorder an event. A game that
crashes leaves no record.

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

## 3. Tests

**Unit tests**, each host, with fake libraries and fake files: the loop calls in
order; every status code becomes the right message and exit status; handles are
freed on every path; a failed write; arguments. Coverage is measured from these
alone.

**Integration tests**, each host against the real libraries:

- every call and every status code, including a bad record, bad index and a call
  after the game has ended;
- every kind of move and event crosses and replays;
- the shared games give the same winners, and every record replays;
- games on several threads;
- a strategy with the wrong fingerprint is refused;
- the header file names exactly what the libraries export;
- memory and undefined-behaviour checkers on the C adapter and C++ host.

## 4. Stages

Each is its own pull request, and CI does the heavy work.

0. **Trial.** Done; results below.
1. **C++ host.** The chapter in `spec/`, both libraries, the C interface, the new
   host with logging and metrics, and the tests. The old C++ version moves to
   `attic/` once the new host matches it.
2. **Python host,** Python 3.13 or later. Same interface and integration cases;
   its logs must equal the C++ host's byte for byte.
3. **Rust/Verus.** Split into a verified library and an unverified program, check
   that nothing the program calls has unchecked preconditions, and add the log
   and metrics. Its logs for the shared games should equal Lean's, which is a
   check between two independent implementations.

4. **Dafny,** as below.

Performance: stage 1 measures the C++ host against the Lean program, and the
limit held in the end-to-end tests is set from that measurement.

## 5. Trial results

Outside the repository, in `mtg-bakeoff/ffi-trial`: two Lean libraries, a shared
handle table, and C++ and Python hosts.

- **Every shared game matched,** from C++ on one and two threads and from Python
  3.13, normal and free-threaded.
- **Cost:** passing a view as a handle took 18 to 25 s for all games, against 10
  to 16 s inside Lean and 81 to 100 s as JSON. With the handle table, two
  threads took 14 s.
- **Refusals** behaved: bad input, bad move, made-up, closed and reused numbers,
  wrong kind, and a strategy library with another fingerprint. Four threads
  moving 400 games had about 49,000 calls refused as busy and none failing
  otherwise.
- **Memory** stayed at 127 MB over five runs of all games. The address checker
  found 264 bytes never freed, from Lean's own start-up.
- **The export check** rejected three planted preconditions, which Lean itself
  exported without complaint.
- **Open: the thread checker** reported races inside Lean's library while several
  threads read the card file at once, and none in the adapter. It cannot see
  inside Lean's memory allocator, so these are probably false, but that is not
  shown. Reading the card file once, as the draft now says, removes the case;
  stage 1 must run the checker again.

Not tried: events, logging, metrics, tallies, Python with the checkers.

Bulk sampling can go on using the Lean program, which needs no boundary.

## 6. Dafny

Dafny compiles into the Go or Rust program that calls it, so its boundary is a
set of Dafny methods, not a C interface. The same rules apply.

**Stays native:** `NativeMap`, `ParallelMap` and `Shuffle`, which Dafny calls for
performance. What is assumed of each is listed and tested against both the Go and
Rust code.

**Moves into Dafny,** out of both command lines (`golang-cli`, `rust-cli`):

- the opening hand and starting life;
- reading card, deck and strategy files, from their text;
- confidence intervals and the number of games to play;
- best-of odds, paired comparison, per-turn estimates, merging shards, and
  rounding of reported bounds;
- the approximation experiment, unless it is retired.

**Stays in the host:** arguments, files, the clock, memory measurement, progress
and printing.

**Boundary:** one module is the only one a host may import, none of its methods
has a `requires`, and a check enforces both.

**Order:** preconditions first, then the constants, file reading, and the
statistics. Each is a pull request, with Dafny verified in CI.

**Statistics: Go proposes, Dafny checks.** Go keeps finding each limit in
floating point; Dafny checks it with whole numbers rounded upward, and prints
only a limit it accepted. A trial, unproved, told a correct limit from one off by
a ten-millionth:

| Games in a seating | One check, rounded | One check, exact |
|---|---|---|
| 1,000 to 15,000 | about 0.1 s | up to 1.7 s |
| 150,000 | 0.8 s | not run |
| 1,500,000 | 5.5 s | not run |

A report needs a few checks, small beside playing that many games. Still to do is
the proof that the rounded check never accepts a wrong limit.

Dafny gets no log or metrics here, since it produces no events.

## 7. Not in this work

- The rules and strategy audits of a log (G7.3, G7.4). Replay shows a record is
  consistent, not that its moves were legal.
- The rule-by-rule auditor table (G7.7), the SQLite card database (G8) and the
  microservice (G9).
- A log from Haskell or Dafny.
- Running games in parallel (milestone 9).

## 8. What stays trusted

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
