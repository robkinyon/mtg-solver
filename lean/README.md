# mtg, the Lean version

Estimates Magic: The Gathering matchups by playing sampled games. So far it
shuffles decks and plays games between decks of creatures that cost nothing. The specification is in `spec/`.

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version named in `lean-toolchain`, and for coverage `gcc` with `gcov`, on x86-64
Linux.

```sh
lake build                     # build .lake/build/bin/mtg
lake exe mtg --help            # run it
lake exe mtg shuffle --cards 3,2,2 --seed 42 --stream 7
lake exe mtg play --deck-a 3=10,1=5,0=25 --deck-b 2=17,0=23 --seed 42 --games 40
lake test                      # build and test it
(cd packages/seeded-shuffle && lake test)   # test the package alone
./check.sh                     # everything CI runs
```

## Layout

`Main.lean` and `Mtg/` are the program: the decks in `Deck.lean`, the game's
rules and their proofs in `Game.lean`, and the command line in the rest. Code meant for other projects goes in a
Lake package of its own under `packages/<name>/`, which the program requires by
path:

- `packages/seeded-shuffle`: the random number generator and the shuffle of a
  list of anything, with their proofs and tests.

## Guarantees

The guarantees of `spec/guarantees.md` are named where they are shown.

| ID | How |
|---|---|
| SAFE-1 | every index carries a proof; `check.sh` rejects the accessors that panic |
| SAFE-2 | Lean accepts no function without a termination proof unless it is marked `partial`, which `check.sh` rejects; the rejection loop's proof is in `Random.lean` |
| SHUFFLE-1 | proved: `shuffle_perm` |
| SHUFFLE-2 | by the type of `shuffle`: a Lean function depends only on its arguments |
| SHUFFLE-3 | proved: `every_ordering_once`, `shuffle_eq_swapAll` and `accept_unbiased` |
| SHUFFLE-4 | proved: `shuffle_map` |
| DECK-1 | proved: `State.fromLibrary_removes` for the library, `State.draw_takes` for the hand |
| GAME-1 | proved: `State.turn_alternates`, `play_opening` and `play_later`; only `State.start` makes an opening state |
| GAME-2 | proved: `play_empty` |
| GAME-3 | `play` is a total function into the two sides, with its termination proof; stated in `game_one_winner` |
| SAMPLE-1 | by the type of `game`; proved: `winners_game`, `Deck.ofEntries?_perm` and `Deck.ofTexts?_perm` |

The proofs cover the program's own code and packages, not the dependencies.

## Checks

`check.sh` fails on the first of:

- the words `sorry`, `native_decide`, `unsafe`, `partial` or `extern` in a Lean
  file, comments included;
- a toolchain that differs between the program and the package;
- a panicking accessor (such as `xs[i]!` or `get!`) or `panic` in the program or
  package;
- a guarantee of a finished milestone that no source names;
- a build warning;
- a failing test;
- a constant of the program, package or tests that depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound` (`scripts/Audit.lean`);
- a definition of the program or package that the program's tests never execute
  (`scripts/coverage.sh`).

## Coverage

Lean has no line coverage: its compiler keeps no source positions in the code it
generates. What is measured instead is function coverage. `scripts/coverage.sh`
compiles the C that Lean generates for the program and its packages with gcov,
runs the program's tests against that build, and requires every definition to be
executed, in at least one of the copies the compiler makes of it. **A branch
that no test takes, inside a function that some test enters, goes unnoticed.**
Line coverage of that C is no substitute, since it has error and memory-reuse
branches that no input reaches.

Left out of the measurement:

- `Tests.lean` and `scripts/`: they do the checking and are not part of the
  program;
- copies of library functions, match splitters and the eliminators of inductive
  types: the compiler makes them, and they have no source of ours.

## Dependencies

Pinned to commits in `lakefile.toml` and `lake-manifest.json`.

- [lean4-cli](https://github.com/leanprover/lean4-cli): argument parsing.
- [LSpec](https://github.com/argumentcomputer/LSpec): testing.
