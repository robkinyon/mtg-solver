# mtg, the Lean version

Estimates Magic: The Gathering matchups by playing sampled games. So far it
shuffles decks and plays games between decks of lands, creatures and instants,
with combat and the stack. The specification is in `spec/`.

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version named in `lean-toolchain`, and for coverage `gcc` with `gcov`, on x86-64
Linux.

On a laptop or shared host, run these as `../tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../AGENTS.md)).

```sh
lake build                     # build .lake/build/bin/mtg
lake exe mtg --help            # run it
lake exe mtg shuffle --cards 3,2,2 --seed 42 --stream 7
lake exe mtg play --cards spec/vectors/cards.toml --deck-a "Test Jackal=20,Mountain=20" \
  --deck-b "Grizzly Bears=18,Forest=22" --seed 42 --games 40
lake test                      # build and test it
(cd packages/seeded-shuffle && lake test)   # test a package alone
(cd packages/turn-game && lake test)
./check.sh                     # everything CI runs
```

## Layout

`Main.lean` and `Mtg/` are the program. What a person reviews: the cards and
their file (`Cards.lean`, and the reading of its TOML in `Toml.lean`), the decks (`Deck.lean`), the rules (`Turn.lean`), the
strategy's choice among the legal moves (`Strategy.lean`), a game
(`Game.lean`), the statements of
the clauses of `spec/goals.md` (`Spec.lean`) and the turn-game layer
(`packages/turn-game/TurnGame.lean`). The proofs are in `Guarantees.lean` and
the files it rests on (`Payment.lean`, `TurnLemmas.lean`, `StepLemmas.lean`,
`Invariant.lean`, `CardLemmas.lean`, `ManaLemmas.lean`). Code meant for other projects goes in a
Lake package of its own under `packages/<name>/`, which the program requires by
path:

- `packages/seeded-shuffle`: the random number generator and the shuffle of a
  list of anything, with their proofs and tests.
- `packages/turn-game`: the layer for two-player turn games, which knows nothing
  of cards. A game gives its state, legal moves, moves' effects, what a player
  sees and a count that shows it ends; `Game.play` plays it out between two
  strategies. Its tests use a game of taking from a pile.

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
| DECK-1 to 3, GAME-1 to 3, SAMPLE-1, PLAY-1 to 3, CARDS-1 to 3, MANA-1 to 4, TURN-1 to 7, COMBAT-1 to 3, SPELL-1 to 4, HOLD-1 | proved clause by clause: each clause `X-n.m` of `spec/goals.md` is `Spec.X_n_m`, proved by `x_n_m` in `Guarantees.lean` |

The proofs cover the program's own code and packages, not the dependencies.

## Checks

`check.sh` fails on the first of:

- the words `sorry`, `native_decide`, `unsafe`, `partial` or `extern` in a Lean
  file, comments included;
- a toolchain that differs between the program and a package;
- a panicking accessor (such as `xs[i]!` or `get!`) or `panic` in the program or
  packages;
- a guarantee of a finished milestone that no source names;
- a clause of a finished milestone without its statement and a proof of exactly
  that statement;
- a build warning;
- a failing test;
- a constant of the program, packages or tests that depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound` (`scripts/Audit.lean`);
- a definition of the program or a package that no test executes
  (`scripts/coverage.sh`).

## Coverage

Lean has no line coverage: its compiler keeps no source positions in the code it
generates. What is measured instead is function coverage. `scripts/coverage.sh`
compiles the C that Lean generates for the program and its packages with gcov,
runs the tests linked against that build and running that build of the program,
and requires every definition to be executed, in at least one of the copies the
compiler makes of it. **A branch
that no test takes, inside a function that some test enters, goes unnoticed.**
Line coverage of that C is no substitute, since it has error and memory-reuse
branches that no input reaches.

Left out of the measurement:

- `Tests.lean` and `scripts/`: they do the checking and are not part of the
  program;
- copies of library functions, match splitters, the eliminators of inductive
  types and the wrappers `deriving DecidableEq` adds: the compiler makes them,
  and they have no source of ours.

## Dependencies

Pinned to commits in `lakefile.toml` and `lake-manifest.json`.

- [lean4-cli](https://github.com/leanprover/lean4-cli): argument parsing.
- [LSpec](https://github.com/argumentcomputer/LSpec): testing.
