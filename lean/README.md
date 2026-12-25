# mtg, the Lean version

Estimates Magic: The Gathering matchups by playing sampled games. So far it only
identifies itself. The specification is in `spec/`.

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version named in `lean-toolchain`, and for coverage `gcc` with `gcov`, on x86-64
Linux.

```sh
lake build                     # build .lake/build/bin/mtg
lake exe mtg --help            # run it
lake test                      # build and test it
./check.sh                     # everything CI runs
```

## Layout

`Main.lean` and `Mtg/` are the program. Code meant for other projects goes in a
Lake package of its own under `packages/<name>/`, which the program requires by
path. There is none yet. When there is, `check.sh` has to audit and cover its
modules too.

## Checks

`check.sh` fails on the first of:

- the words `sorry`, `native_decide`, `unsafe`, `partial` or `extern` in a Lean
  file, comments included;
- a build warning;
- a failing test;
- a constant of the program or tests that depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound` (`scripts/Audit.lean`);
- a function of the program that the tests never execute (`scripts/coverage.sh`).

## Coverage

Lean has no line coverage: its compiler keeps no source positions in the code it
generates. What is measured instead is function coverage. `scripts/coverage.sh`
compiles the C that Lean generates for the program with gcov, runs the tests
against that build, and requires every function in it to be executed. **A branch
that no test takes, inside a function that some test enters, goes unnoticed.**
Line coverage of that C is no substitute, since it has error and memory-reuse
branches that no input reaches.

Left out of the measurement:

- `Tests.lean` and `scripts/`: they do the checking and are not part of the
  program;
- `___boxed` wrappers and `_spec_` copies of library functions: the compiler
  makes them, and they have no source of ours.

## Dependencies

Pinned to commits in `lakefile.toml` and `lake-manifest.json`.

- [lean4-cli](https://github.com/leanprover/lean4-cli): argument parsing.
- [LSpec](https://github.com/argumentcomputer/LSpec): testing.
