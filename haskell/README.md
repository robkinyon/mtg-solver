# mtg (Haskell)

Estimates Magic: The Gathering matchups by playing sampled games. So far the
program only identifies itself. The specification is in [spec/](spec/).

## Commands

Needs GHC 9.12.5 and cabal 3.16 (`ghcup install ghc 9.12.5`), and `cabal update`
once.

```sh
cabal build all              # build, with warnings as errors
cabal test all               # run the tests
cabal run mtg -- --version   # run the program
./check.sh                   # everything CI runs (x86-64 Linux)
```

To change dependencies, edit the `.cabal` file, delete `cabal.project.freeze`,
run `cabal update` and then `cabal freeze`.

## Layout

`mtg/` is the program. Code meant for other projects gets a package in a
directory beside it, which `cabal.project` picks up by itself.

## Checks

- `-Wall` and further warnings, all errors.
- hlint, pinned and fetched by `check.sh`. `.hlint.yaml` also forbids the
  partial functions of the standard libraries.
- Line coverage is measured with GHC's HPC, which is finer than lines: it counts
  expressions, alternatives, guards and declarations, and `check.sh` requires
  100% of each. No code of the program is excluded. The tests' own modules are
  not measured.
