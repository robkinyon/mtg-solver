# Milestone 1: project setup

Set up a project that later milestones grow into. It builds one program, `mtg`,
that does nothing yet but identify itself.

## Program

- `mtg --version` prints `mtg 0.1.0` and exits 0.
- `mtg --help` prints the usage and exits 0.
- `--help` and `--version` are mutually exclusive. Either order of the pair is
  an error, with the same exit status and streams as an unknown option.
- Every option is named; there are no positional arguments. Later milestones add
  subcommands, which are not arguments in this sense.
- One bad argument fails the whole command line, even beside `--help` or
  `--version`.
- No arguments, an unknown option or a positional argument prints a message
  naming the problem and the usage on standard error, prints nothing on standard
  output, and exits 2.

## Project

- The compiler and every third-party dependency are pinned to exact versions,
  so that a build a year from now uses the same ones.
- Code meant for other projects lives in packages of its own, separate from the
  program. Set up the layout for that; do not create empty packages.
- Use a maintained third-party package for argument parsing and for testing.
  Prefer a package to code of your own wherever one does the job.
- `./check.sh` runs, from a clean checkout, everything CI runs: the build with
  warnings as errors, the tests, and the language's checks below. It fails on
  the first problem.
- Tests include ones that run the built program.
- Line coverage of your own code is measured and reported by `check.sh`, and is
  100%. Say in the README why any line is excluded. A language with no line
  coverage tool measures the finest coverage it has, and the README says what
  that misses.
- `ci.yml` is a GitHub Actions workflow running `check.sh`. It will be moved to
  `.github/workflows/<language>.yml`, with the project in a directory named
  `lean/`, `haskell/`, `cpp/` or `rust-verus/`; write its paths for that place, and have it run
  on pull requests and pushes to `main` that touch the project or `spec/`.
- A short `README.md` gives the commands. `LICENSE` is the MIT license.
- Nothing unused: no code, dependency, setting or comment without a purpose.

## Checks by language

**Lean.** Lake. Warnings are errors. `check.sh` fails on `sorry`, on any axiom
beyond `propext`, `Classical.choice` and `Quot.sound` in any theorem of the
project, and on `native_decide`, `unsafe`, `partial` or `extern`.

**Haskell.** A Cabal project that can hold several packages. `-Wall` and more
where useful, as errors. No partial functions. `hlint` passes. No Liquid Haskell.

**C++.** C++23 with CMake and vcpkg in manifest mode. A broad warning set, as
errors. `clang-tidy` passes. The tests also run under the address and
undefined-behavior sanitizers. No formal verification.

**Rust with Verus.** A Cargo workspace, with the Rust toolchain and the Verus
release pinned. Verus verifies every function that the game's results depend on.
Compiler and `clippy` warnings are errors. `check.sh` fails on `assume`,
`admit`, or a function allowed to loop without a `decreases`. What Verus cannot
check, such as reading arguments and printing, is marked `external` or
`external_body`, kept in the program crate, and listed by name in a file that
`check.sh` compares against the source.

## Record

[audit.md](audit.md) defines game records and two audits of them, from
milestone 3. An audit that refuses a record exits 1; a bad command line still
exits 2.
