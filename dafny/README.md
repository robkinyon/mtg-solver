# Dafny implementation

The Dafny kernels and proofs live in `src/`. The separate Rust CLI in `cli/`
uses the Rust code generated from these Dafny sources; it does not use the
separate solver in the repository's `rust/` directory.

From the repository root:

* `./dafny/run.sh verify` verifies all Dafny sources.
* `./dafny/run.sh build` translates the Dafny sources to Rust and compiles the
  CLI.
* `./dafny/run.sh run 2 1` translates and compiles the code, then analyzes the
  full Mountain/Bolt deck with two Mountains and one Bolt.

The CLI takes exactly two arguments: the number of Mountains and number of
Bolts. It uses a 7-card opening hand (clamped to deck size) and 20 opposing life,
then analyzes all possible opening hands and remaining draw orders. Results
are exact empirical bucket probabilities printed as numerator/denominator.

The workflow requires the Dafny CLI, Z3, and Rust/Cargo. Set `Z3_SOLVER_PATH`
when Z3 is not available in the Dafny VS Code extension directory.
