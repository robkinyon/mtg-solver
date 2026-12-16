# Dafny implementation

See the [design document](DESIGN.md) for the solver flow, exact counting model,
proof boundaries, and extension points.

The Dafny kernels and proofs live in `src/`. The separate Rust CLI in `cli/`
uses the Rust code generated from these Dafny sources; it does not use the
separate solver in the repository's `rust/` directory.

Each solve starts with a layer of opening-hand states and advances it one turn
at a time. A state and its remaining card counts identify paths that can be
merged by adding their exact weights. A win accounts for every order of the
remaining physical cards, and surviving paths with no draws left count as
exhausted. The native Rust table in `src/frontier_weights.rs` implements the
trusted finite-map contract in `src/FrontierWeights.dfy`. Dafny computes the
keys and weights. The `reference/` modules contain examples and scripted or
explicit deal enumeration used separately from the generated CLI.

From the repository root:

* `./dafny/run.sh verify` verifies all Dafny sources.
* `./dafny/run.sh build` translates the Dafny sources to Rust and compiles the
  CLI.
* `./dafny/run.sh --mountain 12 --mox-ruby 8 --lightning-bolt 20` translates
  and compiles the code, then analyzes the requested deck.

Card counts are named options. Any registered card that is omitted defaults to
zero; options may appear in any order. Use `--black-lotus COUNT` to include
Black Lotus. The solver casts it for zero mana and sacrifices it for three red
mana when it can spend all three on spells in hand or when the extra mana lets
it cast lethal damage. The CLI uses a 7-card opening hand
(clamped to deck size) and 20 opposing life, then analyzes all possible opening
hands and remaining draw orders. Results are exact empirical bucket
probabilities, displayed as percentages rounded to two decimal places.

The workflow requires the Dafny CLI, Z3, and Rust/Cargo. Set `Z3_SOLVER_PATH`
when Z3 is not available in the Dafny VS Code extension directory.
