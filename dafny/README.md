# Dafny implementation

See the [design document](DESIGN.md) for the solver flow, exact counting model,
proof boundaries, and extension points.

The Dafny modules and proofs live in `src/`. The Rust CLI in `rust-cli/` and the
Go CLI in `golang-cli/` both call a solver generated from those Dafny sources.

Each solve starts with a layer of opening-hand states and advances it one turn
at a time. A state and its remaining card counts identify paths that can be
merged by adding their exact weights. A win accounts for every order of the
remaining physical cards, and surviving paths with no draws left count as
exhausted. The native Rust and Go tables in `src/native_map.rs` and
`src/go/NativeMap/` implement the trusted map contract in `src/NativeMap.dfy`.
Dafny computes the keys and weights. The `reference/` modules contain examples and scripted or
explicit deal enumeration used separately from the generated CLI.

From the repository root:

* `./dafny/run.sh verify` verifies all Dafny sources.
* `./dafny/run.sh build` translates the Dafny sources to Go and builds the
  CLI. Go is the default target.
* `./dafny/run.sh --mountain 12 --mox-ruby 8 --lightning-bolt 20` translates
  and compiles the code, then analyzes the requested deck.
* `./dafny/run.sh --target go build` builds `dafny/build/dafny-cli-go`.
  Use `./dafny/run.sh test` for the Go tests.
* `./dafny/run.sh --target rust all` verifies Dafny and builds the Rust CLI.
  Rust runs and builds use Cargo's optimized release profile. Use
  `./dafny/run.sh --target rust test` for the Rust tests.

CI also runs the same [end-to-end deck fixtures](tests/README.md) against both
compiled CLIs. That document includes local test and performance benchmark commands.

Card counts are named options. Any registered card that is omitted defaults to
zero; options may appear in any order. Use `--black-lotus COUNT` to include
Black Lotus. The solver casts it for zero mana and sacrifices it for three red
mana when it can spend all three on spells in hand or when the extra mana lets
it cast lethal damage. Use `--jackal-pup COUNT` to include Jackal Pup, a 2/1
creature that costs one mana and attacks each turn starting on the turn after
it was cast. The CLI uses a 7-card opening hand
(clamped to deck size) and 20 opposing life, then analyzes all possible opening
hands and remaining draw orders. Percentages normally use two decimal places,
with up to six for small nonzero values. Turns with zero winning deals are omitted.

Use `--lookahead TURNS` to set how many future turns the solver forecasts. The
default is 2. The forecast uses the known hand and battlefield and assumes no
future draws. It can change a play, activation, or decision to pass when the
change moves lethal damage to an earlier turn. Use `--lookahead 0` to run the
default card policy without forecasts.

Use `match` to race two decks and report each deck's win percentage with each
starting player and the equally weighted average. Prefix the card flags
with `--a-` or `--b-`. The solver counts every pair of independently shuffled
decks. Untapped creatures can block, and defenders can cast damaging instants
before combat or in reply to an opposing spell. A player loses on an attempted
draw from an empty library.

```sh
./dafny/run.sh match --a-mountain 8 --a-lightning-bolt 7 --b-mox-ruby 5 --b-jackal-pup 9
```

Match analysis merges equivalent weighted states after each turn and discards
the completed layer. Progress appears on terminal stderr every five seconds
and at layer boundaries. Add `--progress` to show it when stderr is redirected.
The reported weighted-deal coverage is exact before display rounding. The
layer ETA uses states processed per unit of time, since the sizes of future
layers are unknown.

For small matches, `--check-reference` also evaluates the depth-first solver
and checks both seatings' exact win counts. The
[match performance plan](MATCH_PERFORMANCE.md) records the algorithm and
benchmark configurations.

Both targets require Dafny and Z3. The Go target uses `go` and `goimports`
on `PATH`. CI uses Go 1.26 and installs `goimports` with
`go install golang.org/x/tools/cmd/goimports@v0.42.0`. The Rust target uses
Cargo and the utilities selected by its Dafny project file. Set
`Z3_SOLVER_PATH` when Z3 is unavailable in the Dafny VS Code extension directory.
