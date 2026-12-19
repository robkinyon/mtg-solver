# End-to-end deck regressions

The JSON fixtures record the CLI arguments and expected stdout for decks used
in earlier correctness and performance checks. Both compiled backends run the
same cases. Every case checks the exit status, empty stderr, and the complete
report, including the deal denominator and every displayed percentage.

Run the CI suite from the repository root after building the corresponding
target.

```sh
./dafny/run.sh --target go build
python3 dafny/tests/e2e.py dafny/build/dafny-cli-go --check-reference --timeout 120
./dafny/run.sh --target rust build
python3 dafny/tests/e2e.py dafny/build/cli-target/release/dafny-cli --check-reference --timeout 120
```

The fixtures under `fixtures/` were checked against both production targets.
The single-deck cases include Mountain/Bolt versus Mox/Bolt, artifact mana,
creature attacks, lookahead horizons, exhaustion, and probabilities displayed
with up to six decimal places. The two-deck cases include the seven smaller
Mountain/Pup configurations used to validate the forward-counter prototype,
along with other mixed-card and interaction cases.

Pass a specific fixture file after the binary to run a subset, or select
individual named cases with repeatable `--case` options. Each case has a
60-second timeout by default. `--check-reference` compares the exact four win
counts against the depth-first solver for every match case.

## Performance regression

The 40-card Mountain/Pup matchup in `performance.json` uses the expected
report from the exact prototype described in [the performance plan](../MATCH_PERFORMANCE.md).
The depth-first reference has yet to complete this benchmark. The forward
solver now completes it on both targets, so CI evaluates the fixture
separately with a 120-second timeout and without the reference comparison.

```sh
python3 dafny/tests/e2e.py dafny/build/cli-target/release/dafny-cli \
  dafny/tests/performance.json --progress --timeout 120
```

The earlier 60-card matchup below is also a performance
benchmark. Its final win percentages are still unknown, so a correctness
fixture needs a completed reference run.

```sh
./dafny/run.sh --target rust match \
  --a-black-lotus 18 --a-jackal-pup 42 \
  --b-black-lotus 18 --b-lightning-bolt 42
```
