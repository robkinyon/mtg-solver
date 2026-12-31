# End-to-end deck regressions

The JSON fixtures record the CLI arguments and expected stdout for decks used
in earlier correctness and performance checks. Both compiled backends run the
same cases. Every case checks the exit status, empty stderr, and the complete
report, including the deal denominator and every displayed percentage.

Run the CI suite from the repository root after building the corresponding
target.

On a laptop or shared host, run these as `tools/capped COMMAND`, so that nothing is
ever OOM-killed (see [AGENTS.md](../../AGENTS.md)).

```sh
./dafny/run.sh --target go build
python3 dafny/tests/e2e.py dafny/build/dafny-cli-go --exact-counts --timeout 360
./dafny/run.sh --target rust build
python3 dafny/tests/e2e.py dafny/build/cli-target/release/dafny-cli --exact-counts --timeout 360
```

The reusable decklists are in the repository-level [decks directory](../../decks/). The fixtures under `fixtures/` were checked against both production targets.
The single-deck cases include Mountain/Bolt versus Mox/Bolt, artifact mana,
creature attacks, lookahead horizons, exhaustion, and probabilities displayed
with up to six decimal places. The two-deck cases include the seven smaller
Mountain/Pup configurations used to validate the forward-counter prototype,
along with other mixed-card and interaction cases.
Both input modes are exercised with plain and sectioned text deck lists.

Pass a specific fixture file after the binary to run a subset, or select
individual named cases with repeatable `--case` options. Each case has a
60-second timeout by default. `--exact-counts` compares the raw integer
results to frozen pre-refactoring counts. Use `--check-reference` on selected
small match cases or `--check-goldfish-reference` on selected small goldfish
cases to compare the independent depth-first recurrence. The reference
solver shares the merged opening deal with the production solver but has no
memoization or merging of game states, so these checks are deliberately
bounded. See [performance equivalence](../PERFORMANCE_EQUIVALENCE.md) for the
proof contracts and baseline identity.
Use `--progress` to verify progress reporting for single-deck and match cases.

The `goldfish-performance.json` fixtures record six-card-type decks of 20 and
40 cards, including the 40-card deck with default and zero lookahead. The
expected reports were captured from the serial solver before parallelization.
Run them with different CPU and memory limits using the same runner, for example:

```sh
python3 dafny/tests/e2e.py dafny/build/dafny-cli-go dafny/tests/goldfish-performance.json --num-cpus 1 --max-ram 4G --timeout 600
```

The following historical measurements predate the explicit tap-ability and temporary-modifier model.
On a host with four available logical CPUs, the 20-card fixture took 12.21
seconds in the original Go solver and 6.75 seconds in the original Rust
solver. With parallel scheduling, Go took about 8.5 seconds and Rust 6.13
seconds using all available CPUs. The corresponding one-CPU runs took about
18.7 and 12.9 seconds. These measurements used the same deck report and were
run without concurrent verification or test processes.

A separate run of the same fixture with explicit CPU-affinity limits measured
the marginal timing changes on the four-CPU host:

| Available CPUs | Go | Rust |
| ---: | ---: | ---: |
| 1 | 22.89 s | 15.86 s |
| 2 | 12.13 s | 9.29 s |
| 3 | 11.40 s | 8.27 s |
| 4 | 10.52 s | 7.62 s |

Four available CPUs gave about 2.18 times the one-CPU throughput in Go and
2.08 times in Rust. The elapsed times vary between runs, so these measurements
are specific to this workload and host.

The 40-card fixture produced the following exact reports using all four
available CPUs and `--max-ram 4G`.

| Lookahead | Go | Rust |
| ---: | ---: | ---: |
| 0 | 50.88 s | 41.30 s |
| 2 | 192.52 s | 137.60 s |

The original serial Rust solver took 148.48 seconds at horizon two. Across
the two capped runs, peak resident memory was about 339 MiB in Go and 126 MiB
in Rust. At horizon two the deck reaches 80,934 distinct pending states in
one layer and 760,167 across its 26 layers. The turn-four win probability changes from
29.01% at horizon zero to 42.41% at horizon two.

## Performance regression

The 40-card Mountain/Pup matchup in `performance.json` uses the expected
report from the [standalone Python solver](../../attic/python/README.md).
The depth-first reference has yet to complete this benchmark. CI evaluates
the fixture separately with a 600-second timeout and without the reference
comparison. The longer budget accommodates the shared match engine after
removing the specialized land-and-creature transition.

Before implementing Jackal Pup's damage-to-controller trigger, the shared
engines reproduced the former expected report in 566.2 seconds in Go and
267.4 seconds in Rust. Those runs overlapped with verification or other tests.
The updated standalone Python reference gives deck A 57.25% wins and deck B
42.75% using the damage trigger. Both compiled Dafny targets agree with the
updated fixture, completing it in 24.7 seconds in Go and 11.6 seconds in
Rust while other tests were running.

```sh
python3 dafny/tests/e2e.py dafny/build/cli-target/release/dafny-cli \
  dafny/tests/performance.json --progress --timeout 600
```

The earlier 60-card matchup below is also a performance
benchmark. Its final win percentages are still unknown, so a correctness
fixture needs a completed reference run.

```sh
./dafny/run.sh --target rust match \
  --deck-a decks/lotus-18-pup-42.txt --deck-b decks/lotus-18-bolt-42.txt
```


### 40-card benchmark history before adding Jackal Pup's damage trigger

All three implementations previously reported 74.14% wins for deck A and 25.86% for deck B.
The former specialized Dafny solver processed 3,618,990 states across 136 turn layers,
with a peak of 79,109 states. Before the native weighted-map work, the
sequential E2E benchmark measured the following times and peak RSS on the
development machine.

| Implementation | Elapsed | Peak RSS |
| --- | ---: | ---: |
| Python | 7.2 s | 66 MiB |
| Dafny to Rust (release) | 20.9 s | 69 MiB |
| Dafny to Go | 19.4 s | 160 MiB |

The Dafny measurements include match progress reporting. The former
full-state forward implementation had not finished within 120 seconds
in Rust or 180 seconds in Go. Compact ordinary states with arbitrary-precision
state fields took approximately 100 and 90 seconds respectively during
concurrent verification runs.

The native weighted-map investigation reran the same fixture serially on
prebuilt binaries, with progress enabled and without a concurrent build.

| Storage | Go elapsed | Rust elapsed | Go peak RSS | Rust peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Map and linked pending keys | 20.2 s | 21.1 s | 151 MiB | 69 MiB |
| Dense weighted entries with index removal | 10.2 s | 9.9 s | 79 MiB | 44 MiB |
| Dense weighted entries with the index released during draining | 9.9 s | 9.0 s | 69 MiB | 40 MiB |

All runs matched the expected report. Both the single-deck and match solvers
use the final storage implementation. The exact-count reference comparisons
and native adapter tests also passed.

The same clean sequential comparison also exercised three general-solver
fixtures with the expected reports. `bolt_mixed` and `bolt_vs_pup` use the
default lookahead of 2, while `all_cards` uses lookahead 0. The 40-card
Mountain/Pup performance fixture uses lookahead 0 throughout its history.

| E2E fixture | Go before → after | Rust before → after |
| --- | ---: | ---: |
| `bolt_mixed` (single deck) | 0.303 → 0.272 s | 0.230 → 0.219 s |
| `bolt_vs_pup` | 1.046 → 0.901 s | 0.706 → 0.690 s |
| `all_cards` | 13.237 → 11.365 s | 9.935 → 7.801 s |

### Historical lookahead comparison

These measurements precede the creature-first policy, the removal of the
specialized transition and Jackal Pup's damage-to-controller trigger. The following end-to-end fixtures were run sequentially on the prebuilt
Go and Rust release CLIs, without the depth-first reference comparison or
match progress reporting. Each row gives elapsed seconds for lookahead
0, 1 and 2 respectively, and deck A's average win percentage across both
seatings. The new small-match fixtures were also checked against the
depth-first reference on both targets.

| Match (card counts per deck) | Go seconds (0 / 1 / 2) | Rust seconds (0 / 1 / 2) | A wins (0 / 1 / 2) |
| --- | ---: | ---: | ---: |
| 4 Mountain + 8 Pup vs 5 Mountain + 7 Pup | 0.007 / 0.128 / 0.141 | 0.003 / 0.080 / 0.103 | 50.00% / 50.00% / 50.00% |
| 3 Lotus + 9 Pup vs 3 Lotus + 9 Bolt | 0.067 / 0.247 / 0.339 | 0.042 / 0.187 / 0.242 | 89.73% / 91.37% / 92.18% |
| 8 Mountain + 7 Bolt vs 5 Mox Ruby + 9 Pup | 0.377 / 1.098 / 1.359 | 0.238 / 0.799 / 0.912 | 26.11% / 26.11% / 26.11% |

The timing cost of a positive horizon includes repeated planning at each
decision and additional forecast turns. For Mountain/Pup-only matches it
also disabled the former specialized transition. The 40-card fixture
completed at horizon zero on this test run with progress reporting enabled.
For the positive horizons, temporary copies of the performance fixture
changed the lookahead argument and were given a 60-second limit. Neither
target finished either run, so the full runtimes and final reports remain
unmeasured. The table records the last reported turn layer of the first
seating in each timed-out run.

| Lookahead | Go | Rust |
| ---: | ---: | ---: |
| 0 | 15.099 s | 10.475 s |
| 1 | >60 s (layer 25) | >60 s (layer 29) |
| 2 | >60 s (layer 23) | >60 s (layer 26) |

The earlier historical measurements above used horizon zero and were taken
at a different time.

The figures show exact deal counting under three different deterministic
policies, each applied to both decks. Equal displayed percentages need not
imply identical exact counts or identical actions. The planner evaluates
passive-opponent forecasts, so a higher horizon has no general guarantee of
improving matchup play.
See [matchup play style](../PLAY_STYLE.md) for forecast semantics.

The single-deck `pup_lotus_zero`, `pup_lotus_one` and `pup_lotus_two`
fixtures demonstrate the effect of seeing further ahead. With two Black
Lotuses and seven Jackal Pups, horizons 0 and 1 both exhaust every deal
without a kill. Horizon 2 kills on turn 3 in 58.33% of deals. All three
settings complete these small fixtures in less than 0.01 seconds on either
target.

After the creature-first policy change, before Jackal Pup's damage trigger, the `all_cards` fixture reported an
average of 48.63% wins for deck A and 51.37% for deck B. Both compiled targets
agree with the depth-first reference on the four exact win counts.

With the damage trigger enabled, `all_cards` reports 48.74% wins for deck A
and 51.26% for deck B. The new `fanatic_vs_pup` fixture exercises both card
behaviors in a matchup. The `fanatic_mox` fixtures exercise the sacrifice
ability with zero and default lookahead, using an independent enumeration of
all 95,040 physical deals to establish the expected turn distribution.
The `wardriver_flunkies_mox` fixtures use an independent enumeration of the
same number of physical deals to check battle cry and companion requirements
in single-deck play with zero and default lookahead. `wardriver_flunkies_vs_pup`
exercises them in a matchup.

### Generated-code investigation

In an earlier CPU profile, arbitrary-precision integer operations accounted
for roughly 16% of sampled time, including 8.5% for multiplication. The generated Rust runtime also
allocates a new reference-counted big integer for additions and multiplications.
A native multiply-and-accumulate weight operation is a candidate for
reducing intermediate allocations while keeping exact weights.

On the mixed-card `all_cards` fixture, garbage-collector background marking
accounted for about 40% of sampled CPU time. Generated integer operations
accounted for about 18%, and the deck-size/count-sum path accounted for about
6%. The generated `HasReply` quantifier consumed about 7%. A native exact
sequence sum could avoid intermediate sequence and fold operations in the
general engine. Replacing the compiled reply quantifier with a short-circuit
catalog scan is a Dafny-level opportunity. The profile was captured through
the E2E runner while verification was running, before the creature-first policy.
