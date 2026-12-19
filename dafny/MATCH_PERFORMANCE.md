# Exact two-deck match performance plan

## Baseline

Use this matchup as the primary benchmark.

```sh
./dafny/run.sh --target rust match --lookahead 0 \
  --a-mountain 12 --a-jackal-pup 28 --b-mountain 14 --b-jackal-pup 26
```

The current solver evaluates opening pairs depth first and memoizes each full
match state's suffix counts. In separate 12-second probes, both the optimized
Rust CLI and the Go CLI were still processing the first of 64 opening pairs
for the first seating. The weighted-deal percentage measures how much outcome
probability has been accounted for. Branches can represent very different
numbers of deals per unit of compute, especially early in a depth-first traversal.

A temporary Python prototype specialized to lands and one creature type used
compact states and merged weighted paths after each turn. It completed both
seatings of the 40-card matchup in about six seconds, expanding about 3.6 million
states across both seatings with a peak frontier of about 79,000 states. Its
four exact win counts agreed with the current solver on seven smaller fixtures.
The prototype is now available as the [standalone Python solver](../python/README.md).
For the 40-card matchup the prototype reported the following percentages.

| Seating | A wins | B wins |
| --- | ---: | ---: |
| A on the play | 70.71% | 29.29% |
| B on the play | 77.57% | 22.43% |
| Equal-weight average | 74.14% | 25.86% |

The prototype time is a benchmark for the approach. The production solver also
supports other card interactions and lookahead, so measure those configurations
independently.

## 1. Add a forward match counter in Dafny

Work on a separate branch. Keep the depth-first counter as a reference for
small matches during the transition. Reuse `OpeningPlayers`, the exact
combinatorics tables, and `TakeMatchTurn`. The existing turn method owns all
card, combat, and timing decisions.

1. For each seating, seed the first frontier with all opening pairs, weighted
   by the product of the two opening multiplicities. Mark the first turn as
   skipping its draw.
2. Expand each distinct state in the current frontier once. A draw branch
   multiplies the prefix weight by the number of available copies. A skipped
   or failed draw keeps the prefix weight.
3. Credit each terminal branch with its prefix weight times the product of the
   remaining library factorials. Add each continuing branch's prefix weight to
   the next frontier entry for its resulting state.
4. Drop the completed frontier before processing the next layer. Repeat until
   both seatings are resolved. Keep all weights as exact integers.

Prove that terminal win mass plus pending mass equals the initial seating
mass. Pending mass is each frontier weight times the product of the two
remaining library factorials, summed across the layer. Reuse the existing
completion-mass and draw-weight lemmas where they apply. At completion, each
seating must still have the same denominator as `DeckMatchMass`.

## 2. Reduce state and transition costs

Start with full-state keys to establish a correctness baseline. Measure
frontier size, transitions per second, memory use, and wall time before
changing the representation. Then test compact keys with exact equality.
Begin with fields that are determined by the layer or reset before any
transition can observe them. For example, the next active player's old tapped
creature counts are ignored on that player's turn. Preserve the defender's
tapped counts for blocking. Keep mana available for instant replies wherever
the rules permit those replies.

For each field dropped or normalized, establish that states with the same key
produce the same winner or equivalent successor for each possible draw under
the selected policy. Use card capabilities and rule checks for any conditional
optimization, and retain the full key where those conditions do not hold.
Keep card names and card behavior in the catalog. If profiling still shows
hashing or allocation costs after state reduction, benchmark a packed key or
native table behind the existing map contract on both backends.

## 3. Validate, benchmark, and update progress

- Compare all four exact win counts and both seating denominators against the
  depth-first reference. Cover asymmetric decks, empty libraries, skipped
  draws, blocking and tapped creatures, instant replies, artifact mana, and
  both zero and nonzero lookahead.
- Run Dafny verification and both CLI suites. Benchmark prebuilt Go and
  release Rust binaries so translation and compilation are outside the timing.
  Record elapsed time, peak memory, and state counts for the 40-card benchmark
  and for a matrix of smaller mixed-card matchups. Aim for tens of seconds or
  less on the 40-card case and investigate any material regression before
  switching the default solver.
- Keep exact weighted-deal coverage in progress output. Also report the
  seating, current turn, and states processed out of the current frontier.
  Use observed throughput for a current-layer ETA. Future layer sizes are
  unknown until generated, so keep the full-run ETA unknown when no reliable
  estimate is available.

## Implementation results

The forward counter now uses one hash table and list of pending keys per turn
layer. It accounts for all terminal suffix orders and verifies conservation
of the exact deal mass while draining each layer. The same table contract is
used by the general and ordinary transitions.

General keys omit the next active player's expired mana and tapped counts.
The ordinary transition is selected for zero-lookahead matches containing
one mana-producing land type and one vanilla creature type. The card
catalog declares and verifies the ordinary behavior contracts. The solver
uses scalar counts for those two types, including the defending player's
tapped creatures, and infers the library's creature count from the layer
size and land count. Since the card rules do not observe turn numbers or
unused mana in this configuration, those fields are omitted. Card counts
and statistics within the 32-bit bound use native 64-bit arithmetic with
proved overflow bounds. Other configurations use the general key and turn
engine.

The 40-card E2E fixture completed with the expected report for both targets.
Each processed 3,618,990 states in 136 turn layers across the two seatings.
The largest layer contained 79,109 states. These measurements include
progress reporting on prebuilt binaries. Other verification processes were
running during portions of the measurements, so the elapsed times are
indicative rather than controlled benchmarks.

| Representation | Rust elapsed | Go elapsed | Rust peak RSS | Go peak RSS |
| --- | ---: | ---: | ---: | ---: |
| Full-state forward | >120 s | >180 s | — | — |
| Compact ordinary scalar, arbitrary-precision state fields | 100 s | 90 s | 159 MiB | 337 MiB |
| Bounded native ordinary state fields | 21–34 s | 34–46 s | 69 MiB | 165–169 MiB |

The standalone Python solver also completed the same E2E fixture in 14–16
seconds during these concurrent verification and build runs.

A subsequent sequential benchmark using the final prebuilt binaries, with
no concurrent verification or build jobs, produced these results.

| Implementation | Elapsed | Peak RSS |
| --- | ---: | ---: |
| Python | 7.2 s | 66 MiB |
| Dafny to Rust (release) | 20.9 s | 69 MiB |
| Dafny to Go | 19.4 s | 160 MiB |

The Dafny measurements include layer progress reporting and the final
weighted-deal coverage check. All three matched the expected E2E report.

The standard E2E suite compares the exact four win counts with the
depth-first reference. CI also runs the 40-card fixture separately, since
its depth-first reference is too slow. See [the E2E test documentation](tests/README.md).
