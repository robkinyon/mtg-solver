# Establishing performance equivalence

## Objective

An optimization must preserve the complete outcome distribution for the same
deck or matchup, rules, card definitions, strategy, initial conditions, and
lookahead. This is a stronger requirement than conserving the total number
of deals or reproducing the percentages shown by the CLI.

A deliberate rules or strategy change may change results. It should have
its own semantic version and regression expectations. The reference for a
performance-only change is the unoptimized implementation of those same
semantics, rather than a particular implementation language.

The historical Ruby and Rust solvers are valuable independent checks for
shared rules. Both draw a card before playing their first turn, while the
current Dafny goldfish skips that first draw. Ruby's game algorithm is
configurable and Rust can optimize actions over the remaining draw tree.
Cross-language equality should therefore be required only under compatible
rules and strategies.

## Implemented equivalence contracts

The optimized single-deck analyzer in [DealAnalysis.dfy](src/DealAnalysis.dfy)
now proves equality of every outcome bucket to `OpeningValue`, the direct
opening-composition and draw-order recurrence in
[OpeningHandSeeding.dfy](src/OpeningHandSeeding.dfy) and
[DrawFrontier.dfy](src/DrawFrontier.dfy). `AnalyzeAllPossibleDealsReference`
computes the same recurrence independently of aggregation.

The optimized match analyzer in [MatchAnalysis.dfy](src/MatchAnalysis.dfy)
proves each winner's count for both seatings equals `ReferenceWin`. The
reference opening list is specified in [MatchOpenings.dfy](src/MatchOpenings.dfy)
and the winner-specific recurrence is in [MatchReference.dfy](src/MatchReference.dfy).
The executable reference counts unmerged suffixes without a cache.
The former normalized-only memo invariant has been removed with the reference
memoization. Compact match keys are proved lossless for reachable states:
opening players start with zero taps and sources, and every continuing turn
establishes the same canonical condition for the newly active player.

The deterministic `RunPlannedTurn` and `TakeMatchTurn` functions specify the
semantic transitions as pure values of state, selected cards and strategy.
The parallel draw contract in [ParallelTurns.dfy](src/ParallelTurns.dfy)
requires every result coordinate to equal its sequential `RunDrawTurns`
value, including unavailable draws and terminal states.
[WeightedMapProofs.dfy](src/WeightedMapProofs.dfy) proves that insertion and
removal preserve the weighted sum of any continuation measure. Both forward
solvers instantiate this with the reference outcome count and preserve the
resolved-plus-pending sum through every layer and opening seed. The
match reference proves that its two winner counts partition all physical
deals. Matchup normalization follows from that theorem and outcome
equivalence, so production match layers need only the winner-specific
invariants. The weighted map derives its ghost total from the stored
entries using the same weighted-sum proof, with unit continuation weight.

The native map and batch interfaces remain trusted extern boundaries. The
proofs depend on those Go and Rust implementations satisfying their contracts.
Native tests exercise those implementations independently. The proofs also
specify the current modeled rules and strategies, rather than the complete
real-world Magic rules or correctness of imported Oracle card data.

## A semantic reference distribution

Retain a deliberately straightforward reference recurrence for each
supported rules and strategy version. It should be independent of frontier
merging, native maps, parallel scheduling, compressed keys, and other
performance techniques.

For a single-deck state s and an outcome bucket b, define S(s, b) as the
number of physical orders of the remaining library leading to b. If the
state is terminal, its bucket receives the factorial of the remaining
library size. Otherwise, for each available card type c, its remaining
physical multiplicity multiplies the successor distribution:

```text
S(s, b) = Σc remaining(s, c) × S(step(s, c), b)
```

The opening distribution is the sum over legal opening compositions of the
same suffix counts multiplied by their exact hypergeometric numerators.
The match reference uses the same construction for independent opening
hands and alternating draws, with the winner as its outcome bucket.

The pure semantic transition functions are the reference for rules and strategy.
A performance change to a transition can implement it with a Dafny `by method`
body, whose equality to the pure function is verified. Changes to the pure
function itself require an equivalence proof against its previous definition
or an explicit rules or strategy revision. The frozen exact regression counts
also detect changes shared by both the production and reference paths over
the tested domain.

A tiny physical-deal enumerator should also be retained as an independent
executable oracle. Enumerating unique card-type sequences requires
accounting for their physical multiplicities. Raw unweighted counts of
unique sequences and ordered physical-deal counts are different measures.

## Proof obligations for optimized algorithms

The production contracts assert equality to the reference distribution for
**every** result bucket.

For the weighted forward frontier, maintain the following invariant for
each outcome b, in addition to termination and mass conservation:

```text
resolved[b] + Σ pending_state weight(s) × S(s, b) = initial_reference[b]
```

This establishes that merging equivalent states and resolving a branch
preserve its contribution to each bucket. At termination the pending sum
is zero, giving equality of the complete result.

For matchups, maintain the same invariant for both winners and each starting
position. If memoization is introduced again, each entry must equal its reference suffix
distribution.

Specific optimization obligations include:

| Optimization | Required equivalence |
| --- | --- |
| Opening-hand weighting and early terminal credit | Every physical deal belongs to exactly one composition or suffix contribution, with the correct outcome |
| Memoization | Each cache value equals the suffix distribution for its key |
| State canonicalization and compressed keys | States with the same key have identical remaining outcome distributions under the fixed semantics |
| Forward dynamic programming | Every transition preserves each outcome-specific pending and resolved contribution |
| Dense/native maps | Replacement, merging and removal implement the same finite-map operations over exact weights |
| Parallel draw batches | Every returned coordinate equals the sequential transition for that input, independent of scheduling order |
| Native arithmetic and hashing | Exact numbers and structural key equality are preserved; hash collisions cannot merge distinct keys |

The compact match-key proof establishes a stronger reachable-state property.
The active seat has zero tapped counts and an empty ready-source list at
each layer boundary, so restoring those fields is exact.

## Retrospective validation

The repository contains useful immutable checkpoints:

| Checkpoint | Change to investigate |
| --- | --- |
| `468a865` | Initial Dafny solver before the subsequent optimization commits |
| `2671835` | Exact deal-analysis optimization and native draw memoization |
| `ed34975` | Forward dynamic programming |
| `b4a6e89` | Interactive match solver before later performance changes |
| `2228efc` | Forward match optimization and shared E2E regressions |
| `e2ea041` | Dense native weighted frontier maps |
| `2398a09` | Parallel single-deck analysis |

Compare each optimization checkpoint with its compatible pre-change
implementation in isolated source/build directories. Some checkpoints
also changed game code, so first establish which rule and policy versions
can be compared. Use a test-only adapter to extract raw bucket counts
when the historical CLI exposes only rounded percentages. Raw counts with
different opening-order conventions should be compared as exact normalized
fractions.

Historical differential tests give concrete confirmation over the tested
domain. The semantic reference and strengthened invariants provide the
general proof beyond that finite domain. A mismatch in the historical audit
should have a minimal reproducing draw sequence and be investigated before
updating any expected value.

## Continuous regression gates

Both CLIs expose `--json` for unrounded integer counts and `--check-reference`
for exact comparison with the unmerged recurrence. The E2E runner's
`--exact-counts` mode checks frozen integer counts. The baseline for the
existing cases is commit `e39527d`, immediately before strategy extraction
and the transition proof refactor. Goldfish counts were captured using the
same generated solver and a temporary raw-output adapter. Match counts were
captured using its existing JSON command. Fixtures record the original deck
arguments and catalog source. The default uses seven opening cards, 20 life,
and the original aggressive policy; overridden horizons are in the arguments.
For the shared catalog the baseline SHA-256 is
`f2972eb31e53de8fef2517c8da7f2a18e93d450eba9752c8fe8a80b84b854d6e`.

1. Preserve the frozen exact fixture results for performance-only changes.
2. Run both optimized backends against the exact small and performance
   fixtures, including empty decks, duplicate copies, final draws, early
   wins, mana constraints, interactions and different horizons.
3. Run the simple reference on bounded small representative fixtures in CI.
   Its recursive cost makes it impractical on the larger workloads. Expand
   the small-deck coverage as new rules are added.
4. Test native adapters against a simple reference map and sequential
   scheduler, varying hash collisions, large weights, batch sizes, worker
   counts, and operation order. Retain target-specific tests in CI.
5. Check the larger exact E2E fixtures against their frozen raw results
   before reporting performance improvements. Historical comparison builds
   can run in a separate reproducibility job to avoid rebuilding old
   revisions on every small edit. Older semantic-version checkpoints still
   require their own compatibility audit.
6. Run Dafny verification on all source and reference modules and require
   the outcome-specific equivalence contracts. Trigger the differential
   checks when solver code, native adapters, card data, strategies,
   decklists, fixtures, or reference code changes.

For an intentional change in game semantics, establish a new reference
version and explicitly describe the changed rules or policy. For a
performance optimization, retain the same semantic version and exact
expected outcomes. A change to formatting or count representation should
not require changing the mathematical expected results.

## Approximation methods

Approximate evaluations are a separate contract. Exact mode continues to
satisfy reference distribution equality.

Deterministic weighted truncation can prove that the true result lies within
its returned interval by accounting for resolved and unresolved weight.
Monte Carlo estimates require a specified statistical confidence method.
Both should be compared against the exact reference and report the actual
achieved uncertainty. A computation budget expiring before the requested
tolerance is achieved must not be reported as satisfying that tolerance.

See [Approximation options](APPROXIMATION_OPTIONS.md) for the proposed
experiments and metrics.
