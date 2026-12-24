# Options for faster matchup evaluation

The deck search uses deterministic candidate construction, local substitutions,
and bounded populations. Individual matchups continue to use the verified exact
solver. This document evaluates possible reductions in the cost of those
matchups. The [offline experiment harness](approximation_tests.py) implements
opening-pair truncation and Monte Carlo sampling for matchup benchmarks.
Integrating approximation into the deck search and the other proposed methods
remains future work.

## Opening probability concentration

An opening hand of size h from a deck of N physical cards has a composition
weight of the product of binomial coefficients for its card counts. Dividing
that weight by the binomial coefficient C(N, h) gives the composition's exact
probability.

I enumerated the opening compositions of existing regression decklists, using
seven-card hands and sorting the compositions by their exact weights. These
results measure the concentration of opening probability mass, with the top
20% rounded up to a whole composition.

| Deck | Opening compositions | Mass of top 20% | Compositions needed for 80% mass |
| --- | ---: | ---: | ---: |
| Mountain 12 / Jackal Pup 28 | 8 | 59.04% | 3 (37.50%) |
| Mountain 14 / Jackal Pup 26 | 8 | 61.30% | 4 (50.00%) |
| Black Lotus 18 / Jackal Pup 42 | 8 | 58.15% | 3 (37.50%) |
| Red aggro, 20 cards | 416 | 67.92% | 127 (30.53%) |
| Red aggro, 40 cards | 768 | 73.54% | 192 (25.00%) |
| Green-black aggro, 12 cards | 110 | 50.51% | 54 (49.09%) |

Independently drawn opening hands have a joint probability equal to the
product of their individual probabilities. Ranking the opening pairs directly
gives the following results.

| Matchup | Opening pairs | Mass of top 20% | Pairs needed for 80% mass |
| --- | ---: | ---: | ---: |
| Mountain 12 / Pup 28 vs. Mountain 14 / Pup 26 | 64 | 79.79% | 14 (21.88%) |
| Red aggro 40-card mirror | 589,824 | 92.07% | 60,909 (10.33%) |
| Red aggro 20 vs. green-black aggro 12 | 45,760 | 77.07% | 10,357 (22.63%) |

Keeping the top 25% of opening compositions of each red aggro 40-card deck
retains 80% of each deck's opening mass. Their Cartesian product is only
6.25% of the opening-pair classes and covers at least 64% of joint mass.
Processing pairs directly by their joint weight is a different selection strategy.

The 40-card mirror's top 17.48% of opening pairs account for 90% of the
probability mass. Fully resolving its top 20% of opening pairs would leave
7.93 percentage points of unresolved mass, yielding a midpoint error bound
of 3.97 percentage points. For the Mountain/Pup matchup the same 20%
selection would give a midpoint error bound of 10.10 percentage points. This is encouraging for a deterministic evaluation order.
It does not establish the relative cost of processing the remaining draw and
interaction states. The exact regression decklists are in [decks/](../decks/).

## Results from the 25-matchup offline experiment

The December 2026 experiment on `tests/fixtures/match.json` completed 25
exact references and 375 approximations. The separate one- and three-case
runs overlap these fixtures and are excluded from the aggregate. Errors are
absolute differences in average win probability across both seatings,
measured in percentage points. Speedups are medians across runs.

| Method | Mean error (pp) | Worst error (pp) | Median speedup |
| --- | ---: | ---: | ---: |
| Top 20% of opening pairs | 2.37 | 23.75 | 2.46× |
| Joint 64% probability mass | 2.07 | 9.17 | 2.36× |
| Joint 80% probability mass | 1.70 | 9.17 | 1.80× |
| Joint 95% probability mass | 0.51 | 1.51 | 1.34× |
| Independent 80% per deck | 1.63 | 9.17 | 1.88× |
| Monte Carlo, 1,000 samples per seating | 0.49 | 2.77 | 0.20× |
| Monte Carlo, 10,000 samples per seating | 0.10 | 0.66 | 0.02× |

Top-20% selection retained 72.8% mean mass and reached 80% mass in six
of the 25 matchups. It had an error within five points in 21 matchups and
within ten points in 24. The largest error came from the empty-deck
matchup, where the exact losing side had a 0% chance and the midpoint
estimate gave it 23.75%. Lower-coverage deterministic estimates identified
the correct favored side or exact tie in 21 of 25 cases, with four
non-tied cases estimated as ties. No estimate reversed the favored side.
The deterministic intervals contained both exact seating results throughout.

Monte Carlo was slower than exact evaluation on most small fixtures.
On the 46.2-second `all_cards` matchup, the first random seed yielded
a 25.1× speedup at 0.44 points of error with 1,000 samples per seating,
and 2.51× at 0.01 points with 10,000 samples. Only seven exact fixtures
took at least one second, so the timing distribution is too heavily
weighted toward small decks to establish typical speedups on larger pools.

The extended [offline fixture suite](tests/approximation-performance.json)
covers 40-card mana-starved and mana-flooded decks, a close 40-card
matchup with all three lookahead settings, diverse 20-card decks,
a 40-card mixed mirror, and a 60-card Lotus matchup. These workloads
are needed to establish where the observed speed and accuracy tradeoff
persists. The [README](README.md#offline-approximation-experiments)
contains the invocation.

## Option 1. Deterministic weighted partial enumeration

Prioritize opening pairs and subsequent states by their exact outstanding
probability mass. The forward solver already merges equivalent states and
tracks the weight represented by each state. Instead of fully exploring
every state, defer low-weight states while processing high-weight states
first. Retain their unresolved weight so they can be resumed.

Let R be the total probability mass of fully resolved outcomes, W the
resolved mass in which A wins, and U = 1 − R. Then A's true win probability
is in the interval [W, W + U]. The midpoint W + U/2 has a worst-case
absolute error of U/2. An estimate that renormalizes the resolved outcomes
to W/R has a potentially larger error. Both A and B retain exact bounds
as long as the selected and unresolved states form a disjoint partition of
the physical deals.

If each deck's opening selection covers 80% of its mass, selecting their
Cartesian product covers 64% of the joint opening mass. This would give
a 36-percentage-point worst-case interval before resolving anything outside
that selection. Covering 80% of the joint mass permits a midpoint error
of at most 10 percentage points. With equal independent coverage per deck,
this requires approximately 89.44% individual coverage.

The bound can improve much faster when the solver proves outcomes for entire
classes of starved or flooded draws without exploring each continuation.
Prioritizing probability mass also need not imply prioritizing the most
expensive states. A later experiment can compare mass-first with mass
divided by estimated transition cost.

Deterministic anytime weighted-model-counting algorithms use related ideas
to obtain progressively tighter bounds while prioritizing high-weight
assignments. [Anytime Weighted Model Counting with Approximation Guarantees](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CP.2024.10), [Bounded Conditioning](https://arxiv.org/abs/1304.1512).

## Option 2. Stratified deterministic approximation

Partition opening and early draw histories by features such as available
mana sources, colored mana access, casting-cost distribution, and reachable
spells. Compute the exact weight of each stratum. Evaluate its most prevalent
representatives, or fully evaluate selected strata. Refine strata where the
representative outcomes differ or where the predicted winner is sensitive
to the missing mass.

Mana starvation and mana flooding are natural initial strata. Rare opening
classes may also be cheap to evaluate if they reach terminal outcomes quickly,
so their probability mass cannot establish the expected speedup. Their
matchup outcomes must be measured. A weak hand may still win against another
weak hand, and omission of weak hands from both decks need not affect the two
players equally. Representative-state extrapolation would have empirical
error unless an equivalence or outcome bound is established for the entire
stratum. Tracking unevaluated mass preserves deterministic bounds without
that assumption.

This can be combined with option 1 by first processing high-weight strata,
then prioritizing states within each stratum.

## Option 3. Monte Carlo game simulation

Randomly sample physical opening hands and ordered draws, and run each
sampled game through the same verified turn transitions as the exact solver.
Evaluate both seating positions. Sample sizes depend on the desired
confidence and error, rather than the number of possible complete deals.

At a true win probability near 50%, 1,000 independent games in one seating
give an approximate 95% normal-approximation margin of 3.10 percentage
points. At 10,000 games it is about 0.98 percentage points. The implementation
would report appropriate binomial confidence intervals for each seating,
for example Wilson intervals, rather than relying on that illustrative
normal approximation. [NIST proportion confidence intervals](https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/propconf.htm).

Stratified sampling can use the exact mass of mana-source and color-access
strata while sampling continuations within them. This reduces variance when
strata have different win rates. Adaptive sampling can devote additional
games to strata with high uncertainty or high influence on the estimate.
Using common random draw indices for competing candidate evaluations can
also improve estimates of their differences, provided the sampling design
and confidence intervals account for the correlation.
[Adaptive stratified sampling](https://arxiv.org/abs/2107.01355).

Deterministic low-discrepancy sequences are another candidate for selecting
full-game draw scenarios. They deliberately spread evaluation points across
the draw space. A deterministic sequence does not by itself justify a
binomial confidence interval, and discrete, discontinuous win outcomes
require empirical testing. Randomized quasi-Monte Carlo variants can be
tested with independent randomizations. [Quasi-Monte Carlo with categorical variables](https://arxiv.org/abs/2506.16582).

## Option 4. Exact reductions

Several possible reductions preserve the exact result:

- Prove that additional game-state fields are irrelevant to future legal
  actions or outcomes, then canonicalize equivalent keys before merging.
- Reuse common suffix evaluations across matchups with the same relevant
  game state, card behaviors and play policy.
- Identify classes of continuations whose winner is already determined,
  then credit their entire remaining exact weight immediately.
- Derive safe outcome bounds for classes of mana-starved or mana-flooded
  games. Fully resolve a class only when the bound establishes its winner.

Existing frontier merging and terminal outcome weighting already exploit
some of these techniques. Further reductions require proof obligations
showing that the compressed or skipped information cannot change the
computed outcomes.

## Option 5. Adaptive allocation across candidate decks

All four matchup evaluation options can support progressive refinement.
Start with a relatively small evaluation budget for each promising candidate.
Allocate additional computation to decks that remain competitive. When
rigorous score intervals are available, a candidate whose upper bound is
below another candidate's lower bound can be eliminated from that tested
population without reversing their ordering.

Successive halving is a related approach that increases the evaluation
budget of surviving configurations. Approximate scores without guaranteed
bounds require empirical validation to assess the risk of rejecting a
strong deck. [Non-stochastic Best Arm Identification](https://proceedings.mlr.press/v51/jamieson16.html),
[Hyperband resource allocation](https://proceedings.mlr.press/v80/falkner18a.html).

## Option 6. Learned or simplified surrogate evaluation

Use inexpensive features or a coarser simulator to predict matchup outcomes,
then send only the most promising and uncertain candidate pairs to the exact
solver. A surrogate could incorporate mana curves, color access, repeated
damage, removal, and observed exact matchup results. Its error must be
measured on held-out decks and matchups. Unless accompanied by a rigorous
state abstraction, it provides empirical scores and serves as a screening
method. It could be combined with adaptive refinement of exact results.

## Experiment and acceptance criteria

Use the existing [end-to-end fixtures](tests/README.md) with known exact
goldfish distributions and matchup win counts. Include two-card decks,
six-card-type aggro decks, multicolor decks, Lotus decks, and the 40-card
Mountain/Pup performance matchup. Add exact reference fixtures for
mana-starved and mana-flooded distributions if needed.

For each method and parameter setting:

1. Record opening classes, state counts, resolved physical-deal weight,
   total time, and peak memory.
2. Compare the exact and approximate goldfish distributions and each
   seating's matchup win rates. Report absolute and signed errors in
   percentage points.
3. For matches, record the favored side and its advantage, defined as
   P(A wins) − P(B wins). Measure the error in that advantage and whether
   the estimated winner changes. Assess candidate ranking and top-deck
   agreement against the exact results.
4. For deterministic truncation, vary coverage targets across 50%, 64%,
   80%, 90%, and 95%, and verify that the exact result always falls inside
   the reported bounds. Measure actual wall-clock speedup at each level.
5. For Monte Carlo options, vary sample size and repeat with independent
   seeds. Measure confidence interval coverage, error distribution, and
   time to reach the requested interval width.

Compare the attained error and elapsed time across settings to identify the
error-versus-computation tradeoff. Report median, worst observed, and high-percentile errors rather than
averaging away unfavorable cases. Keep some matchup fixtures for validation
after choosing the evaluation strategy, so the settings are not tuned only
to the initial examples.

Future configuration should permit an absolute error tolerance in percentage
points, a computation time or state budget, and a confidence level for
statistical methods. Deterministic methods should report the actual
unresolved mass, guaranteed bounds, estimated advantage, and whether the
favored side is established by the bounds. If the computation budget expires
before the requested tolerance is achieved, return the achieved uncertainty.
