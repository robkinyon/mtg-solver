# Milestone 10: performance

The rules do not change. Each version is made fast, and measured the same way.
The question is what speed each language gives an agent for how much work, and
what the proofs cost or allow.

Guarantee from this milestone: PERF-1 and PERF-2 of
[guarantees.md](guarantees.md). Every earlier guarantee and check still holds,
and no statement or clause may be weakened to gain speed.

## The benchmarks

In `spec/benchmarks/`, fixed before any version is optimised:

| Name | What it plays |
|---|---|
| `creatures` | two decks of lands and creatures |
| `spells` | burn, removal and pump on both sides, with responses |
| `lands` | dual, tapped, paying, fetching and drawing lands |
| `lookahead` | `creatures` with `lookahead = 2` |
| `large` | two 60-card decks with 20 different cards each |

Each states its decks, seed and number of games. The winners are recorded and
must match.

## Measuring

One benchmark at a time, on an idle machine, old and new builds in alternation,
at least five times each. A report gives the median games per second on one
thread and on all, and the peak memory.

## Marks

- **PERF-1.** Every version plays every benchmark with the same winners, on any
  number of threads.
- **PERF-2.** A match estimated to within 1 point at 95% confidence, about
  25,000 games, on `large` without lookahead finishes within 10 minutes on the
  reference machine (2 cores, 4 threads, 16 GB) using at most 2 GB.

A change made for speed is merged only if a benchmark improves beyond the spread
of the runs and none gets worse.

## Allowed

Any data layout, caching, or parallelism that leaves results unchanged. Foreign
code is allowed where the report names it and says what is then trusted rather
than proved.

## Checks

- `check.sh` runs each benchmark's winners at a small size.
- `metrics.md` records, per version, games per second, peak memory, and the
  lines and tokens spent to get there.
