# Lean 4 exploration

Two questions: are the proofs easier to comprehend, and is the solver faster?
Exact solving is expected to give way to Monte Carlo, so both are answered for a
sampling-first design. The exact goldfish solver is ported too, as a
correctness check.

## Answers

**Are the proofs easier to comprehend?** No, not proof by proof. Theorem
statements read about as well as Dafny's contracts, but Lean proof bodies are
tactic scripts that are hard to follow without an editor. The system as a whole
is easier to understand: one language, no hand-written adapters, and several
things Dafny assumes are proved. The port also checks less in one important
place (array indexes and subtraction).

**Is the performance better?** Yes, by a wide margin. On sampled matches Lean
plays 5 to 10 times as many games per second per core as the Rust and Go builds,
with identical results, and scales across cores as well as Rust does.

**Recommendation: move to Lean for the sampling-first solver, and do not mix.**
A sampler needs a new driving layer in any case, the rules are already ported,
and a mix would keep two languages with a trusted boundary between them. Before
committing, spend a small, separate experiment on the alternative: give the
Dafny hot path machine integers and arrays and measure it. Much of the gap seems
to come from how Dafny compiles, not from Dafny as a proof language. If that
gets close, the case for moving rests only on the proof side, which is mixed.

## What was ported

Lean 4.37.1, no Mathlib (core and `Std.HashMap` were enough, so it costs
nothing). Everything is under `lean/`.

| Part | Lean files | Dafny source |
|---|---|---|
| Weighted-game kernel, state budget, packed keys, parallel map | `Sum`, `Codec`, `Layer`, `Parallel`, `Kernel` | `Weighted`, `WeightedGame`, `NativeMap`, `ParallelMap` |
| Mana, turn engine, lookahead | `Mana`, `Engine` | `Mana`, `TurnEngine`, `Lookahead`, `OpeningTurn` |
| Exact goldfish: opening deals and solve | `Deal`, `Goldfish` | `Deal`, `DealAnalysis`, `GoldfishGame` |
| Match rules and sampled games | `Spells`, `Combat`, `Match`, `Sample`, `Shuffle` | `MatchSpells`, `MatchCombat`, `MatchPlay`, `MatchSample`, `Shuffle` |
| Catalog order, command line | `Catalog`, `Main` | `CardCatalog`, `CatalogOrder`, native readers |

Not ported: exact match analysis, reference solvers, progress display, bounded
text reports, the choice of game count from an error bar, and most input
diagnostics. The Lean sampler takes `--games` and reports win counts.

## Do the results agree?

Yes, on everything compared (CI, 4-vCPU runner):

- Sampled matches: 37 matches under 2 seeds, 211048 games per build, identical
  win counts from the Rust, Go and Lean builds. They are every match fixture
  without a state budget plus three larger decks, including the strategy
  fixtures. Identical seeded games mean the shuffle, legal moves and strategy
  choices agree draw for draw.
- Exact goldfish: every goldfish fixture gives the same exact counts, with the
  card catalog in order and shuffled.

## Performance

Sampled matches, the final Lean build against `origin/main`'s Rust and Go builds
on one 4-vCPU runner (2 cores with 2 threads each, AMD EPYC 7763). Median of 3
alternating runs, same seeds and game counts, identical win counts asserted.
"1 core" is games per second on one hardware thread; "2 cores" and "4 threads"
are total games per second.

| Match | Build | 1 core | 2 cores | 4 threads | Peak MiB |
|---|---|---|---|---|---|
| 15-card bolt vs pup, lookahead 2 | Rust | 167 | 307 | 381 | 4 |
| | Go | 163 | 283 | 345 | 25 |
| | Lean | 1389 | 2689 | 3171 | 17 |
| 20-card red vs green-black, lookahead 2 | Rust | 40 | 73 | 90 | 4 |
| | Go | 36 | 63 | 75 | 25 |
| | Lean | 377 | 737 | 846 | 17 |
| 40-card red mirror, lookahead 0 | Rust | 376 | 710 | 883 | 4 |
| | Go | 348 | 604 | 728 | 25 |
| | Lean | 3427 | 6781 | 7869 | 17 |
| 40-card red mirror, lookahead 2 | Rust | 66 | 120 | 148 | 4 |
| | Go | 64 | 113 | 135 | 21 |
| | Lean | 600 | 1196 | 1391 | 15 |
| 60-card lotus pup vs bolt, lookahead 0 | Rust | 1565 | 2923 | 3580 | 5 |
| | Go | 1558 | 2670 | 2828 | 32 |
| | Lean | 8192 | 16227 | 18477 | 19 |

- **Per core:** Lean is 5.2 to 9.4 times the faster of Rust and Go.
- **Scaling:** 1.9 to 2.0 times on the second core for Lean, 1.8 to 1.9 for Rust,
  1.7 to 1.8 for Go. All three gain little from the second hardware threads.
- **Memory:** all are small. Rust is smallest.
- **Across runners:** two earlier runs, with an earlier Lean build, put one-core
  Lean at 4.8 to 9.2 times the others. Rust's own rate on one case varied from
  139 to 229 games per second between runners, so treat single figures loosely.

**Thread scaling needed a fix.** The first Lean build gained only 1.2 to 1.5
times from a second core: every task counted references, atomically, on the same
card list, decks and strategies. Marking those persistent (`persist` in
`Main.lean`) gave the figures above, with unchanged results. Compared on one
runner, it made 4 threads 1.2 to 2.1 times faster.

**Why the gap?** A CPU profile of one match (40 cards, lookahead 0) shows no
single hot spot in the Rust build. Its time goes on the Dafny runtime: freeing
shared sequences, big-integer arithmetic (every `nat` is a big integer),
sequence copies, and `malloc`. Lean keeps small numbers unboxed. Lean is not at
its limit either: allocation and reference counting are about half its profile.

**Allocator.** Lean bundles mimalloc and the other builds use the system
allocator. Preloading Ubuntu's mimalloc 2.0 made Rust several times slower, so
the gap is not explained by Rust lacking it. Go does not use `malloc`.

**Exact goldfish** (correctness check, one run each, all cores, identical exact
counts):

| Case | Rust | Go | Lean |
|---|---|---|---|
| 40 cards, six types | 173.6 s | 216.4 s | 54.0 s |
| 20 cards, six types | 8.5 s | 12.2 s | 2.0 s |
| 40 cards, six types, no lookahead | 41.6 s | 52.4 s | 31.9 s |

## Comprehension

### Size

| | Lines | Non-blank, non-comment |
|---|---|---|
| Dafny files the port draws on (22 files) | 4242 | 3539 |
| Hand-written Rust adapters those need (map, parallel map, shuffle) | 862 | |
| Hand-written Go adapters (same, plus codecs) | 484 | |
| Lean `Mtg/` (no adapters) | 3852 | 3206 |
| Lean `Main.lean` | 248 | |

The verified code is about the same size. The Dafny files also hold things that
were not ported (reference solvers, progress, pair seeding), so line for line
Lean is not shorter. The saving is the native adapters, which exist twice today
and not at all in Lean.

Clean check and build on a 4-vCPU CI runner:

| | Time | Peak memory |
|---|---|---|
| Lean: all proofs and native binary | 6 to 12 s | 480 MiB |
| Dafny: `verify` alone | 181 to 255 s | 790 MiB |
| Dafny: Go build (`run.sh build`) | 186 to 267 s | |
| Dafny: Rust build | 197 to 276 s | |

The Dafny figures cover the whole program, including exact match analysis, so
they overstate the gap for the same scope. The difference is still large enough
to change how it feels to work on a proof.

### Side by side: the kernel's solve theorem

Dafny (`WeightedGame.dfy`):

```dafny
method Solve(r: G.Rules, start: NativeMap.WeightMap<G.State>, ghost bound: nat,
    budget: nat, progress: AnalysisProgress?, seating: Seating) returns (tally: seq<nat>, unknown: nat)
  requires Below(r, start.entries, bound)
  modifies start
  ensures |tally| == G.Outcomes(r)
  ensures forall f: nat -> nat | Indicator(f) ::
    Tally(tally, f) <= old(MapSum(start.entries, Measure(r, f))) <= Tally(tally, f) + unknown
  ensures Decks.SumCounts(tally, 0) + unknown == old(MapSum(start.entries, Mass(r)))
  ensures budget == 0 ==> (unknown == 0 &&
    forall f: nat -> nat :: Tally(tally, f) == old(MapSum(start.entries, Measure(r, f))))
```

Lean (`Kernel.lean`):

```lean
structure Correct (G : Game) (budget : Nat) (total : (Nat → Nat) → Nat) (counts : Array Nat)
    (unknown : Nat) : Prop where
  size : counts.size = G.outcomes
  bounds : ∀ f, (∀ i, f i ≤ 1) → tally f counts ≤ total f ∧ total f ≤ tally f counts + unknown
  mass : counts.toList.sum + unknown = total (fun _ => 1)
  exact : budget = 0 → unknown = 0 ∧ ∀ f, tally f counts = total f

theorem solve_correct (budget bound : Nat) (start : Layer) (h : G.Below bound start) :
    G.Correct budget (G.held start) (G.solve budget bound start).1 (G.solve budget bound start).2
```

These say the same thing and read equally well. Lean can name the conclusion and
reuse it (the goldfish theorem does), and the code is pure, so there is no
`old(...)` or `modifies`.

### Side by side: a proof

"Every order of a library is exactly one sequence of draws." Dafny (`Deal.dfy`):

```dafny
lemma DealsAreOrders(dealt: Opening, k: nat)
  requires |dealt.hand| == |dealt.library.counts| && k <= DeckSize(dealt.library)
  ensures DealValue(dealt, k, LibraryOrders) == LibraryOrders(dealt)
{
  if k > 0 {
    var counts := dealt.library.counts;
    var branches := Draws(dealt);
    var n := DeckSize(dealt.library);
    forall i | 0 <= i < |counts| && counts[i] > 0
      ensures Drawn(k - 1, LibraryOrders)(branches[i].1) == Factorial(n - 1)
    {
      DealsAreOrders(branches[i].1, k - 1);
    }
    DrawEach(branches, Drawn(k - 1, LibraryOrders), counts, Factorial(n - 1));
    ...
```

Lean (`Deal.lean`):

```lean
theorem deals_are_orders : ∀ (k : Nat) (o : Opening), k ≤ total o.library →
    dealValue (fun o => fact (total o.library)) k o = fact (total o.library)
  | 0, _, _ => rfl
  | k + 1, o, h => by
    have : wsum (dealValue (fun o => fact (total o.library)) k) (draws o)
        = total o.library * fact (total o.library - 1) := by
      refine sum_range_count o.library _ (draw o) _ fun i _ => ?_
      refine ⟨by unfold draw; split <;> simp [*], fun hp => ?_⟩
      have d := total_dec o.library i hp
      have e : (draw o i).2.library = o.library.setIfInBounds i (count o.library i - 1) := by
        rw [draw, ite_eq_right (by omega)]
      have t : total (draw o i).2.library = total o.library - 1 := by rw [e]; omega
      rw [deals_are_orders k _ (by omega), t]
    rw [dealValue, this]
    obtain ⟨n, hn⟩ : ∃ n, total o.library = n + 1 := ⟨total o.library - 1, by omega⟩
    simp [hn, fact]
```

The Dafny proof is easier to read on the page: it looks like a program with the
key facts stated. The Lean proof is a script. `refine`, `rw` and `omega` mean
little without an editor showing the goal after each line.

### What a sampling-first design has to prove

| Property | Dafny today | Lean port |
|---|---|---|
| Every sampled draw is of a card still in the library | proved (`TakeFront`) | proved (`take_front`; `play` cannot be written without it) |
| Every turn and game terminates | proved | proved |
| A shuffle holds exactly the deck's cards | **assumed** (`{:axiom} Order`) | proved (`order_arranges`) |
| Shuffle fairness | **assumed** | proved in parts: the choice-to-order map is a bijection (`shuffle_injective`, `shuffle_surjective`), repeated cards keep proportions (`shuffle_map`), rejection leaves remainders equally often (`residues_equally_often`) |
| Parallel map equals sequential map | **assumed** (native) | proved (`parMap_eq`) |
| State keys round-trip | **assumed** (native codecs) | proved (`Codec.decode_encode`) |
| Catalog row order cannot matter | proved | proved (`catalog_order_irrelevant`) |
| Every move made is legal under the rules | partly: phase and size preservation, progress | partly: the same kind of preservation and progress |
| Error bounds on estimates | not proved (floating point in Rust and Go) | not ported, not proved |

Limits of the fairness result: it takes SplitMix64's words to be uniform and
independent, which no proof can establish; the three pieces are not composed
into one probability statement; and `below` stops retrying after 64 rejections
(probability below (60/2^64)^64) so that it terminates.

Neither version states the game rules as a specification separate from the code.
"Rules fidelity" means, in both, that the program is the rules. A real legality
specification (which moves the rules of the game allow, with the strategy shown
to choose among them) would be new work in either language, and is where effort
would buy the most for a sampler.

A proof that the reported intervals cover the true win rate needs probability
theory. That means Mathlib in Lean; Dafny has no practical route.

### Where Lean is worse

- **Indexes and subtraction are unchecked here.** Dafny verifies that every index
  is in range and every `nat` subtraction is non-negative. The port uses total
  accessors (`getD`, `setIfInBounds`) and Lean's truncating `-`, so both
  mistakes silently give 0. Lean can check them (`a[i]'h`), at the price of
  threading proofs through the code. This is the largest loss in the port.
- **The port proves less about the match rules.** Dafny also proves the player
  vectors keep their width and what each turn does to each library; the Lean
  port proves the library equations but not widths (its accessors do not need
  them).
- **Proofs are manual.** Dafny's solver discharges most arithmetic and case
  analysis. In Lean each step is written, and several needed rework because
  `split` or `simp` produced a different shape than expected.
- **Code was reshaped to be provable** (`tryCast`, `deviate`, `turnBody` were
  split out). The result is arguably cleaner, but it is a cost.
- **Thread scaling needed an `unsafe` call.** Nothing warns that sharing values
  between tasks is slow; it took measurement to find (see Performance).
- **Churn.** Recent releases deprecate library lemma names; a port would pin the
  toolchain and pay for upgrades.
- **Smaller ecosystem** than Rust or Go for profiling and libraries.

### Where Lean is better

- One language: no translation step, no hand-written Rust and Go twins of the
  map, codecs, shuffle and parallel map, and far less trusted code.
- Proofs check in seconds and fail deterministically. There is no SMT time-out
  or `{:isolate_assertions}` tuning.
- The kernel checks every proof term, so automation need not be trusted.

### Trusted code in the Lean version

- Lean's kernel, compiler and C toolchain.
- The runtime: tasks and reference counting, GMP big integers, byte arrays, and
  the bundled mimalloc allocator.
- `Main.lean`: file parsing, option reading, win tallying and report text. It
  holds the one `unsafe` call, `Runtime.markPersistent` behind `persist`
  (`implemented_by`), which stops reference counting on the card list, decks and
  strategies that every task reads.
- The proofs use only the standard axioms `propext`, `Classical.choice` and
  `Quot.sound`. Nothing under `Mtg/` has `sorry`, `axiom`, `native_decide`,
  `partial`, `unsafe` or `extern`.

One gap: the layer map's merging of equal keys is not proved (every proof counts
weights, so a failure to merge would cost speed, not correctness). Dafny assumes
it instead.

## Cost of a full port

For a sampling-first solver the port is mostly done: rules, turn engine,
lookahead, strategies, shuffle and seeded games match. Still missing:

- choosing the game count from an error bar, and the intervals (part of the
  451-line `monte_carlo.rs`);
- progress display, state-budget reports and input diagnostics (roughly 1,500
  lines of hand-written Rust today), and their tests;
- a legality specification and any error-bound proof, which are new work that
  Dafny lacks too.

By size, that is perhaps another 1,000 to 2,000 lines of Lean, mostly
unverified front end. It is a rough guess from the Rust line counts. Exact match
analysis (369 lines of Dafny) and the reference solvers would add more, and are
only worth porting if exact solving stays.

## Reproducing

```sh
cd lean && lake build            # builds and checks every proof
cd .. && python3 lean/bench/bench.py check   # needs the Rust and Go builds
python3 lean/bench/bench.py perf
python3 lean/bench/bench.py goldfish
```

The runner figures came from a temporary workflow on the `lean4-exploration`
branch, removed afterwards; its runs keep the full logs.
