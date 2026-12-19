# Dafny solver design

The Dafny solver computes the exact distribution of turns on which a given
deck wins against a passive opponent. It analyzes a fixed deck under one
deterministic play policy. It counts every physical deal compatible with the
opening-hand and draw rules, then groups deals by outcome.

## Inputs and outputs

Run the solver from the repository root with named card counts.

```sh
./dafny/run.sh --mountain 12 --mox-ruby 8 --lightning-bolt 20
```

The CLI derives flag names and their positions from the built-in catalog.
Counts can appear in any order and omitted cards default to zero. The CLI
rejects unknown or repeated flags, missing or invalid counts, and a total that
overflows a native unsigned integer. The Go CLI also checks that the outcome
buckets fit the generated runtime's sequence length. Both CLIs request an
opening hand of up to seven cards and start the opponent at 20 life. Dafny callers can supply a different requested
opening size and initial life to `AnalyzeAllPossibleDeals`.
The optional `--lookahead TURNS` flag selects the forecast horizon and defaults to two future turns.

The CLI prints the deck, opening size, number of complete deals, win
probability for each possible turn, and the probability of exhaustion. Counts
and probability numerators and denominators remain exact. The CLI rounds each
percentage independently, rounding ties up. It starts at two decimal places
and uses up to six for small nonzero values. Turn rows with no winning deals
are omitted. Displayed percentages can sum to slightly more or less than 100%.

The simulator has two phases, a single mana pool, and no opponent actions.
The result distribution describes one deck evaluated under the policy
implemented in the card catalog and turn engine. The policy selects one play
per decision.

## Execution flow

```mermaid
flowchart TD
    A["run.sh selects the Rust or Go CLI"] --> B["Load catalog and parse card counts"]
    B --> C["AnalyzeAllPossibleDeals"]
    C --> D["Build binomial and factorial tables"]
    D --> E["Enumerate and weight opening hand vectors"]
    E --> F["Resolve turn 1 and seed the first frontier"]
    F --> M{"Any unprocessed states in this frontier?"}
    M -->|"Yes"| G{"Take the next weighted state and classify it"}
    G -->|"Opponent life is zero"| H["Add prefix weight × remaining factorial to wins"]
    G -->|"Alive, no draws left"| I["Add prefix weight to exhaustion"]
    G -->|"Alive, draws available"| J["Branch over card types still in the deck"]
    J --> K["Draw a card and resolve the next turn"]
    K --> L["Multiply by remaining copies and merge into next frontier"]
    H --> M
    I --> M
    L --> M
    M -->|"No"| N{"Next frontier is empty?"}
    N -->|"No"| Q["Advance to the next frontier"]
    Q --> M
    N -->|"Yes"| O["Normalize exact outcome counts"]
    O --> P["Round and print percentages"]
```

Each traversal pass processes an entire frontier. The win and exhaustion
branches in the diagram are mutually exclusive for a particular state, but a
frontier can contain all three kinds of state.

## Source map

| Source | Responsibility |
|---|---|
| [Decks.dfy](src/Decks.dfy) | Catalog-indexed count vectors, shared count operations, draws, opening-hand removal, and conservation lemmas. |
| [TurnEngine.dfy](src/TurnEngine.dfy) | Game state, card behavior interface, phase rules, action selection, and turn transitions. |
| [Lookahead.dfy](src/Lookahead.dfy) | Simulate alternate legal actions and rank them by the earliest forecasted kill. |
| [MatchPlay.dfy](src/MatchPlay.dfy) | Keep separate player states and alternate turns in a two-deck race. |
| [MatchOpenings.dfy](src/MatchOpenings.dfy) | Enumerate each deck's weighted opening compositions. |
| [MatchAnalysis.dfy](src/MatchAnalysis.dfy) | Advance weighted turn layers, count both players' wins, and retain the depth-first reference solver. |
| [MatchFrontier.dfy](src/MatchFrontier.dfy) | Merge exact state keys and their prefix weights within a turn layer. |
| [SimpleMatch.dfy](src/SimpleMatch.dfy) | Select and execute bounded scalar transitions for ordinary land and vanilla creature matches. |
| [CardCatalog.dfy](src/CardCatalog.dfy) | Built-in card implementations and their stable catalog order. |
| [OpeningTurn.dfy](src/OpeningTurn.dfy) | Removes a selected opening hand from the deck and resolves turn 1. |
| [DealOutcomes.dfy](src/DealOutcomes.dfy) | Terminal win and exhaustion outcomes shared by production and reference code. |
| [Combinatorics.dfy](src/Combinatorics.dfy) | Factorial and binomial specifications, proved exact lookup tables, and supporting lemmas. |
| [OpeningHandWeights.dfy](src/OpeningHandWeights.dfy) and [OpeningHandSeeding.dfy](src/OpeningHandSeeding.dfy) | Opening-hand weight specifications and proofs, and weighted opening enumeration that seeds the initial frontier. |
| [DrawFrontier.dfy](src/DrawFrontier.dfy) | Draw keys, pending states, and verified advancement of a turn layer. |
| [ExactFractions.dfy](src/ExactFractions.dfy) | Fraction arithmetic with positive denominators. |
| [DealAnalysis.dfy](src/DealAnalysis.dfy) | Production entry point, layer orchestration, exact outcome buckets, and normalization. |
| [NativeMap.dfy](src/NativeMap.dfy), [native_map.rs](src/native_map.rs), and [Go native map](src/go/NativeMap/) | Generic mutable-map contract and its Rust and Go implementations. |
| [reference/](reference/) | Verification examples, explicit enumeration, [opening hand probabilities](reference/OpeningHandProbabilities.dfy), and scripted deals. |
| [rust-cli/src/main.rs](rust-cli/src/main.rs), [golang-cli/main.go](golang-cli/main.go), and [run.sh](run.sh) | CLI input and output, verification, target selection, translation, and build orchestration. |

`DealAnalysis.dfy` is the translation entry point. It includes the catalog to
make the catalog available to the generated libraries. The simulation
modules operate on a catalog passed by the caller, so the turn engine does not
depend on a specific set of cards. The standalone Rust solver in the
repository's `rust/` directory is a separate implementation.

The [scripted reference API](reference/ScriptedDeals.dfy) accepts a selected
opening hand and a sequence of card types. It uses the same opening and turn
transitions as production. It distinguishes an unavailable draw or the end
of a short script from a completed outcome, and returns the remaining deck
and game state. A surviving deal counts as exhausted when its library is empty.

## Model and turn engine

A card ID is a natural number equal to its position in the catalog. A deck,
hand, or collection of permanents uses a vector of counts in that same order.
The aggregate API requires the deck vector and catalog to have equal lengths
and requires each card's reported index to match its position. During a solve,
the state carries hand and permanent vectors, current mana, remaining opponent
life, the turn number, the number of lands played this turn, and the current
phase. The remaining library is maintained separately from that state.

For turn 1, `RunOpeningTurn` removes the opening hand, creates a state with no
permanents and zero mana, and starts the normal phase transitions. No
additional card is drawn on turn 1. On later turns, a draw removes one copy
from the library and adds it to the player's hand before running the turn.

At the start of a turn, `BeginTurn` increments the turn number, resets the
land counter, and computes mana from recurring production by permanents.
During the land phase a land is eligible only if no land has been played that
turn. The resolver consumes that allowance for any successful land play.
After the land phase, creatures that were in play at the start of the turn
attack for their total power in single-deck analysis. The spell phase
follows combat and admits the other card types. In either phase, the
resolver scans the catalog in order and takes the first eligible play whose
`canBePlayed` and `shouldBePlayed` functions both succeed. When the spell phase
has no such play, it tries activations in catalog order. Each successful play
or activation restarts the scan on the updated state.

With lookahead enabled, the solver follows the default trajectory through each
phase and forecasts the result of a different legal play, activation, or pass
at each decision. Each forecast tries one deviation, then follows the default
policy for the rest of the forecast. It runs from the known hand and
battlefield through combat and subsequent turns without drawing cards. The
number of remaining draw steps caps the horizon. The planner selects a
candidate only if it finds earlier lethal damage, and ties keep the existing
choice. The exact deal traversal still branches over every possible actual
draw. A zero horizon uses the default policy directly.

The phase resolver proves progress via
`2 * sum(hand counts) + sum(permanent counts)`. Each successful action
decreases this measure. For example, putting a permanent into play consumes a
hand card, while sacrificing an artifact removes a permanent. Card hooks must
preserve vector widths, turn, and phase, and plays and activations cannot
increase the opponent's life.

| Built-in card | Policy and effect |
|---|---|
| Mountain | Plays in the land phase and provides one mana immediately and one each subsequent turn. |
| Lightning Bolt | Casts in the spell phase when at least one mana is available, spends one mana, and deals three damage, with life clamped at zero. |
| Mox Ruby | Casts for zero mana in the spell phase and produces one mana immediately and one each subsequent turn. |
| Black Lotus | Casts for zero mana and remains in play until sacrificed. It produces three mana upon sacrifice and has no recurring production. The resolver tries spells before activating it. Its heuristic sacrifices when all three mana can be spent on pending spells or the additional mana can pay for the pending spells and their damage is lethal. |
| Jackal Pup | Casts for one mana as a 2/1 creature. It remains in play and attacks for two damage each turn starting on the turn after it was cast. |

## Two-deck race

The two-deck race uses the same card effects with a separate hand, battlefield,
life total, and library for each seat. The first player skips the draw. Later,
an attempt to draw from an empty library loses, and drawing the last card
still allows the player to finish the turn. The compiled `AnalyzeMatch` entry
point takes the two starting states and the first player. It weights each draw
by its remaining copy count and proves that the win buckets sum to the
product of the factorials of the two remaining library sizes.
`AnalyzeDeckMatch` enumerates all opening compositions for each deck, weights
each pair by the product of its opening multiplicities, and counts both seating
assignments. Both assignments have the same total number of physical deals.
For each seating, the forward counter seeds one layer with all weighted opening
pairs. It expands every distinct state once per layer, weighting each draw
by the remaining copies and summing weights for equivalent successors. A
terminal branch contributes its prefix weight multiplied by the two remaining
library factorials. At each layer boundary, finalized win mass plus pending
prefix mass multiplied by the layer's suffix factorials equals the initial
seating mass. The completed layer is discarded.

General keys retain all fields observable by the next turn. The active seat,
skipped draw, and remaining library sizes belong to the layer, and the active
player's previous taps and mana refresh before play. For a zero-lookahead
match containing one ordinary mana land and one vanilla creature type, card
behavior contracts permit a scalar key and bulk transition. Library creature
counts follow from the remaining library sizes and land counts. Each player's
hand and battlefield contain only those two types, and only the defending
player's tapped creature count affects the next combat. The scalar transition
uses native 64-bit counts within proved boundaries, while prefix and suffix
weights remain exact arbitrary-precision naturals. Other configurations use
the general transition.

The depth-first reference remains available through `AnalyzeMatch` and
`AnalyzeDeckMatchReference`. The CLI's `--check-reference` option compares
all four exact win counts against the forward counter.

Ready creatures
attack and untapped defenders block in catalog order, one blocker per attacker.
Combat damage is simultaneous. Only unblocked attackers damage the opponent.
Attacking survivors stay tapped until their next turn.
Damaging instants target an opposing creature they can kill, preferring the
highest power, unless they can deal lethal damage to the opposing player.
The defender can cast one damaging instant before combat and reply with one
before each opposing cast resolves, using an unused mana source or a mana
ability. A lethal reply ends the match before combat damage or the original
spell. Temporary mana expires when the phase ends.

## Exact deal counting

Let `d[i]` be the number of physical copies at card index `i`, let
`N = sum(d)`, and let `h = min(requested opening size, N)`. A complete deal
consists of an unordered subset of `h` distinguishable physical cards and
an ordered list of the remaining physical cards. This makes the common
denominator `choose(N, h) * (N - h)!`. The empty deck still has one complete
deal since `choose(0, 0) = 0! = 1`.

The solver enumerates count vectors `a` such that each `a[i] <= d[i]` and
`sum(a) = h`. The number of physical opening subsets represented by `a` is
the product of `choose(d[i], a[i])` across the catalog. The sum of these
weights is `choose(N, h)`, proved in Dafny using a vector generalization of
Vandermonde's identity. Executable counting reads from exact precomputed
tables. The recursive factorial and binomial definitions specify those
tables.

Each vector is simulated through turn 1 and added to a shared frontier.
A frontier key contains the full game state **and** the remaining card count
vector. The value is the number of physical deal prefixes reaching that key.
Equal keys have the same continuations under the deterministic policy, so
adding their weights preserves every continuation's multiplicity.

The solver classifies each entry with prefix weight `w` and `r` cards still
in the library.

- If the opponent has zero life, add `w * r!` to the win count for this
  turn. Every order of the undrawn cards yields the same already decided win.
- Otherwise, if the library is empty, add `w` to exhaustion.
- Otherwise, for each card type with `c > 0` copies still in the library,
  simulate drawing that type and resolving the next turn. Add `w * c` to the
  resulting key in the next frontier.

The transition preserves completion mass because the copy counts sum to
`r`, and `r * (r - 1)! = r!` for a nonempty library. The solver accumulates
completed mass in the outcome buckets and moves unfinished mass to the next
frontier. This weighting allows the solver to stop playing a won deal without
losing the weight of its undrawn suffix.

For example, with two Mountains, one Lightning Bolt, a one-card opening hand,
and three opposing life, there are `choose(3, 1) * 2! = 6` deals. Opening one
of the two Mountains has weight 2. Following that opening with Bolt wins on
turn 2 and contributes two deals. Following it with the other Mountain
delays Bolt until turn 3 and contributes two deals. Opening Bolt and then
drawing a Mountain gives two more turn-2 wins. The final counts are 4, 2,
and 0 for turn 2, turn 3, and exhaustion, respectively.

The implementation stores a dense sequence of win counts indexed by turn and
a separate exhaustion count. Turn numbering starts at 1. Probability lookup
selects the exhaustion bucket by using the length of the win-count sequence
as the bucket index. The CLI prints only turn buckets through
`1 + (N - h)`, the latest possible played turn.

## Frontier storage and verification

A frontier stores the turn, number of remaining cards, vector width, unique
pending keys, and their positive weights. `Add` updates the map and records a
key on its first insertion. `Take` advances the linked list of pending keys,
which avoids recursively dropping a large key chain in the Rust translation.
Consumed keys can remain in the native map until the frontier is dropped.
Only pending keys contribute to the frontier's ghost total. The traversal
builds the next draw layer and advances to it after the current layer is
consumed, leaving no per-state suffix histograms.

The size of each draw layer depends on the number of distinct reachable
states. Runtime work grows with the number of those states and the number of
card types checked per transition, rather than directly with the number of
physical deals. Deal weights and their products still grow in bit width with
deck size. The binomial table stores rows through `N` and columns through
`h`, and the factorial table stores the factorials through `N - h`.

The Dafny proof checks the relationship between the pending keys and the
stored weights, consistency of turn and remaining counts within a layer,
the weight added by each draw branch, conservation of factorial-weighted
completion mass, and agreement between the bucket sum and the total number
of physical deals. Card and turn contracts verify state-shape, indexing, and
progress obligations. Opaque ghost predicates and helper lemmas expose specific
proof facts where needed, which keeps the verifier from having to unfold the
whole frontier model for every arithmetic obligation.

The native map is a trusted boundary. `NativeMap.dfy` declares a ghost
map and specifies construction, lookup, and insertion. Dafny assumes these
contracts for the external methods. Rust implements them using a
`RefCell<HashMap<K, V>>` and generated structural equality and hashing for the
keys. Go uses structural hashes for draw states and checks collisions with the
Dafny runtime's key equality. Dafny implements card logic, computes weights,
and selects paths to merge. The verifier reasons about the implementation under the map
contracts. The executable also relies on the behavior of the native
adapter, compiler translation, and CLI presentation code. Exact per-bucket
comparisons supplement the proof of total mass by checking outcome
classification when the traversal changes.

## Build and verification workflow

`./dafny/run.sh verify` checks the shared production and reference modules with
Dafny and Z3. The default `translate`, `build`, and `test` commands use Go.
Each target selects a project file under `targets/` and checks the corresponding
implementation of `UtilityContracts`. Go uses `Std.Collections.Seq` for count
and fraction folds and `Std.Math` for bounds. Dafny generates the Go packages
under `dafny/build/DealAnalysis-go/`, where the script stages the native adapters
and sets up the local `GOPATH`. Rust uses portable Dafny utilities and Cargo
builds the CLI against the output under `dafny/build/DealAnalysis-rust/`.
Use `./dafny/run.sh --target rust all` to verify and build Rust.
`Z3_SOLVER_PATH` sets the solver path for both targets.

The script fingerprints the Dafny and Z3 versions, translation options, selected project file,
production Dafny sources, and native adapters. It reuses a translation only
when its fingerprint matches and its expected output files exist. Generated
files belong under the ignored `dafny/build/` directory. Make edits in
`src/`, `targets/`, `rust-cli/`, or `golang-cli/` and regenerate as needed.

## Extending the solver

For a card whose effects fit the existing model, implement `CardBehavior` in
[CardCatalog.dfy](src/CardCatalog.dfy) and append it to `BuiltInCardCatalog`.
Use the new catalog position as its index and a unique `cliOption()` name.
The CLI uses that name automatically. Implement the card's legality and
policy predicates separately, as well as the play and draw transitions.
Cards without an activation return their input state from `activate`.
Check the action progress, state-shape, and numeric bounds in the trait
contracts. Run verification and exercise the card in a small deck where the
expected outcomes can be counted by hand.

For a rule or effect that requires new state, update the shared state and
turn contracts before introducing the new behavior. Any state that can change
future play or draws must be represented in the frontier key or be fixed for
the entire solve. Changes that allow multiple draws in a turn, put cards back
into the library, or change the opening-hand model also require reviewing the
layer invariant and exact weighting model. A policy that explores multiple
legal choices per deal needs a different interpretation from the current
deterministic distribution.

See [Maintainability review](MAINTAINABILITY.md) for proposed cleanup,
constraint review, and module organization.
