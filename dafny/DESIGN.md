# Dafny solver design

## Long-term goals

For constructed formats, the solver should identify strong decks from a card
pool, calculate matchup odds, and compare the effectiveness of different play
strategies for each matchup. For limited formats, it should evaluate draft
picks by how they affect the resulting deck's matchup quality.

The current simulation focuses on aggressive decks. Future support for
control, combo, midrange and other archetypes will require configurable play
strategies, additional card effects and richer interaction rules. The exact
deal-counting engine can serve all these use cases, with card rules and
strategy decisions kept independently configurable as the model grows.

For a large card pool, declarative card definitions can carry mana costs,
types, creature statistics and parameters for supported effects. Dafny can
validate those definitions and verify the shared rules that interpret them.
New mechanics will require additional verified behavior, while new cards
that use existing mechanics can be added as data. A compact catalog for each
analysis can map printed card names to the coordinates needed by the
decks being evaluated, keeping state vectors proportional to the matchup's
card types.

The codebase will be structured around a reusable collectible card game
engine, encompassing decks, cards, game state, state transitions, probability
analysis and strategy interfaces. Individual games will supply their own
rules, turn structures, card mechanics and strategies. Dafny will verify
both the generic engine's invariants and the game-specific rules.

### Historically versioned game rules

Future historical simulation must select a ruleset independently of the card
pool and strategy. Rules changes can alter how an unchanged card behaves.
Store dated ruleset definitions and effective intervals tied to Wizards of
the Coast's Comprehensive Rules, Magic Tournament Rules, update announcements
and card-specific Oracle errata. Each historical event selects the ruleset
and text revision effective on its date and platform. Rule data can select
supported, verified rule variants, such as mulligan procedures, combat-damage
sequencing, mana burn and timing rules. A new variant requires a verified
Dafny transition and regression cases. Keep historical revisions available so
an intentional rules change never silently changes the result of an older
analysis. See [historical backtesting](BACKTESTING.md).

### Card representation and validation

The shared [cards.tsv](cards.tsv) catalog contains printed names,
types, colors, mana costs, tap abilities, statistics and supported effect
parameters. `CardDefinition` and `Activation` represent the parsed values.
Goblin Wardriver carries a battle cry value of one, Mogg Flunkies has the
companion restriction, and Mogg Fanatic has `SacrificeForDamage(1)`.

The verified rules engine interprets these effects. The battle cry rule
establishes the attack trigger, its recipients, and its duration. The
companion rule determines which attack and block declarations are legal.
Universal rules such as priority, mana payment, turn sequencing and combat
resolution also belong to the verified engine. A card definition supplies
the parameters for those rules.

A native loader reads the external file. The Dafny parser checks unique printed names, well-formed costs and statistics, and supported effect constructors. It does not infer restrictions on printed cards from their types.
`ParseCatalog` returns definitions satisfying `ValidDefinitions` or an error
with a line number. Both CLIs select the definitions used by either deck and
call `BuildCatalog` to assign contiguous indices. The shared `DefinedCard`
interprets the verified rules for those parameters.

Keep effect interpretation and validation together in Dafny and use
exhaustive matches over the effect datatype. Adding an effect then requires
implementing its validation and verified transition. Version the data
schema, retain the source revision of the imported Oracle card definitions,
and validate the entire catalog in CI. Changes to the schema or rules must
migrate and revalidate affected definitions and exercise their regression
cases. Card-specific tests and review of the Oracle mapping establish the
accuracy of the imported parameters and effect choices. The proofs establish
the behavior of the declared effects for valid definitions.

### Independently extensible player strategies

The current strategy parameters are supplied by a validated [TOML file](STRATEGIES.md).
The following interface is the planned extension for more expressive policies
and independently configured players.

Separate the legal game transitions from the policy that selects them. The
rules engine enumerates the legal actions at each decision point and applies
a selected legal action, preserving the verified game-state invariants. A
strategy receives a player's view and the available actions, and chooses
one of those actions. The view contains that player's hand, public game
information and any information legitimately known about the decks.

For example, the proposed interfaces could have this shape in Dafny.

```dafny
function LegalActions(state: MatchState, side: Side): seq<Action>
  requires ValidMatchState(state)

method ApplyAction(state: MatchState, side: Side, action: Action)
    returns (next: MatchState)
  requires ValidMatchState(state)
  requires action in LegalActions(state, side)
  ensures ValidMatchState(next)

trait Strategy {
  method ChooseAction(view: PlayerView, legal: seq<Action>)
      returns (choice: Action)
    requires |legal| > 0
    ensures choice in legal
}
```

Actions include casting a spell with its target, using an ability, choosing
attackers and blockers, and passing when permitted. The present
creature-first, attack-all policy can become an aggressive strategy. Other
strategies can evaluate the same legal actions using different priorities,
planning horizons and opponent models. Each matchup can select a separate
strategy and settings for each player. The counting engine can then compare
strategies for the same decks without changing the card rules.

Keep each analysis's strategies and settings fixed while merging weighted
states. If a strategy depends on remembered observations, that memory must
be included in the state key. A strategy must make decisions using its legal
information, even though the exact deal traversal maintains both players'
full states. The available actions must respect this information boundary.
The current deterministic strategy model admits exact counts.
Randomized strategies would additionally need explicit weighted action
branches to preserve exact probabilities.

Supporting combo decks and resource-generating effects will also require
generalizing the current action-count termination proof. The rules engine
must account for progress and resolve game loops according to the modeled
rules, including when repeated legal actions create resources.

## Current scope

The Dafny solver computes the exact distribution of turns on which a deck
wins against a passive opponent, or the win probabilities for a pair of decks
in an interactive matchup. It analyzes supplied decks using a deterministic
play policy with configurable lookahead. It counts every physical deal
compatible with the opening-hand and draw rules, then groups deals by outcome.

## Inputs and outputs

Run the solver from the repository root with a decklist.

```sh
./dafny/run.sh decks/mountain-12-mox-8-bolt-20.txt
```

The CLI resolves printed card names through the shared catalog and reads
only the main deck. Both targets require one decklist for goldfish analysis
or two for a match. The CLI checks counts and native deck size. Both targets
request an opening hand of up to seven cards and start the opponent at 20
life. Dafny callers may supply a different opening size and initial life.
The optional `--lookahead TURNS` flag defaults to two future turns.

The CLI prints the deck, opening size, number of complete deals, win
probability for each possible turn, and the probability of exhaustion. Counts
and probability numerators and denominators remain exact. The CLI rounds each
percentage independently, rounding ties up. It starts at two decimal places
and uses up to six for small nonzero values. Turn rows with no winning deals
are omitted. Displayed percentages can sum to slightly more or less than 100%.

The simulator has two phases, a color-aware mana pool, and no opponent actions.
The result distribution describes one deck evaluated under the policy
implemented in the card catalog and turn engine. The policy selects one play
per decision.

## Execution flow

```mermaid
flowchart TD
    A["run.sh selects the target and applies optional resource limits"] --> B["Load catalog and parse deck input"]
    B --> C["AnalyzeAllPossibleDeals"]
    C --> D["Build binomial and factorial tables"]
    D --> E["Enumerate and weight opening hand vectors"]
    E --> F["Resolve turn 1 and seed the first frontier"]
    F --> M{"Any unprocessed states in this frontier?"}
    M -->|"Yes"| S["Remove a bounded batch of weighted states"]
    S --> K["Simulate the available draws of surviving states across CPU workers"]
    K --> G{"Classify the next state in the batch"}
    G -->|"Opponent life is zero"| H["Add prefix weight × remaining factorial to wins"]
    G -->|"Alive, no draws left"| I["Add prefix weight to exhaustion"]
    G -->|"Alive, draws available"| L["Multiply simulated draws by remaining copies and merge into next frontier"]
    H --> T{"More states in the batch?"}
    I --> T
    L --> T
    T -->|"Yes"| G
    T -->|"No"| M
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
| [Mana.dfy](src/Mana.dfy) | Temporary colored pools, available tap sources, generic and colored costs, and conservation of mana during payment. |
| [TurnEngine.dfy](src/TurnEngine.dfy) | Game state, card behavior interface, phase rules, action selection, and turn transitions. |
| [Lookahead.dfy](src/Lookahead.dfy) | Simulate alternate legal actions and rank them by expected win turn. |
| [MatchPlay.dfy](src/MatchPlay.dfy) | Keep separate player states and alternate turns in a two-deck race. |
| [MatchOpenings.dfy](src/MatchOpenings.dfy) | Enumerate each deck's weighted opening compositions. |
| [MatchAnalysis.dfy](src/MatchAnalysis.dfy), [MatchReference.dfy](src/MatchReference.dfy) | Advance weighted turn layers, count both players' wins, and specify the independent depth-first recurrence. |
| [MatchFrontier.dfy](src/MatchFrontier.dfy) | Merge exact state keys and their prefix weights within a turn layer. |
| [CardCatalog.dfy](src/CardCatalog.dfy), [cards.tsv](cards.tsv) | Typed card definitions, validation, data, and shared behavior. |
| [OpeningTurn.dfy](src/OpeningTurn.dfy) | Removes a selected opening hand from the deck and resolves turn 1. |
| [DealOutcomes.dfy](src/DealOutcomes.dfy) | Terminal win and exhaustion outcomes shared by production and reference code. |
| [Combinatorics.dfy](src/Combinatorics.dfy) | Factorial and binomial specifications, proved exact lookup tables, and supporting lemmas. |
| [OpeningHandWeights.dfy](src/OpeningHandWeights.dfy) and [OpeningHandSeeding.dfy](src/OpeningHandSeeding.dfy) | Opening-hand weight specifications and proofs, and weighted opening enumeration that seeds the initial frontier. |
| [DrawFrontier.dfy](src/DrawFrontier.dfy) | Draw keys, pending states, and verified advancement of a turn layer. |
| [Progress.dfy](src/Progress.dfy) | Shared progress callbacks and exact weighted-deal totals for both analysis modes. |
| [ParallelTurns.dfy](src/ParallelTurns.dfy) | Ordered batch scheduling contract for independent single-deck draw simulations. |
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
the state carries hand and permanent vectors, temporary mana by color, available tap sources, remaining opponent
life, the turn number, the number of lands played this turn, and the current
phase. The remaining library is maintained separately from that state.

For turn 1, `RunOpeningTurn` removes the opening hand, creates a state with no
permanents and zero mana, and starts the normal phase transitions. No
additional card is drawn on turn 1. On later turns, a draw removes one copy
from the library and adds it to the player's hand before running the turn.

At the start of a turn, `BeginTurn` increments the turn number, resets the
land counter, clears temporary mana, and untaps the existing mana sources.
During the land phase a land is eligible only if no land has been played that
turn. The resolver consumes that allowance for any successful land play. The default
land policy ranks legal lands by the number of spells their mana enables,
then by the colored demand they cover. Lookahead can evaluate alternate land
plays.
After the land phase, creatures that were in play at the start of the turn
attack for their total power in single-deck analysis. The spell phase
follows combat and admits the other card types. An eligible play is one whose
`canBePlayed` and `shouldBePlayed` functions both succeed, and a mana source
must also be needed by a spell. The resolver applies each eligible spell to a
copy of the state and keeps the best result, as ordered in the
[play style](PLAY_STYLE.md#choosing-cards-to-play). When the spell phase has no
such play, it tries activations in card order. Each successful play or
activation repeats the comparison on the updated state.

The parsed catalog is sorted by a key derived from each card's properties and
name, and a lemma shows the result does not depend on row order. All card-order
tie-breaks use this order.

With lookahead enabled, the solver follows the default trajectory through each
phase and forecasts the result of a different legal play, activation, or pass
at each decision. Each forecast tries one deviation, then follows the default
policy for the rest of the forecast. It runs from the known hand and
battlefield through combat and subsequent turns without drawing cards. The
number of remaining draw steps caps the horizon. The planner selects a
candidate only if its expected win turn is earlier, estimating from attack
power past the horizon, and ties keep the existing choice. The exact deal traversal still branches over every possible actual
draw. A zero horizon uses the default policy directly.

The phase resolver proves progress via
`2 * sum(hand counts) + sum(permanent counts)`. Each successful action
decreases this measure. For example, putting a permanent into play consumes a
hand card, while sacrificing an artifact removes a permanent. Card hooks must
preserve vector widths, turn, and phase, and plays and activations cannot
increase the opponent's life.

| Built-in card | Policy and effect |
|---|---|
| Basic lands | Tap for one mana of their own color. The default policy ranks available land plays. |
| Lightning Bolt | Casts in the spell phase when red mana is available, spends one red mana, and deals three damage, with life clamped at zero. |
| Mox Ruby | Casts for zero mana in the spell phase and can tap for one red mana immediately or on later turns. |
| Black Lotus | Casts for zero mana and remains in play until sacrificed. It produces three mana of one chosen color upon sacrifice and has no tap ability. The resolver tries spells before activating it. Its heuristic sacrifices when all three mana can be spent on pending spells or the additional mana can pay for the pending spells and their damage is lethal. |
| Jackal Pup | Casts for one mana as a 2/1 creature. It attacks for two damage each turn starting on the turn after it was cast. Damage dealt to it triggers equal damage to its controller. |
| Mogg Fanatic | Casts for one mana as a 1/1 creature. Its free sacrifice ability deals one damage. The default goldfish policy sacrifices Fanatics for lethal damage, and match play also uses the ability against creatures. |
| Blood Pet | Casts for one black mana as a 1/1 and can sacrifice itself for one black mana. |
| Goblin Wardriver | Casts for two red mana as a 2/2. Each attacking copy increases the power of every other attacker by one until the turn changes. |
| Mogg Flunkies | Casts for one generic and one red mana as a 3/3. Attacking or blocking requires another creature to participate. |

## Two-deck race

The [matchup play style](PLAY_STYLE.md) describes the players' decision policy,
combat rules, spell targeting, defensive replies and lookahead in English.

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

Match keys retain all fields observable by the next turn. The active seat,
skipped draw, and remaining library sizes belong to the layer, and the active
player's permanents untap and temporary mana clears before play. Every match uses the
shared card behavior and combat transitions, with exact arbitrary-precision
prefix and suffix weights.

The depth-first reference remains available through `AnalyzeMatch` and
`AnalyzeDeckMatchReference`. The CLI's `--check-reference` option compares
all four exact win counts against the forward counter.

Ready eligible creatures attack and untapped eligible defenders block in
card order, one blocker per attacker. The shared combat participant
function applies companion requirements for both goldfish and match play.
The attacking group determines the total battle cry bonus, with each creature's
own contribution excluded from its power bonus. Surviving creatures retain temporary power and toughness modifiers through the spell phase. Those modifiers are grouped by card index, statistics, and number of copies; they are discarded at the turn boundary.
Combat damage is simultaneous. Only unblocked attackers damage the opponent.
Attacking survivors stay tapped until their next turn.
Damaging instants and activated abilities target an opposing creature they can kill, preferring the
highest power, unless they can deal lethal damage to the opposing player.
The defender can use one damaging instant or activated ability before combat and reply with one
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

A frontier stores its layer metadata and a native weighted map of pending
states. Each distinct key has a positive weight. The weighted map stores
keys and values in a dense collection, with a hash index for accumulation.
Each key is stored once, packed into bytes by an injective, lossless codec, and
decoded when it is taken. Adding a weight merges equal keys in one native
operation. The index is
released when draining starts, and taking a state pops its entry without a
lookup. The index is rebuilt if insertion resumes into a partly consumed map.
The traversal builds the next layer while the current one drains, leaving no
per-state suffix histograms or separate pending-key chain.

Single-deck analysis drains a bounded group of pending states, submits their
independent draw simulations to the native scheduler, and merges the returned
results in the same group order. Dafny verifies the individual simulations,
weight conservation through each group, and the conservation of complete-deal
mass across the whole layer. The native scheduler only needs to preserve input
order and call the verified simulation for each input. Go uses goroutines and
Rust uses scoped threads with the translator's thread-safe runtime. Each group
shares the immutable catalog and state values, so concurrent execution does
not require copies of the complete frontier. Match traversal remains serial.

The size of each draw layer depends on the number of distinct reachable
states. Runtime work grows with the number of those states and the number of
card types checked per transition, rather than directly with the number of
physical deals. Deal weights and their products still grow in bit width with
deck size. The binomial table stores rows through `N` and columns through
`h`, and the factorial table stores the factorials through `N - h`.

The Dafny proof checks exact weight accumulation and removal, consistency
of turn and remaining counts within a layer,
the weight added by each draw branch, conservation of factorial-weighted
completion mass, and agreement between the bucket sum and the total number
of physical deals. Card and turn contracts verify state-shape, indexing, and
progress obligations. Opaque ghost predicates and helper lemmas expose specific
proof facts where needed, which keeps the verifier from having to unfold the
whole frontier model for every arithmetic obligation.

The native maps are trusted boundaries. `NativeMap.dfy` declares ghost maps
and specifies exact lookup and insertion and weight accumulation and
consumption for the forward frontiers. Both targets compare the packed key
bytes, so the codec is part of this boundary.
Dafny owns the keys, computes the weights, selects branches, and proves mass
conservation under those contracts. The native adapter tests cover exact
equality, collisions, codec round trips, accumulation of large weights, and
consumption.
The forward solvers also prove that every resolved outcome plus its pending
reference continuation weight is conserved. The unmerged reference recurrence
specifies exact turn buckets and winner counts. The parallel scheduler
contract requires coordinate equality with sequential turns, and the compact
match keys are lossless on reachable states. Exact integer E2E fixtures
provide independent regression evidence. See [performance equivalence](PERFORMANCE_EQUIVALENCE.md).

## Build and verification workflow

`./dafny/run.sh verify` checks the shared production and reference modules with
Dafny and Z3. The default `translate`, `build`, and `test` commands use Go.
Each target selects a project file under `targets/` and checks the corresponding
implementation of `UtilityContracts`. Go uses `Std.Collections.Seq` for count folds and `Std.Math` for bounds. Dafny generates the Go packages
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

For a card whose effects fit the existing model, add a row to
[cards.tsv](cards.tsv). Use a unique printed name, a supported card
type, the mana cost and tap mana symbols, and the supported effect and
creature parameters. A zero value denotes an absent numeric effect, and
the companion and reflection fields use zero or one. Mana costs use an optional generic count followed by W, U, B, R, G or C symbols. Card colors are stored independently of the cost. A tap ability lists the possible colors of a single mana; sacrifice mana uses a numeric amount for one chosen color, or fixed symbols for a fixed pool. The parser rejects
unsupported combinations. The CLI assigns the analysis index automatically.
Exercise the new card in a small deck where the expected outcomes can be
counted by hand.

For a rule or effect that requires new state, update the shared state and
turn contracts before introducing the new behavior. Any state that can change
future play or draws must be represented in the frontier key or be fixed for
the entire solve. Changes that allow multiple draws in a turn, put cards back
into the library, or change the opening-hand model also require reviewing the
layer invariant and exact weighting model. A policy that explores multiple
legal choices per deal needs a different interpretation from the current
deterministic distribution.

## Maintaining the proofs

Use `./dafny/run.sh verify --analyze-proofs --allow-warnings --log-format text`
to investigate unused assumptions and proof dependencies. A redundant-looking
assertion may still stabilize an automated proof, so check removals with the
pinned compiler and solver. Keep client-side checks when eliminating
postconditions, since weakening a contract can leave its implementation
verified. Consult declaration references separately to identify unused lemmas.

Use the [E2E fixtures](tests/README.md) for exact outcome comparisons and
performance benchmarks.
