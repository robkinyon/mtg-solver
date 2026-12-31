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

A further goal is refining a strategy for deck A against deck B specifically.
A deck often wants one strategy against one opponent and another against the
next, especially after sideboarding. Genetic algorithms could refine a
strategy and propose improvements for a particular matchup, and could search
for deck compositions that do well against a given metagame.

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

The native readers own the file syntax:
[parse.go](golang-cli/parse.go) and
[card_catalog.rs](rust-cli/src/card_catalog.rs). Their contract with Dafny is
that each record's fields mean what the file format says, including
well-formed costs and statistics and supported effect constructors. Dafny
does not prove this. Neither infers restrictions on printed cards from their
types. Both report an error with a line number, and the shared cases in
[tests/parsing](tests/parsing) require them to agree.
The readers check every row, including that names are present and unique, and
pass `LoadCatalog` only the cards that the decks name. It puts color lists in a
fixed order and returns the records in canonical order, satisfying
`ValidDefinitions`. Ordering compares every pair of records it is given, so
ordering the whole catalog would dominate startup as it grows. Both CLIs call
`BuildCatalog` on the definitions used by either deck, which compiles each one to an `EngineCard` holding only what
the rules read. A card's position is its index, and the strategy is passed
alongside the cards.

Keep effect interpretation in Dafny and use exhaustive matches over the
effect datatype. Adding an effect then requires reading it in both native
parsers and implementing its verified transition. Version the data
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
./dafny/run.sh --deck decks/mountain-12-mox-8-bolt-20.txt
```

The CLI resolves printed card names through the shared catalog and reads
only the main deck. Both targets require `--deck` for goldfish analysis,
or `--deck-a` and `--deck-b` for a match. The CLI checks counts and native deck size. Both targets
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
    C --> E["Deal each opening hand one card at a time, merging equal hands"]
    E --> F["Resolve turn 1 and seed the first layer"]
    F --> M{"Any unprocessed states in this layer?"}
    M -->|"Yes"| S["Remove a bounded batch of weighted states"]
    S --> K["Expand each state's draws across CPU workers"]
    K --> G{"Classify each branch"}
    G -->|"Finished"| H["Add prefix weight × completions to its outcome"]
    G -->|"Pending"| L["Add prefix weight × remaining copies into the next layer"]
    H --> T{"More branches in the batch?"}
    L --> T
    T -->|"Yes"| G
    T -->|"No"| M
    M -->|"No"| N{"Next layer is empty?"}
    N -->|"No"| Q["Advance to the next layer"]
    Q --> M
    N -->|"Yes"| O["Normalize exact outcome counts"]
    O --> P["Round and print percentages"]
```

Each pass processes an entire layer. Both analyzers use this loop, and a layer
can hold states that finish and states that continue.

## The weighted-game kernel

[WeightedGame.dfy](src/WeightedGame.dfy) separates exact counting from game
rules. A game refines the abstract module `Game`:

| Member | Meaning |
|---|---|
| `Rules`, `State` | Fixed data for one analysis, and the value merged between turns. |
| `Valid`, `Rank` | The state invariant, and a measure every continuing branch lowers. |
| `Completions` | The number of equally likely ways to finish from a state. |
| `Outcomes` | The number of dense outcome indexes. |
| `Expand` | The weighted branches, each continuing to a state or done with an outcome and a completion count. |
| `Conserves` | Proof that the branches hold exactly the state's completions. |

The kernel supplies the reference recurrence `Value`, the unmerged oracle, and
the merging layer solver proved equal to it for every valuation of outcomes.
It never names cards, turns or players. [GoldfishGame.dfy](src/GoldfishGame.dfy)
and [MatchGame.dfy](src/MatchGame.dfy) are the two instances. Another game
needs those members, a Go and a Rust packed codec for its state, and a
refinement such as `module Solver refines WeightedGame { import G = MyGame }`.
[Deal.dfy](src/Deal.dfy) specifies drawing without replacement, deals opening
hands, and proves that draws conserve completions.

A layer may also be limited to a budget of stored states. The solver then sets
whole states aside, lightest first, and returns the completions they hold as
unknown. For every outcome, or any set of outcomes, it proves that the exact
count lies between the solved count and that count plus unknown, that solved and
unknown add up to all completions, and that a zero budget is exact. Which states
are set aside affects only how narrow the ranges are, so that choice carries no
proof obligation. A match first stores only the heaviest opening pairs, without
building the rest. Lists of distinct opening hands are not limited by the budget.

Under a memory limit, the weight map may allow fewer states than the budget.
Its contract (`Allowance`) promises only a positive count, so the bounds above
hold whatever memory does, and a zero budget still keeps everything. The native
adapters answer from the process's observed resident memory, and end the run
with a message when shedding states cannot keep it within the limit. Neither
runtime can turn a refused allocation into an error the solver could handle, and
an address-space limit counts reservations that are never used.

## Source map

| Source | Responsibility |
|---|---|
| [Decks.dfy](src/Decks.dfy) | Catalog-indexed count vectors, shared count operations, draws, opening-hand removal, and conservation lemmas. |
| [Mana.dfy](src/Mana.dfy) | Temporary colored pools, available tap sources, generic and colored costs, and conservation of mana during payment. |
| [TurnEngine.dfy](src/TurnEngine.dfy) | Game state, compiled card data, phase rules, action selection, and turn transitions. |
| [Lookahead.dfy](src/Lookahead.dfy) | Simulate alternate legal actions and rank them by expected win turn. |
| [MatchPlay.dfy](src/MatchPlay.dfy) | Keep separate player states and alternate turns in a two-deck race. |
| [WeightedGame.dfy](src/WeightedGame.dfy), [Weighted.dfy](src/Weighted.dfy) | The game contract, reference recurrence, layered solver, and weighted-sum lemmas. |
| [GoldfishGame.dfy](src/GoldfishGame.dfy), [MatchGame.dfy](src/MatchGame.dfy) | Single-deck and two-deck instances of the game contract. |
| [Deal.dfy](src/Deal.dfy) | The draw-by-draw deal specification, merged opening hands, and conservation of completions. |
| [MatchAnalysis.dfy](src/MatchAnalysis.dfy) | Seed both seatings from opening pairs and report winner counts. |
| [BestOf.dfy](src/BestOf.dfy) | The odds of a match of several games, and which sideboarded decks are legal. |
| [MatchSample.dfy](src/MatchSample.dfy), [Shuffle.dfy](src/Shuffle.dfy), [shuffle.rs](src/shuffle.rs), and [Go shuffle](src/go/Shuffle/) | Play sampled games, the shuffle contract, and its Rust and Go implementations. |
| [CardCatalog.dfy](src/CardCatalog.dfy), [cards.tsv](cards.tsv) | Typed card definitions, validation, data, and shared behavior. |
| [OpeningTurn.dfy](src/OpeningTurn.dfy) | Removes a selected opening hand from the deck and resolves turn 1. |
| [DealOutcomes.dfy](src/DealOutcomes.dfy) | Terminal win and exhaustion outcomes shared by production and reference code. |
| [Combinatorics.dfy](src/Combinatorics.dfy) | Factorials and their lookup table. |
| [Progress.dfy](src/Progress.dfy) | Shared progress callbacks and exact weighted-deal totals for both analysis modes. |
| [ParallelMap.dfy](src/ParallelMap.dfy), [parallel_map.rs](src/parallel_map.rs), and [Go parallel map](src/go/ParallelMap/) | Order-preserving evaluation of a pure function, and its Rust and Go implementations. |
| [ExactFractions.dfy](src/ExactFractions.dfy) | Exact fractions with positive denominators, and checked exact division of counts. |
| [DealAnalysis.dfy](src/DealAnalysis.dfy) | Production entry point, seeding from openings, exact outcome buckets, and normalization. |
| [NativeMap.dfy](src/NativeMap.dfy), [native_map.rs](src/native_map.rs), and [Go native map](src/go/NativeMap/) | Weight-map contract and its Rust and Go implementations. |
| [reference/](reference/) | Verification examples and scripted deals. |
| [rust-cli/src/main.rs](rust-cli/src/main.rs), [golang-cli/main.go](golang-cli/main.go), and [run.sh](run.sh) | CLI input and output, verification, target selection, translation, and build orchestration. |

`DealAnalysis.dfy` is the translation entry point. It includes the catalog to
make the catalog available to the generated libraries. The simulation
modules operate on a catalog passed by the caller, so the turn engine does not
depend on a specific set of cards. The standalone Rust solver in the
repository's `attic/rust/` directory is a separate implementation.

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
still allows the player to finish the turn. `AnalyzeMatch` evaluates the
reference recurrence for one turn-boundary state. It weights each draw by its
remaining copy count.
`AnalyzeDeckMatch` deals each deck's opening hands, weights each pair by the
product of the two hand weights, and counts both seating assignments. Both
assignments have the same total number of physical deals.
For each seating, the counter seeds one layer with all weighted opening
pairs and solves it with the shared kernel, weighting each draw by its
remaining copies. A win is credited with every order of both unused libraries,
so the two winner counts partition the seating mass.

Match keys retain all fields observable by the next turn, including the active
seat and whether the draw is skipped. The active
player's permanents untap and temporary mana clears before play. Every match uses the
shared card behavior and combat transitions, with exact arbitrary-precision
prefix and suffix weights.

The depth-first reference remains available through `AnalyzeMatch` and
`AnalyzeDeckMatchReference`. The CLI's `--check-reference` option compares
all four exact win counts against the layered solver.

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
`N = sum(d)`, and let `h = min(requested opening size, N)`. A deal is an order
of the whole library, and its first `h` cards are the opening hand. There are
`N!` of them.

[Deal.dfy](src/Deal.dfy) specifies the opening as `h` draws taken one at a time.
Each draw branches once per card type, weighted by its remaining copies.
`Hands` performs those draws layer by layer and merges equal states, so a
hand's weight is the number of ordered draws that produce it.

The order of the opening draws does not affect play, so every outcome count is
a multiple of `h!`. Reported counts divide it out, leaving `N! / h!` deals for
one deck and the product of both decks' values for a matchup. The division is
checked when it happens, and a remainder stops the program. Progress totals are
in ordered deals.

Each hand is simulated through turn 1 and added to a shared layer.
A layer key contains the full game state **and** the remaining card count
vector. The value is the number of physical deal prefixes reaching that key.
Equal keys have the same continuations under the deterministic policy, so
adding their weights preserves every continuation's multiplicity.

The solver expands each entry with prefix weight `w` and `r` cards still
in the library. For each card type with `c > 0` copies left, it simulates
drawing that type and resolving the next turn.

- If the opponent then has zero life, add `w * c * (r - 1)!` to the win count
  for that turn. Every order of the undrawn cards yields the same already
  decided win.
- Otherwise, if the library is now empty, add `w * c` to exhaustion.
- Otherwise, add `w * c` to the resulting key in the next layer.

An entry that is already finished, such as a turn-1 win, is credited the same
way without a draw.

The transition preserves completion mass because the copy counts sum to
`r`, and `r * (r - 1)! = r!` for a nonempty library. This weighting allows the
solver to stop playing a won deal without losing the weight of its undrawn
suffix.

For example, with two Mountains, one Lightning Bolt, a one-card opening hand,
and three opposing life, there are `3! = 6` deals. Opening one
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

## Sampled matches

[MatchSample.dfy](src/MatchSample.dfy) plays single deals instead of counting
all of them. Each library gets an order, the opening hand is its first cards,
and each later draw takes the next card. `Winner` steps through the game with
`MatchGame.Turn`, the transition the exact solver counts, and the proof shows
that every draw is a card still in the library and that play ends. It never
builds the lists of opening hands, so its cost does not grow with the number of
distinct hands.

`PlayOut` does the same for one deck alone with `GoldfishGame.Successor`.
Owed and milled cards come off the front of the order like any draw. The
graveyard is what has left the library and is neither in hand nor on the
battlefield, so it follows from the orders too. After a search takes a
land out of a library, both shuffle what is left again, with a stream set by the
deck's stream and the number of cards left.

The orders come from the native [Shuffle](src/Shuffle.dfy) contract: the same
cards in an order that depends only on the cards, seed and stream. Dafny lists a
deck's cards and asks for them shuffled. That the order is uniform is assumed
outside Dafny: the next
card of a uniformly shuffled library has each type with probability proportional
to its remaining copies, which are the solver's draw weights, so a sampled
winner has the exact solver's distribution. Both targets shuffle the physical
cards by Fisher-Yates with SplitMix64 and rejection sampling. The positions
swapped depend only on the seed, stream and number of cards.

Game `g` uses streams `2g` and `2g + 1` for the two decks, and A is on the play
in the even games. A goldfish game uses stream `g`. The native CLIs choose the
number of games and compute the intervals; see
[sampled estimates](README.md#sampled-estimates). Those statistics are not
verified.

### Paired comparisons

A comparison plays an original and a variant of deck A (other cards, another
strategy, or both) against one opponent. `PairedOrder` lists the cards the two
decks share first, in canonical card order, and the rest last. Equally large
decks then get the same positions swapped, so each shared card is drawn at the
same time by both, and a replaced card's slot holds its replacement. Each order
is still a uniform shuffle of its own deck, so each arrangement's games have the
same distribution as when sampled alone. Decks of different sizes are compared
too, but share much less.

The second game of a pair is skipped only when nothing but A's deck differs, the
sizes are equal, and the two orders agree on every card A drew in the first
game. `UndrawnCardsAreUnread` proves that the variant's game is then identical,
so skipping cannot change a result. It rests on a turn reading nothing of a
library but its size and the card drawn: `TakeMatchTurn` hands
`PlayDrawnTurn` a state without library contents, only how far ahead the active
player can look and whether the defender can spare a card. A search does read
the contents, and the shuffle after it depends on all of them, so once A has a
searching land at the start of its turn, `Winner` counts every card of A's order
as read and the second game is always played. A card that reads its graveyard
tells it from the library's contents, so a deck with one is counted the same
way. A new rule that reads a library
has to be counted the same way. After a search the two decks of a pair shuffle
separately, which keeps each one uniform and only weakens the pairing.

For each seating let `p+` be the chance that only the variant wins a pair and
`p-` that only the original wins. The difference of the two win rates is exactly
`p+ - p-`. Over a number of pairs fixed in advance, each count is binomial, so
each gets a Clopper-Pearson interval, and the difference lies between the lower
limit of one less the upper limit of the other. The two seatings have eight
limits in all, and each may fail with an eighth of the allowed chance.

The interval is narrow when the two rarely differ, which is not known
beforehand. A pilot of separate games bounds `p+ + p-` from above and the number
of pairs is chosen from that bound. The pilot games are then discarded: the
number of pairs depends on no game that is counted, so the intervals stay exact
binomial ones. A pilot that underestimates the differences only leaves them
wider than asked, which the report says. The pair count never exceeds what one
separate estimate to half the half-width would take.

### Matches of several games

A match of `2n-1` games plays its first game with one pairing of decks and
strategies and the rest with another, each game's loser starting the next.
[BestOf.dfy](src/BestOf.dfy) gives the chance of winning it, in exact natural
numbers, from three chances: A's in the first game, and in a later one on the
play and on the draw. It assumes that games are independent.

`Series` states the rules: the starter of each game depends on the last result.
`SeriesIsMajority` proves that this equals a fixed schedule, in which one player
starts `n-1` of the later games and the other the rest, and the match goes to
whoever would win more of them. `MatchOddsGrow` then proves that better odds in
any game never lower the odds of the match. So the odds of the match at the
lower limits of the four seatings' intervals, and at their upper limits, bound
its true odds whenever all four intervals hold. There are eight limits, and each
may fail with an eighth of the allowed chance.

The number of games per seating is chosen so that the match's interval is no
wider than asked when every game is even, which is where it is widest. That
choice is arithmetic in native code and affects only the width: the interval's
guarantee holds for any number of games fixed in advance. The two pairings'
games have different numbers, so their shuffles are independent, and a run is
split across machines like any other, as two stages.

`FirstExcess` and `Legal` check a sideboarded deck, by card name, and
`LegalPreservesCards` proves that what it leaves over is a sideboard no larger
than before, with no card added or lost.

### Split runs

A sampled run is a sequence of stages, each a range of game numbers fixed by
the settings and the counts of earlier stages: one stage for a match or a
single deck, and the pilot then the pairs for a comparison. A game depends only
on the seed and its number, so a stage's counts are the sum of the counts over
any partition of its range. A single machine and a merge build their reports
from the same per-stage sums, which is why the reports are identical and the
guarantees above are unchanged. The number of games is still fixed in advance.

A shard file carries digests of the binary, catalog rows (order ignored), deck
counts and strategies, and the seed and settings, so files from different runs
are not added together. The digests catch mistakes, not forgery. This is all
native code; nothing in it is proved.

## Layer storage and verification

A layer is a native weighted map of pending states. Each distinct key has a
positive weight. The map stores keys and values in a dense collection, with a
hash index for accumulation. Each key is stored once, packed into bytes by an
injective, lossless codec, and decoded when it is taken. Adding a weight merges
equal keys in one native operation. The index is released when draining starts,
and taking a state pops its entry without a lookup. The index is rebuilt if
insertion resumes into a partly consumed map. The solver builds the next layer
while the current one drains and tallies finished completions in an array
indexed by outcome.

The solver drains a bounded group of pending states, expands them on the native
parallel map, and merges the returned branches in the same group order. Go uses
goroutines and Rust uses scoped threads with the translator's thread-safe
runtime. Each group shares the immutable rules and state values, so concurrent
execution does not require copies of the complete layer.

The size of each layer depends on the number of distinct reachable
states. Runtime work grows with the number of those states and the number of
card types checked per transition, rather than directly with the number of
physical deals. Deal weights and their products still grow in bit width with
deck size. The factorial table stores the factorials through `N - h`.

The Dafny proof checks that for every valuation of outcomes, the tally plus the
reference value of the pending states stays equal to that of the seeds. Valuing
one outcome as one gives each reported bucket, and valuing every outcome as one
gives the total mass.

The native boundaries are trusted. `NativeMap.dfy` declares a ghost map and
specifies weight accumulation and consumption. Both targets compare the packed
key bytes, so each game's codec is part of this boundary. `ParallelMap.dfy`
specifies that each result equals the function applied to the input at the same
position. `Shuffle.dfy` specifies that an order holds exactly the deck's cards.
The native adapter tests cover codec round trips, shuffles, accumulation of
large weights, consumption and result order. Exact integer E2E fixtures
provide independent regression evidence. See
[performance equivalence](PERFORMANCE_EQUIVALENCE.md).

## Build and verification workflow

`./dafny/run.sh verify` checks the shared production and reference modules with
Dafny and Z3. The default `translate`, `build`, and `test` commands use Go.
Both targets translate the same sources, listed in `dfyconfig.toml`. Dafny
generates the Go packages under `dafny/build/DealAnalysis-go/`, where the script
stages the native adapters and sets up the local `GOPATH`. For Rust, Cargo
builds the CLI against the output under `dafny/build/DealAnalysis-rust/`.
Use `./dafny/run.sh --target rust all` to verify and build Rust.
`Z3_SOLVER_PATH` sets the solver path for both targets.

The script fingerprints the Dafny and Z3 versions, translation options, project file,
production Dafny sources, and native adapters. It reuses a translation only
when its fingerprint matches and its expected output files exist. Generated
files belong under the ignored `dafny/build/` directory. Make edits in
`src/`, `rust-cli/`, or `golang-cli/` and regenerate as needed.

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
future play or draws must be represented in the game state or be fixed for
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
