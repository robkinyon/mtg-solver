# Goals

What the solver promises, from the top down. The game rules are one branch.

## How to read this

| Tier | What it is | Where |
|---|---|---|
| Goal | why the solver exists | here, `G1` |
| Guarantee | one promise in English | [guarantees.md](guarantees.md), `GAME-2` |
| Clause | one claim in precise English, using only the terms below | here, `GAME-2.1` |
| Statement | the clause in Lean or Dafny, with no proof | a statement file |
| Proof | anything the checker accepts for exactly that statement | a proof file |

People review goals, guarantees, clauses and statements. The checker reviews
proofs. A guarantee holds when all its clauses do and the clauses are judged to
cover it.

A clause of an unfinished milestone reads *to do*.

Each clause has a kind:

- **proved**: a checker accepts a proof of the statement.
- **given**: proved, resting on a named assumption.
- **typed**: the types alone make it true. A reviewer should read the
  definitions it rests on.
- **tested**: exercised on many generated inputs.
- **measured**: a benchmark with a pass mark.
- **assumed**: taken as true.

Lean statements are `def GAME_2_1 : Prop` in `lean/Mtg/Spec.lean`, proved by
`theorem game_2_1 : Spec.GAME_2_1`. Dafny statements are body-less lemmas of an
abstract module, proved by the module refining it, which may not add
preconditions. Dafny's come in three pairs of files in `dafny/src`:
`SharedStatements.dfy` and `SharedGuarantees.dfy`, then `Sampling…` and `Exact…`. Haskell and C++ name a test after the clause.

Rust statements are `pub open spec fn GAME_2_1() -> bool` in a statement file,
`rust-verus/mtg/src/statements.rs`, each proved by a `proof fn game_2_1()` in a
proof file whose only `ensures` is that statement, with no `requires`. A clause
marked proved for Lean is proved there too.

Haskell and C++ have no proofs, so every clause is tested there:

- A statement file holds one named predicate per clause, over its inputs, with
  no test machinery: `haskell/mtg/test/Statements.hs` and
  `cpp/apps/mtg/tests/statements.hpp`, with names such as `GAME_2_1`.
- A check file runs each predicate over generated inputs.
- `check.sh` fails if a clause lacks its predicate or its check.

Dafny proofs and Haskell and C++ checks carry the same two comments as Lean
proofs, and are enforced the same way.

Every Lean proof carries a comment naming the part of the specification it
serves (`Spec:`) and why that part needs it (`Why:`); `check.sh` fails without
one.

## The tree

### G1. A matchup's reported win rate is within its stated error, at the stated confidence

- **G1.1 Games follow the rules.** The GAME, DECK, CARDS, MANA, TURN, COMBAT and
  SPELL and PLAY guarantees. Proved or tested against these chapters; that the chapters
  match the real game is checked by examples and rulings only.
- **G1.2 Each game is a fair, independent sample.** SHUFFLE-1 to 4, SAMPLE-1.
  Given that the generator's draws behave as uniform and independent.
- **G1.3 The error bar covers the true rate at least as often as stated.**
  BOUNDS-1 and 2. Coverage itself has no guarantee yet.
- **G1.4 The number of games is fixed before any result is seen.** No guarantee
  yet.
- **G1.5 Threads and machines do not change the result.** PARALLEL-1, SAMPLE-2
  and 3.

### G2. A strategy reported as better for one deck against another is better

The search for strategies may be any heuristic. Nothing it claims is reported
until a separate judge confirms it, so only the judge needs proof. None of this
is built yet.

- **G2.1** The judge uses games the search never saw. (to be proved)
- **G2.2** Both strategies play the same shuffles. (to be proved; SAMPLE-3)
- **G2.3** The confidence allows for how many candidates competed. (to be proved)
- **G2.4** The search finds known improvements in test matchups. (to be measured)

### G3. A proposed deck is better against the given metagame

Not built yet.

- **G3.1** Every deck proposed is legal, sideboard included. (to be proved;
  SIDE-1)
- **G3.2** It is judged as in G2, weighted by the metagame. (to be proved)

### G4. Answers arrive within the time and memory given, or are refused

Measured. Unreasonable requests are refused before any work starts.

### G5. Estimates agree with real results

Nothing here can be proved: it rests on the strategies playing like good
players. To be measured against recorded match histories.

### G6. A matchup's exact win rate, counted over every order of both decks

Not pursued: 60-card decks have far more states than any machine can hold.
The clauses are kept so that a way around that can be held to them.

- **G6.1** The count is defined by the rules alone. EXACT-1.
- **G6.2** A solver reports it, or true bounds on it. EXACT-2.

Sampled games estimate this rate; no clause says so yet.

## Terms

| Term | Means | Lean | Dafny |
|---|---|---|---|
| library | a player's undrawn cards | a list, front first | a count of each card |
| turn | one player's draw, attack and plays | moves until `.endTurn` | `MatchPlay.TakeMatchTurn` |
| game | turns from the deal until a winner | `Reaches` | `MatchSample.SampledWinner` |
| first turn | a game's opening turn | the moves from `State.start` | `skipDraw` |
| loses | the other player is the winner | `.won` of the other side | `Won(Opponent(..))` |

Dafny draws a card it is given from a library of counts; which card comes next
is the shuffle's business.

## Clauses

### Shared

The game's rules, which sampling and exact solving both rest on.

| ID | From | Claim | Lean | Dafny |
|---|---|---|---|---|
| DECK-1.1 | 3 | A draw takes one copy of the card drawn from the drawer's library; every other card keeps its count. | proved | proved |
| DECK-1.2 | 3 | The card drawn joins the drawer's hand, and the draw changes nothing else. | proved | proved |
| GAME-1.1 | 3 | After a turn that does not end the game, the other player moves. | proved | proved |
| GAME-1.2 | 3 | No turn after the first is a first turn. | proved | proved |
| GAME-1.3 | 3 | The first turn takes no card from a library. | proved | proved |
| GAME-1.4 | 3 | Every later turn takes the front card of the mover's library. | proved | proved |
| GAME-2.1 | 3 | A turn after the first, with an empty library, is won by the opponent. | proved | proved |
| GAME-3.1 | 3 | Playing turn after turn from any state reaches a winner, the one the program reports. | proved | typed |
| GAME-3.2 | 3 | No state and libraries lead to two different winners. | proved | typed |
| PLAY-1.1 | 4 | Each step of a game applies one of the legal moves of its state. | proved | none |
| PLAY-2.1 | 4 | In the creature game, every legal move that does not end it lowers the count. | proved | none |
| PLAY-2.2 | 4 | Making the chosen moves from any state reaches a winner, the one reported. | proved | none |
| PLAY-3.1 | 4 | What a player sees, and their legal moves, do not change when either library is reordered or the opponent holds as many other cards. | proved | none |
| PLAY-3.2 | 5 | Two games that agree on what a player knows give the same choice, whatever the opponent's deck and hand and the order of either library. | proved | proved |
| CARDS-1.1 | 5 | A card file that is accepted gives cards with non-empty names, no two alike. | proved | proved |
| CARDS-2.1 | 6 | Reordering a card file's cards, a card's abilities, a cost's items or any keys changes nothing: the same cards in the same order, or a refusal. | to do | to do |
| CARDS-3.1 | 5 | Reordering the colour letters in a line changes nothing read from it. | proved | proved |
| DECK-2.1 | 5 | At the deal, each player's hand and library together hold each card as often as their deck. | proved | proved |
| MANA-1.1 | 5 | A legal cast spends from the pool as much mana as the cost's total. | proved | proved |
| MANA-1.2 | 5 | Each colour letter of the cost is paid with its own mana of that colour from the pool. | proved | proved |
| MANA-1.3 | 5 | Starting from an empty pool, every creature the strategy chooses is cast: no mana it makes for one leaves a later one unpayable. | proved | proved |
| MANA-2.1 | 5 | The mana a cast does not spend stays in the pool, and a cast taps nothing. | proved | proved |
| MANA-3.1 | 6 | The pool is empty after a step or phase ends. | to do | to do |
| MANA-4.1 | 6 | An ability is legal only when every part of its cost can be paid; activating it pays exactly those parts and, for a mana ability, adds its mana, changing nothing else; another goes on the stack. | to do | to do |
| TURN-1.1 | 6 | The end of a cleanup, when the game goes on, raises the turn number by one; no move that does not end it changes it. | to do | to do |
| TURN-2.1 | 5 | No move raises a life total. Withdrawn at milestone 7. | proved | proved |
| TURN-3.1 | 5 | Playing a card adds no card to a hand. | proved | proved |
| TURN-4.1 | 5 | A land play is legal only while fewer lands have been played this turn than the player's allowance. | proved | proved |
| TURN-5.1 | 6 | With cards from a card file, every move but a pass or done takes a card from a hand, taps or sacrifices a permanent, gives a point of damage or makes a creature block. | to do | to do |
| TURN-6.1 | 5 | A legal play is of a card the mover holds. | proved | proved |
| TURN-6.2 | 6 | In a main phase of their own turn, with the stack empty, a player with priority may cast a creature held exactly when the pool can pay its cost, with each way of paying it. | to do | to do |
| TURN-7.1 | 6 | A turn goes through its steps and phases in order, skipping declare blockers and combat damage only when nothing attacks, and no player has priority in untap or cleanup. | to do | to do |
| TURN-7.2 | 6 | Lands are played and creatures cast only in a main phase of their player's turn with the stack empty. | to do | to do |
| TURN-7.3 | 5 | A creature attacks only if it is untapped and its player has had it since the turn began. | proved | none |
| COMBAT-1.1 | 6 | A block is legal only for an untapped creature of the defending player that blocks nothing yet, against an attacker. | to do | to do |
| COMBAT-2.1 | 6 | A move that takes a creature from the battlefield adds no permanent. | to do | to do |
| COMBAT-3.1 | 6 | In every state where a player has priority, every creature has toughness above its marked damage. | to do | to do |
| SPELL-1.1 | 6 | Resolving an object on the stack leaves the turn number and the phase as they were. | to do | to do |
| SPELL-2.1 | 6 | A legal cast or activation with a target names a player or a permanent on the battlefield. | to do | to do |
| SPELL-3.1 | 6 | The object that resolves is the last one put on the stack. | to do | to do |
| SPELL-3.2 | 6 | An object resolves only on the second of two passes in a row, by different players. | to do | to do |
| SPELL-4.1 | 6 | Resolving with an illegal target changes only the stack and, for a spell, its owner's graveyard. | to do | to do |
| DECK-3.1 | 6 | In every state reached from the deal, each player's library, hand, spells on the stack, permanents and graveyard together hold each card as often as their deck. | to do | to do |
| HOLD-1.1 | 6 | If a held cost can be paid before the strategy casts or activates, it can be paid after. | to do | to do |
| KEY-1.1 | 7 | A block of a flying attacker is legal only for a blocker with flying or reach. | to do | to do |
| KEY-1.2 | 7 | A creature with defender is never a legal attacker. | to do | to do |
| KEY-1.3 | 7 | Attacking taps a creature exactly when it lacks vigilance. | to do | to do |
| KEY-1.4 | 7 | A creature without first strike or double strike deals no damage in the earlier damage step, and one with only first strike deals none in the later. | to do | to do |
| KEY-1.5 | 7 | A creature dealt damage by a creature with deathtouch leaves the battlefield unless it is indestructible. | to do | to do |
| KEY-1.6 | 7 | A trampling attacker deals the player damage only when every blocker left has been given lethal damage. | to do | to do |
| KEY-1.7 | 7 | A player's life rises by the damage their lifelink creatures deal. | to do | to do |
| KEY-1.8 | 7 | Damage never takes an indestructible creature from the battlefield. | to do | to do |
| KEY-1.9 | 7 | No target of a player's spell or ability is a hexproof creature of the opponent's. | to do | to do |
| KEY-1.10 | 7 | After state-based actions no player controls two legendary permanents of one name. | to do | to do |
| KEY-1.11 | 7 | A creature that requires a companion neither attacks nor blocks alone. | to do | to do |
| TRIG-1.1 | 7 | Each event adds each ability it triggers to the stack exactly once, the active player's first. | to do | to do |
| LAND-1.1 | 7 | A permanent that entered tapped has no legal tap ability until it has untapped. | to do | to do |
| SHUFFLE-5.1 | 7 | Two libraries holding the same cards, shuffled in the same game by the same player for the same time, come out alike. | to do | to do |
| LOOK-1.1 | 8 | The move made has a forecast score no worse than that of the move the file's rules give. | to do | to do |
| LOOK-1.2 | 8 | A move other than the rules' is made only if its score is strictly better. | to do | to do |
| STRAT-1.1 | 8 | For every strategy and state, the chosen move is one of the legal moves. | to do | to do |
| STRAT-2.1 | 8 | Reordering a strategy file's lines or listed names gives the same strategy, or a refusal. | to do | to do |
| STRAT-3.1 | 8 | A refused file yields an error and no result. | to do | to do |
| HOLD-1.2 | 8 | No card named in `hold` is cast on its player's own turn except to finish or to prevent their loss. | to do | to do |

### Sampling

| ID | From | Claim | Lean | Dafny |
|---|---|---|---|---|
| SAMPLE-1.1 | 3 | In a run of any length, entry `n` is the winner of game `n`. | proved | proved |
| SAMPLE-1.2 | 3 | The order a deck's entries are written in changes nothing. | proved | tested |

The strategy named in SAMPLE-1 is fixed at milestone 3, play every creature,
and from milestone 8 is the one the strategy files give.
| SAMPLE-2.1 | 9 | Two games that draw the same cards in the same order, with no card reading a library, have the same winner. | to do | to do |
| SAMPLE-3.1 | 9 | A second game is skipped only when its winner equals the first's. | to do | to do |
| PARALLEL-1.1 | 9 | For any split of the game numbers into ranges, the merged counts equal those of one run. | to do | to do |
| SIDE-1.1 | 9 | An accepted sideboarded deck has the main deck's size, and with its sideboard the same cards as before. | to do | to do |
| SIDE-2.1 | 9 | Raising any per-game chance for A never lowers A's chance to win the match. | to do | to do |
| SIDE-3.1 | 9 | The match's chance equals that of giving each player a fixed number of games to start. | to do | to do |
| BOUNDS-1.1 | 9 | For every count of wins, 0 <= lower <= wins/games <= upper <= 1. | to do | to do |
| BOUNDS-2.1 | 9 | A higher confidence gives limits at least as far apart. | to do | to do |
| LIMIT-1.1 | 9 | A refused request plays no game and prints no result. | to do | to do |
| LIMIT-2.1 | 9 | A run's memory stays within the limit given, or it ends with an error. | to do | to do |
| PERF-1.1 | 10 | Each benchmark's recorded winners are reproduced on one thread and on all. | tested | tested |
| PERF-2.1 | 10 | The `large` benchmark meets its time and memory marks. | measured | measured |

### Exact

Part of no milestone (`—`), and stated in Dafny only. A state's wins are the
orders of what is left of both libraries that a player wins from it.

| ID | From | Claim | Lean | Dafny |
|---|---|---|---|---|
| EXACT-1.1 | — | While a card is to be milled, a state's wins are those after milling each card type, weighted by its copies. | none | proved |
| EXACT-1.2 | — | While a land searches, they are those after the search, once for each card left. | none | proved |
| EXACT-1.3 | — | While the mover is owed a card, they are those after drawing each card type, weighted by its copies. | none | proved |
| EXACT-1.4 | — | For a turn that begins with a draw, they are those after playing it with each card type, weighted by its copies. | none | proved |
| EXACT-1.5 | — | For a turn with nothing to draw, they are those after playing it. | none | proved |
| EXACT-1.6 | — | The two players' wins are every order of what is left of both libraries. | none | proved |
| EXACT-2.1 | — | With no limit, each count is the player's wins over every pair of opening hands, for either starting player. | none | proved |
| EXACT-2.2 | — | With a limit, the wins are at least the count and at most the count plus the unknown, which with no limit is nothing. | none | proved |

## What a person reviews

A pull request that changes one of these needs its change read; the rest is
checked by machine.

- `spec/`, apart from `metrics.md`.
- Lean statements: `lean/Mtg/Spec.lean`.
- Lean definitions: `lean/Mtg/Deck.lean`, `Turn.lean`, `Game.lean` and
  `lean/packages/turn-game/TurnGame.lean`. They hold the few proofs the
  definitions cannot be written without.
- Lean checks: `lean/check.sh` and `lean/scripts/`.
- Rust with Verus: the statement file, the definitions the statements read,
  every item Verus is told not to check, and `check.sh`.
- Haskell and C++: the statement files, the input generators (a weak generator
  tests nothing), the definitions, the turn-game package and `check.sh`.
- Dafny statements and checks: `dafny/src/*Statements.dfy` and
  `dafny/tests/guarantees_test.py`. Dafny's definitions share files with their
  proofs, so they are not separated.

The shuffle package still mixes definitions and proofs: its clauses are not
written yet.
