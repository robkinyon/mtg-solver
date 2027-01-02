# Guarantees

The truths every version has to demonstrate. Lean and Rust with Verus prove them;
Haskell and C++ test them. Each applies from the milestone shown, where its chapter defines the
terms exactly.

A version marks where it demonstrates one by naming the ID there. A test must
exercise the claim over many generated inputs, not a few chosen ones.

A `—` in the From column marks a guarantee that no milestone asks for.

| ID | From | Guarantee |
|---|---|---|
| SAFE-1 | 2 | No index is out of range and no count goes below zero. |
| SAFE-2 | 2 | Every loop and recursion ends. |
| SHUFFLE-1 | 2 | A shuffle lists exactly the cards it was given, each as often. |
| SHUFFLE-2 | 2 | A shuffle depends only on the cards, the seed and the stream. |
| SHUFFLE-3 | 2 | Given uniform random draws, every ordering of positions is equally likely. |
| SHUFFLE-4 | 2 | Which positions move depends only on the seed, the stream and the number of cards, never on which cards they are. |
| DECK-1 | 3 | A draw removes exactly one copy of the card drawn and changes nothing else. |
| GAME-1 | 3 | Turns alternate between the players, and only the player who opens skips a draw. |
| GAME-2 | 3 | A player who must draw from an empty library loses at once. |
| GAME-3 | 3 | Every game ends, with exactly one of the two players winning. |
| SAMPLE-1 | 3 | A game's result depends only on the decks, the strategy, the seed and the game's number. |
| PLAY-1 | 4 | A game only ever makes a move that is legal where it is made. |
| PLAY-2 | 4 | Every game of a turn game ends with one winner. |
| PLAY-3 | 4 | A strategy's choice depends only on what its player can see. |
| LOG-1 | 3 | The rules report exactly the listed events, and applying them reproduces every change. |
| CARDS-1 | 5 | Card names in a catalog are non-empty and unique. |
| CARDS-2 | 5 | The order of the catalog's rows changes nothing. |
| CARDS-3 | 5 | The order a card's colors are written in changes nothing. |
| DECK-2 | 5 | The opening hand and the cards left add up to the deck, card by card. |
| MANA-1 | 5 | Casting spends exactly the cost's total, and only mana that was in the pool. |
| MANA-2 | 5 | Mana and lands a payment does not use stay as they were. |
| MANA-3 | 5 | A mana pool does not carry over from one phase to the next. |
| MANA-4 | 5 | Mana is made only by paying an ability's cost or by an effect that resolves. |
| TURN-1 | 5 | A turn advances the turn number by exactly one. |
| TURN-2 | 5 | Nothing raises a life total. Withdrawn at milestone 7, when cards gain life. |
| TURN-3 | 5 | Playing cards never adds a card to the hand; only draws and returns do. |
| TURN-4 | 5 | A player plays no more lands in a turn than their allowance. |
| TURN-5 | 5 | Every action uses something up, so a phase ends. |
| TURN-6 | 5 | A card is played only if it is held, affordable and legal in that phase. |
| TURN-7 | 5 | Each phase of a turn allows only what belongs to it. |
| COMBAT-1 | 6 | A creature that has blocked is not available to block again in that combat. |
| COMBAT-2 | 6 | Removing a creature never increases what is on the battlefield. |
| COMBAT-3 | 6 | Before any player moves again, a creature with zero toughness leaves the battlefield. A creature with damage at least equal to its toughness also leaves unless it has indestructible. |
| SPELL-1 | 6 | Resolving spells never changes the turn or the phase. |
| SPELL-2 | 6 | A chosen target is on the battlefield or is a player. |
| SPELL-3 | 6 | The stack resolves last in, first out, and only after both players pass one after the other. |
| SPELL-4 | 6 | A spell or ability whose target is no longer legal changes nothing but its own place. |
| DECK-3 | 6 | Every card of a deck is in exactly one place: library, hand, stack, battlefield or graveyard. |
| HOLD-1 | 6 | A strategy that holds a spell for the opponent's turn keeps its cost payable: none of its other casts or abilities leaves it unpayable. |
| KEY-1 | 7 | Each card ability changes what is legal, or what happens, exactly as its rule says. |
| TRIG-1 | 7 | A triggered ability goes on the stack once for each time its event happens, before any player moves. |
| LAND-1 | 7 | A permanent that entered tapped makes no mana before it untaps. |
| SHUFFLE-5 | 7 | A shuffle during a game depends only on the cards left, the seed, the game, the player and how many such shuffles came before. |
| LOOK-1 | 8 | Looking ahead never replaces the best line found with a worse one, and ties keep the earlier line. |
| SAMPLE-2 | 9 | A game depends only on the cards actually drawn from a library, unless something reads the library itself. |
| SAMPLE-3 | 9 | A paired comparison reuses a game's result only where the other game would be the same. |
| PARALLEL-1 | 9 | Running in parallel gives the same results, in the same order, as running one at a time. |
| SIDE-1 | 9 | A legal sideboarded deck, with its sideboard, holds the same cards as before, and both keep their sizes. |
| SIDE-2 | 9 | Better odds in a single game never lower the odds of winning the match. |
| SIDE-3 | 9 | Letting the loser of each game choose to start gives the same match odds as giving each player a fixed number of games to start. |
| BOUNDS-1 | 9 | Error bars lie between 0 and 1 and contain the observed rate. |
| BOUNDS-2 | 9 | More confidence never narrows the error bars. |
| EXACT-1 | — | The wins counted from a state are defined by the rules alone, over every order of both libraries. |
| EXACT-2 | — | An exact solver reports those wins, or true bounds on them when it runs out of room. |

## Limitations

What is not promised or not built, as of milestone 7A.

### Not built yet

- Guarantees from milestones 8 and 9 are demonstrated nowhere, nor are TRIG-1,
  LAND-1 and SHUFFLE-5.
- `play` prints the winner of each game. It reports no win rate or error bar.
- There is no sideboarding, best of three, parallel running, lookahead or
  strategy file.
- Of milestone 7, only part 7A is played. Artifacts that are not creatures,
  triggered abilities and the other additions of 7B and 7C are not.
- No version computes exact win rates.

### What the claims mean

- They are about these chapters, not the printed game. That the chapters match
  the real rules is checked only by examples and rulings.
- Games are played by the strategy the chapters describe, so who wins says
  nothing about best play or a good human player.
- Nothing compares results with real match results.
- Sampling assumes the generator's draws are uniform and independent.

### Proofs and tests

- Lean and Rust with Verus prove. Haskell and C++ only test, on generated
  inputs, so a rare case can be missed.
- A proof is only as good as its statement, which a person has to review. It
  also trusts the prover, the compiler, the libraries and the code the prover
  does not check: reading arguments and files, and printing.
- Lean proves MANA-1.3 only where no instant held adds mana, no creature held
  has toughness 0, and nothing held or on the battlefield has damage enough to
  finish the opponent. One example tests a mana spell that cannot be paid for.
- LOG-1 is proved for less than every state. Lean's proofs cover the legal
  moves of states reached from the deal, and Rust with Verus the legal moves of
  states that could arise in a game, with any legend choice already given to its
  chooser. Neither covers each function of the rules on any state: replaying
  relies on no two permanents sharing a number. Haskell and C++ test it on
  sampled states and moves.
- In Rust with Verus replaying events, and refusing those that disagree with the
  state, is proved about the rules as written out for the proofs. The program
  has no replay of its own to run, so it does not rebuild the games of the
  shared test vectors from their events.
- Rust with Verus's shared turn-game layer reports a move's events but cannot
  apply them to a state, so its other test game does not check that they
  reproduce it.
- Events are reported for a whole move. The steps inside it report nothing
  separately.
- Replay checks the players and cards an event names, not amounts. In combat
  where both players have lifelink, it accepts one player's gain reported as
  the other's.
- [goals.md](goals.md) splits guarantees into clauses. That the clauses cover
  their guarantee is a person's judgement.

### The default strategy

- It may tap its only attacker for the mana to clear a blocker or to ready a
  pump, and may then cast a second such spell with nothing left to attack with.
  This waits for lookahead.
- With one attacker and two creatures that could block it, the first in card
  order needing a companion, the chapters do not fix whether one blocks or both.
  This waits for lookahead too.
- A creature cast can give a mana spell its first target, and casting that spell
  next can strand another creature already chosen. This waits for lookahead.
- A mana spell's pump or grant is aimed at the first creature even where only
  another target would make it payable.

### The game

Only what the chapters describe is played. In particular there are no
mulligans, enchantments, sorceries, planeswalkers, tokens, counters or spells
that counter spells. A spell or ability has at most one target.

### Sizes

A card file or request outside these is refused.

| Limit | Value | Versions |
|---|---|---|
| cards in one deck | at most 10000 | all |
| games in one run | 1 to 100000 | all |
| a seed or stream | 0 to 2^64 - 1 | all |
| one mana cost, all symbols together | at most 10000 | all |
| power, toughness, damage, a bonus or mana added, on a card | at most 20 | all |
| effects in one list | 1 to 6 | all |
| items in one ability's cost | at most 6 | all |
