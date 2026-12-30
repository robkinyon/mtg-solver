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
| LOG-1 | 3 | Every change to the state comes with events that reproduce it. |
| LOG-2 | 3 | A run's log holds every game asked for, each with every move, in order, from the deal to the winner. |
| LOG-3 | 3 | The rules audit accepts a log exactly when its games are ones the rules allow, from the shuffles their seed gives. |
| LOG-4 | 3 | Logging and metrics change no winner. |
| LOG-5 | 3 | A run gives the same log, byte for byte, in every version. |
| LOG-6 | 3 | Every event is handed to the writer once, in order. |
| METRIC-1 | 3 | Each count in the metrics is that count over the run's events. |
| STRAT-1 | 3 | The strategy audit accepts a record exactly when every move is its recorded strategy's choice. |
| PLAY-4 | 4 | The moves offered are exactly those the rules allow. |
| CARDS-1 | 5 | Card names in a catalog are non-empty and unique. |
| CARDS-2 | 5 | The order of the catalog's rows changes nothing. |
| CARDS-3 | 5 | The order a card's colors are written in changes nothing. |
| DECK-2 | 5 | The opening hand and the cards left add up to the deck, card by card. |
| MANA-1 | 5 | Casting spends exactly the cost's total, and only mana that was in the pool. |
| MANA-2 | 5 | Mana and lands a payment does not use stay as they were. |
| MANA-3 | 5 | A mana pool does not carry over from one phase to the next. |
| MANA-4 | 5 | Mana is made only by paying an ability's cost. |
| TURN-1 | 5 | A turn advances the turn number by exactly one. |
| TURN-2 | 5 | Nothing raises a life total. |
| TURN-3 | 5 | Playing cards never adds a card to the hand; only draws and returns do. |
| TURN-4 | 5 | A player plays no more lands in a turn than their allowance. |
| TURN-5 | 5 | Every action uses something up, so a phase ends. |
| TURN-6 | 5 | A card is played only if it is held, affordable and legal in that phase. |
| TURN-7 | 5 | Each phase of a turn allows only what belongs to it. |
| COMBAT-1 | 6 | A creature that has blocked is not available to block again in that combat. |
| COMBAT-2 | 6 | Removing a creature never increases what is on the battlefield. |
| COMBAT-3 | 6 | A creature with toughness 0 or damage at least its toughness leaves the battlefield before any player moves again. |
| SPELL-1 | 6 | Resolving spells never changes the turn or the phase. |
| SPELL-2 | 6 | A chosen target is on the battlefield or is a player. |
| SPELL-3 | 6 | The stack resolves last in, first out, and only after both players pass one after the other. |
| SPELL-4 | 6 | A spell or ability whose target is no longer legal changes nothing but its own place. |
| DECK-3 | 6 | Every card of a deck is in exactly one place: library, hand, stack, battlefield or graveyard. |
| HOLD-1 | 6 | A strategy that holds a spell for the opponent's turn can still cast it then: its other casts leave the spell's cost payable. |
| GAME-4 | 6 | A player with no life left loses when a player would next receive priority. |
| GAME-5 | 3 | Each player starts at 20 life. |
| TURN-8 | 6 | Untapping, the end of combat and cleanup do what the chapter says, and nothing else. |
| COMBAT-4 | 6 | Combat damage is dealt as the chapter says. |
| SPELL-5 | 6 | A spell or ability that resolves with a legal target, or none to choose, does exactly what it says. |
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
