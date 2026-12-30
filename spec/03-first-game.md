# Milestone 3: a tiny runnable game

Two players, each with a deck of creatures and blank cards, play sampled games.
The cards cost nothing and nobody blocks: the point is a whole game, end to end,
that later milestones grow. These rules are a small part of what the Dafny solver
plays, and give the same winners.

Guarantees from this milestone: DECK-1, GAME-1 to GAME-3 and SAMPLE-1 of
[guarantees.md](guarantees.md), with those of earlier milestones.

## Cards and decks

A card is a creature with a power from 1 to 20, or a blank, written as power 0.
A deck is a number of copies of each. Its **card order** is creatures from the
highest power to the lowest, then blanks.

## A game

Games are numbered from 0. In game `g`, deck A is shuffled with stream `2g` and
deck B with stream `2g + 1`, both with the run's seed: list the deck in card
order and shuffle it as in [milestone 2](02-shuffling.md). A library is drawn
from the front.

Each player starts at 20 life, with the first 7 cards of their library in hand,
or all of it if it holds fewer. A opens even games and B odd ones. Players then
take turns. A turn, for the player taking it:

1. Draw the next card, except on the game's first turn. A player who must draw
   from an empty library loses at once.
2. Attack: the opponent loses life equal to the total power of the creatures
   this player had on the battlefield when the turn began. A player at 0 life
   has lost at once; life does not go below 0.
3. Put every creature in hand onto the battlefield. Blanks stay in hand.

Nothing else happens: there is no hand limit and no mulligan.

Write the turn as a function, free of input and output, from a state and the card
drawn to the next state or the winner, so that the guarantees can be stated
about it.

## The command

    mtg play --deck-a 3=10,1=5,0=25 --deck-b 2=17,0=23 --seed 42 --games 40

prints one line of 40 letters, the winner of games 0 to 39 in order, each `A` or
`B`.

- `--deck-a` and `--deck-b` are comma-separated `power=count` entries. Each power
  appears at most once, in any order. Counts total at most 10000. A deck may be
  empty, written with counts of 0; an empty list is malformed.
- `--seed` is as in `shuffle`. `--games` is from 1 to 100000.
- All numbers are decimal digits only. All four options are required.
- Errors are handled as in `shuffle`.

## Record

`mtg record` takes the options of `play`, with `--game N` for `--games`, and
prints the [record](audit.md) of game N. `--cards` is as from milestone 5.
`mtg audit-rules` and `mtg audit-strategy` are defined there.
Recording changes no winner.

This chapter's part of a record is the draw, the attack, damage, the loser and
the winner.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt), whose winners come from the
  Dafny solver, is reproduced by the built program.
- `check.sh` holds milestone 3.
- SAMPLE-1 includes: a game's winner does not depend on how many games are
  played, or on the order the entries of a deck are written in.
- Before a version merges, the coordinator plays it on many random decks and
  seeds against Dafny's rules. Each disagreement is traced to the code or to
  this chapter, and counted in [metrics.md](metrics.md).
