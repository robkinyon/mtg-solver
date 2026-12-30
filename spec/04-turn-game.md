# Milestone 4: a layer for two-player turn games

The game of milestone 3 is rebuilt on a layer that knows nothing of cards, so
that other games, and every later rule, go through the same few operations.
Nothing the program prints changes.

Guarantees from this milestone: PLAY-1 to PLAY-3 of
[guarantees.md](guarantees.md), with those of earlier milestones.

## The layer

A package of its own, `turn-game`, with its own tests, meant for other projects.
A game gives it:

- a **state** between two moves, and whose move it is;
- the **legal moves** from a state, at least one;
- what a move does: the next state, or the winner;
- a **view**: what the player to move can see of a state;
- a **count**, a number that every legal move not ending the game lowers.

A **strategy** is given the view and the legal moves, and picks one of them. It
is given nothing else. The layer plays a game out from a state and a strategy
for each player, and returns the winner.

Chance stays outside: whatever is random, such as the order of a library, is
settled in the starting state. A game is then a function of its rules, its
strategies and that state.

## The creature game on the layer

The rules of [milestone 3](03-first-game.md) are unchanged. A turn becomes moves:

- the draw and the attack happen as a turn begins, with no choice made;
- the moves are then **play** a creature of some power held, and **end** the
  turn, which is always legal;
- ending the turn begins the opponent's turn, which may end the game.

The strategy plays a creature while it can, the highest power first, then ends
the turn. A player sees both life totals, both battlefields' total power, the
sizes of both libraries and their own hand: not the order of a library, and not
what the opponent holds.

## Record

The layer also records and audits. A game gives it, for each move, the
[events](audit.md#events) the move makes; the layer writes a
game out, and checks a written game against the legal moves and against given
strategies. It knows nothing of cards, and its tests do this with their other
game.

## Checks

- Every line of [vectors/play.txt](vectors/play.txt) and
  [vectors/shuffle.txt](vectors/shuffle.txt) is still reproduced.
- The package's tests use a game that is not this one, to show the layer stands
  alone.
- The clauses of milestone 3 still hold. Their statements may change to fit the
  new shape, and a person reviews each change.
- `check.sh` holds milestone 4.
