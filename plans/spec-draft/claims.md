# Claims

Draft rows for `guarantees.md` and `goals.md`.

## Guarantees

| ID | Guarantee |
|---|---|
| FFI-1 | Playing through the libraries gives the games the rules and strategy give. |
| FFI-2 | A library asks no caller for a proof, and a refused call changes nothing. |
| LOG-2 | A record holds its game completely, and replays to the same winner. |
| LOG-3 | A run's records are written whole and in game order, or the run fails. |
| METRIC-1 | Every count reported equals its count over the events. |

## Clauses

| ID | Claim | Kind |
|---|---|---|
| FFI-1.1 | Opening a game, then offering, choosing with the strategy and applying until there is a winner, gives the winner `game` gives for those decks, seed and number. | proved |
| FFI-1.2 | Any sequence of move numbers that names a move each time reaches a winner. | proved |
| FFI-1.3 | The compiled libraries give the shared games' winners. | tested |
| FFI-2.1 | Every exported function takes only numbers, text and handles. | checked |
| FFI-2.2 | A call with an input it refuses leaves every game, strategy and tally as it was. | proved |
| FFI-2.3 | A handle that was closed or never made, or is of another kind, is refused. | tested |
| FFI-2.5 | Of two moves applied to one game at once, one is refused. | tested |
| FFI-2.4 | An offer from a library of another fingerprint is refused. | tested |
| PLAY-3.3 | Two games that agree on what the player to move knows make the same offer. | proved |
| LOG-2.1 | A finished game's record is its header, then each move made with the events of that move, in order, then its winner. | proved |
| LOG-2.2 | Reading a record's line gives the move and events it was written from. | proved |
| LOG-2.3 | Replaying the record of a finished game succeeds with its winner. | proved |
| LOG-3.1 | A host writes each game's record once, in game order. | tested |
| LOG-3.2 | A file that cannot be written fails the run, with no winners printed. | tested |
| METRIC-1.1 | A tally's counts are those of the events of the records added to it. | proved |

## Changes to what exists

- **G7.2** becomes: "The log holds every event. The record is proved complete;
  that a host writes it is tested."
- **Which versions.** These apply to the Lean libraries and their hosts, not to
  Haskell. Each version's `check.sh` now requires every ID up to its milestone,
  so `guarantees.md` needs a column naming the versions a guarantee binds, and
  each check reads it.
- **"checked"** is a new kind of clause: a program reads every exported
  function and fails on a forbidden argument.
