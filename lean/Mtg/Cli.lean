import Cli
import Mtg.Shuffle

namespace Mtg

open Cli

/-- Exit code for a command line that `mtg` does not accept. -/
def usageError : UInt32 := 2

/-- Reports `problem` and the `usage` on standard error. -/
def reject (usage problem : String) : IO UInt32 := do
  IO.eprintln problem
  IO.eprintln usage
  return usageError

/-- Handles a well-formed `mtg shuffle`. -/
def runShuffle (parsed : Parsed) : IO UInt32 :=
  match shuffledLine parsed with
  | .error problem => reject parsed.help problem
  | .ok line => do
    IO.println line
    return 0

def shuffleCommand : Cmd := `[Cli|
  shuffle VIA runShuffle;
  "Shuffles a deck and prints the card numbers in their new order."

  FLAGS:
    cards : Counts; "(required) Copies of card 0, card 1 and so on, comma-separated, \
      at most 10000 in all."
    seed : UInt64; "(required) The seed, from 0 to 2^64 - 1."
    stream : UInt64; "(required) The stream of the seed, from 0 to 2^64 - 1."
]

/-- Handles a well-formed command line with no subcommand, help or version. -/
def runWithoutCommand (parsed : Parsed) : IO UInt32 :=
  reject parsed.help "No subcommand or option given."

/-- The command line of `mtg`. -/
def command : Cmd := `[Cli|
  mtg VIA runWithoutCommand; ["0.1.0"]
  "Estimates Magic: The Gathering matchups by playing sampled games."

  SUBCOMMANDS:
    shuffleCommand
]

/-- Runs `mtg` on its arguments and returns the exit code. -/
def run (args : List String) : IO UInt32 := do
  match command.process args with
  | .error (cmd, problem) => reject cmd.help problem
  | .ok (cmd, parsed) =>
    if parsed.hasFlag "help" then
      cmd.printHelp
      return 0
    if parsed.hasFlag "version" then
      IO.println s!"{cmd.meta.name} {cmd.meta.version!}"
      return 0
    cmd.run parsed

end Mtg
