import Cli
import Mtg.Play
import Mtg.Shuffle
import Mtg.Toml

namespace Mtg

open Cli

/-- Exit code for a command line that `mtg` does not accept. -/
def usageError : UInt32 := 2

/-- Reports `problem` and the `usage` on standard error. -/
def reject (usage problem : String) : IO UInt32 := do
  IO.eprintln problem
  IO.eprintln usage
  return usageError

/-- Prints the line a subcommand computes from its options, or rejects them. -/
def runLine (line : Parsed → Except String String) (parsed : Parsed) : IO UInt32 :=
  match line parsed with
  | .error problem => reject parsed.help problem
  | .ok line => do
    IO.println line
    return 0

def runShuffle : Parsed → IO UInt32 := runLine shuffledLine

/-- Reads the card file, then plays. A file that cannot be read is a bad value like any
other. -/
def runPlay (parsed : Parsed) : IO UInt32 := do
  match required parsed "cards" String with
  | .error problem => reject parsed.help problem
  | .ok path =>
    match ← (IO.FS.readFile path).toBaseIO with
    | .ok file => runLine (playedLine path (← Data.ofText file)) parsed
    | .error _ => reject parsed.help s!"Cannot read the card file `{path}`."

def shuffleCommand : Cmd := `[Cli|
  shuffle VIA runShuffle;
  "Shuffles a deck and prints the card numbers in their new order."

  FLAGS:
    cards : Counts; "(required) Copies of card 0, card 1 and so on, comma-separated, \
      at most 10000 in all."
    seed : UInt64; "(required) The seed, from 0 to 2^64 - 1."
    stream : UInt64; "(required) The stream of the seed, from 0 to 2^64 - 1."
]

def playCommand : Cmd := `[Cli|
  play VIA runPlay;
  "Plays sampled games and prints the winner of each, A or B."

  FLAGS:
    cards : String; "(required) The card file, TOML."
    "deck-a" : String; "(required) Deck A as comma-separated name=count entries, at most \
      10000 cards in all."
    "deck-b" : String; "(required) Deck B, written as deck A is."
    seed : UInt64; "(required) The seed, from 0 to 2^64 - 1."
    games : Games; "(required) How many games to play, from 1 to 100000."
]

/-- Handles a well-formed command line with no subcommand, help or version. -/
def runWithoutCommand (parsed : Parsed) : IO UInt32 :=
  reject parsed.help "No subcommand or option given."

/-- The command line of `mtg`. -/
def command : Cmd := `[Cli|
  mtg VIA runWithoutCommand; ["0.1.0"]
  "Estimates Magic: The Gathering matchups by playing sampled games."

  SUBCOMMANDS:
    shuffleCommand;
    playCommand
]

/-- Runs `mtg` on its arguments and returns the exit code. -/
def run (args : List String) : IO UInt32 := do
  match command.process args with
  | .error (cmd, problem) => reject cmd.help problem
  | .ok (cmd, parsed) =>
    if parsed.hasFlag "help" && parsed.hasFlag "version" then
      return ← reject parsed.help "Choose either --help or --version."
    if parsed.hasFlag "help" then
      cmd.printHelp
      return 0
    if parsed.hasFlag "version" then
      IO.println s!"{cmd.meta.name} {cmd.meta.version!}"
      return 0
    cmd.run parsed

end Mtg
