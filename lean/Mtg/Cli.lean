import Cli

namespace Mtg

open Cli

/-- Exit code for a command line that `mtg` does not accept. -/
def usageError : UInt32 := 2

/-- Reports `problem` and the `usage` on standard error. -/
def reject (usage problem : String) : IO UInt32 := do
  IO.eprintln problem
  IO.eprintln usage
  return usageError

/-- Handles a well-formed command line that asks for neither help nor the version. -/
def runWithoutOption (parsed : Parsed) : IO UInt32 :=
  reject parsed.help "No option given."

/-- The command line of `mtg`. -/
def command : Cmd := `[Cli|
  mtg VIA runWithoutOption; ["0.1.0"]
  "Estimates Magic: The Gathering matchups by playing sampled games."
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
