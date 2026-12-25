import LSpec

open LSpec

/-- Runs the built program; `MTG` names another build of it, for coverage. -/
def mtg (args : List String) : IO IO.Process.Output := do
  let program := (← IO.getEnv "MTG").getD ".lake/build/bin/mtg"
  IO.Process.output { cmd := program, args := args.toArray }

def main (args : List String) : IO UInt32 := do
  let version ← mtg ["--version"]
  let help ← mtg ["--help"]
  let rejected ← [
      ([], "No option given."),
      (["--bogus"], "Unknown flag `--bogus`."),
      (["deck"], "Redundant positional argument `deck`."),
      (["--version", "deck"], "Redundant positional argument `deck`.")
    ].mapM fun (input, problem) => return (input, problem, ← mtg input)
  lspecMain (do
    describe "mtg --version" do
      itBool "exits 0" (version.exitCode == 0)
      itBool "prints the version" (version.stdout == "mtg 0.1.0\n")
      itBool "prints no error" version.stderr.isEmpty
    describe "mtg --help" do
      itBool "exits 0" (help.exitCode == 0)
      itBool "prints the usage" (help.stdout.contains "USAGE:")
      itBool "prints no error" help.stderr.isEmpty
    for (input, problem, output) in rejected do
      describe s!"mtg {input}" do
        itBool "exits 2" (output.exitCode == 2)
        itBool "prints nothing on standard output" output.stdout.isEmpty
        itBool "names the problem" (output.stderr.contains problem)
        itBool "prints the usage" (output.stderr.contains "USAGE:")) args
