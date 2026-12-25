import LSpec

open LSpec

/-- Runs the built program; `MTG` names another build of it, for coverage. -/
def mtg (args : List String) : IO IO.Process.Output := do
  let program := (← IO.getEnv "MTG").getD ".lake/build/bin/mtg"
  IO.Process.output { cmd := program, args := args.toArray }

/-- The specification, beside the project or inside it. -/
def vectorsFile : IO String := do
  let inside : System.FilePath := "spec/vectors/shuffle.txt"
  IO.FS.readFile (if ← inside.pathExists then inside else "../spec/vectors/shuffle.txt")

/-- The command line and expected output of each vector. -/
def vectors : IO (List (List String × String)) := do
  let lines := (← vectorsFile).splitOn "\n" |>.filter fun line =>
    !line.isEmpty && !line.startsWith "#"
  lines.mapM fun line => do
    let [cards, seed, stream, order] := line.splitOn "|"
      | throw (IO.userError s!"malformed vector: {line}")
    return (["shuffle", "--cards", cards, "--seed", seed, "--stream", stream], order ++ "\n")

/-- `mtg shuffle` with these option values. -/
def shuffle (cards seed stream : String) : List String :=
  ["shuffle", "--cards", cards, "--seed", seed, "--stream", stream]

def invalid (value flag type : String) : String :=
  s!"Invalid type of argument `{value}` for flag `--{flag} : {type}`."

/-- Command lines that must fail, each with the problem it must name. -/
def rejections : List (List String × String) :=
  [ ([], "No subcommand or option given."),
    (["--bogus"], "Unknown flag `--bogus`."),
    (["deck"], "Redundant positional argument `deck`."),
    (["--version", "deck"], "Redundant positional argument `deck`."),
    (["shuffle"], "Missing required flag `--cards`."),
    (["shuffle", "--cards", "1", "--stream", "0"], "Missing required flag `--seed`."),
    (["shuffle", "--cards", "1", "--seed", "0"], "Missing required flag `--stream`."),
    (["shuffle", "--cards", "1", "--seed"], "Missing argument for flag `--seed`."),
    (shuffle "1" "0" "0" ++ ["--seed", "0"], "Duplicate flag `--seed`."),
    (shuffle "1" "0" "0" ++ ["extra"], "Redundant positional argument `extra`."),
    (["shuffle", "--help", "--seed", "-1"], invalid "-1" "seed" "UInt64"),
    (shuffle "1" "18446744073709551616" "0", invalid "18446744073709551616" "seed" "UInt64"),
    (shuffle "1" "0" "1_000", invalid "1_000" "stream" "UInt64"),
    (shuffle "1" "" "0", invalid "" "seed" "UInt64"),
    (shuffle "" "0" "0", invalid "" "cards" "Counts"),
    (shuffle "1,,2" "0" "0", invalid "1,,2" "cards" "Counts"),
    (shuffle "1, 2" "0" "0", invalid "1, 2" "cards" "Counts"),
    (shuffle "10001" "0" "0", invalid "10001" "cards" "Counts"),
    (shuffle "5000,5001" "0" "0", invalid "5000,5001" "cards" "Counts") ]

def main (args : List String) : IO UInt32 := do
  let version ← mtg ["--version"]
  let help ← mtg ["--help"]
  let shuffleHelp ← mtg ["shuffle", "--help"]
  let largest ← mtg (shuffle "10000" "0" "0")
  let shuffled ← (← vectors).mapM fun (input, expected) =>
    return (input, expected, ← mtg input)
  let rejected ← rejections.mapM fun (input, problem) => return (input, problem, ← mtg input)
  lspecMain (do
    describe "mtg --version" do
      itBool "exits 0" (version.exitCode == 0)
      itBool "prints the version" (version.stdout == "mtg 0.1.0\n")
      itBool "prints no error" version.stderr.isEmpty
    for (name, output) in [("mtg --help", help), ("mtg shuffle --help", shuffleHelp)] do
      describe name do
        itBool "exits 0" (output.exitCode == 0)
        itBool "prints the usage" (output.stdout.contains "USAGE:")
        itBool "prints no error" output.stderr.isEmpty
    describe "the shuffle vectors" do
      itBool "are there" (!shuffled.isEmpty)
      for (input, expected, output) in shuffled do
        itBool s!"mtg {input}" (output.exitCode == 0 && output.stdout == expected)
    describe "a deck of 10000 cards" do
      itBool "is accepted" (largest.stdout == " ".intercalate (List.replicate 10000 "0") ++ "\n")
    for (input, problem, output) in rejected do
      describe s!"mtg {input}" do
        itBool "exits 2" (output.exitCode == 2)
        itBool "prints nothing on standard output" output.stdout.isEmpty
        itBool "names the problem" (output.stderr.contains problem)
        itBool "prints the usage" (output.stderr.contains "USAGE:")) args
