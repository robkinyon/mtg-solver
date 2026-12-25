import LSpec

open LSpec

/-- Runs the built program; `MTG` names another build of it, for coverage. -/
def mtg (args : List String) : IO IO.Process.Output := do
  let program := (← IO.getEnv "MTG").getD ".lake/build/bin/mtg"
  IO.Process.output { cmd := program, args := args.toArray }

/-- `mtg shuffle` with these option values. -/
def shuffle (cards seed stream : String) : List String :=
  ["shuffle", "--cards", cards, "--seed", seed, "--stream", stream]

/-- A vector file of the specification, beside the project or inside it. -/
def vectorsFile (name : String) : IO String := do
  let inside : System.FilePath := "spec/vectors" / name
  IO.FS.readFile (if ← inside.pathExists then inside else ".." / inside)

/-- The command line and expected output of each vector, a line of fields separated by `|`. -/
def vectors (name : String) (command : List String → Option (List String × String)) :
    IO (List (List String × String)) := do
  let lines := (← vectorsFile name).splitOn "\n" |>.filter fun line =>
    !line.isEmpty && !line.startsWith "#"
  lines.mapM fun line => do
    let some (input, expected) := command (line.splitOn "|")
      | throw (IO.userError s!"malformed vector: {line}")
    return (input, expected ++ "\n")

/-- `mtg play` with these option values. -/
def play (deckA deckB seed games : String) : List String :=
  ["play", "--deck-a", deckA, "--deck-b", deckB, "--seed", seed, "--games", games]

def shuffleVector : List String → Option (List String × String)
  | [cards, seed, stream, order] => some (shuffle cards seed stream, order)
  | _ => none

def playVector : List String → Option (List String × String)
  | [deckA, deckB, seed, games, winners] => some (play deckA deckB seed games, winners)
  | _ => none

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
    (shuffle "5000,5001" "0" "0", invalid "5000,5001" "cards" "Counts"),
    (["play"], "Missing required flag `--deck-a`."),
    (["play", "--deck-a", "0=1", "--seed", "0", "--games", "1"],
      "Missing required flag `--deck-b`."),
    (["play", "--deck-a", "0=1", "--deck-b", "0=1", "--games", "1"],
      "Missing required flag `--seed`."),
    (["play", "--deck-a", "0=1", "--deck-b", "0=1", "--seed", "0"],
      "Missing required flag `--games`."),
    (play "0=1" "0=1" "0" "1" ++ ["--games", "1"], "Duplicate flag `--games`."),
    (play "0=1" "0=1" "18446744073709551616" "1", invalid "18446744073709551616" "seed" "UInt64"),
    (play "0=1" "0=1" "0" "0", invalid "0" "games" "Games"),
    (play "0=1" "0=1" "0" "100001", invalid "100001" "games" "Games"),
    (play "0=1" "0=1" "0" "+1", invalid "+1" "games" "Games") ] ++
  ["", "1", "1=", "=1", "1=2=3", "1=1,", "1=1, 2=1", "-1=1", "21=1", "1=1,1=2", "0=10001",
      "1=5000,2=5001"].flatMap fun deck =>
    [ (play deck "0=1" "0" "1", invalid deck "deck-a" "Deck"),
      (play "0=1" deck "0" "1", invalid deck "deck-b" "Deck") ]

/-- Runs each vector. -/
def checked (all : List (List String × String)) :
    IO (List (List String × String × IO.Process.Output)) :=
  all.mapM fun (input, expected) => return (input, expected, ← mtg input)

def main (args : List String) : IO UInt32 := do
  let version ← mtg ["--version"]
  let help ← mtg ["--help"]
  let shuffleHelp ← mtg ["shuffle", "--help"]
  let largest ← mtg (shuffle "10000" "0" "0")
  let playHelp ← mtg ["play", "--help"]
  let emptyDecks ← mtg (play "0=0,20=0" "0=0" "0" "3")
  let largestDecks ← mtg (play "20=1,0=9999" "0=10000" "0" "2")
  let mostGames ← mtg (play "1=1" "0=1" "0" "100000")
  let shuffled ← checked (← vectors "shuffle.txt" shuffleVector)
  let played ← checked (← vectors "play.txt" playVector)
  let rejected ← rejections.mapM fun (input, problem) => return (input, problem, ← mtg input)
  lspecMain (do
    describe "mtg --version" do
      itBool "exits 0" (version.exitCode == 0)
      itBool "prints the version" (version.stdout == "mtg 0.1.0\n")
      itBool "prints no error" version.stderr.isEmpty
    for (name, output) in [("mtg --help", help), ("mtg shuffle --help", shuffleHelp),
        ("mtg play --help", playHelp)] do
      describe name do
        itBool "exits 0" (output.exitCode == 0)
        itBool "prints the usage" (output.stdout.contains "USAGE:")
        itBool "prints no error" output.stderr.isEmpty
    for (name, checks) in [("the shuffle vectors", shuffled), ("the play vectors", played)] do
      describe name do
        itBool "are there" (!checks.isEmpty)
        for (input, expected, output) in checks do
          itBool s!"mtg {input}" (output.exitCode == 0 && output.stdout == expected)
    describe "a deck of 10000 cards" do
      itBool "is accepted" (largest.stdout == " ".intercalate (List.replicate 10000 "0") ++ "\n")
    -- A player due a card from an empty library loses, so whoever opens wins.
    describe "empty decks" do
      itBool "are accepted" (emptyDecks.stdout == "ABA\n")
    describe "decks of 10000 cards" do
      itBool "are accepted" (largestDecks.exitCode == 0 && largestDecks.stdout.length == 3)
    describe "100000 games" do
      itBool "are played" (mostGames.exitCode == 0 && mostGames.stdout.length == 100001)
    for (input, problem, output) in rejected do
      describe s!"mtg {input}" do
        itBool "exits 2" (output.exitCode == 2)
        itBool "prints nothing on standard output" output.stdout.isEmpty
        itBool "names the problem" (output.stderr.contains problem)
        itBool "prints the usage" (output.stderr.contains "USAGE:")) args
