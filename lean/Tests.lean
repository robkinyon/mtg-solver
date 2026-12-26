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
def vectorsPath (name : String) : IO System.FilePath := do
  let inside : System.FilePath := "spec/vectors" / name
  return if ← inside.pathExists then inside else ".." / inside

/-- The command line and expected output of each vector, a line of fields separated by `|`. -/
def vectors (name : String) (command : List String → Option (List String × String)) :
    IO (List (List String × String)) := do
  let lines := (← IO.FS.readFile (← vectorsPath name)).splitOn "\n" |>.filter fun line =>
    !line.isEmpty && !line.startsWith "#"
  lines.mapM fun line => do
    let some (input, expected) := command (line.splitOn "|")
      | throw (IO.userError s!"malformed vector: {line}")
    return (input, expected ++ "\n")

/-- `mtg play` with these option values. -/
def play (cards deckA deckB seed games : String) : List String :=
  ["play", "--cards", cards, "--deck-a", deckA, "--deck-b", deckB, "--seed", seed,
    "--games", games]

def shuffleVector : List String → Option (List String × String)
  | [cards, seed, stream, order] => some (shuffle cards seed stream, order)
  | _ => none

def playVector (cards : String) : List String → Option (List String × String)
  | [deckA, deckB, seed, games, winners] => some (play cards deckA deckB seed games, winners)
  | _ => none

def invalid (value flag type : String) : String :=
  s!"Invalid type of argument `{value}` for flag `--{flag} : {type}`."

/-- Command lines that must fail, each with the problem it must name. -/
def rejections : List (List String × String) :=
  [ ([], "No subcommand or option given."),
    (["--bogus"], "Unknown flag `--bogus`."),
    (["--help", "--version"], "Choose either --help or --version."),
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
    (["play"], "Missing required flag `--cards`.") ]

/-- The command lines of `mtg play` that must fail, given the path of a good card file. -/
def playRejections (cards : String) : List (List String × String) :=
  let played := play cards "Kite=1" "Kite=1"
  [ (["play", "--cards", cards], "Missing required flag `--deck-a`."),
    (["play", "--cards", cards, "--deck-a", "Kite=1", "--seed", "0", "--games", "1"],
      "Missing required flag `--deck-b`."),
    (["play", "--cards", cards, "--deck-a", "Kite=1", "--deck-b", "Kite=1", "--games", "1"],
      "Missing required flag `--seed`."),
    (["play", "--cards", cards, "--deck-a", "Kite=1", "--deck-b", "Kite=1", "--seed", "0"],
      "Missing required flag `--games`."),
    (played "0" "1" ++ ["--games", "1"], "Duplicate flag `--games`."),
    (played "18446744073709551616" "1", invalid "18446744073709551616" "seed" "UInt64"),
    (played "0" "0", invalid "0" "games" "Games"),
    (played "0" "100001", invalid "100001" "games" "Games"),
    (played "0" "+1", invalid "+1" "games" "Games") ] ++
  ["", "Kite", "Kite=", "=1", "Kite=1=2", "Kite=1,", "Kite=1, Ogre=1", "Kite=-1", "Wurm=1",
      "kite=1", "Kite=1,Kite=2", "Kite=10001", "Kite=5000,Ogre=5001"].flatMap fun deck =>
    [ (play cards deck "Kite=1" "0" "1", invalid deck "deck-a" "Deck"),
      (play cards "Kite=1" deck "0" "1", invalid deck "deck-b" "Deck") ]

def header : String := "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors"

/-- Card files that must be refused: each breaks one rule. -/
def refusedFiles : List String :=
  [ "", "name\ttype\nA\tLand\t0\tR\t0\t0\t0" ] ++
  [ "\tLand\t0\tR\t0\t0\t0", "A,B\tLand\t0\tR\t0\t0\t0", "A=B\tLand\t0\tR\t0\t0\t0",
    "A\tSpell\tR\t0\t0\t0\tR", "A\tLand\t1\tR\t0\t0\t0", "A\tLand\t0\tR\t1\t0\t0",
    "A\tLand\t0\tR\t0\t1\t0", "A\tLand\t0\tX\t0\t0\t0", "A\tLand\t0\t\t0\t0\t0",
    "A\tCreature\t\t0\t1\t1\t0", "A\tCreature\tR1\t0\t1\t1\t0",
    "A\tCreature\t1r\t0\t1\t1\t0", "A\tCreature\t1\tR\t1\t1\t0",
    "A\tCreature\t10000G\t0\t1\t1\t0", "A\tCreature\t0\t0\t20\t0\t0",
    "A\tCreature\t1\t0\t21\t1\t0", "A\tCreature\t1\t0\t1\t21\t0",
    "A\tCreature\t1\t0\t-1\t1\t0", "A\tCreature\t1\t0\t1\t\t0",
    "A\tCreature\t1\t0\t1\t1\t", "A\tCreature\t1\t0\t1\t1", "A\tCreature\t1\t0\t1\t1\t0\t",
    "A\tLand\t0\tR\t0\t0\t0\nA\tLand\t0\tG\t0\t0\t0" ].map (header ++ "\n" ++ ·)

/-- One card file written two ways: the rows, and the colour letters in them, in other orders. -/
def writtenTwice : String × String :=
  let file (rows : List String) := "\n".intercalate (header :: rows) ++ "\n"
  (file ["Bear\tCreature\t1GG\t0\t3\t3\tG", "Twin\tCreature\t1GR\t0\t3\t3\tGR",
      "Taiga\tLand\t0\tRG\t0\t0\t0", "Forest\tLand\t0\tG\t0\t0\t0",
      "Grove\tLand\t0\tG\t0\t0\t0", "Mountain\tLand\t0\tR\t0\t0\t0"],
    file ["Mountain\tLand\t0\tR\t0\t0\t0", "Grove\tLand\t0\tG\t0\t0\t0", "",
      "Twin\tCreature\t1RG\t0\t3\t3\tRG", "Forest\tLand\t0\tG\t0\t0\t0",
      "Taiga\tLand\t0\tGR\t0\t0\t0", "Bear\tCreature\t1GG\t0\t3\t3\tG"])

/-- Decks that can cast nothing, so their games run long with the lands piling up: a card file
and the two decks. It guards the winners of such games. -/
def stuck : String × String × String :=
  ("\n".intercalate [header, "L0\tLand\t0\tB\t0\t0\t0", "Barrens\tLand\t0\t0\t0\t0\t0",
      "C1\tCreature\tG\t0\t1\t3\tRG", "C0\tCreature\tW\t0\t4\t4\tW"] ++ "\n",
    "C1=25,L0=35,Barrens=11", "L0=13,C1=16,C0=11,Barrens=2")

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
  let cards := (← vectorsPath "cards.tsv").toString
  let emptyDecks ← mtg (play cards "Kite=0,Ogre=0" "Kite=0" "0" "3")
  let largestDecks ← mtg (play cards "Ogre=1,Mountain=9999" "Forest=10000" "0" "2")
  let mostGames ← mtg (play cards "Kite=1" "Mountain=1" "0" "100000")
  let shuffled ← checked (← vectors "shuffle.txt" shuffleVector)
  let played ← checked (← vectors "play.txt" (playVector cards))
  let rejected ← (rejections ++ playRejections cards).mapM fun (input, problem) =>
    return (input, problem, ← mtg input)
  let (refused, rewritten, long) ← IO.FS.withTempDir fun directory => do
    let run (name : String) (contents : ByteArray) (deck : String) := do
      let path := directory / name
      IO.FS.writeBinFile path contents
      return (path.toString, ← mtg (play path.toString deck deck "7" "40"))
    let binary ← run "binary" ⟨#[0xff, 0xfe]⟩ "A=1"
    let missing := (directory / "missing").toString
    let unread ← mtg (play missing "A=1" "A=1" "0" "1")
    let broken ← refusedFiles.zipIdx.mapM fun (contents, number) => do
      let (path, output) ← run s!"refused{number}" contents.toUTF8 "A=1"
      return (contents, s!"The card file `{path}` is refused.", output)
    let deck := "Bear=8,Twin=8,Taiga=6,Forest=6,Grove=4,Mountain=8"
    let (_, first) ← run "first" writtenTwice.1.toUTF8 deck
    let (_, second) ← run "second" writtenTwice.2.toUTF8 deck
    return ([("a missing file", s!"Cannot read the card file `{missing}`.", unread),
      ("a file that is not text", s!"Cannot read the card file `{binary.1}`.", binary.2)]
      ++ broken, (first, second),
      ← do
        let path := directory / "stuck"
        IO.FS.writeFile path stuck.1
        mtg (play path.toString stuck.2.1 stuck.2.2 "7381903310428506509" "8"))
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
    describe "decks that can cast nothing" do
      itBool "play the same games" (long.stdout == "AAAAAAAA\n")
    describe "a card file with its rows and colour letters reordered" do
      itBool "plays the same games"
        (rewritten.1.exitCode == 0 && rewritten.1.stdout == rewritten.2.stdout)
    for (input, problem, output) in
        rejected.map (fun (input, problem, output) => (s!"mtg {input}", problem, output))
          ++ refused do
      describe input do
        itBool "exits 2" (output.exitCode == 2)
        itBool "prints nothing on standard output" output.stdout.isEmpty
        itBool "names the problem" (output.stderr.contains problem)
        itBool "prints the usage" (output.stderr.contains "USAGE:")) args
