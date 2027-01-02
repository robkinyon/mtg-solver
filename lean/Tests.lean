import LSpec
import Mtg.Events
import Mtg.Play
import Mtg.Toml

open LSpec Mtg TurnGame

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
  let kite := "Test Kite=1"
  let played := play cards kite kite
  [ (["play", "--cards", cards], "Missing required flag `--deck-a`."),
    (["play", "--cards", cards, "--deck-a", kite, "--seed", "0", "--games", "1"],
      "Missing required flag `--deck-b`."),
    (["play", "--cards", cards, "--deck-a", kite, "--deck-b", kite, "--games", "1"],
      "Missing required flag `--seed`."),
    (["play", "--cards", cards, "--deck-a", kite, "--deck-b", kite, "--seed", "0"],
      "Missing required flag `--games`."),
    (played "0" "1" ++ ["--games", "1"], "Duplicate flag `--games`."),
    (played "18446744073709551616" "1", invalid "18446744073709551616" "seed" "UInt64"),
    (played "0" "0", invalid "0" "games" "Games"),
    (played "0" "100001", invalid "100001" "games" "Games"),
    (played "0" "+1", invalid "+1" "games" "Games") ] ++
  ["", "Test Kite", "Test Kite=", "=1", "Test Kite=1=2", "Test Kite=1,",
      "Test Kite=1, Test Ogre=1", "Test Kite=-1", "Wurm=1", "test kite=1",
      "Test Kite=1,Test Kite=2", "Test Kite=10001",
      "Test Kite=5000,Test Ogre=5001"].flatMap fun deck =>
    [ (play cards deck kite "0" "1", invalid deck "deck-a" "Deck"),
      (play cards kite deck "0" "1", invalid deck "deck-b" "Deck") ]

/-- A card of a card file: its name, type and mana cost, then the other lines. -/
def card (name kind cost : String) (more : List String := []) : String :=
  "\n".intercalate (["[[card]]", s!"name = \"{name}\"", s!"type = \"{kind}\"",
    s!"mana_cost = \"{cost}\""] ++ more) ++ "\n"

/-- An ability of the card above it. -/
def ability (cost effect : String) : String :=
  s!"[[card.ability]]\ncost = [{cost}]\neffect = [{effect}]"

def tap : String := "{ tap = true }"

/-- A land that taps for these letters. -/
def land (name letters : String) : String :=
  card name "Land" "0" [ability tap s!"\{ add_mana = \"{letters}\" }"]

def creature (name cost power toughness : String) (more : List String := []) : String :=
  card name "Creature" cost ([s!"power = {power}", s!"toughness = {toughness}"] ++ more)

def instant (name cost effect : String) : String :=
  card name "Instant" cost [s!"effect = [{effect}]"]

/-- A card file that must be accepted: everything a card may state. -/
def rich : String :=
  "".intercalate [
    land "Taiga" "RG",
    card "Vent" "Land" "0" ["supertypes = [\"Basic\", \"Legendary\"]", ability "{ tap = true }, { mana = \"1\" }"
      "{ damage = 1, target = \"any\" }"],
    creature "Fanatic" "R" "1" "1" ["keywords = [\"flying\", \"vigilance\", \"hexproof\", \"indestructible\"]", ability "{ sacrifice = true }, { mana = \"R\" }"
      "{ damage = 20, target = \"any\" }"],
    creature "Trainer" "G" "0" "20" ["keywords = [\"reach\", \"defender\", \"deathtouch\", \"first_strike\", \"double_strike\"]", "colors = \"\"",
      ability "{ tap = true }, { sacrifice = true }" "{ pump = [20, 0], target = \"creature\" }",
      ability tap "{ add_mana = \"WUBRGWUBRGWUBRGWUBRG\" }"],
    card "Golem" "Artifact Creature" "2" ["power = 2", "toughness = 2"],
    instant "Doom" "2" "{ destroy = true, nonartifact = true, max_toughness = 2, target = \"creature\" }",
    "discount = {target = \"tapped\", generic = 1}\n",
    instant "Six" "R" (", ".intercalate ("{ damage = 1, target = \"any\" }"
      :: List.replicate 5 "{ add_mana = \"R\" }")),
    instant "Quick" "R" "{ grant = \"first_strike\", target = \"creature\" }",
    instant "Shock" "R" "{ target = \"any\", damage = 2 }"]

/-- A card file in which spells that destroy are cast. -/
def doomed : String :=
  "".intercalate [land "Mountain" "R", creature "Bear" "1" "2" "2",
    instant "Doom" "1" "{ destroy = true, target = \"creature\" }"]

/-- Card files that must be refused: each breaks one rule. -/
def refusedFiles : List String :=
  [ "name,type\nA,Land", "card = 1", "card = []\nextra = 1", "[card]\nname = \"A\"",
    "card = [1]",
    -- Every card.
    card "" "Land" "0", card "A,B" "Land" "0", card "A=B" "Land" "0",
    "[[card]]\ntype = \"Land\"\nmana_cost = \"0\"", "[[card]]\nname = \"A\"\nmana_cost = \"0\"",
    "[[card]]\nname = \"A\"\ntype = \"Land\"", card "A" "Spell" "R", card "A" "Land" "1",
    card "A" "Land" "0" ["colors = \"X\""], card "A" "Land" "0" ["colors = 0"],
    card "A" "Land" "0" ["power = 1"], card "A" "Land" "0" ["extra = 1"],
    card "A" "Land" "0" ["name = \"B\""], land "A" "R" ++ land "A" "G",
    -- Creatures.
    creature "A" "" "1" "1", creature "A" "R1" "1" "1", creature "A" "1r" "1" "1",
    creature "A" "1" "21" "1", creature "A" "1" "1" "21", creature "A" "1" "-1" "1",
    creature "A" "1" "\"1\"" "1", card "A" "Creature" "1" ["power = 1"],
    creature "A" "1" "1" "1" ["effect = []"],
    -- Abilities.
    card "A" "Land" "0" ["ability = 1"], card "A" "Land" "0" ["ability = [1]"],
    card "A" "Land" "0" [ability "" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability "{ mana = \"1\" }" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability "{ tap = false }" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability "{ tap = true, sacrifice = true }" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability "{ discard = true }" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability "{ mana = \"0r\" }, { tap = true }" "{ add_mana = \"R\" }"],
    card "A" "Land" "0" [ability tap ""],
    card "A" "Land" "0" [ability tap "{ add_mana = \"\" }"],
    card "A" "Land" "0" [ability tap "{ add_mana = \"RRRRRRRRRRRRRRRRRRRRR\" }"],
    card "A" "Land" "0" [ability tap "{ add_mana = \"1\" }"],
    card "A" "Land" "0" [s!"[[card.ability]]\ncost = [{tap}]"],
    card "A" "Land" "0" [ability tap "{ add_mana = \"R\" }" ++ "\nextra = 1"],
    creature "A" "0" "1" "1" ["keywords = [\"unknown\"]"],
    creature "A" "0" "1" "1" ["keywords = [\"reach\", \"reach\"]"],
    card "A" "Land" "0" ["supertypes = [\"Legendary\", \"Legendary\"]"],
    card "A" "Instant" "0" ["supertypes = [\"Legendary\"]", "effect = [{ damage = 1, target = \"any\" }]"],
    creature "A" "0" "1" "1" ["supertypes = [\"Unknown\"]"],
    -- A cost holds at most six items.
    card "A" "Land" "0" [ability (", ".intercalate (List.replicate 7 tap)) "{ add_mana = \"R\" }"],
    -- Effects.
    instant "A" "R" (", ".intercalate (List.replicate 7 "{ add_mana = \"R\" }")),
    instant "A" "R" "{ damage = 0, target = \"any\" }",
    instant "A" "R" "{ damage = 21, target = \"any\" }", instant "A" "R" "{ damage = 1 }",
    instant "A" "R" "{ damage = 1, target = \"creature\" }",
    instant "A" "R" "{ grant = \"double_strike\", target = \"creature\" }",
    instant "A" "R" "{ pump = [1], target = \"creature\" }",
    instant "A" "R" "{ pump = [21, 1], target = \"creature\" }",
    instant "A" "R" "{ pump = [1, 1], target = \"any\" }",
    instant "A" "R" "{ destroy = false, target = \"creature\" }",
    instant "A" "R" "{ destroy = true, target = \"creature\", nonblack = 1 }",
    -- Two targets: any target, and a creature.
    instant "A" "R" "{ damage = 1, target = \"any\" }, { grant = \"flying\", target = \"creature\" }",
    -- Nothing is both made larger or given a keyword and destroyed.
    instant "A" "R" "{ pump = [1, 1], target = \"creature\" }, { destroy = true, target = \"creature\" }",
    instant "A" "R" "{ destroy = true, target = \"creature\" }, { grant = \"indestructible\", target = \"creature\" }",
    instant "A" "R" "{ draw = 1 }", card "A" "Instant" "R",
    card "A" "Instant" "R" ["effect = 1"], instant "A" "R" "1",
    card "A" "Instant" "R" ["effect = [{ damage = 1, target = \"any\" }]", "power = 1"],
    card "A" "Land" "0" ["born = 1979-05-27"], card "A" "Land" "0" ["extra = 1.5"] ]

/-- One card file written two ways: the cards, the abilities, the items of a cost, the keys and
the colour letters in other orders. -/
def writtenTwice : String × String :=
  let fan (cost effect : String) := ability cost effect
  let damage := "{ damage = 1, target = \"any\" }"
  let twoCosts := "{ sacrifice = true }, { mana = \"R\" }"
  let taiga (first second : String) :=
    card "Taiga" "Land" "0" [ability tap s!"\{ add_mana = \"{first}\" }",
      ability tap s!"\{ add_mana = \"{second}\" }"]
  ("".intercalate [creature "Bear" "1GG" "3" "3", creature "Twin" "1GR" "3" "3",
      creature "Fanatic" "R" "1" "1" [fan twoCosts damage, fan "{ sacrifice = true }" damage],
      instant "Bolt" "R" "{ damage = 3, target = \"any\" }",
      taiga "R" "G", land "Forest" "G", land "Grove" "G", land "Mountain" "R"],
    "".intercalate [land "Mountain" "R", land "Grove" "G",
      "[[card]]\ntoughness = 3\nmana_cost = \"1RG\"\ncolors = \"RG\"\npower = 3\n" ++
        "type = \"Creature\"\nname = \"Twin\"\n",
      instant "Bolt" "R" "{ target = \"any\", damage = 3 }", land "Forest" "G", taiga "G" "R",
      creature "Fanatic" "R" "1" "1" [fan "{ sacrifice = true }" damage,
        fan "{ mana = \"R\" }, { sacrifice = true }" damage],
      creature "Bear" "1GG" "3" "3"])

/-- Decks that can cast nothing, so their games run long with the lands piling up: a card file
and the two decks. It guards the winners of such games. -/
def stuck : String × String × String :=
  ("".intercalate [land "L0" "B", card "Barrens" "Land" "0",
      creature "C1" "G" "1" "3" ["colors = \"RG\""], creature "C0" "W" "4" "4"],
    "C1=25,L0=35,Barrens=11", "L0=13,C1=16,C0=11,Barrens=2")

/-- The name of a card file's card and how many copies a deck takes. -/
def copies (entries : List (String × Nat)) : String :=
  ",".intercalate (entries.map fun (name, count) => s!"{name}={count}")

/-- Decks that between them reach every kind of card, ability and target. -/
def spells : List (String × String) :=
  [ (copies [("Test Jackal", 4), ("Mogg Fanatic", 8), ("Grizzly Bears", 4),
        ("Lightning Bolt", 6), ("Giant Growth", 6), ("Test Terror", 4), ("Taiga", 12),
        ("Mountain", 8), ("Forest", 8)],
      copies [("Kalonian Tusker", 8), ("Test Kite", 6), ("Giant Growth", 8), ("Test Terror", 6),
        ("Forest", 20), ("Taiga", 8), ("Test Pillar", 4)]) ]

/-- The state after these moves, when each is legal and none ends the game. -/
def after (state : State) (moves : List Move) : Option State :=
  moves.foldlM (init := state) fun state move =>
    if move ∈ state.moves then
      match state.apply move with
      | .next next => some next
      | .won _ => none
    else none

/-- Keep clearing a blocker while the only attacker's mana is available. -/
def clearingAfterTap : Bool :=
  let ability : Ability := ⟨[.tap], [.addMana [.red]], rfl⟩
  let source : Card := ⟨"Source", .creature, .nothing, 1, 1, [], [ability], [], [], false, false, false, 0⟩
  let view := (State.start .a [] []).view
  let tapped := { view with
    phase := .firstMain
    battlefield := [⟨0, source, true, true, 0, 0, 0, false, [], false⟩]
    theirBattlefield := [⟨1, source, false, true, 0, 0, 0, false, [], false⟩] }
  !clearing tapped && clearing { tapped with pool := [.red] }

/-- A sacrificed source can still kill a larger creature and gain life. -/
def linkedDamage : Bool :=
  let ping : Ability := ⟨[.sacrifice], [.damage 1], rfl⟩
  let source : Card := ⟨"Asp", .creature, .nothing, 1, 1, [], [ping], [],
    [.lifelink, .deathtouch], false, false, false, 0⟩
  let bear := { source with name := "Bear", keywords := [], abilities := [], toughness := 2 }
  let start := State.start .a [] []
  let state := { start with b := start.b.enter 0 bear }
  let after := state.resolve (.ability .a (1, source.keywords) [.damage 1] (some (.permanent 0)))
  let before := { state with a := state.a.enter 1 source }
  let gifted := { state with a := state.a.enter 1 bear }
  let granted := gifted.attempt .a [] [.grant .deathtouch] (some (.permanent 1))
  let departed := { granted with a := granted.a.bury 1 }
  (departed.resolve (.ability .a (1, []) [.damage 1] (some (.permanent 0)))).b.sweep.battlefield.isEmpty &&
    (answers before.view matches [.ability 1 _ (some (.permanent 0))]) &&
    after.a.life == state.a.life + 1 && after.b.sweep.battlefield.isEmpty &&
    (state.resolve (.ability .a (1, source.keywords) [.damage 1] (some (.permanent 1)))).a.life == state.a.life

/-- The effects of a list that need a target share one, and none happens once it is gone. -/
def severalEffects : Bool :=
  let burst : Card := ⟨"Burst", .instant, .nothing, 0, 0, [], [], [.addMana [.red], .damage 1], [],
    false, false, false, 0⟩
  let twice := { burst with effects := [.damage 1, .damage 1] }
  let bear : Card := ⟨"Bear", .creature, .nothing, 2, 2, [], [], [], [], false, false, false, 0⟩
  let start := State.start .a [] []
  let state := { start with a := start.a.enter 0 bear }
  let cast (card : Card) (target : Target) := state.resolve (.spell .a card (some target))
  let raised := cast { burst with effects := [.pump 1 1, .grant .flying] } (.permanent 0)
  let view := { state.view with phase := .secondMain, hand := [twice], theirLife := 2 }
  (cast twice (.player .b)).b.life == state.b.life - 2 &&
    (cast burst (.player .b)).a.pool == [.red] && (cast burst (.player .b)).b.life == state.b.life - 1 &&
    (cast burst (.permanent 7)).a.pool == [] && (cast burst (.permanent 7)).a.graveyard == [burst] &&
    (raised.find 0).any (fun p => p.toughness == 3 && p.keywords.contains .flying) &&
    (finishes view matches [.spell _ (some (.player .b))])

/-- Granting first strike after early damage must not suppress normal damage. -/
def lateGrant : Bool :=
  let bear : Card := ⟨"Bear", .creature, .nothing, 2, 2, [], [], [], [], false, false, false, 0⟩
  let start := State.start .a [] []
  let state := { start with a := { start.a with battlefield := [(Permanent.entering 0 bear).mark (.damage true) []] } }
  let after := state.attempt .a [] [.grant .firstStrike] (some (.permanent 0))
  (after.find 0).any (fun p => p.keywords.contains .firstStrike && p.combatPower (.damage false) == 2) &&
    after.a.heal.battlefield.all (·.granted.isEmpty)

/-- Recheck current toughness after pumping, even if the base card was legal. -/
def removalFilters : Bool :=
  let bear : Card := ⟨"Bear", .creature, .nothing, 2, 2, [], [], [], [], false, false, false, 0⟩
  let removal := Effect.destroy false true (some 2)
  let target := Permanent.entering 0 bear
  let start := State.start .a [] []
  let state := { start with a := start.a.enter 0 bear }
  let pumped := state.attempt .a [] [.pump 0 1] (some (.permanent 0))
  let shielded := state.attempt .a [] [.grant .indestructible] (some (.permanent 0))
  removal.reaches target &&
    ((pumped.attempt .b [] [removal] (some (.permanent 0))).find 0).any (fun p => p.toughness == 3) &&
    ((shielded.attempt .b [] [removal] (some (.permanent 0))).find 0).isSome &&
    !removal.reaches { target with card := { bear with artifact := true } }

/-- The tapped target saves generic mana but still needs a black mana. -/
def discountedCast : Bool :=
  let spell : Card := ⟨"Kill", .instant, ⟨2, [.black]⟩, 0, 0, [], [],
    [.destroy false false none], [], false, false, false, 3⟩
  let bear := { spell with kind := .creature, effects := [], discount := 0, toughness := 2 }
  let start := State.start .a [] []
  let tapped := { Permanent.entering 0 bear with tapped := true }
  let state := { start with
    a := { start.a with pool := [.black] }
    b := { start.b with battlefield := [tapped, .entering 1 bear] } }
  state.casts false spell == [.cast spell [.black] (some (.permanent 0))]

/-- Ordinary creatures keep every copy. A legend is planned only once per controller. -/
def legendPlan : Bool :=
  let hero : Card := ⟨"Hero", .creature, .nothing, 2, 2, [], [], [], [], false, true, false, 0⟩
  let bear := { hero with name := "Bear", legendary := false }
  let view := { (State.start .a [hero, bear, hero, bear] []).view with phase := .secondMain }
  let first := (Player.deal []).enter 0 hero
  let second := first.enter 1 hero
  -- Two entering leaves both until the controller chooses, before anyone has priority.
  let start := State.start .a [] []
  let chooses : Bool := match ({ start with a := second } : State).grant .a false with
    | .next state =>
      state.moves == [.keep 0, .keep 1] &&
        match state.apply (.keep 1) with
        | .next kept => kept.moves.contains .pass && kept.a.battlefield == [.entering 1 hero]
            && kept.a.graveyard == [hero]
        | .won _ => false
    | .won _ => false
  -- The strategy keeps an untapped one, and among those the one that entered last.
  let keeps := fun (field : List Permanent) number =>
    (keepAim { view with battlefield := field }).is (.keep number)
  chooses && keeps [.entering 0 hero, { Permanent.entering 1 hero with tapped := true }] 0 &&
    keeps second.battlefield 1 &&
    chosen .nothing view == [bear, bear, hero] &&
    chosen .nothing { view with battlefield := [.entering 0 hero] } == [bear, bear]

/-- A mana spell for a creature needs a main phase in which the player can cast it. -/
def ritualTiming : Bool :=
  let ritual : Card := ⟨"Ritual", .instant, .nothing, 0, 0, [], [], [.addMana [.red, .red]], [], false, false, false, 0⟩
  let creature : Card := ⟨"Creature", .creature, ⟨0, [.red, .red]⟩, 2, 2, [], [], [], [], false, false, false, 0⟩
  let state := { State.start .a [ritual, creature] [] with phase := .secondMain }
  !(manaSpells .nothing state.view).isEmpty &&
    (manaSpells .nothing { state.view with active := .b }).isEmpty

/-- A mana spell is paid for so that its creature can follow: the mana of the land the creature
needs is left alone, though that land comes first. -/
def ritualKeeps : Bool :=
  let taps (colors : List Color) : Ability := ⟨[.tap], [.addMana colors], rfl⟩
  let first : Card := ⟨"First", .land, .nothing, 0, 0, [], [taps [.red, .red], taps [.green]], [], [], false, false, false, 0⟩
  let second : Card :=
    ⟨"Second", .land, .nothing, 0, 0, [], [taps [.green], taps [.white], taps [.blue]], [], [], false, false, false, 0⟩
  let ritual : Card :=
    ⟨"Ritual", .instant, ⟨0, [.green]⟩, 0, 0, [], [], [.addMana [.green, .green]], [], false, false, false, 0⟩
  let creature : Card := ⟨"Creature", .creature, ⟨2, [.red, .red]⟩, 2, 2, [], [], [], [], false, false, false, 0⟩
  let state := { State.start .a [ritual, creature] [] with phase := .secondMain }
  let view := { state.view with
    battlefield := [⟨0, first, false, true, 0, 0, 0, false, [], false⟩, ⟨1, second, false, true, 0, 0, 0, false, [], false⟩] }
  match priorityAim [] .nothing view [] with
  | .make (.activate 1 ..) => true
  | _ => false

/-- A mana spell whose damage kills nothing may still go on a creature of the opponent's, but
not when it would also give that creature something. -/
def manaAimsSafely : Bool :=
  let bear : Card := ⟨"Bear", .creature, .nothing, 2, 2, [], [], [], [], false, false, false, 0⟩
  let spark : Card :=
    ⟨"Spark", .instant, .nothing, 0, 0, [], [], [.damage 1, .addMana [.red]], [], false, false, false, 0⟩
  let start := State.start .a [] []
  let state := { start with b := start.b.enter 0 bear, phase := .secondMain }
  let aims (effects : List Effect) := manaTargets state.view { spark with effects }
  aims spark.effects == [some (.player .b), some (.permanent 0)] &&
    aims [.grant .lifelink, .damage 1, .addMana [.red]] == [some (.player .b)] &&
    aims [.grant .lifelink, .addMana [.red]] == []

/-- Step 9 plays a second legendary land where the one controlled is tapped, and not while it is
untapped. -/
def replacesTappedLegend : Bool :=
  let taps : Ability := ⟨[.tap], [.addMana [.red]], rfl⟩
  let shrine : Card := ⟨"Shrine", .land, .nothing, 0, 0, [], [taps], [], [], false, true, false, 0⟩
  let goblin : Card :=
    ⟨"Goblin", .creature, ⟨0, [.red]⟩, 1, 1, [], [], [], [], false, false, false, 0⟩
  let state := { State.start .a [shrine, goblin] [] with phase := .secondMain }
  let beside := fun tapped => { state.view with
    battlefield := [{ Permanent.entering 0 shrine with tapped := tapped }] }
  let plays := fun tapped => (aim [] .nothing (beside tapped) state.moves).is (.land shrine)
  plays true && !plays false

/-- A damage spell may be aimed at either player, the one casting it included. -/
def aimsAtEither : Bool :=
  let taps : Ability := ⟨[.tap], [.addMana [.red]], rfl⟩
  let land : Card := ⟨"Land", .land, .nothing, 0, 0, [], [taps], [], [], false, false, false, 0⟩
  let bolt : Card := ⟨"Bolt", .instant, .nothing, 0, 0, [], [], [.damage 3], [], false, false, false, 0⟩
  let state := { State.start .a [bolt, land] [] with phase := .secondMain }
  [Side.a, .b].all fun side => state.moves.contains (.cast bolt [] (some (.player side)))

/-- With a mana spell held that nothing can pay for, the creatures are still all cast. The proof
of MANA-1.3 leaves such a hand out. -/
def castsPastAnIdleRitual : Bool :=
  let bear : Card := ⟨"Bear", .creature, .nothing, 2, 2, [], [], [], [], false, false, false, 0⟩
  let ritual : Card :=
    ⟨"Ritual", .instant, ⟨0, [.red]⟩, 0, 0, [], [], [.addMana [.red, .red]], [], false, false, false, 0⟩
  -- The default choice casts a bear, and two passes let it resolve.
  let cast := fun (state : State) =>
    if (aim [] .nothing state.view state.moves).is (.cast bear [] none) && state.moves.contains (.cast bear [] none) then
      match state.apply (.cast bear [] none) with
      | .next put => match put.apply .pass with
        | .next passed => match passed.apply .pass with
          | .next next => some next
          | .won _ => none
        | .won _ => none
      | .won _ => none
    else none
  let state := { State.start .a [ritual, bear, bear] [] with phase := .secondMain }
  match (cast state).bind cast with
  | some done => done.a.battlefield.length == 2 && done.a.hand == [ritual]
  | none => false

/-- A creature about to be sacrificed still makes mana for its own ability, unless the ability
taps it. -/
def sacrificePaysOwn : Bool :=
  let makes : Ability := ⟨[.tap], [.addMana [.red]], rfl⟩
  let thrown : Ability := ⟨[.mana ⟨0, [.red]⟩, .sacrifice], [.damage 3], rfl⟩
  let source : Card := ⟨"Source", .creature, .nothing, 1, 1, [], [thrown, makes], [], [], false, false, false, 0⟩
  let state := { State.start .a [] [] with phase := .secondMain }
  let view := { state.view with battlefield := [⟨0, source, false, true, 0, 0, 0, false, [], false⟩] }
  counts view ((Use.ability 0 thrown (some (.player .b))).sources .nothing view) thrown.cost.mana &&
    !counts view ((Use.ability 0 makes none).sources .nothing view) thrown.cost.mana

/-- Whether declare blockers and combat damage still come when the only attacker is destroyed
after being declared (CR 508.8). No card file can give the ability used here. -/
def emptiedCombat : Bool :=
  let ability : Ability := ⟨[.sacrifice], [.destroy false false none], rfl⟩
  let permanent (number : Nat) (kind : Kind) (abilities : List Ability) : Permanent :=
    ⟨number, ⟨s!"{number}", kind, .nothing, 1, 1, [], abilities, [], [], false, false, false, 0⟩, false, true, 0, 0, 0, false, [], false⟩
  let player (held : Permanent) : Player := ⟨20, [], [held], [], 1, 0, .ofList [], []⟩
  let declaring : State :=
    ⟨2, .attackers, .a, .a, .attacking, [], [], [], [], 3,
      player (permanent 1 .creature []), player (permanent 2 .land [ability]), []⟩
  let blocking := after declaring [.attack 1, .done, .pass,
    .activate 2 ability [] (some (.permanent 1)), .pass, .pass, .pass, .pass]
  blocking.any (fun state => (state.phase matches .blockers) && state.attacking.isEmpty) &&
    (blocking.bind (after · [.done, .pass, .pass])).any (·.phase matches .damage false)

deriving instance DecidableEq for Library, Player, Object, Stage, State

/-- Whether two moves led to the same state or the same winner. -/
def agree : Outcome State → Outcome State → Bool
  | .next one, .next other => decide (one = other)
  | .won one, .won other => decide (one = other)
  | _, _ => false

/-- Whether a whole game is rebuilt from its start by the events of its moves alone, each state
and the winner (LOG-1.1, LOG-1.2). -/
def rebuilt (deckA deckB : Deck) (seed : UInt64) (number : Nat) : Bool := Id.run do
  let mut state := opening deckA deckB seed number
  let mut mirror := state
  for _ in [0:100000] do
    let move := creatureGame.choice (strategies deckA deckB) state
    let (made, events) := creatureGame.make state move
    let some replayed := creatureGame.replay events mirror | return false
    unless agree replayed made do return false
    match made, replayed with
    | .next next, .next copy =>
      state := next
      mirror := copy
    | _, _ => return true
  return false

/-- Rebuilds the first `games` games of a pairing, its decks as `mtg play` takes them. -/
def rebuilds (catalog : List Card) (deckA deckB : String) (seed : UInt64) (games : Nat) : Bool :=
  match Deck.parse? catalog deckA, Deck.parse? catalog deckB with
  | some mine, some theirs => (List.range games).all (rebuilt mine theirs seed)
  | _, _ => false

/-- A second legendary copy is played and one of the two kept, each move rebuilt from its
events. -/
def rebuildsAKeep : Bool :=
  let shrine : Card := ⟨"Shrine", .land, .nothing, 0, 0, [], [], [], [], false, true, false, 0⟩
  let start := State.start .a [shrine] []
  let state := { start with
    number := 1, phase := .firstMain, a := { start.a with battlefield := [.entering 0 shrine] } }
  let follows (state : State) (move : Move) : Option State :=
    match state.rebuild (state.events move) with
    | some (.next next) =>
      if move ∈ state.moves ∧ agree (.next next) (state.apply move) then some next else none
    | _ => none
  ((follows state (.land shrine)).bind (follows · (.keep 1))).any fun after =>
    after.a.battlefield.map (·.number) == [1] && after.a.graveyard == [shrine]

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
  let cards := (← vectorsPath "cards.toml").toString
  let emptyDecks ← mtg (play cards "Test Kite=0,Test Ogre=0" "Test Kite=0" "0" "3")
  let largestDecks ← mtg (play cards "Test Ogre=1,Mountain=9999" "Forest=10000" "0" "2")
  let mostGames ← mtg (play cards "Test Kite=1" "Mountain=1" "0" "100000")
  let spelled ← spells.mapM fun (deckA, deckB) => mtg (play cards deckA deckB "1" "300")
  let shuffled ← checked (← vectors "shuffle.txt" shuffleVector)
  let played ← checked (← vectors "play.txt" (playVector cards))
  let rejected ← (rejections ++ playRejections cards).mapM fun (input, problem) =>
    return (input, problem, ← mtg input)
  let (refused, rewritten, long, accepted, destroyed, pack) ← IO.FS.withTempDir fun directory => do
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
    let deck := copies [("Bear", 8), ("Twin", 8), ("Fanatic", 6), ("Bolt", 6), ("Taiga", 6),
      ("Forest", 6), ("Grove", 4), ("Mountain", 8)]
    let (_, first) ← run "first" writtenTwice.1.toUTF8 deck
    let (_, second) ← run "second" writtenTwice.2.toUTF8 deck
    let (_, accepted) ← run "rich" rich.toUTF8
      (copies [("Taiga", 8), ("Vent", 4), ("Fanatic", 8), ("Trainer", 8), ("Doom", 4),
        ("Shock", 6), ("Quick", 6), ("Golem", 6)])
    let (_, destroyed) ← run "doomed" doomed.toUTF8
      (copies [("Mountain", 16), ("Bear", 14), ("Doom", 10)])
    let (_, pack) ← run "pack" (creature "Pack" "0" "3" "2"
      ["keywords = [\"needs_companion\", \"trample\", \"vigilance\", \"lifelink\"]"]).toUTF8 "Pack=12"
    return ([("a missing file", s!"Cannot read the card file `{missing}`.", unread),
      ("a file that is not text", s!"Cannot read the card file `{binary.1}`.", binary.2)]
      ++ broken, (first, second),
      ← do
        let path := directory / "stuck"
        IO.FS.writeFile path stuck.1
        mtg (play path.toString stuck.2.1 stuck.2.2 "7381903310428506509" "8"),
      accepted, destroyed, pack)
  let file ← Data.ofText (← IO.FS.readFile cards)
  let some catalog := file.bind Catalog.ofData? | throw (IO.userError "no card file")
  let richFile ← Data.ofText rich
  let some richCards := richFile.bind Catalog.ofData? | throw (IO.userError "no rich cards")
  let replayed := (← vectors "play.txt" (playVector cards)).all fun
    | ([_, _, _, _, deckA, _, deckB, _, seed, _, games], _) =>
      match seed.toNat?, games.toNat? with
      | some seed, some games => rebuilds catalog deckA deckB (UInt64.ofNat seed) games
      | _, _ => false
    | _ => false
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
    describe "the events of whole games" do
      itBool "rebuild the play vectors" replayed
      itBool "rebuild a choice under the legend rule" rebuildsAKeep
      itBool "rebuild games of spells and abilities"
        (spells.all fun (deckA, deckB) => rebuilds catalog deckA deckB 1 300)
      itBool "rebuild games of every card stated" (rebuilds richCards
        (copies [("Taiga", 8), ("Vent", 4), ("Fanatic", 8), ("Trainer", 8), ("Doom", 4),
          ("Shock", 6), ("Quick", 6), ("Golem", 6)])
        (copies [("Taiga", 8), ("Vent", 4), ("Fanatic", 8), ("Trainer", 8), ("Doom", 4),
          ("Shock", 6), ("Quick", 6), ("Golem", 6)]) 7 300)
    describe "removal" do
      itBool "resolves damage from a sacrificed source" linkedDamage
      itBool "keeps normal damage after a late grant" lateGrant
      itBool "discounts only tapped targets" discountedCast
      itBool "checks artifacts and current toughness" removalFilters
      itBool "gives the effects of a list one target between them" severalEffects
    describe "mana timing" do
      itBool "replaces a tapped legendary land" replacesTappedLegend
      itBool "plans at most one legendary copy" legendPlan
      itBool "casts its creatures past a mana spell it cannot pay for" castsPastAnIdleRitual
      itBool "keeps clearing a blocker after tapping the only attacker" clearingAfterTap
      itBool "waits for the creature's controller to be active" ritualTiming
    describe "a pack of vigilant tramplers" do
      itBool "finishes combat with paired attackers and blockers"
        (pack.exitCode == 0 && pack.stdout.length == 41)
      itBool "keeps what the creature needs when paying for a mana spell" ritualKeeps
      itBool "aims a mana spell where it cannot help the opponent" manaAimsSafely
      itBool "lets a player aim damage at either player" aimsAtEither
      itBool "taps a creature for mana before sacrificing it" sacrificePaysOwn
    describe "a combat whose only attacker is gone" do
      itBool "still has declare blockers and combat damage" emptiedCombat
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
    describe "decks of spells and abilities" do
      itBool "play to the end"
        (spelled.all fun output => output.exitCode == 0 && output.stdout.length == 301)
    describe "a card file stating everything a card may" do
      itBool "is accepted" (accepted.exitCode == 0 && accepted.stdout.length == 41)
    describe "a card file with spells that destroy" do
      itBool "plays to the end" (destroyed.exitCode == 0 && destroyed.stdout.length == 41)
    describe "a card file with its cards, abilities, costs, keys and letters reordered" do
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
