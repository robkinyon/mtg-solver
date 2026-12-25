import Mtg

/-! Command line. Unverified: file syntax, option reading and report text. -/
open Mtg

def fail {α} (message : String) : IO α := throw (IO.userError message)

def orFail {α} (what : String) : Option α → IO α
  | some a => pure a
  | none => fail what

def parseColor : Char → Option Color
  | 'W' => some .white | 'U' => some .blue | 'B' => some .black
  | 'R' => some .red | 'G' => some .green | 'C' => some .colorless | _ => none

def parsePool (text : String) : Option Pool :=
  text.toList.foldlM (fun p c => (parseColor c).map fun c => p.add (manaOf c 1)) {}

def parseColors (text : String) : Option (List Color) := do
  let symbols ← (if text = "0" then [] else text.toList).mapM parseColor
  return allColors.filter (· ∈ symbols)

def parseCost (text : String) : Option Cost := do
  let digits := text.toList.takeWhile Char.isDigit
  let colored ← parsePool (String.ofList (text.toList.drop digits.length))
  return ⟨(String.ofList digits).toNat?.getD 0, colored⟩

def parseCard (line : String) : Option CardDefinition := do
  match line.splitOn "\t" with
  | [name, kind, cost, tap, damage, sacMana, sacDamage, power, toughness, cry, companion, reflect,
      pump, destroy, colored] =>
    let k ← match kind with
      | "Land" => some Kind.land | "Instant" => some .instant | "Artifact" => some .artifact
      | "Creature" | "Artifact Creature" => some .creature | _ => none
    let ability ← match sacMana.toNat? with
      | some 0 => do
        let d ← sacDamage.toNat?
        pure (if d = 0 then Ability.none else .sacrificeForDamage d)
      | some n => pure (.sacrificeForMana n)
      | none => (parsePool sacMana).map .sacrificeForFixedMana
    return { name, kind := k, cost := ← parseCost cost, tap := ← parseColors tap
             castDamage := ← damage.toNat?, ability, power := ← power.toNat?
             toughness := ← toughness.toNat?, battleCry := ← cry.toNat?
             requiresCompanion := companion != "0", reflect := reflect != "0", pump := ← pump.toNat?
             destroy := destroy != "0", colors := ← parseColors colored
             artifactCreature := kind = "Artifact Creature" }
  | _ => none

def readLines (path : String) : IO (List String) := do
  return (← IO.FS.readFile path).splitOn "\n" |>.map fun l => (l.dropSuffix "\r").toString

def loadCatalog (path : String) : IO (List CardDefinition) := do
  let records ← ((← readLines path).drop 1 |>.filter (· != "")).mapM fun line =>
    orFail s!"bad catalog line: {line}" (parseCard line)
  unless (records.map (·.name)).Nodup do fail "duplicate card name"
  return canonical records

def words (s : String) : List String :=
  (s.split Char.isWhitespace).toStringList.filter (· != "")

def normalized (name : String) : String := " ".intercalate (words name.toLower)

def readDeck (path : String) (names : List String) : IO (List Nat) := do
  let index := names.map normalized
  let find := fun (name : String) => index.idxOf? (normalized name)
  let mut counts := List.replicate names.length 0
  for raw in ← readLines path do
    let line := " ".intercalate (words ((raw.dropPrefix "\uFEFF").toString))
    if line = "" || line.toLower = "deck" then continue
    if line.toLower = "sideboard" then break
    match words line with
    | count :: rest =>
      let n ← orFail s!"{path}: bad card count in '{line}'" count.toNat?
      let name := " ".intercalate rest
      -- Arena exports can append a set code and collector number.
      let base := (name.splitOn " (").head!
      let i ← orFail s!"{path}: unsupported card \"{name}\"" (find name <|> find base)
      counts := counts.modify i (· + n)
    | [] => pure ()
  return counts

def parseStyle : String → Option Combat
  | "\"always\"" | "true" => some .always
  | "\"trade\"" => some .trade
  | "\"safe\"" => some .safe
  | "\"never\"" | "false" => some .never
  | _ => none

def setKey (s : Strategy) (key value : String) : Option Strategy := do
  let flag : Option Bool := if value = "true" then some true else if value = "false" then some false else none
  match key with
  | "lookahead" => return { s with lookahead := ← value.toNat? }
  | "go_face_at_life" => return { s with goFaceAtLife := ← value.toNat? }
  | "kill_min_power" => return { s with killMinPower := ← value.toNat? }
  | "attack" => return { s with attack := ← parseStyle value }
  | "block" => return { s with block := ← parseStyle value }
  | "prefer_creatures" => return { s with preferCreatures := ← flag }
  | "prefer_affordable_lands" => return { s with preferAffordableLands := ← flag }
  | "reserve_mana_creatures" => return { s with reserveManaCreatures := ← flag }
  | "conserve_sacrifice_mana" => return { s with conserveSacrificeMana := ← flag }
  | "pump_combat" => return { s with pumpCombat := ← flag }
  | "prefer_strongest_target" => return { s with preferStrongestTarget := ← flag }
  | "redirect_damage" => return { s with redirectDamage := ← flag }
  | "defensive_replies" => return { s with defensiveReplies := ← flag }
  | _ => none

def loadStrategy (path : String) : IO Strategy := do
  let mut s : Strategy := {}
  let mut seen : List String := []
  for raw in ← readLines path do
    let line := " ".intercalate (words (raw.splitOn "#").head!)
    if line = "" then continue
    match line.splitOn "=" with
    | [key, value] =>
      let key := key.trimAscii.toString
      if key ∈ seen then fail s!"{path}: duplicate strategy key {key}"
      seen := key :: seen
      s ← orFail s!"{path}: bad strategy line '{line}'"
        (setKey s key value.trimAscii.toString)
    | _ => fail s!"{path}: expected key = value"
  return s

/-! ## Reports -/

def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- Round half up, with more digits for a nonzero ratio that would show as zero. -/
def percentage (numerator denominator : Nat) : String :=
  let rec go (base digits : Nat) (fuel : Nat) : String :=
    let scaled := numerator * (100 * base)
    let units := scaled / denominator + (if scaled % denominator ≥ (denominator + 1) / 2 then 1 else 0)
    let shown := s!"{units / base}.{pad digits (units % base)}%"
    if units > 0 || numerator = 0 then shown else
      match fuel with
      | 0 => shown
      | more + 1 => go (base * 10) (digits + 1) more
  go 100 2 4

def dealCount (n : Nat) : String :=
  let digits := (toString n).toList
  let d := digits ++ ['0', '0']
  s!"{d[0]!}.{d[1]!}{d[2]!}e+{digits.length - 1}"

def quote (n : Nat) : String := s!"\"{n}\""

/-! ## Commands -/

structure Options where
  values : List (String × String)
  json : Bool

def Options.get (o : Options) (key : String) : Option String := o.values.lookup key

def Options.nat (o : Options) (key : String) : IO (Option Nat) :=
  match o.get key with
  | none => pure none
  | some v => some <$> orFail s!"{key} must be a non-negative integer" v.toNat?

def parseOptions : List String → List (String × String) → Bool → IO Options
  | [], values, json => pure ⟨values, json⟩
  | "--json" :: rest, values, _ => parseOptions rest values true
  | key :: value :: rest, values, json =>
    if key ∈ ["--deck", "--deck-a", "--deck-b", "--lookahead", "--strategy", "--strategy-a",
        "--strategy-b", "--max-states", "--games", "--seed", "--grain"]
    then parseOptions rest ((key, value) :: values) json
    else fail s!"Unknown option '{key}'"
  | [key], _, _ => fail s!"Unknown option or missing value '{key}'"

structure Setup where
  names : List String
  /-- Counts in each deck of the cards that appear in any. -/
  decks : List (Array Nat)
  cards : Cards

def setup (deckPaths : List String) : IO Setup := do
  let catalog ← loadCatalog ((← IO.getEnv "MTG_CARD_CATALOG").getD "dafny/cards.tsv")
  let counts ← deckPaths.mapM (readDeck · (catalog.map (·.name)))
  let active := (List.range catalog.length).filter fun i => counts.any fun c => c.getD i 0 > 0
  let definitions := active.map fun i => catalog[i]!
  return ⟨definitions.map (·.name), counts.map fun c => (active.map fun i => c.getD i 0).toArray,
    (definitions.map (·.compile)).toArray⟩

def policy (o : Options) (seat : Option String) : IO Strategy := do
  let path := (seat.bind o.get) <|> o.get "--strategy" <|> (← IO.getEnv "MTG_STRATEGY")
  loadStrategy (path.getD "dafny/strategies/aggro.toml")

def goldfish (o : Options) : IO Unit := do
  let s ← setup [← orFail "--deck is required" (o.get "--deck")]
  let deck := s.decks.head!
  let strategy ← policy o none
  let lookahead := (← o.nat "--lookahead").getD strategy.lookahead
  let budget := (← o.nat "--max-states").getD
    (((← IO.getEnv "MTG_MAX_STATES").bind String.toNat?).getD 0)
  match Goldfish.analyze s.cards strategy lookahead deck 7 20 budget with
  | .error e => fail e
  | .ok r =>
    let all := r.processed + r.unknown
    if o.json then
      let rest := if r.unknown = 0 then "" else s!",\"unknown\":{quote r.unknown}"
      IO.println s!"\{\"deals\":{quote all},\"turns\":[{",".intercalate (r.turnCounts.toList.map quote)}],\"exhausted\":{quote r.exhausted}{rest}}"
    else
      unless r.unknown = 0 do fail "Bounded results are only reported with --json."
      let size := total deck
      let listed := (s.names.zip deck.toList).map fun (n, c) => s!"{n}: {c}"
      IO.println s!"Deck: {size} cards across {s.cards.size} card types ({", ".intercalate listed})"
      IO.println s!"Opening draw: {min 7 size}; opponent life: 20"
      IO.println s!"Complete deals processed: {dealCount all}"
      for turn in List.range' 1 (size - min 7 size + 1) do
        let n := r.turnCounts.getD turn 0
        unless n = 0 do IO.println s!"Turn {turn}: {percentage n r.processed}"
      IO.println s!"Exhausted: {percentage r.exhausted r.processed}"

private unsafe def persistImpl (value : α) : IO α := Runtime.markPersistent value

/-- Trusted. Stops reference counting a value that lasts as long as the process. -/
@[implemented_by persistImpl] private def persist (value : α) : IO α := pure value

/-- Games are played in batches, as the Rust sampler does, to bound memory. -/
def montecarlo (o : Options) : IO Unit := do
  let s ← setup [← orFail "--deck-a is required" (o.get "--deck-a"),
    ← orFail "--deck-b is required" (o.get "--deck-b")]
  let lookahead ← o.nat "--lookahead"
  let seat := fun name => do
    let p ← policy o (some name)
    pure { p with lookahead := lookahead.getD p.lookahead }
  let seats : Seats := ⟨← seat "--strategy-a", ← seat "--strategy-b"⟩
  let games ← orFail "--games is required" (← o.nat "--games")
  let seed ← orFail "--seed is required" (← o.nat "--seed")
  let grain := (← o.nat "--grain").getD 4
  -- Trusted: every task reads these values. Marking them persistent ends their
  -- atomic reference counting, which the threads would otherwise contend for.
  let (cards, seats, a, b) ← persist (s.cards, seats, s.decks[0]!, s.decks[1]!)
  let play := fun game => (game % 2, playGame cards seats a b 7 20 seed.toUInt64 game)
  let mut wins := #[0, 0]
  let mut done := 0
  for _ in List.range (2 * games / 16384 + 1) do
    let batch := min 16384 (2 * games - done)
    for (seating, winner) in parMap grain play (List.range' done batch) do
      if winner = .a then wins := wins.modify seating (· + 1)
    done := done + batch
  let report := fun i => s!"\{\"a_wins\":{quote wins[i]!},\"b_wins\":{quote (games - wins[i]!)}}"
  IO.println s!"\{\"games_per_seating\":{quote games},\"seed\":{quote seed},\"a_on_play\":{report 0},\"b_on_play\":{report 1}}"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "montecarlo" :: rest => montecarlo (← parseOptions rest [] false)
    | _ => goldfish (← parseOptions args [] false)
    return 0
  catch e =>
    IO.eprintln e.toString
    return 2
