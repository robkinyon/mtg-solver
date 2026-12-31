/-! Cards, the card file and card order. Reviewed by a person.

The file is TOML. `Toml.lean` hands its text to the reader Lean ships and gives back `Data`, the
plain tree this file reads cards from. -/

namespace Mtg

/-- A decimal number: digits alone, so no sign, spaces or separators. -/
def decimal? (text : String) : Option Nat :=
  if text.all Char.isDigit then text.toNat? else none

/-! ## Colours and mana -/

inductive Color where
  | white
  | blue
  | black
  | red
  | green
deriving DecidableEq

/-- The colours in the order `W`, `U`, `B`, `R`, `G`. -/
def Color.all : List Color := [.white, .blue, .black, .red, .green]

/-- The place of a colour in `Color.all`. -/
def Color.rank : Color → Nat
  | .white => 0
  | .blue => 1
  | .black => 2
  | .red => 3
  | .green => 4

def Color.ofLetter? : Char → Option Color
  | 'W' => some .white
  | 'U' => some .blue
  | 'B' => some .black
  | 'R' => some .red
  | 'G' => some .green
  | _ => none

/-- The same colours, as often, in the order of `Color.all`. -/
def Color.sorted (colors : List Color) : List Color :=
  Color.all.flatMap fun color => List.replicate (colors.count color) color

/-- The same colours, each once, in the order of `Color.all`. -/
def Color.set (colors : List Color) : List Color :=
  Color.all.filter (· ∈ colors)

/-- An amount of mana. -/
structure ManaCost where
  generic : Nat
  /-- The colour letters, in the order of `Color.all` where read from a file. -/
  colored : List Color
deriving DecidableEq

def ManaCost.total (cost : ManaCost) : Nat := cost.generic + cost.colored.length

/-- No mana at all. -/
def ManaCost.nothing : ManaCost := ⟨0, []⟩

/-- Two costs paid together. -/
def ManaCost.add (first second : ManaCost) : ManaCost :=
  ⟨first.generic + second.generic, first.colored ++ second.colored⟩

/-- `0`, or an optional number followed by colour letters. -/
def ManaCost.parse? (text : String) : Option ManaCost := do
  guard (text ≠ "")
  let number := text.toList.takeWhile Char.isDigit
  let letters ← (text.toList.dropWhile Char.isDigit).mapM Color.ofLetter?
  let generic ← if number.isEmpty then some 0 else decimal? (String.ofList number)
  guard (generic + letters.length ≤ 10000)
  return ⟨generic, Color.sorted letters⟩

/-- Colour letters, or none at all: a card's `colors`. -/
def colors? (text : String) : Option (List Color) := do
  return Color.set (← text.toList.mapM Color.ofLetter?)

/-- The most mana one ability may add, damage one effect may do, and power, toughness or bonus. -/
def maxAmount : Nat := 20

/-- From 1 to `maxAmount` colour letters: the mana an ability adds. -/
def mana? (text : String) : Option (List Color) := do
  let letters ← text.toList.mapM Color.ofLetter?
  guard (0 < letters.length ∧ letters.length ≤ maxAmount)
  return Color.sorted letters

/-! ## Costs, effects and abilities -/

/-- One thing a cost asks for. Later cards add others. -/
inductive Component where
  | mana (cost : ManaCost)
  /-- Tapping the permanent that has the cost. -/
  | tap
  /-- Putting that permanent into its owner's graveyard. -/
  | sacrifice
deriving DecidableEq

/-- Things that must all be paid. -/
abbrev Cost := List Component

/-- The mana a cost asks for, all of it together. -/
def Cost.mana : Cost → ManaCost
  | [] => .nothing
  | .mana mana :: rest => mana.add (Cost.mana rest)
  | _ :: rest => Cost.mana rest

/-- Whether paying the cost takes something from the permanent that has it. -/
def Cost.uses (cost : Cost) : Bool := decide (.tap ∈ cost ∨ .sacrifice ∈ cost)

/-- Those that can be granted come first, in the order grants are compared by. -/
inductive Keyword where
  | firstStrike
  | trample
  | indestructible
  | hexproof
  | deathtouch
  | lifelink
  | vigilance
  | flying
  | reach
  | defender
  | doubleStrike
  | needsCompanion
deriving DecidableEq

inductive Effect where
  | addMana (colors : List Color)
  /-- To a player or a creature. -/
  | damage (amount : Nat)
  /-- +power/+toughness on a creature until end of turn. -/
  | pump (power toughness : Nat)
  /-- Destroy a creature meeting all the targeting restrictions. -/
  | destroy (nonblack nonartifact : Bool) (maxToughness : Option Nat)
  | grant (trait : Keyword)
deriving DecidableEq

/-- Whether an effect is aimed: every one but adding mana. -/
def Effect.targeted : Effect → Bool
  | .addMana _ => false
  | _ => true

structure Ability where
  cost : Cost
  effects : List Effect
  /-- So that a turn ends: every use takes a permanent's tap or the permanent itself. -/
  spends : cost.uses = true
deriving DecidableEq

/-- The mana the effect adds. -/
def Effect.adds : Effect → List Color
  | .addMana colors => colors
  | _ => []

/-- Whether all the effects only add mana. -/
@[noinline] def manaOnly (effects : List Effect) : Bool := effects.all (!·.targeted)

/-- One whose effects only add mana does not use the stack. -/
def Ability.isMana (ability : Ability) : Bool := manaOnly ability.effects

/-! The order of cost items and abilities: by cost items and then effects, in the order of the
specification's tables, smaller numbers and earlier letters first. -/

def Component.key : Component → List Nat
  | .mana cost => 0 :: cost.generic :: cost.colored.map Color.rank
  | .tap => [1]
  | .sacrifice => [2]

def Effect.key : Effect → List Nat
  | .addMana colors => 0 :: colors.map Color.rank
  | .damage amount => [1, amount]
  | .pump power toughness => [2, power, toughness]
  | .grant trait => [3, trait.ctorIdx]
  | .destroy nonblack nonartifact limit =>
    4 :: nonblack.toNat :: nonartifact.toNat :: limit.toList

def Component.le (first second : Component) : Bool := decide (first.key ≤ second.key)

def Ability.le (first second : Ability) : Bool :=
  decide (first.cost.map Component.key < second.cost.map Component.key ∨
    (first.cost.map Component.key = second.cost.map Component.key ∧
      first.effects.map Effect.key ≤ second.effects.map Effect.key))

/-! ## Cards -/

inductive Kind where
  | land
  | creature
  | instant
deriving DecidableEq

structure Card where
  name : String
  kind : Kind
  cost : ManaCost
  power : Nat
  toughness : Nat
  /-- Its own colours, each once. -/
  colors : List Color
  /-- A land's or creature's, in order. -/
  abilities : List Ability
  /-- What an instant does, in written order. -/
  effects : List Effect
  keywords : List Keyword
  basic : Bool
  legendary : Bool
  artifact : Bool
  discount : Nat
deriving DecidableEq

def Card.isLand (card : Card) : Bool := card.kind matches .land

def Card.isCreature (card : Card) : Bool := card.kind matches .creature

/-- The mana the card's own effects add. -/
def Card.spellMana (card : Card) : List Color := card.effects.flatMap Effect.adds

/-- The colours of mana it can make, each once: those of its abilities and its effects. -/
def Card.makes (card : Card) : List Color :=
  Color.set (card.abilities.flatMap (·.effects.flatMap Effect.adds) ++ card.spellMana)

/-! ## Card order -/

/-- What card order compares before the name, the smaller coming first. -/
def Card.key (card : Card) : List Int :=
  let makes := card.makes
  [-(card.cost.total : Int), -(card.power : Int), -(card.toughness : Int), makes.length,
    match card.kind with
    | .land => 0
    | .creature => 1
    | .instant => 2,
    card.cost.generic]
  ++ Color.all.map (fun color => (card.cost.colored.count color : Int))
  ++ Color.all.map (fun color => if color ∈ makes then 1 else 0)
  ++ Color.all.map (fun color => if color ∈ card.colors then 1 else 0)

/-- Whether `first` comes no later than `second` in card order. A card is compared with itself
often, lands above all, so that is answered without building the keys. -/
def Card.le (first second : Card) : Bool :=
  first = second ∨ first.key < second.key ∨ (first.key = second.key ∧ first.name ≤ second.name)

/-! ## The card file -/

/-- A TOML document's values. `other` stands for those no card has a use for. -/
inductive Data where
  | text (value : String)
  | number (value : Int)
  | flag (value : Bool)
  | list (items : List Data)
  | table (entries : List (String × Data))
  | other

/-- A table's entries, if no key is written twice and each is one of `keys`. -/
def Data.entries? (keys : List String) : Data → Option (List (String × Data))
  | .table entries =>
    if (entries.map (·.1)).Nodup ∧ ∀ key ∈ entries.map (·.1), key ∈ keys then some entries
    else none
  | _ => none

def Data.text? : Data → Option String
  | .text value => some value
  | _ => none

def Data.list? : Data → Option (List Data)
  | .list items => some items
  | _ => none

def Data.flag? : Data → Option Bool
  | .flag value => some value
  | _ => none

/-- A whole number from 0 to `maxAmount`. -/
def Data.amount? : Data → Option Nat
  | .number value => if 0 ≤ value ∧ value ≤ maxAmount then some value.toNat else none
  | _ => none

/-- The value of `key`. -/
def field? (entries : List (String × Data)) (key : String) : Option Data :=
  (entries.find? (·.1 = key)).map (·.2)

/-- The value of `key`, or `fallback` when the table has no such key. -/
def fieldOr (entries : List (String × Data)) (key : String) (fallback : Data) : Data :=
  (field? entries key).getD fallback

/-- Whether the table has no key but these. -/
@[noinline] def only (entries : List (String × Data)) (keys : List String) : Bool :=
  entries.all fun entry => decide (entry.1 ∈ keys)

/-- One item of a cost: a table of one key. -/
def Component.ofData? (data : Data) : Option Component := do
  let entries ← data.entries? ["mana", "tap", "sacrifice"]
  guard (entries.length = 1)
  if let some cost := field? entries "mana" then
    return .mana (← cost.text? >>= ManaCost.parse?)
  else if let some written := field? entries "tap" then
    guard (written.flag? = some true)
    return .tap
  else
    guard (field? entries "sacrifice" >>= Data.flag? = some true)
    return .sacrifice

/-- `target = "..."`. -/
def target? (entries : List (String × Data)) (target : String) : Option Unit :=
  guard (field? entries "target" >>= Data.text? = some target)

/-- The keyword names accepted on creatures. -/
def Keyword.ofData? (data : Data) : Option Keyword := do
  match ← data.text? with
  | "flying" => some .flying
  | "reach" => some .reach
  | "defender" => some .defender
  | "vigilance" => some .vigilance
  | "hexproof" => some .hexproof
  | "indestructible" => some .indestructible
  | "deathtouch" => some .deathtouch
  | "first_strike" => some .firstStrike
  | "double_strike" => some .doubleStrike
  | "lifelink" => some .lifelink
  | "trample" => some .trample
  | "needs_companion" => some .needsCompanion
  | _ => none

def Effect.ofData? (data : Data) : Option Effect := do
  let entries ← data.entries? ["add_mana", "damage", "pump", "grant", "destroy", "nonblack", "nonartifact", "max_toughness", "target"]
  if let some added := field? entries "add_mana" then
    guard (only entries ["add_mana"])
    return .addMana (← added.text? >>= mana?)
  else if let some amount := field? entries "damage" then
    guard (only entries ["damage", "target"])
    target? entries "any"
    let amount ← amount.amount?
    guard (0 < amount)
    return .damage amount
  else if let some bonus := field? entries "pump" then
    guard (only entries ["pump", "target"])
    target? entries "creature"
    match ← bonus.list? with
    | [power, toughness] => return .pump (← power.amount?) (← toughness.amount?)
    | _ => none
  else if let some given := field? entries "grant" then
    guard (only entries ["grant", "target"])
    target? entries "creature"
    let trait ← Keyword.ofData? given
    guard (trait ∈ [.firstStrike, .trample, .indestructible, .hexproof, .deathtouch, .lifelink, .vigilance])
    return .grant trait
  else
    guard (only entries ["destroy", "nonblack", "nonartifact", "max_toughness", "target"])
    guard (field? entries "destroy" >>= Data.flag? = some true)
    target? entries "creature"
    let nonblack ← (fieldOr entries "nonblack" (.flag false)).flag?
    let nonartifact := field? entries "nonartifact"
    guard (nonartifact.isSome → nonartifact >>= Data.flag? = some true)
    let limit ← match field? entries "max_toughness" with
      | none => some none
      | some value => value.amount?.map some
    return .destroy nonblack nonartifact.isSome limit

/-- A list of one to six effects. -/
def effects? (data : Data) : Option (List Effect) := do
  let items ← data.list?
  guard (items ≠ [] ∧ items.length ≤ 6)
  let effects ← items.mapM Effect.ofData?
  -- Damage is to any target and every other aimed effect to a creature: two clauses, which
  -- would need two targets.
  guard (¬ (effects.any (· matches .damage _) ∧
    effects.any fun effect => effect.targeted && !(effect matches .damage _)))
  -- Nothing is both made larger or given a keyword and destroyed.
  guard (¬ (effects.any (· matches .destroy ..) ∧
    effects.any fun effect => effect matches .pump .. | .grant _))
  return effects

def Ability.ofData? (data : Data) : Option Ability := do
  let entries ← data.entries? ["cost", "effect"]
  let items ← field? entries "cost" >>= Data.list?
  let costs ← items.mapM Component.ofData?
  guard (costs.length ≤ 6)
  let effects ← field? entries "effect" >>= effects?
  if spends : Cost.uses (costs.mergeSort Component.le) = true then
    some ⟨costs.mergeSort Component.le, effects, spends⟩
  else none

/-- The keys a card of this type may have besides those every card may have. -/
def Kind.keys : Kind → List String
  | .land => ["ability"]
  | .creature => ["power", "toughness", "keywords", "ability"]
  | .instant => ["effect", "discount"]

def Kind.ofText? : String → Option Kind
  | "Land" => some .land
  | "Creature" | "Artifact Creature" => some .creature
  | "Instant" => some .instant
  | _ => none

/-- The keys every card may have. -/
def cardKeys : List String := ["name", "type", "mana_cost", "colors", "supertypes"]

/-- A tapped target can reduce the generic part of an instant's cost. -/
def discount? : Option Data → Option Nat
  | none => some 0
  | some data => do
    let entries ← data.entries? ["target", "generic"]
    target? entries "tapped"
    field? entries "generic" >>= Data.amount?

/-- One `[[card]]` table, if it keeps every rule. -/
def Card.ofData? (data : Data) : Option Card := do
  let entries ← data.entries? (cardKeys ++ ["power", "toughness", "keywords", "ability", "effect", "discount"])
  let name ← field? entries "name" >>= Data.text?
  guard (name ≠ "" ∧ ',' ∉ name.toList ∧ '=' ∉ name.toList)
  let typeName ← field? entries "type" >>= Data.text?
  let kind ← Kind.ofText? typeName
  guard (only entries (cardKeys ++ kind.keys))
  let cost ← field? entries "mana_cost" >>= Data.text? >>= ManaCost.parse?
  guard (kind = .land → cost.total = 0)
  let colors ← match field? entries "colors" with
    | some written => written.text? >>= colors?
    | none => some (Color.set cost.colored)
  let items ← (fieldOr entries "ability" (.list [])).list?
  let abilities ← items.mapM Ability.ofData?
  let types ← ((field? entries "supertypes").getD (.list [])).list? >>= List.mapM Data.text?
  guard (types.Nodup ∧ ∀ t ∈ types, t = "Basic" ∨ t = "Legendary")
  -- Casting one asks for a legendary creature, which is not supported.
  guard (kind = .instant → "Legendary" ∉ types)
  let discount ← discount? (field? entries "discount")
  let card : Card := ⟨name, kind, cost, 0, 0, colors, abilities.mergeSort Ability.le, [], [],
    types.contains "Basic", types.contains "Legendary", typeName == "Artifact Creature", discount⟩
  match kind with
  | .land => return card
  | .creature =>
    let power ← field? entries "power" >>= Data.amount?
    let toughness ← field? entries "toughness" >>= Data.amount?
    let names ← ((field? entries "keywords").getD (.list [])).list?
    let keywords ← names.mapM Keyword.ofData?
    guard keywords.Nodup
    return { card with power, toughness, keywords }
  | .instant =>
    let effects ← field? entries "effect" >>= effects?
    return { card with effects }

/-- The cards of a file, in card order; `none` if the file is refused. A file with no `card` key
holds none. -/
def Catalog.ofData? (data : Data) : Option (List Card) := do
  let entries ← data.entries? ["card"]
  let items ← (fieldOr entries "card" (.list [])).list?
  let cards ← items.mapM Card.ofData?
  guard (cards.map (·.name)).Nodup
  return cards.mergeSort Card.le

end Mtg
