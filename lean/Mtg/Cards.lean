/-! Cards as the card file writes them, and card order. Reviewed by a person. -/

namespace Mtg

/-- A decimal number: digits alone, so no sign, spaces or separators. -/
def decimal? (text : String) : Option Nat :=
  if text.all Char.isDigit then text.toNat? else none

inductive Color where
  | white
  | blue
  | black
  | red
  | green
deriving DecidableEq

/-- The colours in the order `W`, `U`, `B`, `R`, `G`. -/
def Color.all : List Color := [.white, .blue, .black, .red, .green]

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
  /-- The colour letters, in the order of `Color.all`. -/
  colored : List Color
deriving DecidableEq

def ManaCost.total (cost : ManaCost) : Nat := cost.generic + cost.colored.length

/-- `0`, or an optional number followed by colour letters. -/
def ManaCost.parse? (text : String) : Option ManaCost := do
  guard (text ≠ "")
  let number := text.toList.takeWhile Char.isDigit
  let letters ← (text.toList.dropWhile Char.isDigit).mapM Color.ofLetter?
  let generic ← if number.isEmpty then some 0 else decimal? (String.ofList number)
  return ⟨generic, Color.sorted letters⟩

/-- `0` for none, or colour letters. -/
def colors? (text : String) : Option (List Color) :=
  if text = "0" then some []
  else do
    guard (text ≠ "")
    return Color.set (← text.toList.mapM Color.ofLetter?)

structure Card where
  name : String
  isLand : Bool
  cost : ManaCost
  /-- The colours of mana it can make, each once. -/
  makes : List Color
  power : Nat
  toughness : Nat
  /-- Its own colours, each once. -/
  colors : List Color
deriving DecidableEq

/-- The most power or toughness a card may have. -/
def maxPower : Nat := 20

/-- The card of one line's fields, if they keep every rule. -/
def Card.ofFields? : List String → Option Card
  | [name, type, cost, tapMana, power, toughness, colors] => do
    let card : Card := ⟨name, type = "Land", ← ManaCost.parse? cost, ← colors? tapMana,
      ← decimal? power, ← decimal? toughness, ← colors? colors⟩
    guard (name ≠ "" ∧ ',' ∉ name.toList ∧ '=' ∉ name.toList)
    guard (type = "Land" ∨ type = "Creature")
    guard (card.cost.total ≤ 10000 ∧ card.power ≤ maxPower ∧ card.toughness ≤ maxPower)
    guard (if card.isLand then
        card.cost.total = 0 ∧ card.power = 0 ∧ card.toughness = 0
      else tapMana = "0" ∧ card.toughness > 0)
    return card
  | _ => none

def Card.parse? (line : String) : Option Card :=
  Card.ofFields? (line.splitOn "\t")

/-! ## Costs and abilities -/

/-- One thing a cost asks for. Later cards add others. -/
inductive Component where
  | mana (cost : ManaCost)
  /-- Tapping the permanent that has the cost. -/
  | tap
deriving DecidableEq

/-- Things that must all be paid. -/
abbrev Cost := List Component

structure Ability where
  cost : Cost
  /-- Its effect: one mana of this colour, added to its controller's pool. -/
  adds : Color
deriving DecidableEq

/-- The card's mana abilities. The rules read any cost; what the card file can give is one for
each colour in `tap_mana`, whose cost is tapping the permanent. -/
def Card.abilities (card : Card) : List Ability := card.makes.map (⟨[.tap], ·⟩)

/-- What casting the card costs. -/
def Card.castCost (card : Card) : Cost := [.mana card.cost]

/-! ## Card order -/

/-- What card order compares before the name, the smaller coming first. -/
def Card.key (card : Card) : List Int :=
  [-(card.cost.total : Int), -(card.power : Int), -(card.toughness : Int), card.makes.length,
    if card.isLand then 0 else 1, card.cost.generic]
  ++ Color.all.map (fun color => (card.cost.colored.count color : Int))
  ++ Color.all.map (fun color => if color ∈ card.makes then 1 else 0)
  ++ Color.all.map (fun color => if color ∈ card.colors then 1 else 0)

/-- Whether `first` comes no later than `second` in card order. A card is compared with itself
often, lands above all, so that is answered without building the keys. -/
def Card.le (first second : Card) : Bool :=
  first = second ∨ first.key < second.key ∨ (first.key = second.key ∧ first.name ≤ second.name)

/-! ## The card file -/

def header : String := "name\ttype\tcost\ttap_mana\tpower\ttoughness\tcolors"

/-- The cards of a file's lines, in card order; `none` if the file is refused. -/
def Catalog.ofLines? : List String → Option (List Card)
  | [] => none
  | first :: rows => do
    guard (first = header)
    let cards ← (rows.filter (· ≠ "")).mapM Card.parse?
    guard (cards.map (·.name)).Nodup
    return cards.mergeSort Card.le

def Catalog.parse? (text : String) : Option (List Card) :=
  Catalog.ofLines? (text.splitOn "\n")

end Mtg
