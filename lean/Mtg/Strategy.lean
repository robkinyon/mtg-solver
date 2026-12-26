import Mtg.Turn

/-! The one strategy: which of the legal moves is made. Reviewed by a person.

After the attack: play a land if one is wanted, the best one held; choose the creatures to cast
and cast them; end the turn.

A strategy is asked again before each move and remembers nothing, so "the land first" is read
from the view: a land is only considered while none of the lands is tapped. Once a tap has been
made the creatures have begun. A creature that costs nothing taps nothing, but casting one does
not change whether a land is wanted. The creatures are chosen afresh before each cast; MANA-1.3
shows that the same ones come out. -/

namespace Mtg

open TurnGame

/-- The costs of these cards added together. -/
def combined (cards : List Card) : Cost :=
  ⟨(cards.map (·.cost.generic)).sum, cards.flatMap (·.cost.colored)⟩

/-- Whether a land is wanted: some creature of `own`, the player's deck, could not be paid for, or
the creatures held could not all be paid for at once. -/
def wanted (own : List Card) (view : View) : Bool :=
  own.any (fun card => !payable card.cost view.untapped)
    || !payable (combined (view.hand.filter (!·.isLand))) view.untapped

/-- `a × (d + 1) + m`, with `land` counted as if on the battlefield. -/
def landScore (view : View) (land : Card) : Nat :=
  let untapped := List.merge [land] view.untapped Card.le
  let held := view.hand.filter (!·.isLand)
  let alone := held.countP fun card => payable card.cost untapped
  let letters := held.flatMap (·.cost.colored)
  let matched := (Color.all.map fun color =>
    min (untapped.countP (color ∈ ·.makes)) (letters.count color)).sum
  alone * (letters.length + 1) + matched

/-- Whether `first` is a land play no worse than `second`: by score, then card order. -/
def betterLand (view : View) (first second : Move) : Bool :=
  match first, second with
  | .land a, .land b =>
    decide (landScore view b < landScore view a) ||
      (decide (landScore view a = landScore view b) && a.le b)
  | _, _ => true

/-- The order creatures are chosen and cast in: highest power, then lowest total cost, then card
order. -/
def castsFirst (first second : Card) : Bool :=
  decide (second.power < first.power) ||
    (decide (first.power = second.power) &&
      (decide (first.cost.total < second.cost.total) ||
        (decide (first.cost.total = second.cost.total) && first.le second)))

/-- Each card in turn whose cost, combined with those already chosen, can be paid. -/
def pick (untapped : List Card) (chosen : List Card) : List Card → List Card
  | [] => []
  | card :: rest =>
    if payable (combined (chosen ++ [card])) untapped then
      card :: pick untapped (chosen ++ [card]) rest
    else pick untapped chosen rest

/-- The creatures to cast, in order. -/
def chosen (view : View) : List Card :=
  pick view.untapped [] ((view.hand.filter (!·.isLand)).mergeSort castsFirst)

/-- The lands to tap for a creature: for each colour letter and then each generic mana, the first
untapped land in card order that makes it and leaves all still to be paid payable, `others` being
the cost of the other creatures chosen. -/
def tapFor (others : Cost) : List Color → Nat → List Card → List Card
  | color :: colored, generic, untapped =>
    match untapped.find? fun land => decide (color ∈ land.makes) &&
        payable ⟨generic + others.generic, colored ++ others.colored⟩ (untapped.erase land) with
    | some land => land :: tapFor others colored generic (untapped.erase land)
    | none => []
  | [], generic + 1, untapped =>
    match untapped.find? fun land =>
        payable ⟨generic + others.generic, others.colored⟩ (untapped.erase land) with
    | some land => land :: tapFor others [] generic (untapped.erase land)
    | none => []
  | [], 0, _ => []

/-- Whether the move is the next one for the creatures: casting the first chosen, tapping the
lands `tapFor` names, or ending the turn when none is chosen. -/
def castsNext (view : View) : Move → Bool :=
  match chosen view with
  | [] => (· = .endTurn)
  | card :: rest => fun
    | .cast other tapped => decide (other = card) &&
        tapped.isPerm (tapFor (combined rest) card.cost.colored card.cost.generic view.untapped)
    | _ => false

def Move.playsLand : Move → Bool
  | .land _ => true
  | _ => false

/-- The land play to make, if one is to be made. -/
def landMove (own : List Card) (view : View) (moves : List Move) : Option Move :=
  if view.lands.length ≤ view.untapped.length && wanted own view then
    ((moves.filter Move.playsLand).mergeSort (betterLand view)).head?
  else none

/-- The strategy of a player whose own deck holds the creature cards `own`. The fallback is for
moves that are not this game's.

Not inlined, so that the coverage check sees it run. -/
@[noinline] def strategy (own : List Card) : Strategy View Move :=
  fun view moves nonEmpty =>
    match found : (landMove own view moves).or (moves.find? (castsNext view)) with
    | some move => ⟨move, by
        rcases Option.or_eq_some_iff.mp found with land | ⟨_, cast⟩
        · unfold landMove at land
          split at land
          · exact (List.mem_filter.mp
              (List.mem_mergeSort.mp (List.mem_of_head? land))).1
          · cases land
        · exact List.mem_of_find?_eq_some cast⟩
    | none => ⟨moves.head nonEmpty, List.head_mem nonEmpty⟩

end Mtg
