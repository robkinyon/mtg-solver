import Mtg.Turn

/-! The one strategy: which of the legal moves is made. Reviewed by a person.

A spell that can materially affect combat is cast in the first main phase, any other in the
second. No card yet can, so it passes in every phase but the second main. There: play a land if
one is wanted, the best one held; choose the creatures to cast; for each, tap lands for its mana
one at a time and cast it; pass.

A strategy is asked again before each move and remembers nothing, so "the land first" is read
from the view: a land is only considered while nothing of the phase's creatures has begun, which
is while the pool is empty and none of them has arrived this turn. The creatures are chosen
afresh before each move, the mana in the pool counting; MANA-1.3 shows that the same ones come
out. -/

namespace Mtg

open TurnGame

/-- The costs of these cards added together. -/
def combined (cards : List Card) : ManaCost :=
  ⟨(cards.map (·.cost.generic)).sum, cards.flatMap (·.cost.colored)⟩

/-- The untapped lands that make mana, each with its place, in card order; among lands of one
card, the earlier on the battlefield first. -/
def untappedLands (view : View) : List (Nat × Card) :=
  (view.battlefield.zipIdx.filterMap fun (permanent, place) =>
    if permanent.card.isLand && !permanent.card.makes.isEmpty && !permanent.tapped then
      some (place, permanent.card)
    else none).mergeSort fun first second => first.2.le second.2

/-- What these lands can give, as sources of mana. -/
def sources (lands : List (Nat × Card)) : List (List Color) := lands.map (·.2.makes)

/-- Whether this is the phase to cast the card in: the second main, for a creature. -/
def castNow (view : View) (card : Card) : Bool :=
  !card.isLand && view.phase matches .secondMain

/-- The creature cards held that are to be cast in this phase. -/
def looked (view : View) : List Card := view.hand.filter (castNow view)

/-- Whether a land is wanted, in the second main phase: some creature of `own`, the player's
deck, could not be paid for, or the creatures held could not all be paid for at once. -/
def wanted (own : List Card) (view : View) : Bool :=
  let lands := sources (untappedLands view)
  (view.phase matches .secondMain) && (own.any (fun card => !payable card.cost lands)
    || !payable (combined (looked view)) lands)

/-- `a × (d + 1) + m` for the creature cards `held`, with `land` counted as if on the battlefield
beside the sources `untapped`. -/
def landScore (held : List Card) (untapped : List (List Color)) (land : Card) : Nat :=
  let lands := land.makes :: untapped
  let alone := held.countP fun card => payable card.cost lands
  let letters := held.flatMap (·.cost.colored)
  let matched := (Color.all.map fun color =>
    min (lands.countP (color ∈ ·)) (letters.count color)).sum
  alone * (letters.length + 1) + matched

/-- Whether `first` is a land play no worse than `second`: by score, then card order. -/
def betterLand (held : List Card) (untapped : List (List Color)) (first second : Move) : Bool :=
  match first, second with
  | .land a, .land b =>
    let score := landScore held untapped
    decide (score b < score a) || (decide (score a = score b) && a.le b)
  | _, _ => true

/-- The order creatures are chosen and cast in: highest power, then lowest total cost, then card
order. -/
def castsFirst (first second : Card) : Bool :=
  decide (second.power < first.power) ||
    (decide (first.power = second.power) &&
      (decide (first.cost.total < second.cost.total) ||
        (decide (first.cost.total = second.cost.total) && first.le second)))

/-- Each card in turn whose cost, combined with those already chosen, can be paid. -/
def pick (mana : List (List Color)) (chosen : List Card) : List Card → List Card
  | [] => []
  | card :: rest =>
    if payable (combined (chosen ++ [card])) mana then
      card :: pick mana (chosen ++ [card]) rest
    else pick mana chosen rest

/-- The creatures to cast, in order: paid for by the mana in the pool and the untapped lands. The
lands are not put in order when there is no creature to choose, as in every phase but one. -/
def chosen (view : View) : List Card :=
  match (looked view).mergeSort castsFirst with
  | [] => []
  | cards => pick (view.pool.map ([·]) ++ sources (untappedLands view)) [] cards

/-- What of a cost is still to be made, when the pool holds what has been made for it: its
letters not yet in the pool, and the generic mana the rest of the pool does not cover. -/
def still (cost : ManaCost) (pool : List Color) : ManaCost :=
  let colored := pool.foldl List.erase cost.colored
  ⟨cost.generic - (pool.length - (cost.colored.length - colored.length)), colored⟩

/-- The next land to tap for `need`, and for which colour: for its first letter, or else for a
generic mana, the first untapped land in card order that makes it and leaves all still to be paid
payable, `others` being the cost of the other creatures chosen. A generic mana is made in the
first colour the land makes. `none` when nothing is needed. -/
def tapFor (others need : ManaCost) (lands : List (Nat × Card)) : Option (Nat × Color) :=
  match need.colored with
  | color :: colored =>
    (lands.find? fun land => decide (color ∈ land.2.makes) &&
      payable ⟨need.generic + others.generic, colored ++ others.colored⟩
        (sources (lands.erase land))).map fun land => (land.1, color)
  | [] =>
    if need.generic = 0 then none
    else
      (lands.find? fun land =>
        payable ⟨need.generic - 1 + others.generic, others.colored⟩
          (sources (lands.erase land))).bind fun land => land.2.makes.head?.map ((land.1, ·))

/-- What the creatures ask for next. -/
inductive Aim where
  | pass
  | tap (place : Nat) (color : Color)
  | cast (card : Card)

/-- Tapping the land `tapFor` names for the first chosen, casting it once its mana is made, or
passing when none is chosen. -/
def aim (view : View) : Aim :=
  match chosen view with
  | [] => .pass
  | card :: rest =>
    match tapFor (combined rest) (still card.cost view.pool) (untappedLands view) with
    | some (place, color) => .tap place color
    | none => .cast card

/-- Whether the move does what is asked for. -/
def Aim.is : Aim → Move → Bool
  | .pass, move => move = .pass
  | .tap place color, move => move = .activate place ⟨[.tap], color⟩ []
  | .cast card, .cast other _ => decide (other = card)
  | .cast _, _ => false

/-- Whether the move plays a land that has a mana ability; no other land is played. -/
def Move.playsSource : Move → Bool
  | .land card => !card.makes.isEmpty
  | _ => false

/-- Whether the creatures of this phase have begun: mana has been made, or one has arrived
this turn. -/
def begun (view : View) : Bool :=
  !view.pool.isEmpty ||
    view.battlefield.any fun permanent => !permanent.since && castNow view permanent.card

/-- The land play to make, if one is to be made. -/
def landMove (own : List Card) (view : View) (moves : List Move) : Option Move :=
  if !begun view && wanted own view then
    ((moves.filter Move.playsSource).mergeSort
      (betterLand (looked view) (sources (untappedLands view)))).head?
  else none

/-- The strategy of a player whose own deck holds the creature cards `own`. The fallback is for
moves that are not this game's.

What the creatures ask for is worked out once, before the moves are looked through.

Not inlined, so that the coverage check sees it run. -/
@[noinline] def strategy (own : List Card) : Strategy View Move :=
  fun view moves nonEmpty =>
    match found : (landMove own view moves).or (moves.find? (aim view).is) with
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
