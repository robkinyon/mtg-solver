import LSpec
import TurnGame

/-! The layer on a game of its own. Players take one or two tokens from a pile in turn, and
whoever takes the last one wins. Who wins under perfect play is known: the player to move, unless
the pile is a multiple of 3. -/

open LSpec LSpec.Prop TurnGame

deriving instance BEq for Side

structure Pile where
  tokens : Nat
  mover : Side

def moves (pile : Pile) : List Nat :=
  if 2 ≤ pile.tokens then [1, 2] else [1]

def take (pile : Pile) (taken : Nat) : Outcome Pile :=
  if pile.tokens ≤ taken then .won pile.mover
  else .next ⟨pile.tokens - taken, pile.mover.other⟩

def takeAway : Game Pile Nat Nat Nat where
  mover := Pile.mover
  moves := moves
  some_move pile := by unfold moves; split <;> simp
  apply := take
  make pile taken := (take pile taken, [taken])
  make_apply _ _ := rfl
  replay events pile := match events with
    | [taken] => some (take pile taken)
    | _ => none
  view := Pile.tokens
  counted := ⟨Pile.tokens, by
    intro pile taken next legal moved
    have positive : 0 < taken := by
      unfold moves at legal
      split at legal <;> simp at legal <;> omega
    unfold take at moved
    split at moved
    · cases moved
    · cases moved
      dsimp only
      omega⟩

/-- Leaves a multiple of 3 when it can. -/
def perfect : Strategy Nat Nat := fun tokens moves nonEmpty =>
  if winning : tokens % 3 ∈ moves then ⟨tokens % 3, winning⟩
  else ⟨moves.head nonEmpty, List.head_mem nonEmpty⟩

/-- Picks by the bits of `choices`. -/
def arbitrary (choices : Nat) : Strategy Nat Nat := fun tokens moves nonEmpty =>
  if h : (choices >>> tokens) % 2 < moves.length then ⟨moves[(choices >>> tokens) % 2], List.getElem_mem h⟩
  else ⟨moves.head nonEmpty, List.head_mem nonEmpty⟩

/-- The player who should win plays perfectly and the other however `choices` says. -/
def expectedWinnerWins (tokens choices : Nat) (mover : Side) : Bool :=
  let winner := if tokens % 3 = 0 then mover.other else mover
  let strategies := fun side => if side == winner then perfect else arbitrary choices
  takeAway.play strategies ⟨tokens, mover⟩ == winner

def main (args : List String) : IO UInt32 := do
  lspecMain (do
    describe "a game of taking from a pile" do
      itBool "gives with a move the events that give its result"
        (let pile : Pile := ⟨5, .a⟩
        let (made, events) := takeAway.make pile 2
        match made, takeAway.replay events pile, takeAway.replay [] pile with
        | .next one, some (.next other), none => one.tokens == other.tokens
        | _, _, _ => false)
      prop "is won by the side that should win it" (forAll (Gen.chooseNat 1 60) fun tokens =>
        forAll (Gen.chooseNat 0 1000000000) fun choices =>
          expectedWinnerWins tokens choices .a && expectedWinnerWins tokens choices .b)) args
