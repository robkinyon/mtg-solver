import Mtg.Turn

/-! Facts about the moves that the game cannot be defined without. Checked by Lean; nothing here
needs review. -/

namespace Mtg

/-- Spec: chapter 3, "a library is drawn from the front"; DECK-1.
Why: a library is nothing but its cards, so the clauses can say what one holds by its cards
alone. -/
theorem Library.eq_ofList (library : Library) : library = .ofList library.cards := by
  obtain ⟨cards, size, rfl⟩ := library
  rfl

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.2 is this, and ending a turn needs it to show that games end. -/
theorem Player.draw_cons (player : Player) (card : Card) (rest : List Card)
    (front : player.library.cards = card :: rest) :
    player.draw = some ({ player with library := .ofList rest }.take card) := by
  obtain ⟨life, hand, lands, untapped, creatures, library⟩ := player
  rw [library.eq_ofList, front]
  rfl

/-- Spec: GAME-2, "a player who must draw from an empty library loses at once".
Why: GAME-2.1, and GAME-1.2, which needs that a turn that goes on did draw. -/
theorem Player.draw_nil (player : Player) (empty : player.library.cards = []) :
    player.draw = none := by
  obtain ⟨life, hand, lands, untapped, creatures, library⟩ := player
  rw [library.eq_ofList, empty]
  rfl

/-- Spec: chapter 4, "the legal moves from a state, at least one"; PLAY-2, SAFE-2.
Why: the layer only takes a game that always has a move; ending the turn is one. -/
theorem State.some_move (state : State) : state.moves ≠ [] := by
  simp [State.moves]

/-- Spec: chapter 4, "ending the turn begins the opponent's turn"; chapter 5, turn steps 1 to 3.
Why: PLAY-2.1, GAME-1.1, 1.2, 1.4, TURN-1.1 and TURN-2.1 all need what a turn ended into holds:
the opponent has untapped and drawn, and the attack has changed only the life of the player who
ended. -/
theorem State.endTurn_draws {state next : State} (ended : state.apply .endTurn = .next next) :
    next.mover = state.mover.other ∧ next.turn = state.turn + 1 ∧
      state.them.untap.draw = some next.me ∧ next.them.life ≤ state.me.life ∧
      next.them.hand = state.me.hand ∧ next.them.library = state.me.library := by
  simp only [State.apply, State.begin, State.pass] at ended
  cases drawn : state.them.untap.draw with
  | none => simp [drawn] at ended
  | some me =>
    simp only [drawn] at ended
    by_cases dead : state.me.life - me.attack = 0
    · simp [dead] at ended
    · simp only [dead, ↓reduceIte] at ended
      cases ended
      exact ⟨rfl, rfl, rfl, Nat.sub_le _ _, rfl, rfl⟩

/-- Spec: chapter 5, "legal moves"; TURN-6.
Why: PLAY-2.1 and TURN-4.1, 5.1, 6.1 and 6.2 all need what being legal says of a land play. -/
theorem State.legal_land {state : State} {card : Card} (legal : .land card ∈ state.moves) :
    state.landPlayed = false ∧ card ∈ state.me.hand := by
  cases played : state.landPlayed with
  | true => simp [State.moves, played] at legal
  | false =>
    simp [State.moves, played] at legal
    exact ⟨rfl, legal.1⟩

/-- Spec: chapter 5, "cast a creature held in hand, tapping a set of untapped lands that pays
its cost"; TURN-6.
Why: exactly what being legal says of a cast. -/
theorem State.cast_mem (state : State) (card : Card) (tapped : List Card) :
    .cast card tapped ∈ state.moves ↔
      card ∈ state.me.hand ∧ card.isLand = false ∧
        tapped ∈ payments card.cost state.me.untapped := by
  have split : .cast card tapped ∈ state.moves ↔ ∃ held, held ∈ state.me.hand ∧
      held.isLand = false ∧ tapped ∈ payments held.cost state.me.untapped ∧ held = card := by
    cases played : state.landPlayed <;> simp [State.moves, played, and_assoc]
  rw [split]
  exact ⟨fun ⟨_, held, creature, pays, same⟩ => same ▸ ⟨held, creature, pays⟩,
    fun ⟨held, creature, pays⟩ => ⟨card, held, creature, pays, rfl⟩⟩

/-- Spec: TURN-5.1, "every play takes a card from the mover's hand".
Why: it is that clause, and PLAY-2.1 needs it to show that a turn ends. -/
theorem State.play_takes {state : State} {move : Move} {card : Card} (legal : move ∈ state.moves)
    (plays : move.card? = some card) :
    ∃ next, state.apply move = .next next ∧ (card :: next.me.hand).Perm state.me.hand ∧
      next.them = state.them ∧ next.me.library = state.me.library := by
  cases move with
  | endTurn => cases plays
  | land played =>
    cases plays
    exact ⟨_, rfl, (List.perm_cons_erase (State.legal_land legal).2).symm, rfl, rfl⟩
  | cast played tapped =>
    cases plays
    have held := ((state.cast_mem _ _).mp legal).1
    exact ⟨_, rfl, (List.perm_cons_erase held).symm, rfl, rfl⟩

/-- Spec: PLAY-2.1, "every legal move that does not end the game lowers the count"; SAFE-2.
Why: the layer only takes a game with such a count, which is what makes `play` end. -/
theorem State.apply_lowers (state : State) (move : Move) (next : State)
    (legal : move ∈ state.moves) (moved : state.apply move = .next next) :
    next.count < state.count := by
  cases plays : move.card? with
  | some card =>
    obtain ⟨after, applied, hand, them, library⟩ := State.play_takes legal plays
    rw [moved] at applied
    cases applied
    have := hand.length_eq
    simp only [List.length_cons] at this
    simp only [State.count, them, library]
    omega
  | none =>
    cases move with
    | land => cases plays
    | cast => cases plays
    | endTurn =>
      obtain ⟨_, _, drawn, _, hand, deck⟩ := State.endTurn_draws moved
      cases library : state.them.library.cards with
      | nil => simp [state.them.untap.draw_nil library] at drawn
      | cons card rest =>
        rw [state.them.untap.draw_cons card rest library, Option.some.injEq] at drawn
        simp only [State.count, hand, deck, ← drawn, Player.take, Player.untap, library,
          List.length_cons, Library.ofList]
        omega

end Mtg
