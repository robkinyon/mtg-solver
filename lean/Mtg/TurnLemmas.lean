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
  obtain ⟨life, hand, battlefield, pool, allowance, played, library⟩ := player
  rw [library.eq_ofList, front]
  rfl

/-- Spec: GAME-2, "a player who must draw from an empty library loses at once".
Why: GAME-2.1, and GAME-1.2, which needs that a turn that goes on did draw. -/
theorem Player.draw_nil (player : Player) (empty : player.library.cards = []) :
    player.draw = none := by
  obtain ⟨life, hand, battlefield, pool, allowance, played, library⟩ := player
  rw [library.eq_ofList, empty]
  rfl

/-- Spec: chapter 4, "the legal moves from a state, at least one"; PLAY-2, SAFE-2.
Why: the layer only takes a game that always has a move; passing is one. -/
theorem State.some_move (state : State) : state.moves ≠ [] := by
  simp [State.moves]

/-- Spec: chapter 5, "casting a card has a cost too: the mana of its `cost`".
Why: paying that list of one thing is taking mana that can pay it. -/
theorem pay_mana (cost : ManaCost) (pool : List Color) :
    pay [.mana cost] none pool
      = (spends cost pool).map fun spent => ⟨none, spent.foldl List.erase pool, spent⟩ := by
  simp [pay, payFrom, Component.pay]

/-- Spec: chapter 5, "its cost is tapping the land".
Why: an untapped permanent can pay that in one way, a tapped one not at all. -/
theorem pay_tap (permanent : Permanent) (pool : List Color) :
    pay [.tap] (some permanent) pool
      = if permanent.tapped then [] else [⟨some { permanent with tapped := true }, pool, []⟩] := by
  cases tapped : permanent.tapped <;> simp [pay, payFrom, Component.pay, Option.filter, tapped]

/-- Spec: chapter 5, "legal moves"; TURN-6.
Why: exactly what being legal says of a land play. -/
theorem State.land_mem (state : State) (card : Card) :
    .land card ∈ state.moves ↔
      state.phase.isMain = true ∧ state.me.landsPlayed < state.me.allowance ∧
        card ∈ state.me.hand ∧ card.isLand = true := by
  simp only [State.moves, List.mem_append]
  constructor
  · rintro (((played | used) | cast) | passed)
    · split at played
      · next allowed =>
        simp only [List.mem_map, List.mem_filter, List.mem_eraseDups] at played
        obtain ⟨_, ⟨held, isLand⟩, same⟩ := played
        cases same
        exact ⟨allowed.1, allowed.2, held, isLand⟩
      · cases played
    · split at used
      · cases used
      · simp at used
    · split at cast
      · simp at cast
      · cases cast
    · simp at passed
  · rintro ⟨main, more, held, isLand⟩
    refine .inl (.inl (.inl ?_))
    rw [ite_eq_left ⟨main, more⟩]
    simp [held, isLand]

/-- Spec: chapter 5, "activate an ability of one of the player's permanents, in any phase with
moves, if every part of its cost can be paid".
Why: exactly what being legal says of an ability. -/
theorem State.activate_mem (state : State) (place : Nat) (ability : Ability)
    (spent : List Color) :
    .activate place ability spent ∈ state.moves ↔
      state.phase ≠ .untap ∧ ∃ permanent, state.me.battlefield[place]? = some permanent ∧
        ability ∈ permanent.card.abilities ∧
        ∃ paid ∈ pay ability.cost (some permanent) state.me.pool, paid.spent = spent := by
  have split : .activate place ability spent ∈ state.moves ↔
      .activate place ability spent ∈ (if state.phase matches .untap then [] else
        state.me.battlefield.zipIdx.flatMap fun (permanent, place) =>
          permanent.card.abilities.flatMap fun ability =>
            (pay ability.cost (some permanent) state.me.pool).map fun paid =>
              Move.activate place ability paid.spent) := by
    simp only [State.moves, List.mem_append]
    constructor
    · rintro (((played | used) | cast) | passed)
      · split at played
        · simp at played
        · cases played
      · exact used
      · split at cast
        · simp at cast
        · cases cast
      · simp at passed
    · exact fun used => .inl (.inl (.inr used))
  rw [split]
  have used : .activate place ability spent ∈ (state.me.battlefield.zipIdx.flatMap
      fun (permanent, place) => permanent.card.abilities.flatMap fun ability =>
        (pay ability.cost (some permanent) state.me.pool).map fun paid =>
          Move.activate place ability paid.spent)
      ↔ ∃ permanent, state.me.battlefield[place]? = some permanent ∧
        ability ∈ permanent.card.abilities ∧
        ∃ paid ∈ pay ability.cost (some permanent) state.me.pool, paid.spent = spent := by
    simp only [List.mem_flatMap, List.mem_map, Prod.exists, List.mk_mem_zipIdx_iff_getElem?,
      Move.activate.injEq]
    constructor
    · rintro ⟨permanent, _, there, _, has, paid, among, rfl, rfl, same⟩
      exact ⟨permanent, there, has, paid, among, same⟩
    · rintro ⟨permanent, there, has, paid, among, same⟩
      exact ⟨permanent, place, there, ability, has, paid, among, rfl, rfl, same⟩
  cases now : state.phase <;>
    first
    | exact used.trans ⟨fun legal => ⟨nofun, legal⟩, fun legal => legal.2⟩
    | exact ⟨fun legal => (nomatch legal), fun legal => absurd rfl legal.1⟩

/-- Spec: chapter 5, "cast a creature held in hand, in a main phase, paying its cost from the
mana pool"; TURN-6.
Why: exactly what being legal says of a cast. -/
theorem State.cast_mem (state : State) (card : Card) (spent : List Color) :
    .cast card spent ∈ state.moves ↔
      state.phase.isMain = true ∧ card ∈ state.me.hand ∧ card.isLand = false ∧
        spent ∈ spends card.cost state.me.pool := by
  simp only [State.moves, List.mem_append]
  constructor
  · rintro (((played | used) | cast) | passed)
    · split at played
      · simp at played
      · cases played
    · split at used
      · cases used
      · simp at used
    · split at cast
      · next main =>
        simp only [Card.castCost, pay_mana, List.mem_flatMap, List.mem_filter, List.mem_eraseDups,
          List.map_map, List.mem_map, Function.comp, Move.cast.injEq] at cast
        obtain ⟨_, ⟨held, creature⟩, _, pays, rfl, rfl⟩ := cast
        exact ⟨main, held, by simpa using creature, pays⟩
      · cases cast
    · simp at passed
  · rintro ⟨main, held, creature, pays⟩
    refine .inl (.inr ?_)
    rw [ite_eq_left main]
    simp only [Card.castCost, pay_mana, List.mem_flatMap, List.mem_filter, List.mem_eraseDups,
      List.map_map, List.mem_map, Function.comp, Move.cast.injEq]
    exact ⟨card, ⟨held, by simp [creature]⟩, spent, pays, rfl, rfl⟩

/-- Spec: MANA-4.1, "activating it pays exactly those parts and adds its effect", for an ability
a card file gives.
Why: what a legal ability does, which the MANA, TURN and PLAY clauses about it rest on. -/
theorem State.activated {state : State} {place : Nat} {ability : Ability} {spent : List Color}
    (legal : .activate place ability spent ∈ state.moves) :
    ∃ permanent, state.me.battlefield[place]? = some permanent ∧
      ability ∈ permanent.card.abilities ∧ permanent.tapped = false ∧ ability.cost = [.tap] ∧
      spent = [] ∧
      state.me.activate place ability spent = { state.me with
        battlefield := state.me.battlefield.set place { permanent with tapped := true }
        pool := Color.sorted (ability.adds :: state.me.pool) } := by
  obtain ⟨_, permanent, there, has, paid, among, same⟩ := (state.activate_mem _ _ _).mp legal
  have tapping : ability.cost = [.tap] := by
    obtain ⟨color, _, rfl⟩ := List.mem_map.mp has
    rfl
  rw [tapping, pay_tap] at among
  cases ready : permanent.tapped
  · rw [ready] at among
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at among
    subst among
    subst same
    refine ⟨permanent, there, has, ready, tapping, rfl, ?_⟩
    simp [Player.activate, there, tapping, pay_tap, ready]
  · rw [ready] at among
    cases among

/-- Spec: TURN-5.1, "every move but a pass takes a card from the mover's hand or taps an untapped
permanent".
Why: it is that clause, and PLAY-2.1 needs it to show that a phase ends. -/
theorem State.uses_up {state : State} {move : Move} (legal : move ∈ state.moves)
    (goes : move ≠ .pass) :
    ∃ me, state.apply move = .next { state with me } ∧ me.library = state.me.library ∧
      ((∃ card, move.card? = some card ∧ (card :: me.hand).Perm state.me.hand ∧
          ∃ entered, me.battlefield = state.me.battlefield ++ [.entering entered]) ∨
        (me.hand = state.me.hand ∧ ∃ place permanent,
          state.me.battlefield[place]? = some permanent ∧ permanent.tapped = false ∧
          me.battlefield = state.me.battlefield.set place { permanent with tapped := true })) := by
  cases move with
  | pass => exact absurd rfl goes
  | land played =>
    have held := ((state.land_mem _).mp legal).2.2.1
    exact ⟨_, rfl, rfl, .inl ⟨played, rfl, (List.perm_cons_erase held).symm, _, rfl⟩⟩
  | cast played spent =>
    have held := ((state.cast_mem _ _).mp legal).2.1
    exact ⟨_, rfl, rfl, .inl ⟨played, rfl, (List.perm_cons_erase held).symm, _, rfl⟩⟩
  | activate place ability spent =>
    obtain ⟨permanent, there, _, ready, _, _, does⟩ := State.activated legal
    refine ⟨_, rfl, ?_, .inr ⟨?_, place, permanent, there, ready, ?_⟩⟩ <;> rw [does]

/-- Spec: PLAY-2.1, for a pass.
Why: passing uses up no card, so it is the phases and the draw that bring a game to its end. -/
theorem State.pass_lowers (state next : State) (moved : state.pass = .next next) :
    next.count < state.count := by
  have attacked : ∀ player : Player, player.attacked.cards = player.cards ∧
      player.attacked.hand = player.hand ∧ player.attacked.library = player.library ∧
      player.attacked.ready ≤ player.ready := by
    intro player
    refine ⟨by simp [Player.cards, Player.attacked], rfl, rfl, ?_⟩
    simp only [Player.ready, Player.attacked, List.countP_map]
    refine List.countP_mono_left fun permanent _ ready => ?_
    simp only [Function.comp] at ready
    split at ready
    · cases ready
    · exact ready
  obtain ⟨turn, phase, mover, me, them⟩ := state
  cases phase with
  | untap =>
    cases moved
    simp only [State.count, State.wait, State.enter, Player.cards, Player.ready]
    refine Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right ?_ (Nat.succ_pos _)) _) _) _
    by_cases turn = 0 <;> by_cases turn ≤ 1 <;> simp [*] <;> omega
  | upkeep =>
    simp only [State.pass, State.drawStep, State.enter] at moved
    by_cases opening : turn ≤ 1
    · simp only [opening, ↓reduceIte] at moved
      cases moved
      simp only [State.count, State.wait, Player.cards, Player.ready]
      refine Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right ?_ (Nat.succ_pos _)) _) _) _
      by_cases turn = 0 <;> by_cases turn ≤ 1 <;> simp [*] <;> omega
    · simp only [opening, ↓reduceIte] at moved
      cases front : me.library.cards with
      | nil =>
        rw [Player.draw_nil _ (by exact front)] at moved
        cases moved
      | cons card rest =>
        rw [Player.draw_cons _ card rest (by exact front)] at moved
        cases moved
        simp only [State.count, State.wait, Player.cards, Player.ready, Player.take,
          Library.ofList, front, List.length_cons]
        rw [ite_eq_right (show turn ≠ 0 by omega), ite_eq_right opening,
          show rest.length + (me.hand.length + 1) + me.battlefield.length
            = rest.length + 1 + me.hand.length + me.battlefield.length by omega,
          show rest.length + 1 + them.library.cards.length
            = (rest.length + them.library.cards.length) + 1 by omega,
          Nat.add_mul (rest.length + them.library.cards.length) 1]
        omega
  | draw =>
    cases moved
    simp only [State.count, State.wait, State.enter, Player.cards, Player.ready]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (by decide) _) (Nat.succ_pos _)) _) _) _
  | firstMain =>
    simp only [State.pass, State.combatStep, State.enter] at moved
    by_cases dead : them.life - ({ me with pool := [] } : Player).attack = 0
    · simp only [dead, ↓reduceIte] at moved
      cases moved
    · simp only [dead, ↓reduceIte] at moved
      cases moved
      have mine := attacked { me with pool := [] }
      simp only [State.count, State.wait, mine.1, mine.2.1, mine.2.2.1]
      have ready := mine.2.2.2
      simp only [Player.cards, Player.ready] at ready ⊢
      refine Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left
        (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (by decide) _) (Nat.succ_pos _)) _) _)
        (Nat.add_le_add_right ready _)
  | combat =>
    cases moved
    simp only [State.count, State.wait, State.enter, Player.cards, Player.ready]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (by decide) _) (Nat.succ_pos _)) _) _) _
  | secondMain =>
    cases moved
    simp only [State.count, State.wait, State.enter, Player.cards, Player.ready]
    exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left (by decide) _) (Nat.succ_pos _)) _) _) _
  | ending =>
    cases moved
    simp only [State.count, State.wait, State.nextTurn, State.enter, Player.untap, Player.cards,
      Player.ready, List.length_map]
    have one := List.countP_le_length (p := fun p : Permanent => !p.tapped)
      (l := them.battlefield.map fun p => { p with tapped := false, since := true })
    have two := List.countP_le_length (p := fun p : Permanent => !p.tapped) (l := me.battlefield)
    rw [List.length_map] at one
    rw [Nat.add_comm them.library.cards.length, Nat.add_comm them.hand.length,
      show them.library.cards.length + them.hand.length + them.battlefield.length
          + (me.library.cards.length + me.hand.length + me.battlefield.length)
        = me.library.cards.length + me.hand.length + me.battlefield.length
          + (them.library.cards.length + them.hand.length + them.battlefield.length) by omega]
    generalize step : me.library.cards.length + me.hand.length + me.battlefield.length
      + (them.library.cards.length + them.hand.length + them.battlefield.length) + 1 = size
    -- The end phase is a step further than the upkeep it leads to, unless the turn number was
    -- still 0.
    by_cases zero : turn = 0
    · subst zero
      simp only [Nat.zero_add, Nat.one_ne_zero, Nat.le_refl, ↓reduceIte]
      omega
    · have later : ¬turn + 1 ≤ 1 := by omega
      simp only [zero, later, Nat.add_one_ne_zero, ↓reduceIte, Nat.zero_add]
      omega

/-- Spec: PLAY-2.1, "every legal move that does not end the game lowers the count"; SAFE-2.
Why: the layer only takes a game with such a count, which is what makes `play` end. -/
theorem State.apply_lowers (state : State) (move : Move) (next : State)
    (legal : move ∈ state.moves) (moved : state.apply move = .next next) :
    next.count < state.count := by
  by_cases passes : move = .pass
  · subst passes
    exact State.pass_lowers state next moved
  · obtain ⟨me, applied, library, used⟩ := State.uses_up legal passes
    rw [moved] at applied
    cases applied
    rcases used with ⟨card, _, hand, entered, battlefield⟩ |
      ⟨hand, place, permanent, there, ready, battlefield⟩
    · have size := hand.length_eq
      simp only [List.length_cons] at size
      have cards : me.cards = state.me.cards := by
        simp only [Player.cards, library, battlefield, List.length_append, List.length_singleton]
        omega
      have more : me.ready = state.me.ready + 1 := by
        simp [Player.ready, battlefield, Permanent.entering]
      have wait : ({ state with me } : State).wait = state.wait := rfl
      simp only [State.count, cards, more, library, wait]
      omega
    · obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp there
      have cards : me.cards = state.me.cards := by
        simp only [Player.cards, library, hand, battlefield, List.length_set]
      have fewer : me.ready + 1 = state.me.ready := by
        have positive : 0 < state.me.ready := List.countP_pos_iff.mpr
          ⟨permanent, List.mem_of_getElem? there, by simp [ready]⟩
        have counted : me.ready = state.me.ready - 1 := by
          simp only [Player.ready, battlefield] at positive ⊢
          rw [List.countP_set inside]
          simp [found, ready]
        omega
      have wait : ({ state with me } : State).wait = state.wait := rfl
      simp only [State.count, cards, library, hand, wait]
      omega

end Mtg
