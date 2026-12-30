import Mtg.Turn

/-! Facts about the moves: which are legal, what paying a cost comes to and that every game
ends. The game cannot be defined without the last. Checked by Lean; nothing here needs
review. -/

namespace Mtg

open TurnGame

/-! ## Libraries -/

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
    player.draw = some { player with library := .ofList rest, hand := card :: player.hand } := by
  obtain ⟨life, hand, battlefield, pool, allowance, played, library, graveyard⟩ := player
  rw [library.eq_ofList, front]
  rfl

/-- Spec: GAME-2, "a player who must draw from an empty library loses at once".
Why: GAME-2.1, and the clauses about a turn that goes on, which needs that it did draw. -/
theorem Player.draw_nil (player : Player) (empty : player.library.cards = []) :
    player.draw = none := by
  obtain ⟨life, hand, battlefield, pool, allowance, played, library, graveyard⟩ := player
  rw [library.eq_ofList, empty]
  rfl

/-! ## The legal moves -/

/-- Spec: KEY-1.11.
Why: the companion check only removes choices from a declaration. -/
theorem State.declare_mem {state : State} {declared : List Nat} {choices : List Move} {m : Move}
    (legal : m ∈ state.declare declared choices) : m ∈ choices ++ [.done] := by
  unfold State.declare at legal
  split at legal
  · rcases List.mem_append.mp legal with first | done
    · exact List.mem_append.mpr (.inl (List.mem_filter.mp first).1)
    · exact List.mem_append.mpr (.inr done)
  · split at legal
    · cases choices with
      | nil => exact legal
      | cons => exact List.mem_append.mpr (.inl legal)
    · exact legal
  · exact legal

/-- Spec: chapter 4, "the legal moves from a state, at least one"; PLAY-2, SAFE-2.
Why: the layer only takes a game that always has a move; passing or "done" is one. -/
theorem State.some_move (state : State) : state.moves ≠ [] := by
  have some : ∀ moves : List Move, orDone moves ≠ [] := by
    intro moves
    cases moves <;> simp [orDone]
  unfold State.moves State.priorityMoves
  have declaration : ∀ declared choices, state.declare declared choices ≠ [] := by
    intro declared choices
    unfold State.declare
    split
    · simp
    · split
      · exact some _
      · simp
    · simp
  cases state.stage <;> simp [State.divisionMoves, some, declaration]

/-- Spec: chapter 7, "trample".
Why: separating optional assignments does not create new damage recipients. -/
theorem State.division_mem {state : State} {move : Move} (legal : move ∈ state.divisionMoves) :
    move = .done ∨ move ∈ state.divisions.map .assign := by
  unfold State.divisionMoves at legal
  rcases List.mem_append.mp legal with needed | extra
  · cases h : (state.divisions.filter state.required).map Move.assign with
    | nil => left; simpa [h, orDone] using needed
    | cons m ms =>
      rw [h] at needed
      have member : move ∈ (state.divisions.filter state.required).map Move.assign := by
        rw [h]
        exact needed
      obtain ⟨n, found, rfl⟩ := List.mem_map.mp member
      exact .inr (List.mem_map.mpr ⟨n, (List.mem_filter.mp found).1, rfl⟩)
  · obtain ⟨n, found, rfl⟩ := List.mem_map.mp extra
    exact .inr (List.mem_map.mpr ⟨n, (List.mem_filter.mp found).1, rfl⟩)

/-- Spec: KEY-1.10.
Why: while a legend is being chosen, nothing else is offered. -/
theorem State.keeping_mem {numbers : List Nat} {move : Move}
    (legal : move ∈ orDone (numbers.map .keep)) : move = .done ∨ ∃ number, move = .keep number := by
  cases numbers with
  | nil => exact .inl (by simpa [orDone] using legal)
  | cons =>
    obtain ⟨number, _, rfl⟩ := List.mem_map.mp legal
    exact .inr ⟨number, rfl⟩

/-- Spec: chapter 6, "legal moves".
Why: what each legal move is one of, read by every clause about a kind of move. -/
theorem State.priority_of_mem {state : State} {move : Move} (legal : move ∈ state.moves)
    (kind : (∃ c, move = .land c) ∨ (∃ c s t, move = .cast c s t) ∨
      (∃ n a s t, move = .activate n a s t) ∨ move = .pass) :
    (∃ passed, state.stage = .priority passed) ∧ move ∈ state.priorityMoves := by
  have none : ∀ moves : List Move, move ∈ orDone moves → move = .done ∨ move ∈ moves := by
    intro moves member
    cases moves with
    | nil => exact .inl (by simpa [orDone] using member)
    | cons => exact .inr member
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority passed => exact ⟨⟨passed, rfl⟩, legal⟩
  case attacking =>
    have legal := State.declare_mem legal
    unfold State.attackOptions at legal
    exfalso
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl <;> simp at legal
  case blocking =>
    have legal := State.declare_mem legal
    unfold State.blockOptions at legal
    exfalso
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl <;> simp at legal
  case dividing =>
    exfalso
    have := State.division_mem legal
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl <;> simp at this
  case discarding =>
    exfalso
    have := none _ legal
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl <;>
      (simp at this; try (split at this <;> simp at this))
  case keeping =>
    exfalso
    rcases State.keeping_mem legal with same | ⟨_, same⟩ <;> subst same <;>
      rcases kind with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | h <;> cases h

/-- Spec: chapter 6, "play a land: only on the player's own turn with the stack empty".
Why: the casts and uses among the moves with priority are never land plays. -/
theorem State.casts_shape {state : State} {sorcery : Bool} {card : Card} {move : Move}
    (member : move ∈ state.casts sorcery card) :
    ∃ spent target, move = .cast card spent target ∧
      spent ∈ spends (state.castCost card target) (state.player state.acting).pool ∧
      (card.isCreature = true → sorcery = true ∧ target = none) ∧
      (card.isCreature = false → target ∈ state.aims card.effects) := by
  unfold State.casts at member
  simp only at member
  split at member
  · rename_i creature
    split at member
    · rename_i may
      obtain ⟨way, among, rfl⟩ := List.mem_map.mp member
      exact ⟨_, _, rfl, among, fun _ => ⟨may, rfl⟩, fun no => by simp [creature] at no⟩
    · cases member
  · rename_i other
    obtain ⟨targets, aimed, member⟩ := List.mem_flatMap.mp member
    obtain ⟨way, among, rfl⟩ := List.mem_map.mp member
    exact ⟨_, _, rfl, among, fun yes => absurd yes other, fun _ => aimed⟩

/-- Spec: chapter 6, "activate an ability of a permanent the player controls, if its cost can be
paid".
Why: what the uses of one permanent are. -/
theorem State.uses_shape {state : State} {number : Nat} {move : Move}
    (member : move ∈ state.uses number) :
    ∃ permanent ability paid targets,
      lookup (state.player state.acting).battlefield number = some permanent ∧
      ability ∈ permanent.card.abilities ∧
      paid ∈ pay ability.cost (some permanent) (state.player state.acting).pool ∧
      move = .activate number ability paid.spent targets ∧
      targets ∈ state.aims ability.effects := by
  unfold State.uses at member
  simp only at member
  split at member
  · cases member
  · rename_i permanent found
    obtain ⟨ability, has, member⟩ := List.mem_flatMap.mp member
    obtain ⟨paid, among, member⟩ := List.mem_flatMap.mp member
    obtain ⟨targets, aimed, rfl⟩ := List.mem_map.mp member
    exact ⟨permanent, ability, paid, targets, found, has, among, rfl, aimed⟩

/-- Spec: chapter 6, "with priority".
Why: every move with priority is one of the four kinds, and this says from where. -/
theorem State.mem_priorityMoves {state : State} {move : Move} :
    move ∈ state.priorityMoves ↔
      (∃ card, move = .land card ∧ state.acting = state.active ∧ state.phase.isMain = true ∧
          state.stack = [] ∧
          (state.player state.acting).landsPlayed < (state.player state.acting).allowance ∧
          card ∈ (state.player state.acting).hand ∧ card.isLand = true) ∨
      (∃ card, card ∈ (state.player state.acting).hand ∧ card.isLand = false ∧
          move ∈ state.casts (decide (state.acting = state.active) && state.phase.isMain &&
            state.stack.isEmpty) card) ∨
      (∃ number, number ∈ (state.player state.acting).battlefield.map (·.number) ∧
          move ∈ state.uses number) ∨
      move = .pass := by
  unfold State.priorityMoves
  simp only [List.mem_append, List.mem_singleton, or_assoc]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ Iff.rfl))
  · split
    · rename_i may
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at may
      simp only [List.mem_map, List.mem_filter, List.mem_eraseDups]
      constructor
      · rintro ⟨card, ⟨held, land⟩, rfl⟩
        exact ⟨card, rfl, may.1.1.1, may.1.1.2, may.1.2, may.2, held, land⟩
      · rintro ⟨card, rfl, _, _, _, _, held, land⟩
        exact ⟨card, ⟨held, land⟩, rfl⟩
    · rename_i may
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at may
      constructor
      · exact fun member => (nomatch member)
      · rintro ⟨_, _, own, main, empty, more, _⟩
        exact absurd ⟨⟨⟨own, main⟩, empty⟩, more⟩ may
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_eraseDups, Bool.not_eq_true',
      and_assoc]
  · rw [List.mem_flatMap]

/-- Spec: chapter 6, "play a land".
Why: exactly what being legal says of a land play. -/
theorem State.land_mem {state : State} {card : Card} (legal : .land card ∈ state.moves) :
    (∃ passed, state.stage = .priority passed) ∧ state.acting = state.active ∧
      state.phase.isMain = true ∧ state.stack = [] ∧
      (state.player state.acting).landsPlayed < (state.player state.acting).allowance ∧
      card ∈ (state.player state.acting).hand ∧ card.isLand = true := by
  obtain ⟨priority, member⟩ := State.priority_of_mem legal (.inl ⟨_, rfl⟩)
  rcases State.mem_priorityMoves.mp member with ⟨_, same, rest⟩ | ⟨_, _, _, cast⟩ |
    ⟨_, _, used⟩ | pass
  · cases same
    exact ⟨priority, rest⟩
  · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
    cases same
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
    cases same
  · cases pass

/-- Spec: chapter 6, "cast a creature", "cast an instant: at any time, if it has a legal
target".
Why: exactly what being legal says of a cast. -/
theorem State.cast_mem {state : State} {card : Card} {spent : List Color}
    {target : Option Target} (legal : .cast card spent target ∈ state.moves) :
    (∃ passed, state.stage = .priority passed) ∧ card ∈ (state.player state.acting).hand ∧
      card.isLand = false ∧ .cast card spent target ∈
        state.casts (decide (state.acting = state.active) && state.phase.isMain &&
          state.stack.isEmpty) card := by
  obtain ⟨priority, member⟩ := State.priority_of_mem legal (.inr (.inl ⟨_, _, _, rfl⟩))
  rcases State.mem_priorityMoves.mp member with ⟨_, same, _⟩ | ⟨other, held, notLand, cast⟩ |
    ⟨_, _, used⟩ | pass
  · cases same
  · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
    cases same
    exact ⟨priority, held, notLand, cast⟩
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
    cases same
  · cases pass

/-- Spec: chapter 6, "activate an ability".
Why: exactly what being legal says of a use. -/
theorem State.activate_mem {state : State} {number : Nat} {ability : Ability}
    {spent : List Color} {target : Option Target}
    (legal : .activate number ability spent target ∈ state.moves) :
    (∃ passed, state.stage = .priority passed) ∧
      .activate number ability spent target ∈ state.uses number := by
  obtain ⟨priority, member⟩ :=
    State.priority_of_mem legal (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  rcases State.mem_priorityMoves.mp member with ⟨_, same, _⟩ | ⟨_, _, _, cast⟩ |
    ⟨other, _, used⟩ | pass
  · cases same
  · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
    cases same
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
    cases same
    exact ⟨priority, used⟩
  · cases pass

/-- Spec: chapter 6, "declarations".
Why: exactly what being legal says of declaring an attacker. -/
theorem State.attack_mem {state : State} {number : Nat} (legal : .attack number ∈ state.moves) :
    state.stage = .attacking ∧ ∃ permanent ∈ (state.player state.acting).battlefield,
      permanent.number = number ∧ permanent.attacks = true ∧ number ∉ state.attackers := by
  have priority : .attack number ∉ state.priorityMoves := by
    rw [State.mem_priorityMoves]
    rintro (⟨_, same, _⟩ | ⟨_, _, _, cast⟩ | ⟨_, _, used⟩ | pass)
    · cases same
    · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
      cases same
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
      cases same
    · cases pass
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority => exact absurd legal priority
  case attacking =>
    have legal := State.declare_mem legal
    unfold State.attackOptions at legal
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_singleton, reduceCtorEq,
      or_false, Move.attack.injEq] at legal
    obtain ⟨permanent, ⟨member, attacks⟩, same⟩ := legal
    simp only [Permanent.mayDeclare, Bool.and_eq_true, decide_eq_true_eq] at attacks
    exact ⟨rfl, permanent, member, same, attacks.1, same ▸ attacks.2⟩
  case blocking =>
    have := State.declare_mem legal
    simp [State.blockOptions] at this
  case dividing =>
    have := State.division_mem legal
    simp at this
  case discarding =>
    exfalso
    split at legal
    · cases held : (state.player state.acting).hand.eraseDups <;>
        simp [held, orDone] at legal
    · simp [orDone] at legal
  case keeping => rcases State.keeping_mem legal with same | ⟨_, same⟩ <;> cases same

/-- Spec: COMBAT-1.1, "a block is legal only for an untapped creature of the defending player that
blocks nothing yet, against an attacker".
Why: exactly what being legal says of a block. -/
theorem State.block_mem {state : State} {blocker attacker : Nat}
    (legal : .block blocker attacker ∈ state.moves) :
    state.stage = .blocking ∧
      (∃ permanent ∈ (state.player state.acting).battlefield, permanent.number = blocker ∧
        permanent.card.isCreature = true ∧ permanent.tapped = false) ∧
      (state.blocks.any (·.1 = blocker)) = false ∧
      ∃ target ∈ state.attacking, target.number = attacker ∧
        ∃ source ∈ (state.player state.acting).battlefield, source.number = blocker ∧
          source.canReach target = true := by
  have priority : .block blocker attacker ∉ state.priorityMoves := by
    rw [State.mem_priorityMoves]
    rintro (⟨_, same, _⟩ | ⟨_, _, _, cast⟩ | ⟨_, _, used⟩ | pass)
    · cases same
    · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
      cases same
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
      cases same
    · cases pass
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority => exact absurd legal priority
  case attacking =>
    have := State.declare_mem legal
    simp [State.attackOptions] at this
  case blocking =>
    have legal := State.declare_mem legal
    unfold State.blockOptions at legal
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_singleton, reduceCtorEq, or_false, Move.block.injEq, Bool.and_eq_true,
      Bool.not_eq_true'] at legal
    obtain ⟨permanent, ⟨member, ⟨creature, untapped⟩, free⟩, other, ⟨attacks, reaches⟩, same, also⟩ := legal
    exact ⟨rfl, ⟨permanent, member, same, creature, untapped⟩, same ▸ free, other, attacks, also,
      permanent, member, same, reaches⟩
  case dividing =>
    have := State.division_mem legal
    simp at this
  case discarding =>
    exfalso
    split at legal
    · cases held : (state.player state.acting).hand.eraseDups <;>
        simp [held, orDone] at legal
    · simp [orDone] at legal
  case keeping => rcases State.keeping_mem legal with same | ⟨_, same⟩ <;> cases same

/-- Spec: chapter 6, "one move gives one point to one blocker".
Why: exactly what being legal says of giving a point of damage. -/
theorem State.assign_mem {state : State} {blocker : Nat} (legal : .assign blocker ∈ state.moves) :
    state.stage = .dividing ∧ blocker ∈ state.divisions := by
  have priority : .assign blocker ∉ state.priorityMoves := by
    rw [State.mem_priorityMoves]
    rintro (⟨_, same, _⟩ | ⟨_, _, _, cast⟩ | ⟨_, _, used⟩ | pass)
    · cases same
    · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
      cases same
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
      cases same
    · cases pass
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority => exact absurd legal priority
  case attacking =>
    have := State.declare_mem legal
    simp [State.attackOptions] at this
  case blocking =>
    have := State.declare_mem legal
    simp [State.blockOptions] at this
  case dividing =>
    refine ⟨rfl, ?_⟩
    simpa using State.division_mem legal
  case discarding =>
    exfalso
    split at legal
    · cases held : (state.player state.acting).hand.eraseDups <;>
        simp [held, orDone] at legal
    · simp [orDone] at legal
  case keeping => rcases State.keeping_mem legal with same | ⟨_, same⟩ <;> cases same

/-- Spec: KEY-1.10.
Why: a legend is chosen only when one is shared, and only one of those. -/
theorem State.keep_mem {state : State} {number : Nat} (legal : .keep number ∈ state.moves) :
    (∃ side, state.stage = .keeping side) ∧ number ∈ (state.player state.acting).keepable := by
  have priority : .keep number ∉ state.priorityMoves := by
    rw [State.mem_priorityMoves]
    rintro (⟨_, same, _⟩ | ⟨_, _, _, cast⟩ | ⟨_, _, used⟩ | pass)
    · cases same
    · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
      cases same
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
      cases same
    · cases pass
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority => exact absurd legal priority
  case attacking =>
    have := State.declare_mem legal
    simp [State.attackOptions] at this
  case blocking =>
    have := State.declare_mem legal
    simp [State.blockOptions] at this
  case dividing =>
    have := State.division_mem legal
    simp at this
  case discarding =>
    split at legal
    · cases held : (state.player state.acting).hand.eraseDups <;>
        simp [held, orDone] at legal
    · simp [orDone] at legal
  case keeping side =>
    refine ⟨⟨side, rfl⟩, ?_⟩
    cases held : (state.player state.acting).keepable with
    | nil => simp [held, orDone] at legal
    | cons first rest =>
      rw [held] at legal
      have member : .keep number ∈ (first :: rest).map Move.keep := legal
      obtain ⟨other, has, same⟩ := List.mem_map.mp member
      cases same
      exact has

/-- Spec: chapter 6, "discarding: one move discards one card".
Why: exactly what being legal says of a discard. -/
theorem State.discard_mem {state : State} {card : Card} (legal : .discard card ∈ state.moves) :
    state.stage = .discarding ∧ card ∈ (state.player state.acting).hand := by
  have priority : .discard card ∉ state.priorityMoves := by
    rw [State.mem_priorityMoves]
    rintro (⟨_, same, _⟩ | ⟨_, _, _, cast⟩ | ⟨_, _, used⟩ | pass)
    · cases same
    · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
      cases same
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
      cases same
    · cases pass
  unfold State.moves at legal
  cases now : state.stage <;> rw [now] at legal <;> simp only at legal
  case priority => exact absurd legal priority
  case attacking =>
    have := State.declare_mem legal
    simp [State.attackOptions] at this
  case blocking =>
    have := State.declare_mem legal
    simp [State.blockOptions] at this
  case dividing =>
    have := State.division_mem legal
    simp at this
  case discarding =>
    refine ⟨rfl, ?_⟩
    split at legal
    · cases held : (state.player state.acting).hand.eraseDups with
      | nil => simp [held, orDone] at legal
      | cons first rest =>
        rw [held] at legal
        have member : .discard card ∈ (first :: rest).map Move.discard := legal
        rw [← held] at member
        obtain ⟨other, has, same⟩ := List.mem_map.mp member
        cases same
        exact List.mem_eraseDups.mp has
    · simp [orDone] at legal
  case keeping => rcases State.keeping_mem legal with same | ⟨_, same⟩ <;> cases same

/-! ## Paying -/
/-- Spec: TURN-6.2, "a creature held may be cast exactly when the pool can pay its cost".
Why: every choice the moves list is of the pool's mana, of the size asked. -/
theorem choose_sound (n : Nat) (pool : List Color) :
    ∀ set ∈ choose n pool, set.length = n ∧ ∃ rest, (set ++ rest).Perm pool := by
  fun_induction choose n pool with
  | case1 pool =>
    intro set member
    rw [List.mem_singleton.mp member]
    exact ⟨rfl, pool, .rfl⟩
  | case2 => nofun
  | case3 => nofun
  | case4 n color rest _ with_ without =>
    intro set member
    rcases List.mem_append.mp member with taken | left
    · obtain ⟨others, chosen, rfl⟩ := List.mem_map.mp taken
      obtain ⟨length, spare, perm⟩ := with_ others chosen
      exact ⟨by simp [length], spare, perm.cons color⟩
    · obtain ⟨length, spare, perm⟩ := without set left
      refine ⟨length, spare ++ color :: rest.filter ([color].elem ·), ?_⟩
      rw [← List.append_assoc]
      refine (perm.append_right _).trans (List.perm_middle.trans (.cons color ?_))
      exact List.perm_append_comm.trans (List.filter_append_perm _ rest)

/-- Spec: MANA-2.1, "the mana a cast does not spend stays in the pool".
Why: erasing the mana spent one by one leaves the rest. -/
theorem erased_perm {spent left pool : List Color} (within : (spent ++ left).Perm pool) :
    (spent.foldl List.erase pool).Perm left := by
  induction spent generalizing pool with
  | nil => exact within.symm
  | cons color spent ih =>
    exact ih (by simpa using within.erase color)

/-- Spec: MANA-1.1 and 1.2, "each colour letter is paid with its own mana of that colour".
Why: what the listed spendings are, which every clause about paying rests on. -/
theorem mem_spends_sound {cost : ManaCost} {pool spent : List Color}
    (listed : spent ∈ spends cost pool) :
    (∃ left, (spent ++ left).Perm pool) ∧ spent.length = cost.total ∧
      ∀ color, cost.colored.count color ≤ spent.count color := by
  obtain ⟨chosen, colored⟩ := List.mem_filter.mp listed
  obtain ⟨length, rest⟩ := choose_sound _ _ _ chosen
  refine ⟨rest, length, fun color => ?_⟩
  by_cases member : color ∈ cost.colored
  · exact of_decide_eq_true (List.all_eq_true.mp colored color member)
  · simp [List.count_eq_zero.mpr member]

/-- Spec: MANA-4.1, "activating it pays exactly those parts".
Why: what paying any list of parts comes to: each is paid, and no more. -/
theorem payFrom_parts (cost : Cost) (start paid : Paid) (member : paid ∈ payFrom cost start) :
    ∃ taken, paid.spent = start.spent ++ taken ∧ (taken ++ paid.pool).Perm start.pool ∧
      taken.length = (Cost.mana cost).total ∧
      (∀ color, (Cost.mana cost).colored.count color ≤ taken.count color) ∧
      (.tap ∈ cost → (∃ permanent, start.source = some permanent ∧ permanent.canTap = true) ∧
        cost.count .tap = 1) ∧
      (.sacrifice ∈ cost → start.source.isSome = true ∧ cost.count .sacrifice = 1) ∧
      paid.source = if .sacrifice ∈ cost then none
        else if .tap ∈ cost then start.source.map ({ · with tapped := true })
        else start.source := by
  induction cost generalizing start with
  | nil =>
    rw [payFrom, List.mem_singleton] at member
    subst member
    exact ⟨[], by simp, .rfl, rfl, by simp [Cost.mana, ManaCost.nothing], nofun, nofun, rfl⟩
  | cons component cost ih =>
    rw [payFrom] at member
    obtain ⟨middle, first, rest⟩ := List.mem_flatMap.mp member
    cases component with
    | mana mana =>
      obtain ⟨spent, among, rfl⟩ := List.mem_map.mp first
      obtain ⟨⟨left, within⟩, length, letters⟩ := mem_spends_sound among
      obtain ⟨taken, all, pooled, size, colors, tapping, sacrificing, source⟩ := ih _ rest
      refine ⟨spent ++ taken, by rw [all, List.append_assoc], ?_, ?_, fun color => ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc]
        exact (pooled.append_left spent).trans
          (((erased_perm within).append_left spent).trans within)
      · simp only [Cost.mana, ManaCost.add, ManaCost.total, List.length_append] at size length ⊢
        omega
      · have one := colors color
        have two := letters color
        simp only [Cost.mana, ManaCost.add, List.count_append] at one two ⊢
        omega
      · simpa [List.count_cons] using tapping
      · simpa [List.count_cons] using sacrificing
      · simpa using source
    | tap =>
      simp only [Component.pay, List.mem_map, Option.mem_toList,
        Option.filter_eq_some_iff] at first
      obtain ⟨permanent, ⟨has, ready⟩, rfl⟩ := first
      obtain ⟨taken, all, pooled, size, colors, tapping, sacrificing, source⟩ := ih _ rest
      have once : Component.tap ∉ cost := fun again => by
        obtain ⟨⟨other, same, can⟩, _⟩ := tapping again
        cases same
        simp [Permanent.canTap] at can
      refine ⟨taken, all, pooled, size, colors, fun _ => ⟨⟨permanent, has, ready⟩, ?_⟩,
        fun sacrificed => ?_, ?_⟩
      · rw [List.count_cons_self, List.count_eq_zero.mpr once]
      · have later : Component.sacrifice ∈ cost := by simpa using sacrificed
        exact ⟨by simp [has], by simpa [List.count_cons] using (sacrificing later).2⟩
      · simp only [source, once, ↓reduceIte, has, Option.map_some, List.mem_cons_self,
          List.mem_cons, reduceCtorEq, false_or]
    | sacrifice =>
      simp only [Component.pay, List.mem_map, Option.mem_toList] at first
      obtain ⟨permanent, has, rfl⟩ := first
      obtain ⟨taken, all, pooled, size, colors, tapping, sacrificing, source⟩ := ih _ rest
      have no_tap : Component.tap ∉ cost := fun again => by
        obtain ⟨⟨_, same, _⟩, _⟩ := tapping again
        cases same
      have once : Component.sacrifice ∉ cost := fun again => by
        exact nomatch (sacrificing again).1
      refine ⟨taken, all, pooled, size, colors, fun tapped => ?_, fun _ => ⟨by simp [has], ?_⟩, ?_⟩
      · exact absurd (by simpa using tapped) no_tap
      · rw [List.count_cons_self, List.count_eq_zero.mpr once]
      · simp [source, once, no_tap]

/-- Spec: chapter 6, "an ability's cost must include tap or sacrifice, so that a turn ends".
Why: paying such a cost takes the permanent's tap or the permanent. -/
theorem pay_spends {cost : Cost} (uses : cost.uses = true) {permanent : Permanent}
    {pool : List Color} {paid : Paid} (member : paid ∈ pay cost (some permanent) pool) :
    paid.source = none ∨
      (permanent.tapped = false ∧ paid.source = some { permanent with tapped := true }) := by
  obtain ⟨_, _, _, _, _, tapping, _, source⟩ := payFrom_parts _ _ _ member
  by_cases sacrificed : Component.sacrifice ∈ cost
  · exact .inl (by simpa [sacrificed] using source)
  · have tapped : Component.tap ∈ cost := by
      simp only [Cost.uses, decide_eq_true_eq] at uses
      exact uses.resolve_right sacrificed
    obtain ⟨⟨other, same, ready⟩, _⟩ := tapping tapped
    cases same
    refine .inr ⟨?_, by simpa [sacrificed, tapped] using source⟩
    simp only [Permanent.canTap, Bool.and_eq_true, Bool.not_eq_true'] at ready
    exact ready.1

/-- Spec: chapter 6, "a move names a permanent by its number".
Why: what is looked up is at the place it is replaced or removed. -/
theorem lookup_split {battlefield : List Permanent} {number : Nat} {permanent : Permanent}
    (found : lookup battlefield number = some permanent) :
    ∃ before after, battlefield = before ++ permanent :: after ∧
      place battlefield number = before.length ∧ permanent.number = number := by
  induction battlefield with
  | nil => cases found
  | cons first rest ih =>
    rw [lookup, List.find?_cons] at found
    split at found
    · rename_i suits
      cases found
      exact ⟨[], rest, rfl, by rw [place, List.findIdx_cons]; simp [suits],
        of_decide_eq_true suits⟩
    · rename_i other
      obtain ⟨before, after, split, at_, named⟩ := ih found
      refine ⟨first :: before, after, by rw [split]; rfl, ?_, named⟩
      rw [place, List.findIdx_cons, other]
      simpa [place] using at_

/-- Spec: MANA-4.1.
Why: what a use of an ability that can be made leaves. -/
theorem useAbility_some {battlefield : List Permanent} {pool : List Color} {number : Nat}
    {ability : Ability} {spent : List Color} {used : Used}
    (done : useAbility battlefield pool number ability spent = some used) :
    ∃ before permanent after paid, battlefield = before ++ permanent :: after ∧
      lookup battlefield number = some permanent ∧
      paid ∈ pay ability.cost (some permanent) pool ∧ paid.spent = spent ∧
      used.pool = (if ability.isMana then
          Color.sorted (ability.effects.flatMap Effect.adds ++ paid.pool)
        else paid.pool) ∧
      ((paid.source = none ∧ used.battlefield = before ++ after ∧ used.buried = [permanent.card])
        ∨ ∃ now, paid.source = some now ∧ used.battlefield = before ++ now :: after ∧
          used.buried = []) := by
  unfold useAbility at done
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at done
  obtain ⟨permanent, found, paid, chosen, result⟩ := done
  obtain ⟨before, after, split, at_, _⟩ := lookup_split found
  have among := List.mem_of_find?_eq_some chosen
  have same : paid.spent = spent :=
    of_decide_eq_true (List.find?_some (p := fun paid : Paid => decide (paid.spent = spent)) chosen)
  refine ⟨before, permanent, after, paid, split, found, among, same, ?_⟩
  cases source : paid.source with
  | none =>
    rw [source] at result
    cases result
    refine ⟨rfl, .inl ⟨rfl, ?_, rfl⟩⟩
    show battlefield.eraseIdx (place battlefield number) = _
    rw [at_, split, List.eraseIdx_append_of_length_le (Nat.le_refl _)]
    simp
  | some now =>
    rw [source] at result
    cases result
    refine ⟨rfl, .inr ⟨now, rfl, ?_, rfl⟩⟩
    show battlefield.set (place battlefield number) now = _
    rw [at_, split, List.set_append_right _ _ (Nat.le_refl _)]
    simp

/-! ## Combat damage -/

/-- Spec: chapter 6, "combat damage is assigned and dealt".
Why: dealing it only marks damage and changes life. -/
theorem State.deal_keeps (state : State) :
    state.deal.turn = state.turn ∧ state.deal.phase = state.phase ∧
      state.deal.blocks = state.blocks ∧ state.deal.a.library = state.a.library ∧
      state.deal.b.library = state.b.library ∧ state.deal.stack = state.stack ∧
      state.deal.a.value state.blocks = state.a.value state.blocks ∧
      state.deal.b.value state.blocks = state.b.value state.blocks := by
  have same : ∀ (damage : Permanent → Strikes) (battlefield : List Permanent),
      (battlefield.map fun p =>
          Permanent.value state.blocks (p.mark (damage p)))
        = battlefield.map (Permanent.value state.blocks) := fun _ _ => rfl
  cases side : state.active <;>
    simp [State.deal, Player.struck, State.update, side, Side.other, Player.value, Function.comp_def, same]

/-! ## Every game ends -/

/-- Lower in `State.measure`. -/
def Lower (next state : State) : Prop := WellFoundedRelation.rel next.measure state.measure

/-- Spec: PLAY-2.1.
Why: the ways a measure of four numbers goes down, in one statement. -/
theorem lower_of {next state : State}
    (first : (if next.turn = 0 then 1 else 0) ≤ if state.turn = 0 then (1 : Nat) else 0)
    (second : next.a.library.cards.length + next.b.library.cards.length
      ≤ state.a.library.cards.length + state.b.library.cards.length)
    (rest : (if next.turn = 0 then 1 else 0) < (if state.turn = 0 then (1 : Nat) else 0) ∨
      next.a.library.cards.length + next.b.library.cards.length
        < state.a.library.cards.length + state.b.library.cards.length ∨
      next.wait < state.wait ∨ (next.wait ≤ state.wait ∧ next.inStep < state.inStep)) :
    Lower next state := by
  unfold Lower State.measure
  simp only [WellFoundedRelation.rel, Prod.lex_def, InvImage, sizeOf_nat]
  omega

/-- Spec: PLAY-2.1.
Why: two moves down are down, which a discard that ends a turn needs. -/
theorem Lower.trans {first second third : State} (one : Lower first second)
    (two : Lower second third) : Lower first third := by
  unfold Lower at one two ⊢
  generalize first.measure = x at one ⊢
  generalize second.measure = y at one two
  generalize third.measure = z at two ⊢
  obtain ⟨_, _, _, _⟩ := x
  obtain ⟨_, _, _, _⟩ := y
  obtain ⟨_, _, _, _⟩ := z
  simp only [WellFoundedRelation.rel, Prod.lex_def, InvImage, sizeOf_nat] at one two ⊢
  omega

/-- Spec: PLAY-2.1.
Why: a sum over some of a list's members is no more than over all. -/
theorem sum_sublist {α : Type} (f : α → Nat) {some all : List α} (within : some.Sublist all) :
    (some.map f).sum ≤ (all.map f).sum := by
  induction within with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Spec: PLAY-2.1.
Why: state-based actions only take away. -/
theorem value_sweep (blocks : List (Nat × Nat)) (player : Player) :
    (player.sweep).value blocks ≤ player.value blocks := by
  have := sum_sublist (Permanent.value blocks)
    (List.filter_sublist (p := (!·.dies)) (l := player.battlefield))
  simp only [Player.value, Player.sweep]
  omega

/-- Spec: PLAY-2.1.
Why: keeping one legend puts at least one other into the graveyard. -/
theorem value_keep (blocks : List (Nat × Nat)) (player : Player) (number : Nat)
    (offered : number ∈ player.keepable) :
    (player.keep number).value blocks < player.value blocks := by
  obtain ⟨_, shared⟩ := List.mem_filter.mp offered
  cases found : lookup player.battlefield number with
  | none => simp [found] at shared
  | some kept =>
    rw [found] at shared
    simp only [Option.any_some, Player.shares, Bool.and_eq_true, decide_eq_true_eq] at shared
    obtain ⟨matched, front, back, split, early⟩ := List.find?_eq_some_iff_append.mp found
    have at_ : place player.battlefield number = front.length := by
      have none : front.findIdx (fun p => decide (p.number = number)) = front.length :=
        List.findIdx_eq_length.mpr fun p member => by simpa using early p member
      simp [place, split, List.findIdx_append, none, List.findIdx_cons, of_decide_eq_true matched]
    have taken : player.battlefield.take front.length = front := by rw [split, List.take_left]
    have dropped : player.battlefield.drop (front.length + 1) = back := by
      rw [split, List.drop_append]
      simp [List.drop_of_length_le]
    have le : ∀ part : List Permanent,
        ((part.filter fun p => decide (p.card ≠ kept.card)).map (Permanent.value blocks)).sum
          ≤ (part.map (Permanent.value blocks)).sum :=
      fun _ => sum_sublist _ List.filter_sublist
    have lt : ∀ part : List Permanent, kept.card ∈ part.map (·.card) →
        ((part.filter fun p => decide (p.card ≠ kept.card)).map (Permanent.value blocks)).sum
          < (part.map (Permanent.value blocks)).sum := by
      intro part member
      obtain ⟨other, inside, same⟩ := List.mem_map.mp member
      have perm := List.perm_cons_erase inside
      have fewer := perm.filter fun p => decide (p.card ≠ kept.card)
      rw [List.filter_cons_of_neg (by simp [same])] at fewer
      rw [(fewer.map _).sum_nat, (perm.map _).sum_nat, List.map_cons, List.sum_cons]
      have := le (part.erase other)
      have : 0 < other.value blocks := by
        simp only [Permanent.value]
        omega
      omega
    have twice : kept.card ∈ front.map (·.card) ∨ kept.card ∈ back.map (·.card) := by
      have many := shared.2
      rw [split, List.map_append, List.map_cons, List.count_append, List.count_cons_self] at many
      simp only [← List.count_pos_iff]
      omega
    simp only [Player.keep, found, at_, taken, dropped, Player.value]
    have total : (player.battlefield.map (Permanent.value blocks)).sum
        = (front.map (Permanent.value blocks)).sum + kept.value blocks
          + (back.map (Permanent.value blocks)).sum := by
      rw [split]
      simp [List.sum_append_nat, Nat.add_assoc]
    rw [total]
    simp only [List.map_append, List.map_cons, List.sum_append_nat, List.sum_cons]
    have := le front
    have := le back
    rcases twice with one | one <;> have := lt _ one <;> omega

/-- Spec: PLAY-2.1.
Why: a change that raises no permanent's value raises no player's. -/
theorem value_change (blocks : List (Nat × Nat)) (player : Player) (number : Nat)
    (change : Permanent → Permanent)
    (lower : ∀ permanent, (change permanent).value blocks ≤ permanent.value blocks) :
    (player.change number change).value blocks ≤ player.value blocks := by
  simp only [Player.value, Player.change, List.map_map]
  refine Nat.add_le_add_left ?_ _
  induction player.battlefield with
  | nil => exact Nat.le_refl _
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp]
    refine Nat.add_le_add ?_ ih
    split
    · exact lower _
    · exact Nat.le_refl _

/-- Spec: PLAY-2.1.
Why: destroying only takes away. -/
theorem value_bury (blocks : List (Nat × Nat)) (player : Player) (number : Nat) :
    (player.bury number).value blocks ≤ player.value blocks := by
  unfold Player.bury
  split
  · exact Nat.le_refl _
  · have := sum_sublist (Permanent.value blocks)
      (List.eraseIdx_sublist player.battlefield (place player.battlefield number))
    simp only [Player.value]
    omega

/-- Spec: PLAY-2.1.
Why: tapping what is untapped, or making a creature block, lowers a value. -/
theorem sum_lower {α : Type} (f g : α → Nat) (all : List α) (le : ∀ x ∈ all, f x ≤ g x)
    {one : α} (member : one ∈ all) (lt : f one < g one) : (all.map f).sum < (all.map g).sum := by
  induction all with
  | nil => cases member
  | cons first rest ih =>
    have others : (rest.map f).sum ≤ (rest.map g).sum := by
      clear ih member
      induction rest with
      | nil => exact Nat.le_refl _
      | cons second rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (le _ (by simp))
          (ih fun x inside => le x (by
            rcases List.mem_cons.mp inside with rfl | later
            · simp
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)))
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have := ih (fun x inside => le x (List.mem_cons_of_mem _ inside)) later
      have := le first List.mem_cons_self
      omega

/-- Spec: chapter 6, "state-based actions".
Why: what giving priority leaves, when the game goes on. -/
theorem State.granted {state next : State} {side : Side} {passed : Bool}
    (moved : state.grant side passed = .next next) :
    ∃ acting stage, next = { state.both Player.sweep with acting, stage } ∧
      ((acting = side ∧ stage = .priority passed ∧ (state.both Player.sweep).chooser = none) ∨
        stage = .keeping side) ∧
      state.a.life ≠ 0 ∧ state.b.life ≠ 0 := by
  unfold State.grant at moved
  split at moved
  · cases moved
  split at moved
  · cases moved
  dsimp only at moved
  split at moved <;> cases moved
  · exact ⟨_, _, rfl, .inr rfl, by assumption, by assumption⟩
  · exact ⟨_, _, rfl, .inl ⟨rfl, rfl, by assumption⟩, by assumption, by assumption⟩

/-- Spec: PLAY-2.1.
Why: after priority is given, what is left in the step is at most what was there. -/
theorem State.inStep_granted {state next : State} {side : Side} {passed : Bool}
    (moved : state.grant side passed = .next next) :
    next.turn = state.turn ∧ next.phase = state.phase ∧
      next.a.library = state.a.library ∧ next.b.library = state.b.library ∧
      next.inStep ≤ 4 * (state.a.value state.blocks + state.b.value state.blocks
        + (state.stack.map Object.value).sum) + 1 := by
  have one := value_sweep state.blocks state.a
  have two := value_sweep state.blocks state.b
  obtain ⟨_, _, rfl, shape, _⟩ := State.granted moved
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rcases shape with ⟨_, rfl, _⟩ | rfl <;>
    simp only [State.inStep, State.both, Nat.add_zero]
  · cases passed <;> simp only <;> omega
  · omega

/-- Spec: PLAY-2.1.
Why: a move made with priority that goes on to give priority lowers the measure when what it
leaves is worth less. -/
theorem State.lower_granted {state after next : State} {side : Side} {passed : Bool}
    (moved : after.grant side passed = .next next) (turn : after.turn = state.turn)
    (phase : after.phase = state.phase)
    (libraries : after.a.library.cards.length + after.b.library.cards.length
      = state.a.library.cards.length + state.b.library.cards.length)
    (less : after.a.value after.blocks + after.b.value after.blocks
        + (after.stack.map Object.value).sum
      < state.a.value state.blocks + state.b.value state.blocks
        + (state.stack.map Object.value).sum) :
    Lower next state := by
  obtain ⟨turned, phased, one, two, bound⟩ := State.inStep_granted moved
  have wait : next.wait = state.wait := by
    simp only [State.wait, turned, turn, phased, phase]
  have size : 4 * (state.a.value state.blocks + state.b.value state.blocks
      + (state.stack.map Object.value).sum) ≤ state.inStep := by
    unfold State.inStep
    omega
  refine lower_of (by rw [turned, turn]; exact Nat.le_refl _) (by rw [one, two]; omega)
    (.inr (.inr (.inr ⟨Nat.le_of_eq wait, by omega⟩)))

/-- Spec: chapter 6, "until end of turn" bonuses end at cleanup.
Why: the next turn's upkeep is a step nearer a draw, or the turn number stops being 0. -/
theorem State.lower_finishTurn {state next before : State}
    (moved : state.finishTurn = .next next) (turn : state.turn = before.turn)
    (libraries : state.a.library.cards.length + state.b.library.cards.length
      = before.a.library.cards.length + before.b.library.cards.length)
    (late : 1 < before.wait) : Lower next before := by
  unfold State.finishTurn at moved
  obtain ⟨turned, phased, one, two, _⟩ := State.inStep_granted moved
  have kept : next.a.library.cards.length + next.b.library.cards.length
      = state.a.library.cards.length + state.b.library.cards.length := by
    rw [one, two]
    simp only [State.enter, State.both, State.update]
    cases state.active <;> rfl
  have number : next.turn = state.turn + 1 := turned
  have upkeep : next.phase = .upkeep := phased
  refine lower_of ?_ (by omega) ?_
  · rw [number]
    split <;> omega
  · by_cases zero : before.turn = 0
    · left
      rw [number, ite_eq_left zero, ite_eq_right (Nat.succ_ne_zero _)]
      omega
    · right; right; left
      have later : ¬state.turn + 1 ≤ 1 := by omega
      simp only [State.wait, upkeep, number, later, ↓reduceIte]
      exact late

/-- Spec: PLAY-2.1.
Why: a step that begins, keeping turn and libraries, at a lower wait lowers the measure. -/
theorem State.lower_wait {next before : State} (turn : next.turn = before.turn)
    (one : next.a.library = before.a.library) (two : next.b.library = before.b.library)
    (less : next.wait < before.wait) : Lower next before :=
  lower_of (by rw [turn]; exact Nat.le_refl _) (by rw [one, two]; exact Nat.le_refl _)
    (.inr (.inr (.inl less)))

/-- Spec: chapter 6, "turns"; PLAY-2.1.
Why: every step or phase that ends brings a draw nearer, or draws. -/
theorem State.lower_advance {state next : State} (moved : state.advance = .next next) :
    Lower next state := by
  have finish : ∀ (s : State), s.finishTurn = .next next → s.turn = state.turn →
      s.a.library = state.a.library → s.b.library = state.b.library → 1 < state.wait →
      Lower next state := fun s done turn one two late =>
    State.lower_finishTurn done turn (by rw [one, two]) late
  have granted : ∀ (s : State) (side : Side), s.grant side false = .next next →
      s.turn = state.turn → s.a.library = state.a.library → s.b.library = state.b.library →
      (∀ n : State, n.turn = state.turn → n.phase = s.phase → n.wait < state.wait) →
      Lower next state := by
    intro s side done turn one two less
    obtain ⟨turned, phased, first, second, _⟩ := State.inStep_granted done
    exact State.lower_wait (turned.trans turn) (first.trans one) (second.trans two)
      (less _ (turned.trans turn) phased)
  have awaited : ∀ (s : State) (side : Side) (stage : Stage), s.await side stage = .next next →
      s.turn = state.turn → s.a.library = state.a.library → s.b.library = state.b.library →
      (∀ n : State, n.turn = state.turn → n.phase = s.phase → n.wait < state.wait) →
      Lower next state := by
    intro s side stage done turn one two less
    cases done
    exact State.lower_wait turn one two (less _ turn rfl)
  have damageStep : ∀ early, state.begin (.damage early) = .next next →
      (∀ n : State, n.turn = state.turn → n.phase = .damage early → n.wait < state.wait) →
      Lower next state := by
    intro early step less
    simp only [State.begin] at step
    split at step
    · obtain ⟨turn, phase, _, one, two, _⟩ := State.deal_keeps (state.enter (.damage early))
      exact granted _ _ step turn one two fun n same phased => less n same (phased.trans phase)
    · exact awaited (state.enter (.damage early)) _ _ step rfl rfl rfl less
  unfold State.advance at moved
  split at moved
  · rename_i cleanup
    exact finish state moved rfl rfl rfl (by simp [State.wait, cleanup])
  rename_i other
  unfold State.following at moved
  cases now : state.phase <;> rw [now] at moved <;> simp only at moved
  case cleanup => exact absurd now other
  case untap =>
    refine granted (state.enter .upkeep) _ moved rfl rfl rfl fun n turn phase => ?_
    have : n.phase = .upkeep := phase
    simp only [State.wait, this, turn, now]
    split <;> omega
  case upkeep =>
    simp only [State.begin] at moved
    split at moved
    · rename_i early
      have early : state.turn ≤ 1 := early
      refine granted (state.enter .draw) _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .draw := phase
      simp [State.wait, this, now, early]
    · split at moved
      · cases moved
      · rename_i drawn done
        obtain ⟨turned, _, first, second, _⟩ := State.inStep_granted moved
        have fewer : drawn.library.cards.length
            + 1 = (state.player state.active).library.cards.length := by
          have same : (state.enter .draw).player (state.enter .draw).active
              = { state.player state.active with pool := [] } := by
            cases side : state.active <;>
              simp [State.enter, State.both, State.player, side]
          rw [same] at done
          cases cards : (state.player state.active).library.cards with
          | nil =>
            rw [Player.draw_nil { state.player state.active with pool := [] } cards] at done
            cases done
          | cons card rest =>
            rw [Player.draw_cons { state.player state.active with pool := [] } card rest cards]
              at done
            cases done
            simp [Library.ofList]
        have less : next.a.library.cards.length + next.b.library.cards.length
            < state.a.library.cards.length + state.b.library.cards.length := by
          rw [first, second]
          have side : (state.enter .draw).active = state.active := rfl
          cases side : state.active <;> rw [side] at fewer <;>
            simp only [State.update, State.enter, State.both, side, State.player] at fewer ⊢ <;>
            omega
        have same : next.turn = state.turn := by
          rw [turned]
          cases side : (state.enter .draw).active <;> simp only [State.update] <;> rfl
        exact lower_of (by rw [same]; exact Nat.le_refl _) (Nat.le_of_lt less) (.inr (.inl less))
  case draw =>
    refine granted (state.enter .firstMain) _ moved rfl rfl rfl fun n _ phase => ?_
    have : n.phase = .firstMain := phase
    simp [State.wait, this, now]
  case firstMain =>
    refine granted (state.enter .beginCombat) _ moved rfl rfl rfl fun n _ phase => ?_
    have : n.phase = .beginCombat := phase
    simp [State.wait, this, now]
  case beginCombat =>
    refine awaited (state.enter .attackers) _ _ moved rfl rfl rfl fun n _ phase => ?_
    have : n.phase = .attackers := phase
    simp [State.wait, this, now]
  case attackers =>
    split at moved
    · refine granted (state.enter .endCombat) _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .endCombat := phase
      simp [State.wait, this, now]
    · refine awaited (state.enter .blockers) _ _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .blockers := phase
      simp [State.wait, this, now]
  case blockers =>
    split at moved
    · refine granted (state.enter .endCombat) _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .endCombat := phase
      simp [State.wait, this, now]
    · refine damageStep state.hasEarly moved fun n _ phase => ?_
      cases early : state.hasEarly <;> simp [State.wait, phase, now, early]
  case damage early =>
    cases early
    · refine granted (state.enter .endCombat) _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .endCombat := phase
      simp [State.wait, this, now]
    · refine damageStep false moved fun n _ phase => ?_
      simp [State.wait, phase, now]
  case endCombat =>
    refine granted _ _ moved rfl rfl rfl fun n _ phase => ?_
    have : n.phase = .secondMain := phase
    simp [State.wait, this, now]
  case secondMain =>
    refine granted (state.enter .ending) _ moved rfl rfl rfl fun n _ phase => ?_
    have : n.phase = .ending := phase
    simp [State.wait, this, now]
  case ending =>
    simp only [State.begin] at moved
    split at moved
    · refine awaited (state.enter .cleanup) _ _ moved rfl rfl rfl fun n _ phase => ?_
      have : n.phase = .cleanup := phase
      simp [State.wait, this, now]
    · exact finish (state.enter .cleanup) moved rfl rfl rfl (by simp [State.wait, now])

/-- Spec: PLAY-2.1.
Why: an effect takes no card from a library and adds nothing that could be used again. -/
theorem State.affect_keeps (state : State) (traits : List Keyword) (effect : Effect) (target : Target) :
    let after := state.affect traits effect target
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.blocks = state.blocks ∧
      after.stack = state.stack ∧ after.a.library = state.a.library ∧
      after.b.library = state.b.library ∧
      after.a.value state.blocks ≤ state.a.value state.blocks ∧
      after.b.value state.blocks ≤ state.b.value state.blocks := by
  have same : ∀ blocks (p : Permanent),
      (∀ n t, Permanent.value blocks { p with damage := n, touched := t } = Permanent.value blocks p) ∧
      ∀ m n, Permanent.value blocks { p with bonusPower := m, bonusToughness := n }
        = Permanent.value blocks p := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  intro after
  unfold after State.affect
  split
  · rename_i amount side
    cases side <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      value_change _ _ _ _ fun p => Nat.le_of_eq ((same _ p).1 _ _),
      value_change _ _ _ _ fun p => Nat.le_of_eq ((same _ p).1 _ _)⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      value_change _ _ _ _ fun p => Nat.le_of_eq ((same _ p).2 _ _),
      value_change _ _ _ _ fun p => Nat.le_of_eq ((same _ p).2 _ _)⟩
  · rename_i trait number
    have kept := fun player => value_change state.blocks player number
      (fun p => { p with granted := trait :: p.granted }) (fun _ => Nat.le_refl _)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, kept state.a, kept state.b⟩
  · have library : ∀ (p : Player) n, (p.bury n).library = p.library := by
      intro p n
      unfold Player.bury
      split <;> rfl
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨rfl, rfl, rfl, rfl, library _ _, library _ _, value_bury _ _ _, value_bury _ _ _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- Spec: chapter 7, "several effects".
Why: what survives adding mana and each aimed effect survives all of them. -/
theorem State.act_induct (motive : State → Prop) (controller : Side) (traits : List Keyword)
    (target : Option Target)
    (hit : ∀ s effect target, effect.targeted = true → motive s →
      motive ((s.linked controller traits effect).affect traits effect target))
    (effects : List Effect)
    (mana : ∀ s colors, .addMana colors ∈ effects → motive s →
      motive (s.update controller fun player =>
        { player with pool := Color.sorted (colors ++ player.pool) })) :
    ∀ s : State, motive s → motive (effects.foldl (State.act controller traits target) s) := by
  induction effects with
  | nil => intro s holds; exact holds
  | cons effect rest more =>
    intro s holds
    refine more (fun s colors among => mana s colors (.tail _ among)) _ ?_
    cases effect with
    | addMana colors => exact mana _ _ (.head _) holds
    | _ =>
      simp only [State.act]
      split
      · split
        · exact hit _ _ _ rfl holds
        · exact holds
      · exact holds

/-- Spec: chapter 7, "several effects".
Why: the same for a whole resolution. -/
theorem State.attempt_induct (motive : State → Prop) (controller : Side)
    (traits : List Keyword)
    (hit : ∀ s effect target, effect.targeted = true → motive s →
      motive ((s.linked controller traits effect).affect traits effect target))
    (state : State) (effects : List Effect) (target : Option Target)
    (mana : ∀ s colors, .addMana colors ∈ effects → motive s →
      motive (s.update controller fun player =>
        { player with pool := Color.sorted (colors ++ player.pool) }))
    (holds : motive state) :
    motive (state.attempt controller traits effects target) := by
  unfold State.attempt
  split
  · exact State.act_induct motive controller traits target hit _ mana _ holds
  · exact holds

/-- Spec: PLAY-2.1.
Why: the same for effects that are only tried. -/
theorem State.attempt_keeps (state : State) (controller : Side) (traits : List Keyword)
    (effects : List Effect) (target : Option Target) :
    let after := state.attempt controller traits effects target
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.blocks = state.blocks ∧
      after.stack = state.stack ∧ after.a.library = state.a.library ∧
      after.b.library = state.b.library ∧
      after.a.value state.blocks ≤ state.a.value state.blocks ∧
      after.b.value state.blocks ≤ state.b.value state.blocks := by
  refine State.attempt_induct (fun after =>
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.blocks = state.blocks ∧
      after.stack = state.stack ∧ after.a.library = state.a.library ∧
      after.b.library = state.b.library ∧
      after.a.value state.blocks ≤ state.a.value state.blocks ∧
      after.b.value state.blocks ≤ state.b.value state.blocks) controller traits ?_ state
    effects target (fun s colors _ holds => by cases controller <;> exact holds)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · intro s effect target _ ⟨turn, phase, blocks, stack, one, two, a, b⟩
    obtain ⟨turn', phase', blocks', stack', one', two', a', b'⟩ :=
      State.affect_keeps (s.linked controller traits effect) traits effect target
    have linked : ∀ s' : State, s' = s.linked controller traits effect →
        s'.turn = s.turn ∧ s'.phase = s.phase ∧ s'.blocks = s.blocks ∧ s'.stack = s.stack ∧
          s'.a.library = s.a.library ∧ s'.b.library = s.b.library ∧
          s'.a.value s.blocks = s.a.value s.blocks ∧ s'.b.value s.blocks = s.b.value s.blocks := by
      rintro _ rfl
      cases controller <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨c, d, e, f, g, h, i, j⟩ := linked _ rfl
    rw [e, blocks] at a' b'
    rw [blocks] at i j
    exact ⟨turn'.trans (c.trans turn), phase'.trans (d.trans phase),
      blocks'.trans (e.trans blocks), stack'.trans (f.trans stack),
      one'.trans (g.trans one), two'.trans (h.trans two),
      Nat.le_trans a' (i ▸ a), Nat.le_trans b' (j ▸ b)⟩

/-- Spec: PLAY-2.1.
Why: an object that resolves is worth more on the stack than what it leaves. -/
theorem State.resolve_keeps (state : State) (object : Object) :
    let after := state.resolve object
    after.turn = state.turn ∧ after.phase = state.phase ∧ after.blocks = state.blocks ∧
      after.stack = state.stack ∧ after.a.library = state.a.library ∧
      after.b.library = state.b.library ∧
      after.a.value state.blocks + after.b.value state.blocks
        < state.a.value state.blocks + state.b.value state.blocks + object.value := by
  intro after
  unfold after State.resolve
  cases object with
  | ability controller source effects target =>
    obtain ⟨one, two, three, four, five, six, seven, eight⟩ :=
      State.attempt_keeps state controller (state.sourceTraits source) effects target
    refine ⟨one, two, three, four, five, six, ?_⟩
    simp only [Object.value]
    omega
  | spell controller card target =>
    simp only
    split
    · rename_i creature
      have entered : ∀ player : Player,
          (player.enter state.number card : Player).value state.blocks
            ≤ player.value state.blocks + 5 := by
        intro player
        have : (Permanent.entering state.number card).value state.blocks ≤ 5 := by
          simp only [Permanent.value, Permanent.entering, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        simp only [Player.value, Player.enter]
        simp only [List.map_append, List.sum_append_nat, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil] <;> omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases controller <;>
        first
        | rfl
        | (simp only [State.update, Object.value, creature, ↓reduceIte]
           have := entered state.a
           have := entered state.b
           omega)
    · rename_i other
      have buried : ∀ s : State, let out := s.update controller fun player =>
            { player with graveyard := player.graveyard ++ [card] }
          out.turn = s.turn ∧ out.phase = s.phase ∧ out.blocks = s.blocks ∧
            out.stack = s.stack ∧ out.a.library = s.a.library ∧ out.b.library = s.b.library ∧
            out.a.value state.blocks = s.a.value state.blocks ∧
            out.b.value state.blocks = s.b.value state.blocks := by
        intro s
        cases controller <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨one, two, three, four, five, six, seven, eight⟩ :=
        State.attempt_keeps state controller card.keywords card.effects target
      obtain ⟨a, b, c, d, e, f, g, h⟩ :=
        buried (state.attempt controller card.keywords card.effects target)
      refine ⟨a.trans one, b.trans two, c.trans three, d.trans four, e.trans five,
        f.trans six, ?_⟩
      show (State.update _ controller _).a.value _ + (State.update _ controller _).b.value _ < _
      rw [g, h]
      simp only [Object.value, other, ↓reduceIte, Bool.false_eq_true]
      omega

/-- Spec: PLAY-2.1, "every legal move that does not end the game lowers the count"; SAFE-2.
Why: the layer only takes a game whose moves end, which is what makes `play` end. -/
theorem State.apply_lowers (state : State) (move : Move) (next : State)
    (legal : move ∈ state.moves) (moved : state.apply move = .next next) :
    Lower next state := by
  -- A move within the step: what is left to do in it is less.
  have within : ∀ after : State, after.turn = state.turn → after.phase = state.phase →
      after.a.library = state.a.library → after.b.library = state.b.library →
      after.inStep < state.inStep → Lower after state := by
    intro after turn phase one two less
    exact lower_of (by rw [turn]; exact Nat.le_refl _) (by rw [one, two]; exact Nat.le_refl _)
      (.inr (.inr (.inr ⟨by simp [State.wait, turn, phase], less⟩)))
  cases move with
  | land card =>
    obtain ⟨_, _, _, _, _, held, _⟩ := State.land_mem legal
    have length := (List.perm_cons_erase held).length_eq
    rw [List.length_cons] at length
    have fresh : (Permanent.entering state.number card).value state.blocks ≤ 5 := by
      simp only [Permanent.value, Permanent.entering, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    refine State.lower_granted moved ?_ ?_ ?_ ?_ <;>
      cases side : state.acting <;> first | rfl | skip
    all_goals
      rw [side] at length
      simp only [State.update, State.player] at length ⊢
      simp only [Player.value, Player.enter]
      simp only [List.map_append, List.sum_append_nat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] <;> omega
  | cast card spent targets =>
    obtain ⟨_, held, _, _⟩ := State.cast_mem legal
    have length := (List.perm_cons_erase held).length_eq
    rw [List.length_cons] at length
    have weight : (Object.spell state.acting card targets).value ≤ 6 := by
      simp only [Object.value]
      split <;> omega
    refine State.lower_granted moved ?_ ?_ ?_ ?_ <;>
      cases side : state.acting <;> first | rfl | skip
    all_goals
      rw [side] at length weight
      simp only [State.update, State.player] at length ⊢
      simp only [Player.value, List.map_cons, List.sum_cons]
      omega
  | activate number ability spent targets =>
    obtain ⟨_, member⟩ := State.activate_mem legal
    simp only [State.apply] at moved
    split at moved
    · rename_i permanent used found done
      obtain ⟨before, same, after, paid, split, again, among, _, _, shape⟩ := useAbility_some done
      have eq : same = permanent := Option.some.inj (again.symm.trans found)
      subst eq
      -- The permanent is tapped or gone, so its side is worth at least two less.
      have worth : ((used.battlefield.map (Permanent.value state.blocks)).sum) + 2
          ≤ ((state.player state.acting).battlefield.map (Permanent.value state.blocks)).sum := by
        have least : 2 ≤ same.value state.blocks := by
          unfold Permanent.value
          omega
        rw [split]
        rcases shape with ⟨_, gone, _⟩ | ⟨changed, source, kept, _⟩
        · rw [gone]
          simp only [List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
          omega
        · rcases pay_spends ability.spends among with none | ⟨ready, tapped⟩
          · rw [none] at source
            cases source
          · rw [tapped] at source
            cases source
            rw [kept]
            have : Permanent.value state.blocks { same with tapped := true } + 2
                = same.value state.blocks := by
              simp only [Permanent.value, ready, ↓reduceIte, Bool.false_eq_true]
              omega
            simp only [List.map_append, List.sum_append_nat, List.map_cons, List.sum_cons]
            omega
      cases mana : ability.isMana <;> simp only [mana, Bool.false_eq_true, ↓reduceIte] at moved
      case true =>
        refine State.lower_granted moved ?_ ?_ ?_ ?_ <;>
          cases side : state.acting <;> first | rfl | skip
        all_goals
          rw [side] at worth
          simp only [State.update, State.player] at worth ⊢
          simp only [Player.value]
          omega
      case false =>
        refine State.lower_granted moved ?_ ?_ ?_ ?_ <;>
          cases side : state.acting <;> first | rfl | skip
        all_goals
          rw [side] at worth
          simp only [State.update, State.player] at worth ⊢
          simp only [Player.value, List.map_cons, List.sum_cons, Object.value]
          omega
    · rename_i impossible
      obtain ⟨permanent, ability', paid, _, found, has, among, same, _⟩ :=
        State.uses_shape member
      cases same
      have can : useAbility (state.player state.acting).battlefield
          (state.player state.acting).pool number ability paid.spent ≠ none := by
        unfold useAbility
        rw [found]
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases chosen : (pay ability.cost (some permanent) (state.player state.acting).pool).find?
            (·.spent = paid.spent) with
        | none =>
          rw [List.find?_eq_none] at chosen
          exact absurd (chosen paid among) (by simp)
        | some other => simp
      cases done : useAbility (state.player state.acting).battlefield
          (state.player state.acting).pool number ability paid.spent with
      | none => exact absurd done can
      | some used => exact (impossible permanent used found done).elim
  | pass =>
    obtain ⟨⟨passed, now⟩, _⟩ := State.priority_of_mem legal (.inr (.inr (.inr rfl)))
    simp only [State.apply, State.pass, now] at moved
    cases passed with
    | false =>
      simp only at moved
      obtain ⟨turn, phase, one, two, _⟩ := State.inStep_granted moved
      refine within next turn phase one two ?_
      have first := value_sweep state.blocks state.a
      have second := value_sweep state.blocks state.b
      obtain ⟨_, _, rfl, shape, _⟩ := State.granted moved
      rcases shape with ⟨_, rfl, _⟩ | rfl <;>
        simp only [State.inStep, State.both, now, Nat.add_zero] <;> omega
    | true =>
      simp only at moved
      split at moved
      · rename_i top rest stacked
        obtain ⟨turn, phase, blocks, stack, one, two, less⟩ :=
          State.resolve_keeps { state with stack := rest, stage := .priority true } top
        obtain ⟨turned, phased, first, second, bound⟩ := State.inStep_granted moved
        refine within next (turned.trans turn) (phased.trans phase) (first.trans one)
          (second.trans two) ?_
        refine Nat.lt_of_le_of_lt bound ?_
        rw [blocks, stack]
        simp only [State.inStep, now, Nat.add_zero, stacked,
          List.map_cons, List.sum_cons] at less ⊢
        omega
      · exact State.lower_advance moved
  | attack number =>
    obtain ⟨now, permanent, member, named, _, fresh⟩ := State.attack_mem legal
    cases moved
    -- Marking an attacker never increases the value of its battlefield.
    have le : ∀ player : Player, (player.change number Permanent.onAttack).value state.blocks
        ≤ player.value state.blocks := by
      intro player
      simp only [Player.value, Player.change, List.map_map]
      refine Nat.add_le_add_left ?_ _
      induction player.battlefield with
      | nil => exact Nat.le_refl _
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons]
        refine Nat.add_le_add ?_ ih
        simp only [Function.comp_apply]
        split
        · unfold Permanent.value
          refine Nat.add_le_add ?_ (Nat.le_refl _)
          cases tap : p.tapped <;> simp [Permanent.onAttack, tap] <;> split <;> omega
        · exact Nat.le_refl _
    have less : (((state.player state.acting).change number Permanent.onAttack).battlefield.map
          fun p => if p.number ∈ number :: state.attackers then 0 else 1).sum
        < ((state.player state.acting).battlefield.map
          fun p => if p.number ∈ state.attackers then 0 else 1).sum := by
      simp only [Player.change, List.map_map]
      refine sum_lower _ _ _ (fun p _ => ?_) member ?_
      · by_cases same : p.number = number
        · simp [Function.comp_apply, same, Permanent.onAttack]
        · simp [Function.comp_apply, same]
      · simp [Function.comp_apply, named, fresh, Permanent.onAttack]
    have bound := le (state.player state.acting)
    refine within _ ?_ ?_ ?_ ?_ ?_ <;>
      cases side : state.acting <;> first | rfl | skip
    all_goals
      rw [side] at less bound
      simp only [State.inStep, State.update, State.player, now, side] at less bound ⊢
      omega
  | block blocker attacker =>
    obtain ⟨now, ⟨permanent, member, named, _, _⟩, free, _⟩ := State.block_mem legal
    cases moved
    have le : ∀ p : Permanent,
        p.value ((blocker, attacker) :: state.blocks) ≤ p.value state.blocks := by
      intro p
      simp only [Permanent.value, List.any_cons, Bool.or_eq_true]
      refine Nat.add_le_add_left ?_ _
      by_cases already : state.blocks.any (·.1 = p.number) = true
      · simp [already]
      · rw [ite_eq_right already]
        split <;> omega
    have strict : permanent.value ((blocker, attacker) :: state.blocks)
        < permanent.value state.blocks := by
      simp [Permanent.value, named, free]
    have players : ∀ p : Player,
        p.value ((blocker, attacker) :: state.blocks) ≤ p.value state.blocks := by
      intro p
      simp only [Player.value]
      refine Nat.add_le_add_left ?_ _
      induction p.battlefield with
      | nil => exact Nat.le_refl _
      | cons first rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (le _) ih
    have mine : (state.player state.acting).value ((blocker, attacker) :: state.blocks)
        < (state.player state.acting).value state.blocks := by
      simp only [Player.value]
      exact Nat.add_lt_add_left (sum_lower _ _ _ (fun p _ => le p) member strict) _
    refine within _ rfl rfl rfl rfl ?_
    simp only [State.inStep, now, Nat.add_zero]
    have one := players state.a
    have two := players state.b
    cases side : state.acting <;> rw [side] at mine <;> simp only [State.player] at mine <;> omega
  | done =>
    simp only [State.apply] at moved
    have declared : ∀ now : state.stage = .attacking ∨ state.stage = .blocking,
        state.grant state.active false = .next next → Lower next state := by
      intro now moved
      obtain ⟨turn, phase, one, two, bound⟩ := State.inStep_granted moved
      refine within next turn phase one two (Nat.lt_of_le_of_lt bound ?_)
      rcases now with now | now <;> simp only [State.inStep, now] <;> omega
    cases now : state.stage <;> rw [now] at moved <;> simp only at moved
    case attacking => exact declared (.inl now) moved
    case blocking => exact declared (.inr now) moved
    case dividing =>
      obtain ⟨turn, phase, one, two, bound⟩ := State.inStep_granted moved
      have deal := State.deal_keeps state
      refine within next (turn.trans deal.1) (phase.trans deal.2.1) (one.trans deal.2.2.2.1)
        (two.trans deal.2.2.2.2.1) (Nat.lt_of_le_of_lt bound ?_)
      rw [deal.2.2.1, deal.2.2.2.2.2.1, deal.2.2.2.2.2.2.1, deal.2.2.2.2.2.2.2]
      simp only [State.inStep, now]
      omega
    case discarding => exact State.lower_advance moved
    case keeping => exact State.lower_advance moved
    case priority passed =>
      cases moved
      unfold State.moves at legal
      rw [now] at legal
      obtain ⟨_, member⟩ : True ∧ Move.done ∈ state.priorityMoves := ⟨trivial, legal⟩
      rcases State.mem_priorityMoves.mp member with ⟨_, same, _⟩ | ⟨_, _, _, cast⟩ |
        ⟨_, _, used⟩ | pass
      · cases same
      · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
        cases same
      · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
        cases same
      · cases pass
  | assign blocker =>
    obtain ⟨now, member⟩ := State.assign_mem legal
    -- One point fewer is left to divide.
    have less : (state.attacking.map
          ({ state with assigned := blocker :: state.assigned } : State).owed).sum
        < (state.attacking.map state.owed).sum := by
      obtain ⟨attacker, attacks, among⟩ := List.mem_flatMap.mp member
      split at among
      · cases among
      rename_i owes
      have fewer : ∀ p : Permanent,
          ({ state with assigned := blocker :: state.assigned } : State).owed p
            ≤ state.owed p := by
        intro p
        unfold State.owed
        have : ({ state with assigned := blocker :: state.assigned } : State).blockersOf p.number
            = state.blockersOf p.number := rfl
        rw [this]
        simp only [List.countP_cons]
        split <;> omega
      refine sum_lower _ _ _ (fun p _ => fewer p) attacks ?_
      unfold State.owed at owes ⊢
      have : ({ state with assigned := blocker :: state.assigned } : State).blockersOf
          attacker.number = state.blockersOf attacker.number := rfl
      rw [this]
      simp only [List.countP_cons, decide_eq_true among, ↓reduceIte]
      by_cases many : 2 ≤ (state.blockersOf attacker.number).length ∨ .trample ∈ attacker.keywords
      · simp only [many, ↓reduceIte] at owes ⊢
        omega
      · exact absurd (ite_eq_right many) owes
    have smaller : ({ state with assigned := blocker :: state.assigned } : State).inStep
        < state.inStep := by
      have same : ({ state with assigned := blocker :: state.assigned } : State).attacking
          = state.attacking := rfl
      simp only [now] at less same
      simp only [State.inStep, now, same]
      omega
    simp only [State.apply] at moved
    split at moved
    · have deal := State.deal_keeps { state with assigned := blocker :: state.assigned }
      have granted := State.inStep_granted moved
      refine within next (granted.1.trans deal.1) (granted.2.1.trans deal.2.1)
        (granted.2.2.1.trans deal.2.2.2.1) (granted.2.2.2.1.trans deal.2.2.2.2.1) ?_
      refine Nat.lt_of_le_of_lt granted.2.2.2.2 ?_
      rw [deal.2.2.1, deal.2.2.2.2.2.1, deal.2.2.2.2.2.2.1, deal.2.2.2.2.2.2.2]
      simp only [State.inStep, now]
      omega
    · cases moved
      exact within _ rfl rfl rfl rfl smaller
  | discard card =>
    obtain ⟨now, held⟩ := State.discard_mem legal
    have length := (List.perm_cons_erase held).length_eq
    rw [List.length_cons] at length
    let after := state.update state.acting fun player =>
      { player with hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }
    have kept : after.turn = state.turn ∧ after.phase = state.phase ∧
        after.a.library = state.a.library ∧ after.b.library = state.b.library ∧
        after.inStep < state.inStep := by
      have stage : after.stage = state.stage := by
        unfold after
        cases side : state.acting <;> rfl
      unfold after at stage ⊢
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> cases side : state.acting <;> first | rfl | skip
      all_goals
        rw [side] at length
        simp only [State.update, State.player] at length ⊢
        simp only [State.inStep, now, Nat.add_zero, Player.value]
        omega
    simp only [State.apply] at moved
    split at moved
    · cases moved
      exact within _ kept.1 kept.2.1 kept.2.2.1 kept.2.2.2.1 kept.2.2.2.2
    · have lower := State.lower_advance moved
      have same : after.wait = state.wait := by simp [State.wait, kept.1, kept.2.1]
      have below := within after kept.1 kept.2.1 kept.2.2.1 kept.2.2.2.1 kept.2.2.2.2
      exact lower.trans below
  | keep number =>
    simp only [State.apply] at moved
    split at moved
    · rename_i side now
      have offered := (State.keep_mem legal).2
      have less := value_keep state.blocks (state.player state.acting) number offered
      obtain ⟨turn, phase, one, two, bound⟩ := State.inStep_granted moved
      have rest : ∀ after : State, after = state.update state.acting (·.keep number) →
          after.turn = state.turn ∧ after.phase = state.phase ∧
            after.a.library = state.a.library ∧ after.b.library = state.b.library ∧
            after.stack = state.stack ∧ after.blocks = state.blocks ∧
            after.a.value state.blocks + after.b.value state.blocks
              < state.a.value state.blocks + state.b.value state.blocks := by
        rintro after rfl
        have library : ∀ player : Player, (player.keep number).library = player.library := by
          intro player
          unfold Player.keep
          split <;> rfl
        cases acting : state.acting <;> rw [acting] at less <;> simp only [State.player] at less <;>
          refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩ <;>
          first
          | exact library _
          | rfl
          | (simp only [State.update]; omega)
      obtain ⟨a, b, c, d, e, f, g⟩ := rest _ rfl
      refine within next (turn.trans a) (phase.trans b) (one.trans c) (two.trans d)
        (Nat.lt_of_le_of_lt bound ?_)
      rw [e, f]
      simp only [State.inStep, now]
      omega
    · rename_i other
      obtain ⟨⟨side, now⟩, _⟩ := State.keep_mem legal
      exact absurd now (other side)

/-- Spec: PLAY-2, "every game of a turn game ends".
Why: a number that every move lowers is what the layer asks for. Each state has finitely many
moves and none begins an endless run of them, so one more than the most of the states after it is
such a number. -/
theorem State.counted : ∃ count : State → Nat, ∀ state move next, move ∈ state.moves →
    state.apply move = .next next → count next < count state := by
  have founded : WellFounded fun next state : State =>
      ∃ move ∈ state.moves, state.apply move = .next next := by
    refine Subrelation.wf (r := Lower) ?_ (InvImage.wf State.measure WellFoundedRelation.wf)
    rintro next state ⟨move, legal, moved⟩
    exact State.apply_lowers state move next legal moved
  let count : State → Nat := founded.fix fun state below =>
    (state.moves.attach.map fun move =>
      match moved : state.apply move.1 with
      | .next next => below next ⟨move.1, move.2, moved⟩ + 1
      | .won _ => 0).foldr max 0
  refine ⟨count, fun state move next legal moved => ?_⟩
  have unfolded : count state = (state.moves.attach.map fun move =>
      match _moved : state.apply move.1 with
      | .next next => count next + 1
      | .won _ => 0).foldr max 0 := founded.fix_eq _ _
  have most : ∀ (all : List Nat) (one : Nat), one ∈ all → one ≤ all.foldr max 0 := by
    intro all
    induction all with
    | nil => nofun
    | cons first rest ih =>
      intro one member
      rw [List.foldr_cons]
      rcases List.mem_cons.mp member with rfl | later
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih one later) (Nat.le_max_right _ _)
  rw [unfolded]
  refine most _ (count next + 1) (List.mem_map.mpr ⟨⟨move, legal⟩, List.mem_attach _ _, ?_⟩)
  split
  · rename_i other same
    rw [moved] at same
    cases same
    rfl
  · rename_i same
    rw [moved] at same
    cases same

end Mtg
