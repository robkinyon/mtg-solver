import Mtg.Payment

/-! The proofs of the statements in `Mtg/Spec.lean`, each under its clause's name. Checked by
Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: the order could only matter where entries become counts. This shows it does not, for parsed
entries. -/
theorem Deck.ofEntries?_perm (catalog : List Card) {first second : List (String × Nat)}
    (perm : first.Perm second) :
    Deck.ofEntries? catalog first = Deck.ofEntries? catalog second := by
  have known : (first.all fun entry => entry.1 ∈ catalog.map (·.name))
      = second.all fun entry => entry.1 ∈ catalog.map (·.name) := perm.all_eq
  have distinct : (first.map (·.1)).Nodup ↔ (second.map (·.1)).Nodup := (perm.map _).nodup_iff
  have copies : ∀ name : String, ((first.filter (·.1 = name)).map (·.2)).sum
      = ((second.filter (·.1 = name)).map (·.2)).sum :=
    fun name => ((perm.filter _).map _).sum_nat
  simp only [Deck.ofEntries?, known, distinct, copies]

/-- Spec: SAMPLE-1.2.
Why: the command line gives texts, not entries. Parsing reordered texts must give reordered
entries, or fail both ways. -/
private theorem mapM_perm {α β : Type} (f : α → Option β) {first second : List α}
    (perm : first.Perm second) : Option.Rel List.Perm (first.mapM f) (second.mapM f) := by
  induction perm with
  | nil => exact .some .nil
  | cons x _ ih =>
    simp only [List.mapM_cons]
    cases f x with
    | none => exact .none
    | some y =>
      revert ih
      generalize List.mapM f _ = left
      generalize List.mapM f _ = right
      intro ih
      cases ih with
      | none => exact .none
      | some same => exact .some (same.cons y)
  | swap x y l =>
    simp only [List.mapM_cons]
    cases f x <;> cases f y <;> cases List.mapM f l <;>
      first | exact .none | exact .some (.swap ..)
  | trans _ _ first_ih second_ih =>
    revert first_ih second_ih
    generalize List.mapM f _ = left
    generalize List.mapM f _ = middle
    generalize List.mapM f _ = right
    intro first_ih second_ih
    cases first_ih with
    | none => exact second_ih
    | some same =>
      cases second_ih with
      | some same' => exact .some (same.trans same')

/-- Spec: SAMPLE-1.2, as the program receives a deck.
Why: joins the two facts above, so the clause covers parsing and not only the parsed list. -/
theorem Deck.ofTexts?_perm (catalog : List Card) {first second : List String}
    (perm : first.Perm second) :
    Deck.ofTexts? catalog first = Deck.ofTexts? catalog second := by
  have entries := mapM_perm entry? perm
  unfold Deck.ofTexts?
  revert entries
  generalize first.mapM entry? = left
  generalize second.mapM entry? = right
  intro entries
  cases entries with
  | none => rfl
  | some same => exact Deck.ofEntries?_perm catalog same

/-- Spec: DECK-1.1, "a draw takes one copy of the card drawn; every other card keeps its count".
Why: a draw that lost or copied a card would change every later draw, and so the win rate. -/
theorem deck_1_1 : Spec.DECK_1_1 := by
  intro player card rest front
  refine ⟨_, player.draw_cons card rest front, fun other => ?_⟩
  have kept : ({ player with library := .ofList rest }.take card).library.cards = rest := rfl
  rw [kept, front]
  simp [List.count_cons]

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.1 covers the library; this covers where the card goes. -/
theorem deck_1_2 : Spec.DECK_1_2 := Player.draw_cons

/-- Spec: chapter 5, "legal moves".
Why: GAME-1.1, 1.3, TURN-1.1, 2.1, 3.1 and 4.1 all rest on what a move that is not a pass
leaves as it was. -/
theorem State.play_keeps (state : State) (move : Move) (plays : move ≠ .pass) :
    ∃ me, state.apply move = .next { state with me } ∧ me.life = state.me.life ∧
      me.library = state.me.library ∧ me.hand.Sublist state.me.hand ∧
      me.allowance = state.me.allowance ∧
      me.landsPlayed = state.me.landsPlayed + if Spec.playsLand move then 1 else 0 := by
  cases move with
  | pass => exact absurd rfl plays
  | land card => exact ⟨_, rfl, rfl, rfl, List.erase_sublist, rfl, rfl⟩
  | cast card spent => exact ⟨_, rfl, rfl, rfl, List.erase_sublist, rfl, rfl⟩
  | activate place ability spent =>
    refine ⟨_, rfl, ?_⟩
    simp only [Player.activate]
    split
    · exact ⟨rfl, rfl, .refl _, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, .refl _, rfl, rfl⟩

/-- Spec: chapter 5, the same moves.
Why: the clauses are stated of a move known to have led to `next`. -/
theorem State.played_keeps {state next : State} {move : Move} (plays : move ≠ .pass)
    (moved : state.apply move = .next next) :
    next.phase = state.phase ∧ next.mover = state.mover ∧ next.turn = state.turn ∧
      next.me.life = state.me.life ∧ next.me.library = state.me.library ∧
      next.me.hand.Sublist state.me.hand ∧ next.them = state.them ∧
      next.me.allowance = state.me.allowance ∧
      next.me.landsPlayed = state.me.landsPlayed + if Spec.playsLand move then 1 else 0 := by
  obtain ⟨me, applied, life, library, hand, allowance, played⟩ := state.play_keeps move plays
  rw [moved] at applied
  cases applied
  exact ⟨rfl, rfl, rfl, life, library, hand, rfl, allowance, played⟩

/-- Spec: chapter 5, "untap, upkeep, draw, first main, combat, second main, end".
Why: what passing leaves as it was in every phase, and what it changes in the few that change
anything; the GAME, MANA and TURN clauses about passing all read from here. -/
theorem State.passed {state next : State} (moved : state.apply .pass = .next next) :
    (next.me.pool = [] ∧ next.them.pool = []) ∧
    (state.phase = .ending → next = state.nextTurn) ∧
    (state.phase ≠ .ending → next.turn = state.turn ∧ next.mover = state.mover ∧
      next.me.allowance = state.me.allowance ∧ next.me.landsPlayed = state.me.landsPlayed ∧
      next.me.life = state.me.life ∧ next.them.life ≤ state.them.life) ∧
    (state.phase ≠ .upkeep ∨ state.turn ≤ 1 → state.phase ≠ .ending →
      next.me.library = state.me.library ∧ next.them.library = state.them.library) ∧
    next.phase = match state.phase with
      | .untap => .upkeep
      | .upkeep => .draw
      | .draw => .firstMain
      | .firstMain => .combat
      | .combat => .secondMain
      | .secondMain => .ending
      | .ending => .upkeep := by
  obtain ⟨turn, phase, mover, me, them⟩ := state
  replace moved : (State.mk turn phase mover me them).pass = .next next := moved
  cases phase with
  | untap =>
    cases moved
    exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | upkeep =>
    simp only [State.pass, State.drawStep, State.enter] at moved
    by_cases opening : turn ≤ 1
    · simp only [opening, ↓reduceIte] at moved
      cases moved
      exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
        fun _ _ => ⟨rfl, rfl⟩, rfl⟩
    · simp only [opening, ↓reduceIte] at moved
      cases front : me.library.cards with
      | nil =>
        rw [Player.draw_nil _ (by exact front)] at moved
        cases moved
      | cons card rest =>
        rw [Player.draw_cons _ card rest (by exact front)] at moved
        cases moved
        refine ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
          fun other _ => ?_, rfl⟩
        rcases other with other | first
        · exact absurd rfl other
        · exact absurd first opening
  | draw =>
    cases moved
    exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | firstMain =>
    simp only [State.pass, State.combatStep, State.enter] at moved
    by_cases dead : them.life - ({ me with pool := [] } : Player).attack = 0
    · simp only [dead, ↓reduceIte] at moved
      cases moved
    · simp only [dead, ↓reduceIte] at moved
      cases moved
      exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.sub_le _ _⟩,
        fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | combat =>
    cases moved
    exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | secondMain =>
    cases moved
    exact ⟨⟨rfl, rfl⟩, nofun, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
      fun _ _ => ⟨rfl, rfl⟩, rfl⟩
  | ending =>
    cases moved
    exact ⟨⟨rfl, rfl⟩, fun _ => rfl, fun other => absurd rfl other,
      fun _ other => absurd rfl other, rfl⟩

/-- Spec: chapter 5, "passing in the end phase ends the turn".
Why: the clauses that tell the two sides apart need to know whether the move did that. -/
theorem State.kept_turn {state next : State} {move : Move} (moved : state.apply move = .next next)
    (goes : ¬Spec.EndsTurn state move) :
    next.turn = state.turn ∧ next.mover = state.mover ∧ next.me.allowance = state.me.allowance ∧
      next.me.landsPlayed = state.me.landsPlayed + (if Spec.playsLand move then 1 else 0) ∧
      next.me.life ≤ state.me.life ∧ next.them.life ≤ state.them.life := by
  by_cases passes : move = .pass
  · subst passes
    obtain ⟨turn, mover, allowance, played, life, theirs⟩ :=
      (State.passed moved).2.2.1 fun ending => goes ⟨rfl, ending⟩
    exact ⟨turn, mover, allowance, played, Nat.le_of_eq life, theirs⟩
  · obtain ⟨_, mover, turn, life, _, _, them, allowance, played⟩ :=
      State.played_keeps passes moved
    exact ⟨turn, mover, allowance, played, Nat.le_of_eq life, them ▸ Nat.le_refl _⟩

/-- Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
Why: without it a player could take two turns running, or lose the turn by playing a card. -/
theorem game_1_1 : Spec.GAME_1_1 := by
  intro state next move moved
  by_cases ends : Spec.EndsTurn state move
  · rw [ite_eq_left ends]
    obtain ⟨rfl, ending⟩ := ends
    rw [(State.passed moved).2.1 ending]
    rfl
  · rw [ite_eq_right ends]
    exact (State.kept_turn moved ends).2.1

/-- Spec: GAME-1.4, "every later turn takes one card from the mover's library".
Why: the card drawn must be the front one, so that the shuffle alone decides it. -/
theorem game_1_4 : Spec.GAME_1_4 := by
  intro state next card rest upkeep later front moved
  replace moved : state.pass = .next next := moved
  have drawing : ¬state.turn ≤ 1 := Nat.not_le.mpr later
  simp only [State.pass, upkeep, State.drawStep, State.enter, drawing, ↓reduceIte] at moved
  rw [Player.draw_cons _ card rest (by exact front)] at moved
  cases moved
  rfl

/-- Spec: GAME-1.2, "no turn after the first is a first turn".
Why: only the first turn goes without a draw, so every later turn must take a card. -/
theorem game_1_2 : Spec.GAME_1_2 := by
  intro state next upkeep later moved
  cases front : state.me.library.cards with
  | nil =>
    replace moved : state.pass = .next next := moved
    have drawing : ¬state.turn ≤ 1 := Nat.not_le.mpr later
    simp only [State.pass, upkeep, State.drawStep, State.enter, drawing, ↓reduceIte] at moved
    rw [Player.draw_nil _ (by exact front)] at moved
    cases moved
  | cons card rest =>
    refine ⟨card, ?_⟩
    rw [game_1_4 state next card rest upkeep later front moved]
    rfl

/-- Spec: GAME-1.3, "the first turn takes no card from a library".
Why: the player who opens must not gain a card: not from the start, nor on the way through the
turn. -/
theorem game_1_3 : Spec.GAME_1_3 := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun state next move moved kept side => ?_⟩
  by_cases ends : Spec.EndsTurn state move
  · obtain ⟨rfl, ending⟩ := ends
    rw [(State.passed moved).2.1 ending]
    obtain ⟨turn, phase, mover, me, them⟩ := state
    cases side <;> cases mover <;> rfl
  · have libraries :
        next.me.library = state.me.library ∧ next.them.library = state.them.library := by
      by_cases passes : move = .pass
      · subst passes
        refine (State.passed moved).2.2.2.1 ?_ fun ending => ends ⟨rfl, ending⟩
        rcases kept with other | first | other
        · exact absurd rfl other
        · exact .inr (Nat.le_of_eq first)
        · exact .inl other
      · obtain ⟨_, _, _, _, library, _, them, _⟩ := State.played_keeps passes moved
        exact ⟨library, congrArg Player.library them⟩
    have mover := (State.kept_turn moved ends).2.1
    unfold Spec.playerOf
    rw [mover]
    cases side <;> cases state.mover <;> first | exact libraries.1 | exact libraries.2

/-- Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
Why: it is how a game with no damage still ends. -/
theorem game_2_1 : Spec.GAME_2_1 := by
  intro state upkeep later empty
  show state.pass = .won state.mover.other
  have drawing : ¬state.turn ≤ 1 := Nat.not_le.mpr later
  simp only [State.pass, upkeep, State.drawStep, State.enter, drawing, ↓reduceIte]
  rw [Player.draw_nil _ (by exact empty)]

/-- Spec: PLAY-1.1, "each step of a game applies one of the legal moves of its state".
Why: a strategy must not be able to win by a move the rules do not allow. -/
theorem play_1_1 : Spec.PLAY_1_1 := by
  intro State Move View game strategies state
  refine ⟨Subtype.property _, ?_⟩
  rw [Game.play]
  split <;> rename_i same <;> rw [same]

/-- Spec: PLAY-2.1, "in the creature game, every legal move that does not end it lowers the
count".
Why: without it a turn could go on for ever, and the game would have no winner. -/
theorem play_2_1 : Spec.PLAY_2_1 := State.apply_lowers

/-- Spec: PLAY-2.2, "making the chosen moves from any state reaches a winner, the one reported".
Why: `Reaches` says what a game is without mentioning `play`. This shows `play` plays that game,
so the winner it reports is a real one. -/
theorem play_2_2 : Spec.PLAY_2_2 := by
  intro State Move View game strategies state
  fun_induction game.play strategies state with
  | case1 _ _ moved => exact .won moved
  | case2 _ _ moved ih => exact .next moved ih

/-- Spec: GAME-3.1, "playing turn after turn reaches a winner, the one the program reports".
Why: PLAY-2.2 for this game, whatever the strategies, the program's among them. -/
theorem game_3_1 : Spec.GAME_3_1 := play_2_2 _ _ _ creatureGame

/-- Spec: GAME-3.2, "no state and libraries lead to two different winners".
Why: GAME-3.1 alone would allow `Reaches` to permit other winners too, leaving the definition of
a game ambiguous. -/
theorem game_3_2 : Spec.GAME_3_2 := by
  intro strategies state first second one two
  induction one with
  | won moved =>
    cases two with
    | won also =>
      rw [moved] at also
      cases also
      rfl
    | next also _ => rw [moved] at also; cases also
  | next moved _ ih =>
    cases two with
    | won also => rw [moved] at also; cases also
    | next also rest =>
      rw [moved] at also
      cases also
      exact ih rest

/-- Spec: PLAY-3.1, "what a player sees does not change with the order of either library or the
cards the opponent holds, as many".
Why: a strategy is given the view and the legal moves alone, so if neither changes, no strategy
can act on what is hidden. -/
theorem play_3_1 : Spec.PLAY_3_1 := by
  intro state mine theirs held own other many
  exact ⟨by simp [creatureGame, State.view, Library.ofList, state.me.library.sized,
    state.them.library.sized, own, other, many, List.map_const'], rfl⟩

/-- Spec: PLAY-3.2, "two games that agree on what a player knows give the same choice".
Why: a strategy that saw the opponent's deck, hand or the order of a library would report win
rates no player could get. -/
theorem play_3_2 : Spec.PLAY_3_2 := by
  intro deckA deckB otherA otherB state other same
  simp only [Spec.knowledge, Spec.Knowledge.mk.injEq] at same
  obtain ⟨mover, deck, turn, phase, life, hand, battlefield, pool, allowance, landsPlayed,
    librarySize, theirLife, theirBattlefield, theirPool, theirHand, theirLibrarySize⟩ := same
  have view : state.view = other.view := by
    simp only [State.view, state.me.library.sized, state.them.library.sized,
      other.me.library.sized, other.them.library.sized, List.map_const', turn, phase, life, hand,
      battlefield, pool, allowance, landsPlayed, librarySize, theirLife, theirBattlefield,
      theirPool, theirHand, theirLibrarySize]
  have moves : state.moves = other.moves := by
    simp only [State.moves, phase, landsPlayed, allowance, hand, battlefield, pool]
  have strategy : strategies deckA deckB state.mover = strategies otherA otherB other.mover := by
    rw [← mover]
    cases side : state.mover <;> rw [← mover, side] at deck <;>
      simp only [strategies, creaturesOf, deck]
  have chooses : ∀ (strategy : Strategy View Move) (view : View) (first second : List Move)
      (some : first ≠ []) (also : second ≠ []), first = second →
      (strategy view first some).val = (strategy view second also).val := by
    intro strategy view first second some also same
    subst same
    rfl
  show (strategies deckA deckB state.mover state.view state.moves state.some_move).val
    = (strategies otherA otherB other.mover other.view other.moves other.some_move).val
  rw [strategy, view]
  exact chooses _ _ _ _ _ _ moves

/-- Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
Why: asking for more games must extend the sample, never change games already in it. -/
theorem sample_1_1 : Spec.SAMPLE_1_1 := by
  intro deckA deckB seed games number played
  simp [winners, played]

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: two ways of writing one deck must give the same estimate. -/
theorem sample_1_2 : Spec.SAMPLE_1_2 := fun catalog _ _ => Deck.ofTexts?_perm catalog

/-- Spec: CARDS-1, "card names in a catalog are non-empty".
Why: CARDS-1.1 needs it of each line that is read. -/
theorem Card.named {line : String} {card : Card} (read : Card.parse? line = some card) :
    card.name ≠ "" := by
  unfold Card.parse? Card.ofFields? at read
  split at read
  · simp only [guard, failure, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, guarded, read⟩ := read
    split at guarded
    case isFalse => cases guarded
    case isTrue kept =>
      obtain ⟨_, _, _, _, _, _, result⟩ := read
      cases result
      exact kept.1
  · cases read

/-- Spec: CARDS-1.1.
Why: every card of an accepted file was read from one of its lines. -/
private theorem source_of_mapM {α β : Type} (f : α → Option β) {inputs : List α}
    {outputs : List β} (read : inputs.mapM f = some outputs) :
    ∀ output ∈ outputs, ∃ input, f input = some output := by
  induction inputs generalizing outputs with
  | nil =>
    cases read
    simp
  | cons input inputs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨first, readFirst, rest, readRest, result⟩ := read
    cases result
    intro output member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨input, readFirst⟩
    · exact ih readRest output later

/-- Spec: CARDS-1.1, "an accepted card file gives cards with non-empty names, no two alike".
Why: a deck names its cards, so a name must mean one card. -/
theorem cards_1_1 : Spec.CARDS_1_1 := by
  intro text catalog accepted
  unfold Catalog.parse? at accepted
  cases lines : text.splitOn "\n" with
  | nil => simp [lines, Catalog.ofLines?] at accepted
  | cons first rows =>
    rw [lines] at accepted
    simp only [Catalog.ofLines?, guard, failure, Option.bind_eq_bind, Option.bind_eq_some_iff]
      at accepted
    obtain ⟨_, _, cards, read, _, unique, sorted⟩ := accepted
    have distinct : (cards.map (·.name)).Nodup := by
      by_cases h : (cards.map (·.name)).Nodup
      · exact h
      · simp [h] at unique
    cases sorted
    have perm := List.mergeSort_perm cards Card.le
    refine ⟨fun card member => ?_, (perm.map _).nodup_iff.mpr distinct⟩
    obtain ⟨line, parsed⟩ := source_of_mapM Card.parse? read card (perm.mem_iff.mp member)
    exact Card.named parsed

/-- Spec: chapter 5, "cards are ordered by, in turn".
Why: the order's laws are those of the keys and names, whatever is answered first. -/
theorem Card.le_iff (a b : Card) :
    a.le b = true ↔ a.key < b.key ∨ (a.key = b.key ∧ a.name ≤ b.name) := by
  simp only [Card.le, decide_eq_true_eq]
  refine ⟨fun le => ?_, .inr⟩
  rcases le with rfl | le
  · exact .inr ⟨rfl, Std.le_refl _⟩
  · exact le

/-- Spec: CARDS-2.1, "reordering a card file's rows changes nothing".
Why: card order decides which lands are tapped and how a deck is listed, so it must be a total
order. -/
theorem Card.le_total (a b : Card) : (a.le b || b.le a) = true := by
  simp only [Bool.or_eq_true, Card.le_iff]
  rcases Std.lt_trichotomy a.key b.key with less | same | more
  · exact .inl (.inl less)
  · rcases (Std.le_total : a.name ≤ b.name ∨ b.name ≤ a.name) with first | second
    · exact .inl (.inr ⟨same, first⟩)
    · exact .inr (.inr ⟨same.symm, second⟩)
  · exact .inr (.inl more)

/-- Spec: CARDS-2.1.
Why: sorting gives one result only for a transitive order. -/
theorem Card.le_trans (a b c : Card) (first : a.le b = true) (second : b.le c = true) :
    a.le c = true := by
  simp only [Card.le_iff] at *
  rcases first with less | ⟨same, names⟩ <;> rcases second with less' | ⟨same', names'⟩
  · exact .inl (Std.lt_trans less less')
  · exact .inl (same' ▸ less)
  · exact .inl (same ▸ less')
  · exact .inr ⟨same.trans same', Std.le_trans names names'⟩

/-- Spec: CARDS-2.1, "names, by character code", the last thing card order compares.
Why: two cards of one catalog that tie both ways have one name, so they are one card. -/
theorem Card.le_antisymm_name (a b : Card) (first : a.le b = true) (second : b.le a = true) :
    a.name = b.name := by
  simp only [Card.le_iff] at *
  rcases first with less | ⟨same, names⟩ <;> rcases second with less' | ⟨same', names'⟩
  · exact absurd (Std.lt_trans less less') (Std.lt_irrefl)
  · exact absurd (same' ▸ less) (Std.lt_irrefl)
  · exact absurd (same ▸ less') (Std.lt_irrefl)
  · exact Std.le_antisymm names names'

/-- Spec: CARDS-2.1; CARDS-1, "names are unique".
Why: it turns cards that tie in card order into the same card. -/
private theorem same_of_name {cards : List Card} (distinct : (cards.map (·.name)).Nodup)
    {a b : Card} (inA : a ∈ cards) (inB : b ∈ cards) (named : a.name = b.name) : a = b := by
  induction cards with
  | nil => cases inA
  | cons card cards ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inA with rfl | laterA <;>
      rcases List.mem_cons.mp inB with rfl | laterB
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, laterB, named.symm⟩) distinct.1
    · exact absurd (List.mem_map.mpr ⟨a, laterA, named⟩) distinct.1
    · exact ih distinct.2 laterA laterB

/-- Spec: CARDS-2.1, "the same cards in the same order, or a refusal".
Why: two ways of writing one card file must give the same games. -/
theorem cards_2_1 : Spec.CARDS_2_1 := by
  intro first rows others perm
  have read := mapM_perm Card.parse? (perm.filter (· ≠ ""))
  simp only [Catalog.ofLines?]
  revert read
  generalize (rows.filter (· ≠ "")).mapM Card.parse? = left
  generalize (others.filter (· ≠ "")).mapM Card.parse? = right
  intro read
  cases read with
  | none => rfl
  | @some cards reordered same =>
    have names : (cards.map (·.name)).Nodup ↔ (reordered.map (·.name)).Nodup :=
      (same.map _).nodup_iff
    by_cases distinct : (cards.map (·.name)).Nodup
    · have sorted : cards.mergeSort Card.le = reordered.mergeSort Card.le := by
        apply List.Perm.eq_of_pairwise (le := fun a b => a.le b = true) _
          (List.pairwise_mergeSort Card.le_trans Card.le_total _)
          (List.pairwise_mergeSort Card.le_trans Card.le_total _)
          (((List.mergeSort_perm ..).trans same).trans (List.mergeSort_perm ..).symm)
        intro a b inA inB one two
        rw [List.mem_mergeSort] at inA inB
        exact same_of_name distinct inA (same.mem_iff.mpr inB) (Card.le_antisymm_name a b one two)
      simp [distinct, names.mp distinct, sorted]
    · simp [distinct, mt names.mpr distinct, guard, failure]

/-- Spec: CARDS-3.1, "reordering the colour letters in a line changes nothing".
Why: the letters of a cost end up in one fixed order, so no order of writing them shows. -/
theorem Color.sorted_perm {first second : List Color} (perm : first.Perm second) :
    Color.sorted first = Color.sorted second := by
  simp only [Color.sorted, perm.count_eq]

/-- Spec: CARDS-3.1.
Why: the same for the colours a card makes and has. -/
theorem colors?_perm {first second : List Char} (perm : first.Perm second) :
    colors? (.ofList first) = colors? (.ofList second) := by
  have zero : (String.ofList first = "0") ↔ (String.ofList second = "0") := by
    rw [show "0" = String.ofList ['0'] by rfl, String.ofList_inj, String.ofList_inj]
    exact ⟨fun h => (List.perm_singleton.mp (h ▸ perm.symm)),
      fun h => (List.perm_singleton.mp (h ▸ perm))⟩
  have empty : (String.ofList first = "") ↔ (String.ofList second = "") := by
    simp only [String.ofList_eq_empty_iff]
    exact ⟨fun h => (h ▸ perm).nil_eq.symm, fun h => (h ▸ perm).eq_nil⟩
  have read := mapM_perm Color.ofLetter? perm
  have set : Option.map Color.set (first.mapM Color.ofLetter?)
      = Option.map Color.set (second.mapM Color.ofLetter?) := by
    revert read
    generalize first.mapM Color.ofLetter? = left
    generalize second.mapM Color.ofLetter? = right
    intro read
    cases read with
    | none => rfl
    | some same => simp [Color.set, same.mem_iff]
  simp only [colors?, zero, ne_eq, empty, String.toList_ofList]
  split
  · rfl
  · have mapped : ∀ letters : Option (List Color),
        (do return Color.set (← letters)) = Option.map Color.set letters :=
      fun letters => by cases letters <;> rfl
    simp only [mapped, set]

/-- Spec: CARDS-3.1, for a cost.
Why: a cost is a number and then letters, and only the letters are reordered. -/
theorem ManaCost.parse?_perm {number first second : List Char} (digits : ∀ c ∈ number, c.isDigit)
    (letters : ∀ c ∈ first, ¬ c.isDigit) (perm : first.Perm second) :
    ManaCost.parse? (.ofList (number ++ first)) = ManaCost.parse? (.ofList (number ++ second)) := by
  have others : ∀ c ∈ second, ¬ c.isDigit := fun c member => letters c (perm.mem_iff.mpr member)
  have split : ∀ letters : List Char, (∀ c ∈ letters, ¬ c.isDigit) →
      (number ++ letters).takeWhile Char.isDigit = number ∧
        (number ++ letters).dropWhile Char.isDigit = letters := by
    intro letters none
    have take : letters.takeWhile Char.isDigit = [] := by
      cases letters with
      | nil => rfl
      | cons c _ => simp [none c (by simp)]
    have drop : letters.dropWhile Char.isDigit = letters := by
      cases letters with
      | nil => rfl
      | cons c _ => simp [none c (by simp)]
    rw [List.takeWhile_append_of_pos digits, List.dropWhile_append_of_pos digits, take, drop]
    simp
  have empty : (String.ofList (number ++ first) = "")
      ↔ (String.ofList (number ++ second) = "") := by
    simp only [String.ofList_eq_empty_iff, List.append_eq_nil_iff]
    exact and_congr_right' ⟨fun h => (h ▸ perm).nil_eq.symm, fun h => (h ▸ perm).eq_nil⟩
  have read := mapM_perm Color.ofLetter? perm
  simp only [ManaCost.parse?, String.toList_ofList, split first letters, split second others, ne_eq,
    empty]
  revert read
  generalize first.mapM Color.ofLetter? = left
  generalize second.mapM Color.ofLetter? = right
  intro read
  cases read with
  | none => rfl
  | some same => simp [Color.sorted_perm same]

/-- Spec: CARDS-3.1, "reordering the colour letters in a line changes nothing read from it".
Why: `R G` and `G R` are one card, so a file written either way gives the same games. -/
theorem cards_3_1 : Spec.CARDS_3_1 := by
  intro name type power toughness number letters letters' tap tap' colors colors' digits none
    cost mana own
  have zero : (String.ofList tap = "0") ↔ (String.ofList tap' = "0") := by
    rw [show "0" = String.ofList ['0'] by rfl, String.ofList_inj, String.ofList_inj]
    exact ⟨fun h => (List.perm_singleton.mp (h ▸ mana.symm)),
      fun h => (List.perm_singleton.mp (h ▸ mana))⟩
  simp only [Card.ofFields?, ManaCost.parse?_perm digits none cost, colors?_perm mana,
    colors?_perm own, zero]

/-- Spec: DECK-2.1, "each player's hand and library together hold each card as often as their
deck".
Why: a deal that lost or copied a card would play another deck. -/
theorem deck_2_1 : Spec.DECK_2_1 := by
  intro deckA deckB seed number
  intro state deck
  have dealt : ∀ side, ((Player.deal (library deckA deckB seed number side)).hand
      ++ (Player.deal (library deckA deckB seed number side)).library.cards).Perm
      (deck side).cards := by
    intro side
    simp only [Player.deal, Library.ofList, List.take_append_drop]
    cases side <;> exact SeededShuffle.shuffle_perm ..
  exact ⟨dealt _, dealt _⟩

/-- Spec: MANA-1.1, "a legal cast spends from the pool as much mana as the cost's total".
Why: a cheaper payment would let a player cast what they cannot afford. -/
theorem mana_1_1 : Spec.MANA_1_1 := by
  intro state card spent legal
  obtain ⟨within, length, _⟩ := mem_spends ((state.cast_mem _ _).mp legal).2.2.2
  exact ⟨length, within⟩

/-- Spec: MANA-1.2, "each colour letter of the cost is paid with its own mana of that colour from
the pool".
Why: the right amount of mana of the wrong colours must not pay. -/
theorem mana_1_2 : Spec.MANA_1_2 := fun state _ _ legal =>
  (mem_spends ((state.cast_mem _ _).mp legal).2.2.2).2.2

/-- Spec: MANA-2.1, "the mana a cast does not spend stays in the pool, and a cast taps nothing".
Why: ties the spending of the clauses above to what casting does. -/
theorem mana_2_1 : Spec.MANA_2_1 := by
  intro state next card spent legal cast
  obtain ⟨⟨left, within⟩, _⟩ := mem_spends ((state.cast_mem _ _).mp legal).2.2.2
  cases cast
  exact ⟨((erased_perm within).append_left spent).trans within, rfl, rfl⟩

/-- Spec: MANA-3.1, "the pool is empty after the phase changes".
Why: mana carried over would pay for what it was not made for. -/
theorem mana_3_1 : Spec.MANA_3_1 := by
  intro state next move moved changed
  by_cases passes : move = .pass
  · subst passes
    exact (State.passed moved).1
  · exact absurd (State.played_keeps passes moved).1 changed

/-- Spec: MANA-4.1, "an ability is legal only when every part of its cost can be paid; activating
it pays exactly those parts".
Why: it holds of any cost list, so a later card's ability is paid by the same rule. -/
theorem pay_parts (cost : Cost) (permanent : Permanent) (pool : List Color) (paid : Paid)
    (member : paid ∈ pay cost (some permanent) pool) :
    (.tap ∈ cost → permanent.tapped = false ∧ cost.count .tap = 1) ∧
      paid.source = some (if .tap ∈ cost then { permanent with tapped := true } else permanent) ∧
      (paid.spent ++ paid.pool).Perm pool ∧
      paid.spent.length = ((Spec.manaParts cost).map (·.total)).sum ∧
      ∀ color, ((Spec.manaParts cost).map (·.colored.count color)).sum ≤ paid.spent.count color := by
  have general : ∀ (cost : Cost) (start paid : Paid) (permanent : Permanent),
      start.source = some permanent → paid ∈ payFrom cost start →
      ∃ taken, paid.spent = start.spent ++ taken ∧ (taken ++ paid.pool).Perm start.pool ∧
        taken.length = ((Spec.manaParts cost).map (·.total)).sum ∧
        (∀ color, ((Spec.manaParts cost).map (·.colored.count color)).sum ≤ taken.count color) ∧
        (.tap ∈ cost → permanent.tapped = false ∧ cost.count .tap = 1) ∧
        paid.source = some (if .tap ∈ cost then { permanent with tapped := true }
          else permanent) := by
    intro cost
    induction cost with
    | nil =>
      intro start paid permanent has member
      rw [payFrom, List.mem_singleton] at member
      subst member
      exact ⟨[], by simp, .rfl, rfl, fun _ => Nat.le_refl _, nofun, has⟩
    | cons component cost ih =>
      intro start paid permanent has member
      rw [payFrom] at member
      obtain ⟨middle, first, rest⟩ := List.mem_flatMap.mp member
      cases component with
      | mana mana =>
        obtain ⟨spent, among, rfl⟩ := List.mem_map.mp first
        obtain ⟨⟨left, within⟩, length, letters⟩ := mem_spends among
        obtain ⟨taken, all, pooled, size, colors, tapping, source⟩ :=
          ih { start with pool := spent.foldl List.erase start.pool,
                          spent := start.spent ++ spent } paid permanent has rest
        refine ⟨spent ++ taken, by rw [all, List.append_assoc], ?_, ?_, fun color => ?_, ?_, ?_⟩
        · rw [List.append_assoc]
          exact (pooled.append_left spent).trans
            (((erased_perm within).append_left spent).trans within)
        · simp [Spec.manaParts, length, size]
        · have := colors color
          have := letters color
          simp only [Spec.manaParts, List.filterMap_cons, List.map_cons, List.sum_cons,
            List.count_append] at *
          omega
        · simpa [List.count_cons] using tapping
        · simpa using source
      | tap =>
        simp only [Component.pay, has, List.mem_map, Option.mem_toList,
          Option.filter_eq_some_iff] at first
        obtain ⟨_, ⟨same, ready⟩, rfl⟩ := first
        cases same
        have ready : permanent.tapped = false := by simpa using ready
        obtain ⟨taken, all, pooled, size, colors, tapping, source⟩ :=
          ih _ paid { permanent with tapped := true } rfl rest
        have once : Component.tap ∉ cost := fun again => nomatch (tapping again).1
        refine ⟨taken, all, pooled, by simpa [Spec.manaParts] using size,
          fun color => by simpa [Spec.manaParts] using colors color, fun _ => ⟨ready, ?_⟩, ?_⟩
        · rw [List.count_cons_self, List.count_eq_zero.mpr once]
        · rw [source, ite_eq_right once, ite_eq_left List.mem_cons_self]
  obtain ⟨taken, all, pooled, size, colors, tapping, source⟩ :=
    general cost _ paid permanent rfl member
  rw [List.nil_append] at all
  subst all
  exact ⟨tapping, source, pooled, size, colors⟩

/-- Spec: MANA-4.1, and MANA-4, "mana is made only by paying an ability's cost".
Why: mana from anywhere else, or for less than its cost, would be free. -/
theorem mana_4_1 : Spec.MANA_4_1 := by
  refine ⟨pay_parts, ?_, ?_⟩
  · intro state next place ability spent legal moved
    obtain ⟨permanent, there, has, ready, tapping, rfl, does⟩ := State.activated legal
    cases moved
    refine ⟨permanent, ⟨some { permanent with tapped := true }, state.me.pool, []⟩,
      { permanent with tapped := true }, there, has, ?_, rfl, rfl, ?_, ?_⟩
    · rw [tapping, pay_tap, ready]
      exact List.mem_singleton_self _
    · rw [does]
      exact sorted_same _
    · rw [does]
  · intro state next move moved other
    by_cases passes : move = .pass
    · subst passes
      obtain ⟨mine, theirs⟩ := (State.passed moved).1
      rw [mine, theirs]
      exact Nat.zero_le _
    cases move with
    | pass => exact absurd rfl passes
    | activate place ability spent => exact absurd rfl (other place ability spent)
    | land => cases moved; exact Nat.le_refl _
    | cast card spent =>
      cases moved
      have fewer : ∀ spent pool : List Color,
          (spent.foldl List.erase pool).length ≤ pool.length := by
        intro spent
        induction spent with
        | nil => exact fun _ => Nat.le_refl _
        | cons color spent ih =>
          exact fun pool => Nat.le_trans (ih _) List.length_erase_le
      exact Nat.add_le_add_right (fewer _ _) _

/-- Spec: chapter 5, "highest power first; among equals, lowest total cost first; among those, in
card order"; MANA-1.3.
Why: the creatures are chosen afresh before each cast, which needs one order of them. -/
theorem castsFirst_total (a b : Card) : (castsFirst a b || castsFirst b a) = true := by
  have cards := Card.le_total a b
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at cards ⊢
  rcases cards with first | second <;> grind

/-- Spec: chapter 5, the same order.
Why: sorting gives one result only for a transitive order. -/
theorem castsFirst_trans (a b c : Card) (first : castsFirst a b = true)
    (second : castsFirst b c = true) : castsFirst a c = true := by
  have cards := Card.le_trans a b c
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at first second ⊢
  grind

/-- Spec: chapter 5, the same order; CARDS-1, "names are unique".
Why: only one card can come both first and last among equals. -/
theorem castsFirst_antisymm (a b : Card) (first : castsFirst a b = true)
    (second : castsFirst b a = true) : a.name = b.name := by
  have cards := Card.le_antisymm_name a b
  simp only [castsFirst, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at first second
  grind

/-- Spec: chapter 5, "choose each one whose cost, combined with those already chosen, can be
paid".
Why: what is chosen can be paid all together. -/
theorem pick_payable (mana : List (List Color)) (before cards : List Card)
    (can : payable (combined before) mana = true) :
    payable (combined (before ++ pick mana before cards)) mana = true := by
  induction cards generalizing before with
  | nil => simpa [pick] using can
  | cons card cards ih =>
    rw [pick]
    split
    · next pays => simpa using ih _ pays
    · exact ih _ can

/-- Spec: chapter 5, the same.
Why: everything before the first creature chosen could not be paid for alone. -/
theorem pick_cons {mana : List (List Color)} {cards rest : List Card} {card : Card}
    (picked : pick mana [] cards = card :: rest) :
    ∃ before after, cards = before ++ card :: after ∧
      (∀ other ∈ before, payable (combined [other]) mana = false) ∧
      payable (combined [card]) mana = true ∧ rest = pick mana [card] after := by
  induction cards with
  | nil => cases picked
  | cons first cards ih =>
    rw [pick, List.nil_append] at picked
    split at picked
    · next pays =>
      cases picked
      exact ⟨[], cards, rfl, by simp, pays, rfl⟩
    · next cannot =>
      obtain ⟨before, after, rfl, none, pays, same⟩ := ih picked
      refine ⟨first :: before, after, rfl, fun other member => ?_, pays, same⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact Bool.eq_false_iff.mpr cannot
      · exact none other later

/-- Spec: chapter 5, "the combined cost of several creatures".
Why: what pays for several creatures pays for the first of them. -/
theorem payable_prefix {first second : List Card} {mana : List (List Color)}
    (can : payable (combined (first ++ second)) mana = true) :
    payable (combined first) mana = true := by
  obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
  have colors : (combined (first ++ second)).colored
      = (combined first).colored ++ (combined second).colored := List.flatMap_append
  rw [colors] at given
  obtain ⟨own, spare, divided, _, mine, _⟩ := given.split
  refine (payable_iff _ _).mpr ⟨?_, (mine.spare spare).perm divided.symm⟩
  simp only [combined, ManaCost.total, List.map_append, List.sum_append_nat,
    List.flatMap_append, List.length_append] at enough ⊢
  omega

/-- Spec: MANA-1.3, "no mana it makes for one leaves a later one unpayable".
Why: once a land is tapped for a colour there is less to choose from, but if all that was chosen
can still be paid, the choice comes out the same. -/
theorem pick_same {more less : List (List Color)}
    (weaker : ∀ cost, payable cost less = true → payable cost more = true)
    (cards before : List Card)
    (can : payable (combined (before ++ pick more before cards)) less = true) :
    pick less before cards = pick more before cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons card cards ih =>
    rw [pick] at can
    rw [pick, pick]
    by_cases whole : payable (combined (before ++ [card])) more = true
    · rw [ite_eq_left whole] at can ⊢
      have all : payable (combined ((before ++ [card]) ++ pick more (before ++ [card]) cards))
          less = true := by simpa using can
      rw [ite_eq_left (payable_prefix all)]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at can ⊢
      rw [ite_eq_right (mt (weaker _) whole)]
      exact ih _ can

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: once a creature is paid for, choosing again from what is left gives the rest of the same
choice. -/
theorem pick_after {card : Card} {mana spent left : List (List Color)}
    (within : (spent ++ left).Perm mana) (length : spent.length = card.cost.total)
    (paid : Given card.cost.colored spent) (cards before : List Card)
    (can : payable (combined (before ++ pick mana (card :: before) cards)) left = true) :
    pick mana (card :: before) cards = pick left before cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons other cards ih =>
    have added : payable (combined (before ++ [other])) left = true →
        payable (combined (card :: before ++ [other])) mana = true := by
      intro rest
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp rest
      have size := within.length_eq
      rw [List.length_append, length] at size
      refine (payable_iff _ _).mpr ⟨?_, (paid.join given).perm within⟩
      simp only [combined, ManaCost.total, List.cons_append, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.length_append] at enough size ⊢
      omega
    rw [pick] at can
    rw [pick, pick]
    by_cases whole : payable (combined (card :: before ++ [other])) mana = true
    · rw [ite_eq_left whole] at can ⊢
      have all : payable (combined ((before ++ [other])
          ++ pick mana (card :: (before ++ [other])) cards)) left = true := by
        simpa using can
      rw [ite_eq_left (payable_prefix all)]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at can ⊢
      rw [ite_eq_right (mt added whole)]
      exact ih _ can

/-- Spec: chapter 5, "go through the creature cards held"; MANA-1.3.
Why: casting a creature takes it from the order of those looked at and leaves the others in
place. -/
theorem sorted_erase {hand : List Card} {card : Card} {looks : Card → Bool} (held : card ∈ hand)
    (seen : looks card = true) (unique : ∀ a ∈ hand, ∀ b ∈ hand, a.name = b.name → a = b) :
    ((hand.erase card).filter looks).mergeSort castsFirst
      = ((hand.filter looks).mergeSort castsFirst).erase card := by
  have split := (List.perm_cons_erase held).filter looks
  rw [List.filter_cons_of_pos seen] at split
  have same : (((hand.erase card).filter looks).mergeSort castsFirst).Perm
      (((hand.filter looks).mergeSort castsFirst).erase card) := by
    refine (List.mergeSort_perm ..).trans ?_
    simpa using (((List.mergeSort_perm ..).trans split).erase card).symm
  refine List.Perm.eq_of_pairwise (le := fun a b => castsFirst a b = true) ?_
    (List.pairwise_mergeSort castsFirst_trans castsFirst_total _)
    ((List.pairwise_mergeSort castsFirst_trans castsFirst_total _).sublist List.erase_sublist)
    same
  intro a b inA inB one two
  refine unique a ?_ b ?_ (castsFirst_antisymm a b one two)
  · exact List.mem_of_mem_erase (List.mem_filter.mp (List.mem_mergeSort.mp inA)).1
  · exact (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_erase inB))).1

/-- Spec: chapter 5, "go through the creature cards held".
Why: that the lands are not looked at when there is no card changes nothing that is chosen. -/
theorem chosen_eq (view : View) :
    chosen view = pick (view.pool.map ([·]) ++ sources (untappedLands view)) []
      ((looked view).mergeSort castsFirst) := by
  unfold chosen
  split
  · rename_i none
    rw [none, pick]
  · rfl

/-- Spec: chapter 5, "1. Land"; MANA-1.3.
Why: the strategy makes the land play when there is one to make. -/
theorem strategy_land {own : List Card} {view : View} {moves : List Move} {move : Move}
    (nonEmpty : moves ≠ []) (land : landMove own view moves = some move) :
    (strategy own view moves nonEmpty).val = move ∧ ∃ card, move = .land card := by
  constructor
  · unfold strategy
    split
    · rename_i found
      rw [land] at found
      exact (Option.some.inj found).symm
    · rename_i found
      rw [land] at found
      cases found
  · unfold landMove at land
    split at land
    · have member := (List.mem_filter.mp
        (List.mem_mergeSort.mp (List.mem_of_head? land))).2
      cases move with
      | land card => exact ⟨card, rfl⟩
      | activate => cases member
      | cast => cases member
      | pass => cases member
    · cases land

/-- Spec: chapter 5, "3. Cast them".
Why: with no land play to make, the choice is the first legal move that is the next one for the
creatures. -/
theorem choice_casts {own : List Card} {state : State}
    (noLand : landMove own state.view state.moves = none)
    (some : ∃ move ∈ state.moves, (aim state.view).is move = true) :
    creatureGame.choice (fun _ => strategy own) state ∈ state.moves ∧
      (aim state.view).is (creatureGame.choice (fun _ => strategy own) state) = true := by
  obtain ⟨move, next⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr some)
  have choice : creatureGame.choice (fun _ => strategy own) state = move := by
    show (strategy own state.view state.moves _).val = move
    unfold strategy
    split
    · rename_i found
      rw [noLand, Option.none_or, next] at found
      exact (Option.some.inj found).symm
    · rename_i found
      rw [noLand, Option.none_or, next] at found
      cases found
  rw [choice]
  exact ⟨List.mem_of_find?_eq_some next, List.find?_some next⟩

/-- Spec: chapter 5, "the untapped lands".
Why: what the strategy counts as one is a permanent that can be tapped for mana. -/
theorem mem_untappedLands {view : View} {land : Nat × Card} (member : land ∈ untappedLands view) :
    ∃ permanent, view.battlefield[land.1]? = some permanent ∧ permanent.card = land.2 ∧
      permanent.card.isLand = true ∧ permanent.tapped = false ∧ land.2.makes ≠ [] := by
  obtain ⟨⟨permanent, place⟩, among, kept⟩ :=
    List.mem_filterMap.mp (List.mem_mergeSort.mp member)
  simp only at kept
  by_cases suits : (permanent.card.isLand && !permanent.card.makes.isEmpty && !permanent.tapped) = true
  · rw [ite_eq_left suits] at kept
    cases kept
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at suits
    exact ⟨permanent, List.mk_mem_zipIdx_iff_getElem?.mp among, rfl, suits.1.1, suits.2,
      suits.1.2⟩
  · rw [ite_eq_right suits] at kept
    cases kept

/-- Spec: chapter 5, "tap an untapped land"; MANA-1.3.
Why: tapping one land takes it, and nothing else, out of the untapped ones. -/
theorem untappedLands_tap {view : View} {land : Nat × Card} (member : land ∈ untappedLands view)
    {permanent : Permanent} (there : view.battlefield[land.1]? = some permanent) :
    (untappedLands view).Perm (land :: untappedLands { view with
      battlefield := view.battlefield.set land.1 { permanent with tapped := true } }) := by
  obtain ⟨found, has, card, isLand, ready, makes⟩ := mem_untappedLands member
  obtain rfl : found = permanent := Option.some.inj (has.symm.trans there)
  obtain ⟨inside, at_⟩ := List.getElem?_eq_some_iff.mp has
  have split : view.battlefield = view.battlefield.take land.1 ++ found ::
      view.battlefield.drop (land.1 + 1) := by
    rw [← at_, List.getElem_cons_drop, List.take_append_drop]
  have set : view.battlefield.set land.1 { found with tapped := true }
      = view.battlefield.take land.1 ++ { found with tapped := true } ::
        view.battlefield.drop (land.1 + 1) := List.set_eq_take_append_cons_drop .. |>.trans
    (ite_eq_left inside)
  have size : (view.battlefield.take land.1).length = land.1 :=
    List.length_take_of_le (Nat.le_of_lt inside)
  have makes' : found.card.makes.isEmpty = false := by
    simpa [card] using makes
  refine (List.mergeSort_perm ..).trans (.trans ?_ ((List.mergeSort_perm ..).symm.cons land))
  rw [set]
  conv => lhs; rw [split]
  simp only [List.zipIdx_append, List.zipIdx_cons, List.filterMap_append, List.filterMap_cons,
    size, Nat.zero_add, isLand, ready, makes', Bool.not_false, Bool.and_self, Bool.not_true,
    Bool.and_false, ↓reduceIte, Bool.false_eq_true]
  rw [card]
  exact List.perm_middle

/-- Spec: MANA-1.3, one mana of a creature's cost.
Why: with no land play to make and mana still wanted, the strategy taps a land for it, and leaves
the same creatures chosen, one mana nearer. -/
theorem strategy_makes {own : List Card} {state : State} {card : Card} {rest : List Card}
    (first : chosen state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none)
    (part : state.me.pool.length + (still card.cost state.me.pool).total = card.cost.total)
    (wanting : 0 < (still card.cost state.me.pool).total)
    (can : payable ⟨(still card.cost state.me.pool).generic + (combined rest).generic,
      (still card.cost state.me.pool).colored ++ (combined rest).colored⟩
      (sources (untappedLands state.view)) = true) :
    ∃ place ability me,
      creatureGame.choice (fun _ => strategy own) state = .activate place ability [] ∧
      state.apply (.activate place ability []) = .next { state with me } ∧
      chosen ({ state with me } : State).view = card :: rest ∧ me.hand = state.me.hand ∧
      me.pool.length = state.me.pool.length + 1 ∧
      (still card.cost me.pool).total + 1 = (still card.cost state.me.pool).total ∧
      payable ⟨(still card.cost me.pool).generic + (combined rest).generic,
        (still card.cost me.pool).colored ++ (combined rest).colored⟩
        (sources (untappedLands ({ state with me } : State).view)) = true ∧
      me.pool ≠ [] := by
  obtain ⟨land, among, color, gives, taps, head, after⟩ := tapFor_finds (combined rest)
    (still card.cost state.me.pool) (untappedLands state.view)
    (fun land member => by
      obtain ⟨_, _, _, _, _, makes⟩ := mem_untappedLands member
      exact makes) wanting can
  obtain ⟨permanent, there, same, isLand, ready, _⟩ := mem_untappedLands among
  have has : (⟨[.tap], color⟩ : Ability) ∈ permanent.card.abilities :=
    List.mem_map.mpr ⟨color, same ▸ gives, rfl⟩
  have main : state.phase ≠ .untap := by
    intro untap
    have none : looked state.view = [] := by
      refine List.filter_eq_nil_iff.mpr fun other _ => ?_
      simp [castNow, State.view, untap]
    have empty : chosen state.view = [] := by
      simp [chosen_eq, none, pick]
    rw [first] at empty
    cases empty
  have legal : .activate land.1 ⟨[.tap], color⟩ [] ∈ state.moves :=
    (state.activate_mem _ _ _).mpr ⟨main, permanent, there, has,
      ⟨some { permanent with tapped := true }, state.me.pool, []⟩,
      by rw [pay_tap, ready]; exact List.mem_singleton_self _, rfl⟩
  have next : (aim state.view).is (.activate land.1 ⟨[.tap], color⟩ []) = true := by
    simp only [aim, first]
    rw [show still card.cost state.view.pool = still card.cost state.me.pool from rfl, taps]
    exact decide_eq_true rfl
  obtain ⟨_, suits⟩ := choice_casts noLand ⟨_, legal, next⟩
  have choice : creatureGame.choice (fun _ => strategy own) state
      = .activate land.1 ⟨[.tap], color⟩ [] := by
    revert suits
    generalize creatureGame.choice (fun _ => strategy own) state = move
    intro suits
    simp only [aim, first] at suits
    rw [show still card.cost state.view.pool = still card.cost state.me.pool from rfl,
      taps] at suits
    exact of_decide_eq_true suits
  obtain ⟨found, at_, _, _, _, _, does⟩ := State.activated legal
  obtain rfl : found = permanent := Option.some.inj (at_.symm.trans there)
  have pooled : (state.me.activate land.1 ⟨[.tap], color⟩ []).pool.Perm (color :: state.me.pool) := by
    rw [does]
    exact sorted_same _
  -- What is still wanted, once the mana is in the pool.
  have colored : (still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).colored
      = (still card.cost state.me.pool).colored.erase color := by
    show (state.me.activate land.1 ⟨[.tap], color⟩ []).pool.foldl List.erase card.cost.colored
      = (state.me.pool.foldl List.erase card.cost.colored).erase color
    rw [erased_listing (pooled.trans (List.perm_append_singleton color state.me.pool).symm),
      List.foldl_append]
    rfl
  have length : (state.me.activate land.1 ⟨[.tap], color⟩ []).pool.length = state.me.pool.length + 1 :=
    pooled.length_eq
  have generic : (still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).generic
      = if (still card.cost state.me.pool).colored = []
        then (still card.cost state.me.pool).generic - 1
        else (still card.cost state.me.pool).generic := by
    have now : (still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).generic
        = card.cost.generic - ((state.me.pool.length + 1) - (card.cost.colored.length
          - ((still card.cost state.me.pool).colored.erase color).length)) := by
      rw [← colored, ← length]
      rfl
    have before : (still card.cost state.me.pool).generic
        = card.cost.generic - (state.me.pool.length - (card.cost.colored.length
          - (still card.cost state.me.pool).colored.length)) := rfl
    have shorter : (still card.cost state.me.pool).colored.length ≤ card.cost.colored.length := by
      have : ∀ pool colored : List Color, (pool.foldl List.erase colored).length ≤ colored.length := by
        intro pool
        induction pool with
        | nil => exact fun _ => Nat.le_refl _
        | cons other pool ih => exact fun _ => Nat.le_trans (ih _) List.length_erase_le
      exact this _ _
    rw [now]
    cases letters : (still card.cost state.me.pool).colored with
    | nil =>
      rw [letters] at before
      simp only [ite_true, List.erase_nil, List.length_nil, Nat.sub_zero] at before ⊢
      have := part
      simp only [ManaCost.total, letters, List.length_nil] at this wanting
      omega
    | cons letter others =>
      have := head letter others letters
      subst this
      rw [letters] at before shorter
      simp only [reduceCtorEq, ↓reduceIte, List.erase_cons_head, List.length_cons] at before shorter ⊢
      omega
  have one : (still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).total + 1
      = (still card.cost state.me.pool).total := by
    simp only [ManaCost.total, generic, colored] at wanting ⊢
    cases letters : (still card.cost state.me.pool).colored with
    | nil =>
      rw [letters] at wanting
      simp only [List.length_nil, ite_true, List.erase_nil] at wanting ⊢
      omega
    | cons letter others =>
      have := head letter others letters
      subst this
      simp only [reduceCtorEq, ↓reduceIte, List.erase_cons_head, List.length_cons]
      omega
  have rest_can : payable ⟨(still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).generic
      + (combined rest).generic,
      (still card.cost (state.me.activate land.1 ⟨[.tap], color⟩ []).pool).colored
        ++ (combined rest).colored⟩ (sources ((untappedLands state.view).erase land)) = true := by
    rw [generic, colored]
    exact after
  -- The untapped lands, once this one is tapped.
  have tapped : (untappedLands state.view).Perm (land :: untappedLands
      ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view) := by
    refine (untappedLands_tap among there).trans (.cons land (.of_eq ?_))
    simp only [untappedLands, State.view, does]
  have fewer : (sources ((untappedLands state.view).erase land)).Perm (sources (untappedLands
      ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view)) :=
    ((List.perm_cons_erase among).symm.trans tapped).cons_inv.map _
  have now := (payable_perm rfl .rfl fewer).symm.trans rest_can
  refine ⟨land.1, ⟨[.tap], color⟩, _, choice, rfl, ?_, by rw [does], length, one, now,
    fun empty => by rw [empty] at length; cases length⟩
  · have weaker : ∀ cost, payable cost
        ((state.me.activate land.1 ⟨[.tap], color⟩ []).pool.map ([·]) ++ sources (untappedLands
          ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view)) = true →
        payable cost (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) = true := by
      intro cost could
      have narrow : ((state.me.activate land.1 ⟨[.tap], color⟩ []).pool.map ([·])
            ++ sources (untappedLands
              ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view)).Perm
          ([color] :: (state.me.pool.map ([·]) ++ sources (untappedLands
            ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view))) :=
        (pooled.map _).append_right _
      have wide : (state.me.pool.map ([·]) ++ sources (untappedLands state.view)).Perm
          (land.2.makes :: (state.me.pool.map ([·]) ++ sources (untappedLands
            ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view))) :=
        ((tapped.map _).append_left _).trans List.perm_middle
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp could
      refine (payable_iff _ _).mpr ⟨?_, ((given.perm narrow).wider (wide := land.2.makes)
        (fun c member => List.mem_singleton.mp member ▸ gives)).perm wide.symm⟩
      rw [wide.length_eq]
      rw [narrow.length_eq] at enough
      exact enough
    have before : pick (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) []
        ((state.me.hand.filter (castNow state.view)).mergeSort castsFirst) = card :: rest :=
        (chosen_eq _).symm.trans first
    rw [chosen_eq]
    show pick ((state.me.activate land.1 ⟨[.tap], color⟩ []).pool.map ([·]) ++ sources (untappedLands
        ({ state with me := state.me.activate land.1 ⟨[.tap], color⟩ [] } : State).view)) []
      (((state.me.activate land.1 ⟨[.tap], color⟩ []).hand.filter
        (castNow state.view)).mergeSort castsFirst) = card :: rest
    rw [show (state.me.activate land.1 ⟨[.tap], color⟩ []).hand = state.me.hand by rw [does]]
    refine (pick_same weaker _ [] ?_).trans before
    rw [before, List.nil_append]
    obtain ⟨enough, given⟩ := (payable_iff _ _).mp now
    refine (payable_iff _ _).mpr ⟨?_, ?_⟩
    · have size : (combined (card :: rest)).total = card.cost.total + (combined rest).total := by
        simp only [combined, ManaCost.total, List.map_cons, List.sum_cons, List.flatMap_cons,
          List.length_append]
        omega
      rw [size, List.length_append, List.length_map, length]
      simp only [ManaCost.total, List.length_append] at enough one part ⊢
      omega
    · exact Given.pooled (colored := card.cost.colored) (others := (combined rest).colored) _ given
/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: with its mana made the first creature chosen is cast, the rest are still chosen, and the
land step is over. -/
theorem strategy_casts {own : List Card} {state : State} {card : Card} {rest : List Card}
    (first : chosen state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none)
    (unique : ∀ a ∈ state.me.hand, ∀ b ∈ state.me.hand, a.name = b.name → a = b)
    (part : state.me.pool.length = card.cost.total)
    (made : still card.cost state.me.pool = ⟨0, []⟩)
    (can : payable (combined rest) (sources (untappedLands state.view)) = true) :
    ∃ spent me,
      creatureGame.choice (fun _ => strategy own) state = .cast card spent ∧
      state.apply (.cast card spent) = .next { state with me } ∧
      chosen ({ state with me } : State).view = rest ∧ me.hand = state.me.hand.erase card ∧
      me.pool = [] ∧
      landMove own ({ state with me } : State).view ({ state with me } : State).moves = none := by
  have picked : pick (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) []
      ((state.me.hand.filter (castNow state.view)).mergeSort castsFirst) = card :: rest :=
        (chosen_eq _).symm.trans first
  have held : card ∈ state.me.hand ∧ castNow state.view card = true := by
    obtain ⟨before, after, sorted, _⟩ := pick_cons picked
    have member : card ∈ (state.me.hand.filter (castNow state.view)).mergeSort castsFirst := by
      simp [sorted]
    exact List.mem_filter.mp (List.mem_mergeSort.mp member)
  have creature : card.isLand = false ∧ state.phase.isMain = true := by
    have now := held.2
    simp only [castNow, State.view, Bool.and_eq_true, Bool.not_eq_true'] at now
    refine ⟨now.1, ?_⟩
    revert now
    cases state.phase <;> simp [Phase.isMain]
  have letters : ∀ color, card.cost.colored.count color ≤ state.me.pool.count color := by
    intro color
    have none : state.me.pool.foldl List.erase card.cost.colored = [] :=
      congrArg ManaCost.colored made
    have := count_erased color state.me.pool card.cost.colored
    rw [none, List.count_nil] at this
    omega
  obtain ⟨listed, among, same⟩ := spends_complete (cost := card.cost) (pool := state.me.pool)
    (spent := state.me.pool) ⟨⟨[], by simp⟩, part, letters⟩
  have next : ∀ move, (aim state.view).is move = true ↔ ∃ spent, move = .cast card spent := by
    intro move
    have nothing : tapFor (combined rest) (still card.cost state.view.pool)
        (untappedLands state.view) = none := by
      rw [show still card.cost state.view.pool = still card.cost state.me.pool from rfl, made]
      rfl
    simp only [aim, first, nothing]
    cases move <;> simp [Aim.is]
  have legal : .cast card listed ∈ state.moves :=
    (state.cast_mem _ _).mpr ⟨creature.2, held.1, creature.1, among⟩
  obtain ⟨member, suits⟩ := choice_casts noLand ⟨_, legal, (next _).mpr ⟨_, rfl⟩⟩
  obtain ⟨spent, choice⟩ := (next _).mp suits
  rw [choice] at member
  obtain ⟨⟨left, within⟩, size, _⟩ := mem_spends ((state.cast_mem _ _).mp member).2.2.2
  have empty : left = [] := by
    have := within.length_eq
    rw [List.length_append, size, part] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst empty
  have drained : spent.foldl List.erase state.me.pool = [] := (erased_perm within).eq_nil
  -- The lands are as they were: a creature has joined them.
  have lands : untappedLands ({ state with me := state.me.castAndResolve card spent } : State).view
      = untappedLands state.view := by
    simp [untappedLands, State.view, Player.castAndResolve, Player.cast, Spell.resolve, Permanent.entering, List.zipIdx_append,
      creature.1]
  refine ⟨spent, _, choice, rfl, ?_, rfl, drained, ?_⟩
  · obtain ⟨before, after, sorted, none, _, same⟩ := pick_cons picked
    have weaker : ∀ cost, payable cost (sources (untappedLands state.view)) = true →
        payable cost (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) = true := by
      intro cost could
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp could
      refine (payable_iff _ _).mpr ⟨?_, (given.spare _).perm List.perm_append_comm⟩
      rw [List.length_append]
      omega
    have absent : card ∉ before := fun member => by
      have paid : payable (combined [card])
          (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) = true := by
        have all := pick_payable (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) []
          (cards := (state.me.hand.filter (castNow state.view)).mergeSort castsFirst)
          (by simp [payable, combined, ManaCost.total, covers])
        rw [picked, List.nil_append] at all
        exact payable_prefix (first := [card]) all
      rw [none card member] at paid
      cases paid
    have still_not : ∀ other ∈ before,
        payable (combined [other]) (sources (untappedLands state.view)) = false :=
      fun other member => Bool.eq_false_iff.mpr fun could => by
        have := weaker _ could
        rw [none other member] at this
        cases this
    have skipped : ∀ skip : List Card,
        (∀ other ∈ skip, payable (combined [other]) (sources (untappedLands state.view)) = false) →
        pick (sources (untappedLands state.view)) [] (skip ++ after)
          = pick (sources (untappedLands state.view)) [] after := by
      intro skip
      induction skip with
      | nil => exact fun _ => rfl
      | cons other skip ih =>
        intro no
        rw [List.cons_append, pick, List.nil_append, ite_eq_right (by simp [no other (by simp)])]
        exact ih fun x member => no x (List.mem_cons_of_mem _ member)
    rw [chosen_eq]
    show pick ((spent.foldl List.erase state.me.pool).map ([·]) ++ sources (untappedLands
        ({ state with me := state.me.castAndResolve card spent } : State).view)) []
      (((state.me.hand.erase card).filter (castNow state.view)).mergeSort castsFirst) = rest
    rw [drained, lands, List.map_nil, List.nil_append, sorted_erase held.1 held.2 unique, sorted,
      List.erase_append_right _ absent, List.erase_cons_head, skipped before still_not, same]
    refine (pick_after (spent := state.me.pool.map ([·])) .rfl (by simpa using part) ?_ after []
      (by simpa [← same] using can)).symm
    have none_left : state.me.pool.foldl List.erase card.cost.colored = [] :=
      congrArg ManaCost.colored made
    have := Given.pooled state.me.pool (colored := card.cost.colored) (others := []) (lands := [])
      (by rw [none_left]; exact .none _)
    simpa using this
  · -- The creature has arrived this turn, so the creatures of this phase have begun.
    have started : begun ({ state with me := state.me.castAndResolve card spent } : State).view = true := by
      have now : castNow ({ state with me := state.me.castAndResolve card spent } : State).view card
          = true := held.2
      simp only [begun, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨.entering card, by
        simp [State.view, Player.castAndResolve, Player.cast, Spell.resolve], by
        simpa [Permanent.entering] using now⟩
    simp [landMove, started]

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast: no mana it makes for one leaves
a later one unpayable".
Why: the strategy chooses creatures by what can be paid together, so making mana must not undo
that. -/
theorem mana_1_3 : Spec.MANA_1_3 := by
  intro own state unique drained noLand
  have start : landMove own state.view state.moves = none := by
    cases land : landMove own state.view state.moves with
    | none => rfl
    | some move =>
      obtain ⟨made, card, rfl⟩ := strategy_land state.some_move land
      exact absurd made (noLand card)
  clear noLand
  generalize same : chosen state.view = cards
  induction cards generalizing state with
  | nil => exact .done _
  | cons card rest ih =>
    -- The mana for the first, one land at a time.
    have making : ∀ wanting (now : State), (still card.cost now.me.pool).total = wanting →
        chosen now.view = card :: rest → landMove own now.view now.moves = none →
        now.me.hand = state.me.hand →
        now.me.pool.length + (still card.cost now.me.pool).total = card.cost.total →
        payable ⟨(still card.cost now.me.pool).generic + (combined rest).generic,
          (still card.cost now.me.pool).colored ++ (combined rest).colored⟩
          (sources (untappedLands now.view)) = true →
        Spec.Casts own now (card :: rest) := by
      intro wanting
      induction wanting with
      | zero =>
        intro now none first noLand hand part can
        have made : still card.cost now.me.pool = ⟨0, []⟩ := by
          revert none
          generalize still card.cost now.me.pool = cost
          intro none
          obtain ⟨generic, colored⟩ := cost
          simp only [ManaCost.total, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at none
          rw [none.1, none.2]
        rw [made] at can part
        obtain ⟨spent, me, choice, applied, next, fewer, empty, noNext⟩ :=
          strategy_casts first noLand (hand ▸ unique) (by simpa [ManaCost.total] using part) made
            (by simpa using can)
        refine .cast choice applied (ih _ ?_ empty noNext next)
        show ∀ a ∈ me.hand, ∀ b ∈ me.hand, a.name = b.name → a = b
        rw [fewer, hand]
        exact fun a inA b inB =>
          unique a (List.mem_of_mem_erase inA) b (List.mem_of_mem_erase inB)
      | succ wanting more =>
        intro now total first noLand hand part can
        obtain ⟨place, ability, me, choice, applied, next, kept, longer, one, rest_can, filled⟩ :=
          strategy_makes first noLand part (by omega) can
        have noNext : landMove own ({ now with me } : State).view ({ now with me } : State).moves
            = none := by
          have started : begun ({ now with me } : State).view = true := by
            simp [begun, State.view, List.isEmpty_eq_false_iff.mpr filled]
          simp [landMove, started]
        refine .make choice applied (more _ ?_ next noNext (kept.trans hand) ?_ rest_can)
        · show (still card.cost me.pool).total = wanting
          omega
        · show me.pool.length + (still card.cost me.pool).total = card.cost.total
          omega
    have nothing : still card.cost state.me.pool = card.cost := by
      simp [still, drained]
    have all := pick_payable (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) []
      (cards := (state.me.hand.filter (castNow state.view)).mergeSort castsFirst)
      (by simp [payable, combined, ManaCost.total, covers])
    have picked : pick (state.me.pool.map ([·]) ++ sources (untappedLands state.view)) []
        ((state.me.hand.filter (castNow state.view)).mergeSort castsFirst) = card :: rest :=
      (chosen_eq _).symm.trans same
    rw [picked, List.nil_append, drained, List.map_nil, List.nil_append] at all
    refine making _ state rfl same start rfl ?_ ?_
    · rw [nothing, drained]
      exact Nat.zero_add _
    · rw [nothing]
      simpa [combined] using all

/-- Spec: TURN-1.1, "passing in the end phase, when the game goes on, raises the turn number by
one; no other move changes it".
Why: the number is what a player sees of how long the game has run. -/
theorem turn_1_1 : Spec.TURN_1_1 := by
  intro state next move moved
  by_cases ends : Spec.EndsTurn state move
  · rw [ite_eq_left ends]
    obtain ⟨rfl, ending⟩ := ends
    rw [(State.passed moved).2.1 ending]
    rfl
  · rw [ite_eq_right ends]
    exact (State.kept_turn moved ends).1

/-- Spec: TURN-2.1, "no move raises a life total".
Why: with it, damage once dealt stays dealt. -/
theorem turn_2_1 : Spec.TURN_2_1 := by
  intro state next move moved side
  by_cases ends : Spec.EndsTurn state move
  · obtain ⟨rfl, ending⟩ := ends
    rw [(State.passed moved).2.1 ending]
    obtain ⟨turn, phase, mover, me, them⟩ := state
    cases side <;> cases mover <;> exact Nat.le_refl _
  · obtain ⟨_, mover, _, _, mine, theirs⟩ := State.kept_turn moved ends
    unfold Spec.playerOf
    rw [mover]
    cases side <;> cases state.mover <;> first | exact mine | exact theirs

/-- Spec: TURN-3.1, "playing a card adds no card to a hand".
Why: a play that returned a card could be repeated for ever. -/
theorem turn_3_1 : Spec.TURN_3_1 := by
  intro state next move plays moved
  obtain ⟨_, _, _, _, _, hand, them, _⟩ := State.played_keeps plays moved
  exact ⟨hand, congrArg Player.hand them⟩

/-- Spec: TURN-4.1, "a land play is legal only while fewer lands have been played this turn than
the player's allowance".
Why: a land play past the allowance would be another game. The count must go up with each, and
nothing else change it within the turn, or the limit would mean nothing. -/
theorem turn_4_1 : Spec.TURN_4_1 := by
  refine ⟨fun state card legal => ((state.land_mem card).mp legal).2.1,
    fun state next move goes moved => ?_⟩
  obtain ⟨_, _, allowance, played, _⟩ := State.kept_turn moved goes
  exact ⟨allowance, played⟩

/-- Spec: TURN-5.1, "every move but a pass takes a card from the mover's hand or taps an untapped
permanent".
Why: with it a phase cannot go on for ever. -/
theorem turn_5_1 : Spec.TURN_5_1 := by
  intro state move legal goes
  obtain ⟨me, applied, _, used⟩ := State.uses_up legal goes
  refine ⟨_, applied, ?_⟩
  rcases used with ⟨card, plays, hand, _⟩ | ⟨_, place, permanent, there, ready, battlefield⟩
  · exact .inl ⟨card, plays, hand⟩
  · exact .inr ⟨place, permanent, there, ready, battlefield⟩

/-- Spec: TURN-6.1, "a legal play is of a card the mover holds".
Why: a strategy can only choose a legal move, so it cannot play what it does not hold. -/
theorem turn_6_1 : Spec.TURN_6_1 := by
  intro state move card legal plays
  cases move with
  | pass => cases plays
  | activate => cases plays
  | land =>
    cases plays
    exact ((state.land_mem _).mp legal).2.2.1
  | cast =>
    cases plays
    exact ((state.cast_mem _ _).mp legal).2.1

/-- Spec: TURN-6.2, "a creature held may be cast exactly when the pool can pay its cost, with each
way of paying it", in a main phase.
Why: the rules leave the choice to the player, so no paying mana may be missing, and no other may
pass. -/
theorem turn_6_2 : Spec.TURN_6_2 := by
  intro state card spent main held creature
  constructor
  · rintro ⟨listed, legal, same⟩
    obtain ⟨⟨left, within⟩, length, letters⟩ := mem_spends ((state.cast_mem _ _).mp legal).2.2.2
    exact ⟨⟨left, (same.symm.append_right left).trans within⟩,
      same.length_eq.symm.trans length, fun color => same.count_eq color ▸ letters color⟩
  · intro pays
    obtain ⟨listed, among, same⟩ := spends_complete pays
    exact ⟨listed, (state.cast_mem _ _).mpr ⟨main, held, creature, among⟩, same⟩

/-- Spec: TURN-7.1, "a turn goes through untap, upkeep, draw, first main, combat, second main and
end, in that order, and no move is made in untap".
Why: what a card may do, and when, hangs on the phase. -/
theorem turn_7_1 : Spec.TURN_7_1 := by
  refine ⟨fun state next moved => (State.passed moved).2.2.2.2, fun state next ending moved => ?_,
    fun state next move moved past => ?_, fun _ _ _ => rfl⟩
  · rw [(State.passed moved).2.1 ending]
    exact ⟨rfl, rfl⟩
  · by_cases passes : move = .pass
    · subst passes
      rw [(State.passed moved).2.2.2.2]
      cases state.phase <;> nofun
    · rw [(State.played_keeps passes moved).1]
      exact past

/-- Spec: TURN-7.2, "lands are played and creatures cast only in a main phase".
Why: a creature cast in combat would change which creatures attack. -/
theorem turn_7_2 : Spec.TURN_7_2 := by
  intro state card legal
  have main : state.phase.isMain = true := by
    rcases legal with land | ⟨spent, cast⟩
    · exact ((state.land_mem _).mp land).1
    · exact ((state.cast_mem _ _).mp cast).1
  revert main
  cases state.phase <;> simp [Phase.isMain]

/-- Spec: TURN-7.3, "a creature attacks only if it is untapped and its player has had it
since the turn began".
Why: a creature that attacked as it arrived would be worth more than it is. -/
theorem turn_7_3 : Spec.TURN_7_3 := by
  refine ⟨fun state next first moved => ?_, fun _ => rfl⟩
  replace moved : state.pass = .next next := moved
  simp only [State.pass, first, State.combatStep, State.enter] at moved
  by_cases dead : state.them.life - ({ state.me with pool := [] } : Player).attack = 0
  · simp only [dead, ↓reduceIte] at moved
    cases moved
  · simp only [dead, ↓reduceIte] at moved
    cases moved
    refine ⟨rfl, fun place before after was now tapped => ?_⟩
    simp only [Player.attacked, List.getElem?_map, was, Option.map_some, Option.some.injEq] at now
    split at now
    · next attacks =>
      simp only [Permanent.attacks, Bool.and_eq_true] at attacks
      exact .inr attacks.1.2
    · subst now
      exact .inl tapped

end Mtg
