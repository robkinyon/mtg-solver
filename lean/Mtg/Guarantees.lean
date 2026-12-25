import Mtg.Spec

/-! The proofs of the statements in `Mtg/Spec.lean`, each under its clause's name. Checked by
Lean; nothing here needs review. -/

namespace Mtg

/-- Spec: goals.md, "game": turns from the deal until a winner.
Why: `play` carries the proof that it ends inside its definition. This restates one step without
it, so the clause proofs can unfold a single turn. -/
theorem play_turn (state : State) (mine theirs : List Card) :
    play state mine theirs =
      match state.turn (state.fromLibrary mine).1 with
      | .error winner => winner
      | .ok next => play next theirs (state.fromLibrary mine).2 := by
  rw [play]
  split <;> rename_i same <;> rw [same]

/-- Spec: GAME-1.3, "the first turn takes no card from a library"; chapter 3, turn step 1.
Why: GAME-1.3 only says what `fromLibrary` returns. GAME-3.1 and 3.2 need the same fact about
`play`: both libraries go on unchanged. -/
theorem play_opening (state : State) (mine theirs : List Card) (first : state.opening = true) :
    play state mine theirs =
      match state.turn none with
      | .error winner => winner
      | .ok next => play next theirs mine := by
  rw [play_turn]
  simp only [State.fromLibrary, first, ↓reduceIte]

/-- Spec: GAME-1.4, "every later turn takes one card from the mover's library".
Why: the step GAME-3.1 and 3.2 use to show that `play` draws the front card, exactly as
`Reaches` says a game does. -/
theorem play_later (state : State) (card : Card) (rest theirs : List Card)
    (later : state.opening = false) :
    play state (card :: rest) theirs =
      match state.turn (some card) with
      | .error winner => winner
      | .ok next => play next theirs rest := by
  rw [play_turn]
  simp only [State.fromLibrary, later, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
    List.tail_cons]

/-- Spec: GAME-2, "a player who must draw from an empty library loses at once".
Why: GAME-2.1 is about one turn. This carries it to the whole game, the empty-library case of
GAME-3.1 and 3.2. -/
theorem play_empty (state : State) (theirs : List Card) (later : state.opening = false) :
    play state [] theirs = state.mover.other := by
  rw [play_turn]
  simp only [State.fromLibrary, later, Bool.false_eq_true, ↓reduceIte, List.head?_nil,
    state.turn_empty later]

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: the order could only matter where entries become counts. This shows it does not, for parsed
entries. -/
theorem Deck.ofEntries?_perm {first second : List (Card × Nat)} (perm : first.Perm second) :
    Deck.ofEntries? first = Deck.ofEntries? second := by
  have powers : first.all (·.1 ≤ maxPower) = second.all (·.1 ≤ maxPower) := perm.all_eq
  have distinct : (first.map (·.1)).Nodup ↔ (second.map (·.1)).Nodup := (perm.map _).nodup_iff
  have copies : ∀ power, ((first.filter (·.1 = power)).map (·.2)).sum
      = ((second.filter (·.1 = power)).map (·.2)).sum :=
    fun power => ((perm.filter _).map _).sum_nat
  simp only [Deck.ofEntries?, powers, distinct, copies]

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
theorem Deck.ofTexts?_perm {first second : List String} (perm : first.Perm second) :
    Deck.ofTexts? first = Deck.ofTexts? second := by
  have entries := mapM_perm entry? perm
  unfold Deck.ofTexts?
  revert entries
  generalize first.mapM entry? = left
  generalize second.mapM entry? = right
  intro entries
  cases entries with
  | none => rfl
  | some same => exact Deck.ofEntries?_perm same

/-- Spec: DECK-1.1, "a draw takes one copy of the card drawn; every other card keeps its count".
Why: a draw that lost or copied a card would change every later draw, and so the win rate. -/
theorem deck_1_1 : Spec.DECK_1_1 := by
  intro state library rest card drawn
  unfold State.fromLibrary at drawn
  split at drawn
  · cases drawn
  · obtain ⟨first, rfl⟩ := Prod.mk.inj drawn
    have whole : library = card :: library.tail := by
      cases library with
      | nil => cases first
      | cons head tail =>
        cases first
        rfl
    intro other
    have counted : (card :: library.tail).count other
        = library.tail.count other + if card = other then 1 else 0 := by
      simp [List.count_cons]
    rwa [← whole] at counted

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.1 covers the library; this covers where the card goes. -/
theorem deck_1_2 : Spec.DECK_1_2 := by
  intro state card later
  simp [State.draw, later]

/-- Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
Why: without it a player could take two turns running. -/
theorem game_1_1 : Spec.GAME_1_1 :=
  fun state next drawn continues => (state.turn_alternates next drawn continues).1

/-- Spec: GAME-1.2, "no turn after the first is a first turn".
Why: only a first turn skips the draw, so this limits the skip to once a game. -/
theorem game_1_2 : Spec.GAME_1_2 :=
  fun state next drawn continues => (state.turn_alternates next drawn continues).2

/-- Spec: GAME-1.3, "the first turn takes no card from a library".
Why: the player who opens must not gain a card. -/
theorem game_1_3 : Spec.GAME_1_3 := by
  intro state library first
  simp [State.fromLibrary, first]

/-- Spec: GAME-1.4, "every later turn takes one card from the mover's library".
Why: the card drawn must be the front one, so that the shuffle alone decides it. -/
theorem game_1_4 : Spec.GAME_1_4 := by
  intro state card rest later
  simp [State.fromLibrary, later]

/-- Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
Why: it is how a game with no damage still ends. -/
theorem game_2_1 : Spec.GAME_2_1 := State.turn_empty

/-- Spec: GAME-3.1, "playing turn after turn reaches a winner, the one the program reports".
Why: `Reaches` says what a game is without mentioning `play`. This shows the program plays that
game, so the winner it reports is a real one. -/
theorem game_3_1 : Spec.GAME_3_1 := by
  intro state mine theirs
  cases first : state.opening with
  | true =>
    rw [play_opening state mine theirs first]
    cases same : state.turn none with
    | error winner => exact .firstEnds first same
    | ok next => exact .firstContinues first same (game_3_1 next theirs mine)
  | false =>
    cases mine with
    | nil =>
      rw [play_empty state theirs first]
      exact .empty first
    | cons card rest =>
      rw [play_later state card rest theirs first]
      cases same : state.turn (some card) with
      | error winner => exact .laterEnds first same
      | ok next => exact .laterContinues first same (game_3_1 next theirs rest)
termination_by state mine theirs => mine.length + theirs.length + state.opening.toNat
decreasing_by
  all_goals
    have later := (state.turn_alternates next _ same).2
    simp [first, later]
    try omega

/-- Spec: GAME-3.2, "no state and libraries lead to two different winners".
Why: GAME-3.1 alone would allow `Reaches` to permit other winners too, leaving the definition of
a game ambiguous. -/
theorem game_3_2 : Spec.GAME_3_2 := by
  intro state mine theirs first second one two
  have reported : ∀ {state mine theirs winner},
      Spec.Reaches state mine theirs winner → play state mine theirs = winner := by
    intro state mine theirs winner reaches
    induction reaches with
    | firstEnds opening ends => rw [play_opening _ _ _ opening, ends]
    | firstContinues opening continues _ same => rw [play_opening _ _ _ opening, continues]; exact same
    | empty later => exact play_empty _ _ later
    | laterEnds later ends => rw [play_later _ _ _ _ later, ends]
    | laterContinues later continues _ same =>
      rw [play_later _ _ _ _ later, continues]; exact same
  rw [← reported one, ← reported two]

/-- Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
Why: asking for more games must extend the sample, never change games already in it. -/
theorem sample_1_1 : Spec.SAMPLE_1_1 := by
  intro deckA deckB seed games number played
  simp [winners, played]

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: two ways of writing one deck must give the same estimate. -/
theorem sample_1_2 : Spec.SAMPLE_1_2 := fun _ _ => Deck.ofTexts?_perm

end Mtg
