import Mtg.Spec

/-! The proofs of the statements in `Mtg/Spec.lean`, each under its clause's name. Checked by
Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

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
  intro player card rest front
  refine ⟨_, player.draw_cons card rest front, fun other => ?_⟩
  have kept : ({ player with library := .ofList rest }.take card).library.cards = rest := by
    unfold Player.take
    split <;> rfl
  rw [kept, front]
  simp [List.count_cons]

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.1 covers the library; this covers where the card goes. -/
theorem deck_1_2 : Spec.DECK_1_2 := Player.draw_cons

/-- Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
Why: without it a player could take two turns running, or lose the turn by playing a card. -/
theorem game_1_1 : Spec.GAME_1_1 := by
  intro state next move moved
  cases move with
  | play creature =>
    cases moved
    rfl
  | endTurn => exact (State.endTurn_draws moved).1

/-- Spec: GAME-1.4, "every later turn takes one card from the mover's library".
Why: the card drawn must be the front one, so that the shuffle alone decides it. -/
theorem game_1_4 : Spec.GAME_1_4 := by
  intro state next card rest front ended
  have drawn := (State.endTurn_draws ended).2.1
  rw [deck_1_2 state.them card rest front] at drawn
  exact (Option.some.inj drawn).symm

/-- Spec: GAME-1.2, "no turn after the first is a first turn".
Why: only the first turn goes without a draw, so every turn a player ends into must take a card.
-/
theorem game_1_2 : Spec.GAME_1_2 := by
  intro state next ended
  cases front : state.them.library.cards with
  | nil =>
    have drawn := (State.endTurn_draws ended).2.1
    simp [state.them.draw_nil front] at drawn
  | cons card rest =>
    refine ⟨card, ?_⟩
    rw [game_1_4 state next card rest front ended]
    unfold Player.take
    split <;> rfl

/-- Spec: chapter 3, "each player starts with the first 7 cards of their library in hand".
Why: GAME-1.3 needs that dealing takes those cards and no more. -/
theorem Player.deal_library (cards : List Card) :
    (Player.deal cards).library = .ofList (cards.drop handSize) := by
  have kept : ∀ (cards : List Card) (player : Player),
      (cards.foldl Player.take player).library = player.library := by
    intro cards
    induction cards with
    | nil => exact fun _ => rfl
    | cons card rest ih =>
      intro player
      rw [List.foldl_cons, ih]
      unfold Player.take
      split <;> rfl
  exact kept _ _

/-- Spec: GAME-1.3, "the first turn takes no card from a library".
Why: the player who opens must not gain a card: not from the start, nor from a play. -/
theorem game_1_3 : Spec.GAME_1_3 :=
  ⟨fun _ mine theirs => ⟨congrArg Library.cards (Player.deal_library mine),
      congrArg Library.cards (Player.deal_library theirs)⟩,
    fun _ _ => ⟨_, rfl, rfl, rfl⟩⟩

/-- Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
Why: it is how a game with no damage still ends. -/
theorem game_2_1 : Spec.GAME_2_1 := by
  intro state empty
  simp [State.apply, State.begin, State.pass, state.them.draw_nil empty, Side.other]
  cases state.mover <;> rfl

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

/-- Spec: PLAY-3.1, "what a player sees does not change with the order of either library".
Why: a strategy is given the view and the legal moves alone, so if neither changes, no strategy
can act on the order. -/
theorem play_3_1 : Spec.PLAY_3_1 := by
  intro state mine theirs own other
  exact ⟨by simp [creatureGame, State.view, Library.ofList, state.me.library.sized,
    state.them.library.sized, own.length_eq, other.length_eq], rfl⟩

/-- Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
Why: asking for more games must extend the sample, never change games already in it. -/
theorem sample_1_1 : Spec.SAMPLE_1_1 := by
  intro deckA deckB seed games number played
  simp [winners, played]

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: two ways of writing one deck must give the same estimate. -/
theorem sample_1_2 : Spec.SAMPLE_1_2 := fun _ _ => Deck.ofTexts?_perm

end Mtg
