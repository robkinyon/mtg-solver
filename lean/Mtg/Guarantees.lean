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

/-- Spec: chapter 5, "a creature goes to the battlefield", "a land enters untapped".
Why: GAME-1.1, 1.3, TURN-1.1, 2.1 and 3.1 all rest on what a move that does not end the turn
leaves as it was. -/
theorem State.play_keeps (state : State) (move : Move) (plays : move ≠ .endTurn) :
    ∃ next, state.apply move = .next next ∧ next.mover = state.mover ∧ next.turn = state.turn ∧
      next.me.life = state.me.life ∧ next.me.library = state.me.library ∧
      next.me.hand.Sublist state.me.hand ∧ next.them = state.them := by
  cases move with
  | endTurn => exact absurd rfl plays
  | land card => exact ⟨_, rfl, rfl, rfl, rfl, rfl, List.erase_sublist, rfl⟩
  | cast card tapped => exact ⟨_, rfl, rfl, rfl, rfl, rfl, List.erase_sublist, rfl⟩

/-- Spec: chapter 5, the same moves.
Why: the clauses are stated of a move known to have led to `next`. -/
theorem State.played_keeps {state next : State} {move : Move} (plays : move ≠ .endTurn)
    (moved : state.apply move = .next next) :
    next.mover = state.mover ∧ next.turn = state.turn ∧ next.me.life = state.me.life ∧
      next.me.library = state.me.library ∧ next.me.hand.Sublist state.me.hand ∧
      next.them = state.them := by
  obtain ⟨after, applied, kept⟩ := state.play_keeps move plays
  rw [moved] at applied
  cases applied
  exact kept

/-- Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
Why: without it a player could take two turns running, or lose the turn by playing a card. -/
theorem game_1_1 : Spec.GAME_1_1 := by
  intro state next move moved
  cases move with
  | endTurn => exact (State.endTurn_draws moved).1
  | land => exact (State.played_keeps (by nofun) moved).1
  | cast => exact (State.played_keeps (by nofun) moved).1

/-- Spec: GAME-1.4, "every later turn takes one card from the mover's library".
Why: the card drawn must be the front one, so that the shuffle alone decides it. -/
theorem game_1_4 : Spec.GAME_1_4 := by
  intro state next card rest front ended
  have drawn := (State.endTurn_draws ended).2.2.1
  rw [deck_1_2 state.them.untap card rest front] at drawn
  exact (Option.some.inj drawn).symm

/-- Spec: GAME-1.2, "no turn after the first is a first turn".
Why: only the first turn goes without a draw, so every turn a player ends into must take a card.
-/
theorem game_1_2 : Spec.GAME_1_2 := by
  intro state next ended
  cases front : state.them.library.cards with
  | nil =>
    have drawn := (State.endTurn_draws ended).2.2.1
    simp [state.them.untap.draw_nil front] at drawn
  | cons card rest =>
    refine ⟨card, ?_⟩
    rw [game_1_4 state next card rest front ended]
    rfl

/-- Spec: GAME-1.3, "the first turn takes no card from a library".
Why: the player who opens must not gain a card: not from the start, nor from a play. -/
theorem game_1_3 : Spec.GAME_1_3 := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun state move plays => ?_⟩
  obtain ⟨next, applied, _, _, _, library, _, them⟩ := state.play_keeps move plays
  exact ⟨next, applied, library, congrArg Player.library them⟩

/-- Spec: GAME-2.1, "a turn after the first, with an empty library, is won by the opponent".
Why: it is how a game with no damage still ends. -/
theorem game_2_1 : Spec.GAME_2_1 := by
  intro state empty
  simp [State.apply, State.begin, State.pass, state.them.untap.draw_nil empty, Side.other]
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

/-- Spec: PLAY-3.1, "what a player sees does not change with the order of either library or the
cards the opponent holds, as many".
Why: a strategy is given the view and the legal moves alone, so if neither changes, no strategy
can act on what is hidden. -/
theorem play_3_1 : Spec.PLAY_3_1 := by
  intro state mine theirs held own other many
  exact ⟨by simp [creatureGame, State.view, Library.ofList, state.me.library.sized,
    state.them.library.sized, own, other, many], rfl⟩

/-- Spec: PLAY-3.2, "two games that agree on what a player knows give the same choice".
Why: a strategy that saw the opponent's deck, hand or the order of a library would report win
rates no player could get. -/
theorem play_3_2 : Spec.PLAY_3_2 := by
  intro deckA deckB otherA otherB state other same
  simp only [Spec.knowledge, Spec.Knowledge.mk.injEq] at same
  obtain ⟨mover, deck, turn, landPlayed, life, hand, lands, untapped, creatures, librarySize,
    theirLife, theirLands, theirUntapped, theirCreatures, theirHandSize, theirLibrarySize⟩ := same
  have view : state.view = other.view := by
    simp only [State.view, state.me.library.sized, state.them.library.sized,
      other.me.library.sized, other.them.library.sized, turn, landPlayed, life, hand, lands,
      untapped, creatures, librarySize, theirLife, theirLands, theirUntapped, theirCreatures,
      theirHandSize, theirLibrarySize]
  have moves : state.moves = other.moves := by
    simp only [State.moves, landPlayed, hand, untapped]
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

/-- Spec: CARDS-2.1, "reordering a card file's rows changes nothing".
Why: card order decides which lands are tapped and how a deck is listed, so it must be a total
order. -/
theorem Card.le_total (a b : Card) : (a.le b || b.le a) = true := by
  simp only [Card.le, Bool.or_eq_true, decide_eq_true_eq]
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
  simp only [Card.le, decide_eq_true_eq] at *
  rcases first with less | ⟨same, names⟩ <;> rcases second with less' | ⟨same', names'⟩
  · exact .inl (Std.lt_trans less less')
  · exact .inl (same' ▸ less)
  · exact .inl (same ▸ less')
  · exact .inr ⟨same.trans same', Std.le_trans names names'⟩

/-- Spec: CARDS-2.1, "names, by character code", the last thing card order compares.
Why: two cards of one catalog that tie both ways have one name, so they are one card. -/
theorem Card.le_antisymm_name (a b : Card) (first : a.le b = true) (second : b.le a = true) :
    a.name = b.name := by
  simp only [Card.le, decide_eq_true_eq] at *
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
theorem Cost.parse?_perm {number first second : List Char} (digits : ∀ c ∈ number, c.isDigit)
    (letters : ∀ c ∈ first, ¬ c.isDigit) (perm : first.Perm second) :
    Cost.parse? (.ofList (number ++ first)) = Cost.parse? (.ofList (number ++ second)) := by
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
  simp only [Cost.parse?, String.toList_ofList, split first letters, split second others, ne_eq,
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
  simp only [Card.ofFields?, Cost.parse?_perm digits none cost, colors?_perm mana,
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

/-- Spec: MANA-1.1, "a legal cast taps as many lands as the cost's total, each untapped before and
none twice".
Why: a cheaper payment would let a player cast what they cannot afford. -/
theorem mana_1_1 : Spec.MANA_1_1 := by
  intro state card tapped legal
  obtain ⟨within, pays⟩ := mem_payments ((state.cast_mem _ _).mp legal).2.2
  exact ⟨pays.1, within⟩

/-- Spec: MANA-1.2, "each colour letter of the cost can be given its own tapped land that makes
that colour".
Why: the right number of lands of the wrong colours must not pay. -/
theorem mana_1_2 : Spec.MANA_1_2 := fun state _ _ legal =>
  (mem_payments ((state.cast_mem _ _).mp legal).2.2).2.2

/-- Spec: MANA-2.1, "the lands a payment does not tap stay untapped".
Why: ties the payment of the clauses above to what casting does to the battlefield. -/
theorem mana_2_1 : Spec.MANA_2_1 := by
  intro state next card tapped legal cast
  obtain ⟨⟨left, within⟩, _⟩ := mem_payments ((state.cast_mem _ _).mp legal).2.2
  cases cast
  exact ⟨((erased_perm within).append_left tapped).trans within, rfl, rfl⟩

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
theorem pick_payable (untapped before cards : List Card)
    (can : payable (combined before) untapped = true) :
    payable (combined (before ++ pick untapped before cards)) untapped = true := by
  induction cards generalizing before with
  | nil => simpa [pick] using can
  | cons card cards ih =>
    rw [pick]
    split
    · next pays => simpa using ih _ pays
    · exact ih _ can

/-- Spec: chapter 5, the same.
Why: everything before the first creature chosen could not be paid for alone. -/
theorem pick_cons {untapped cards rest : List Card} {card : Card}
    (picked : pick untapped [] cards = card :: rest) :
    ∃ before after, cards = before ++ card :: after ∧
      (∀ other ∈ before, payable (combined [other]) untapped = false) ∧
      payable (combined [card]) untapped = true ∧ rest = pick untapped [card] after := by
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

/-- Spec: MANA-1.3, "no payment of its leaves a later one unpayable".
Why: once a creature is paid for, choosing again from the lands left gives the rest of the same
choice. -/
theorem pick_after {card : Card} {untapped tapped left : List Card}
    (within : (tapped ++ left).Perm untapped) (pays : Spec.Pays card.cost tapped)
    (cards before : List Card)
    (can : payable (combined (before ++ pick untapped (card :: before) cards)) left = true) :
    pick untapped (card :: before) cards = pick left before cards := by
  induction cards generalizing before with
  | nil => rfl
  | cons other cards ih =>
    have added : payable (combined (before ++ [other])) left = true →
        payable (combined (card :: before ++ [other])) untapped = true := by
      intro rest
      obtain ⟨enough, given⟩ := (payable_iff _ _).mp rest
      have size := within.length_eq
      rw [List.length_append, pays.1] at size
      refine (payable_iff _ _).mpr ⟨?_, (pays.2.join given).perm within⟩
      simp only [combined, Cost.total, List.cons_append, List.map_cons, List.sum_cons,
        List.flatMap_cons, List.length_append] at enough size ⊢
      omega
    rw [pick] at can
    rw [pick, pick]
    by_cases whole : payable (combined (card :: before ++ [other])) untapped = true
    · rw [ite_eq_left whole] at can ⊢
      have all : payable (combined ((before ++ [other])
          ++ pick untapped (card :: (before ++ [other])) cards)) left = true := by
        simpa using can
      have rest : payable (combined (before ++ [other])) left = true := by
        obtain ⟨enough, given⟩ := (payable_iff _ _).mp all
        rw [payable_iff]
        have colors : (combined ((before ++ [other])
              ++ pick untapped (card :: (before ++ [other])) cards)).colored
            = (combined (before ++ [other])).colored
              ++ (combined (pick untapped (card :: (before ++ [other])) cards)).colored :=
          List.flatMap_append
        rw [colors] at given
        obtain ⟨own, spare, divided, _, mine, _⟩ := given.split
        refine ⟨?_, (mine.spare spare).perm divided.symm⟩
        simp only [combined, Cost.total, List.map_append, List.sum_append_nat,
          List.flatMap_append, List.length_append] at enough ⊢
        omega
      rw [ite_eq_left rest]
      exact congrArg _ (ih _ all)
    · rw [ite_eq_right whole] at can ⊢
      rw [ite_eq_right (mt added whole)]
      exact ih _ can

/-- Spec: chapter 5, "go through the creature cards held"; MANA-1.3.
Why: casting a creature takes it from the order of those held and leaves the others in place. -/
theorem sorted_erase {hand : List Card} {card : Card} (held : card ∈ hand)
    (creature : card.isLand = false)
    (unique : ∀ a ∈ hand, ∀ b ∈ hand, a.name = b.name → a = b) :
    ((hand.erase card).filter (!·.isLand)).mergeSort castsFirst
      = ((hand.filter (!·.isLand)).mergeSort castsFirst).erase card := by
  have split := (List.perm_cons_erase held).filter (!·.isLand)
  rw [List.filter_cons_of_pos (by simp [creature])] at split
  have same : (((hand.erase card).filter (!·.isLand)).mergeSort castsFirst).Perm
      (((hand.filter (!·.isLand)).mergeSort castsFirst).erase card) := by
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
      | cast => cases member
      | endTurn => cases member
    · cases land

/-- Spec: chapter 5, "3. Cast them"; MANA-1.3.
Why: with no land play to make, the strategy casts the first creature chosen, and what it taps
leaves the rest of the choice payable. -/
theorem strategy_casts {own : List Card} {state : State} {card : Card} {rest : List Card}
    (first : chosen state.view = card :: rest)
    (noLand : landMove own state.view state.moves = none) :
    ∃ tapped left,
      creatureGame.choice (fun _ => strategy own) state = .cast card tapped ∧
      .cast card tapped ∈ state.moves ∧ (tapped ++ left).Perm state.me.untapped ∧
      Spec.Pays card.cost tapped ∧ payable (combined rest) left = true := by
  have all := pick_payable state.me.untapped [] (cards :=
    (state.me.hand.filter (!·.isLand)).mergeSort castsFirst)
    (by simp [payable, combined, Cost.total, covers])
  have picked : pick state.me.untapped []
      ((state.me.hand.filter (!·.isLand)).mergeSort castsFirst) = card :: rest := first
  rw [picked, List.nil_append] at all
  have held : card ∈ state.me.hand ∧ card.isLand = false := by
    obtain ⟨before, after, sorted, _⟩ := pick_cons picked
    have member : card ∈ (state.me.hand.filter (!·.isLand)).mergeSort castsFirst := by
      simp [sorted]
    simpa using List.mem_filter.mp (List.mem_mergeSort.mp member)
  obtain ⟨left, within, pays, others⟩ := tapFor_pays (combined rest) card.cost.colored
    card.cost.generic state.me.untapped (by simpa [combined] using all)
  obtain ⟨listed, among, same⟩ := payments_complete within pays
  have legal : .cast card listed ∈ state.moves :=
    (state.cast_mem _ _).mpr ⟨held.1, held.2, among⟩
  have found : (state.moves.find? (castsNext state.view)).isSome :=
    List.find?_isSome.mpr ⟨_, legal, by
      simp only [castsNext, first, decide_true, Bool.true_and]
      exact List.isPerm_iff.mpr same⟩
  obtain ⟨move, next⟩ := Option.isSome_iff_exists.mp found
  have suits := List.find?_some next
  have member := List.mem_of_find?_eq_some next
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
  cases move with
  | land => simp [castsNext, first] at suits
  | endTurn => simp [castsNext, first] at suits
  | cast other tapped =>
    simp only [castsNext, first, Bool.and_eq_true, decide_eq_true_eq] at suits
    obtain ⟨rfl, perm⟩ := suits
    have perm := List.isPerm_iff.mp perm
    exact ⟨tapped, left, choice, member, (perm.append_right left).trans within,
      ⟨perm.length_eq.trans pays.1, pays.2.perm perm.symm⟩, others⟩

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast".
Why: after a cast there is still no land play to make, and the same creatures are still chosen.
-/
theorem casts_all (own : List Card) (cards : List Card) (state : State)
    (first : chosen state.view = cards)
    (unique : ∀ a ∈ state.me.hand, ∀ b ∈ state.me.hand, a.name = b.name → a = b)
    (fewer : state.me.untapped.length ≤ state.me.lands.length)
    (noLand : landMove own state.view state.moves = none) : Spec.Casts own state cards := by
  induction cards generalizing state with
  | nil => exact .done _
  | cons card rest ih =>
    obtain ⟨tapped, left, choice, legal, within, pays, others⟩ := strategy_casts first noLand
    obtain ⟨held, creature, _⟩ := (state.cast_mem _ _).mp legal
    have remaining := erased_perm within
    refine .cast choice rfl (ih _ ?_ ?_ ?_ ?_)
    · have picked : pick state.me.untapped []
          ((state.me.hand.filter (!·.isLand)).mergeSort castsFirst) = card :: rest := first
      obtain ⟨before, after, sorted, none, alone, same⟩ := pick_cons picked
      have smaller : ∀ cost, payable cost left = true → payable cost state.me.untapped = true := by
        intro cost can
        obtain ⟨enough, given⟩ := (payable_iff _ _).mp can
        refine (payable_iff _ _).mpr ⟨?_, (given.spare tapped).perm
          (List.perm_append_comm.trans within)⟩
        have := within.length_eq
        rw [List.length_append] at this
        omega
      have absent : card ∉ before := fun member => by
        rw [none card member] at alone
        cases alone
      have still : ∀ other ∈ before, payable (combined [other]) left = false :=
        fun other member => Bool.eq_false_iff.mpr fun can => by
          have := smaller _ can
          rw [none other member] at this
          cases this
      have skipped : ∀ (skip : List Card),
          (∀ other ∈ skip, payable (combined [other]) left = false) →
          pick left [] (skip ++ after) = pick left [] after := by
        intro skip
        induction skip with
        | nil => exact fun _ => rfl
        | cons other skip ih =>
          intro no
          rw [List.cons_append, pick, List.nil_append, ite_eq_right (by simp [no other (by simp)])]
          exact ih fun x member => no x (List.mem_cons_of_mem _ member)
      show pick (tapped.foldl List.erase state.me.untapped) []
        (((state.me.hand.erase card).filter (!·.isLand)).mergeSort castsFirst) = rest
      have unchanged : ∀ cards before, pick (tapped.foldl List.erase state.me.untapped) before cards
          = pick left before cards := by
        intro cards
        induction cards with
        | nil => exact fun _ => rfl
        | cons other cards ih =>
          intro before
          rw [pick, pick, payable_perm rfl .rfl remaining, ih, ih]
      rw [unchanged, sorted_erase held creature unique, sorted,
        List.erase_append_right _ absent, List.erase_cons_head, skipped before still, same]
      exact (pick_after within pays after [] (by simpa [← same] using others)).symm
    · exact fun a inA b inB =>
        unique a (List.mem_of_mem_erase inA) b (List.mem_of_mem_erase inB)
    · show (tapped.foldl List.erase state.me.untapped).length ≤ state.me.lands.length
      have := within.length_eq
      rw [List.length_append] at this
      rw [remaining.length_eq]
      omega
    · show landMove own (State.view { state with me := state.me.deploy card tapped })
        (State.moves { state with me := state.me.deploy card tapped }) = none
      unfold landMove at noLand ⊢
      split
      case isFalse => rfl
      case isTrue now =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at now
        have size := within.length_eq
        rw [List.length_append, pays.1] at size
        have kept : state.me.lands.length
            ≤ (tapped.foldl List.erase state.me.untapped).length := now.1
        rw [remaining.length_eq] at kept
        have free : card.cost.total = 0 := by omega
        have nothing : tapped = [] := List.length_eq_zero_iff.mp (pays.1.trans free)
        subst nothing
        have colorless : card.cost.colored = [] ∧ card.cost.generic = 0 := by
          simp only [Cost.total, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at free
          exact ⟨free.2, free.1⟩
        have split := (List.perm_cons_erase held).filter (!·.isLand)
        rw [List.filter_cons_of_pos (by simp [creature])] at split
        have same : payable (combined (state.me.hand.filter (!·.isLand))) state.me.untapped
            = payable (combined ((state.me.hand.erase card).filter (!·.isLand)))
                state.me.untapped := by
          refine payable_perm ?_ ?_ .rfl
          · simpa [combined, colorless.2] using (split.map (·.cost.generic)).sum_nat
          · simpa [combined, colorless.1] using
              split.flatMap_right (fun c : Card => c.cost.colored)
        have before : (decide (state.view.lands.length ≤ state.view.untapped.length)
            && wanted own state.view) = true := by
          have wants : wanted own state.view = true := by
            have after := now.2
            simp only [wanted] at after ⊢
            exact same ▸ after
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨now.1, wants⟩
        rw [ite_eq_left before, List.head?_eq_none_iff] at noLand
        rw [List.head?_eq_none_iff]
        have empty := List.length_eq_zero_iff.mpr noLand
        rw [List.length_mergeSort, List.length_eq_zero_iff, List.filter_eq_nil_iff] at empty
        apply List.length_eq_zero_iff.mp
        rw [List.length_mergeSort, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro move member lands
        cases move with
        | cast => cases lands
        | endTurn => cases lands
        | land land =>
          refine empty (.land land) ?_ rfl
          have legal := State.legal_land member
          have inHand : land ∈ state.me.hand := List.mem_of_mem_erase legal.2
          have isLand : land.isLand = true := by
            cases played : state.landPlayed <;> simp [State.moves, played] at member <;>
              exact member.2
          have unplayed : state.landPlayed = false := legal.1
          simp [State.moves, unplayed, inHand, isLand]

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast: no payment of its leaves a later
one unpayable".
Why: the strategy chooses creatures by what can be paid together, so tapping must not undo that.
-/
theorem mana_1_3 : Spec.MANA_1_3 := by
  intro own state unique fewer noLand
  refine casts_all own _ state rfl unique fewer ?_
  cases land : landMove own state.view state.moves with
  | none => rfl
  | some move =>
    obtain ⟨made, card, rfl⟩ := strategy_land state.some_move land
    exact absurd made (noLand card)

/-- Spec: TURN-1.1, "ending a turn raises the turn number by one; no other move changes it".
Why: the number is what a player sees of how long the game has run. -/
theorem turn_1_1 : Spec.TURN_1_1 := by
  intro state next move moved
  cases move with
  | endTurn => exact (State.endTurn_draws moved).2.1
  | land => exact (State.played_keeps (by nofun) moved).2.1
  | cast => exact (State.played_keeps (by nofun) moved).2.1

/-- Spec: TURN-2.1, "no move raises a life total".
Why: with it, damage once dealt stays dealt. -/
theorem turn_2_1 : Spec.TURN_2_1 := by
  intro state next move moved
  have played : move ≠ .endTurn → next.me.life ≤ state.me.life ∧ next.them.life ≤ state.them.life := by
    intro plays
    obtain ⟨_, _, life, _, _, them⟩ := State.played_keeps plays moved
    exact ⟨Nat.le_of_eq life, them ▸ Nat.le_refl _⟩
  cases move with
  | endTurn =>
    obtain ⟨_, _, drawn, hurt, _⟩ := State.endTurn_draws moved
    refine ⟨?_, hurt⟩
    cases front : state.them.library.cards with
    | nil => simp [state.them.untap.draw_nil front] at drawn
    | cons card rest =>
      rw [state.them.untap.draw_cons card rest front] at drawn
      rw [← Option.some.inj drawn]
      exact Nat.le_refl _
  | land => exact played (by nofun)
  | cast => exact played (by nofun)

/-- Spec: TURN-3.1, "playing a card adds no card to a hand".
Why: a play that returned a card could be repeated for ever. -/
theorem turn_3_1 : Spec.TURN_3_1 := by
  intro state next move plays moved
  obtain ⟨_, _, _, _, hand, them⟩ := State.played_keeps plays moved
  exact ⟨hand, congrArg Player.hand them⟩

/-- Spec: TURN-4.1, "after a land is played, no land play is legal until the turn ends".
Why: a second land a turn would be another game. -/
theorem turn_4_1 : Spec.TURN_4_1 := by
  intro state next later card played turn other
  have stays : later.landPlayed = true := by
    induction turn with
    | now =>
      cases played
      rfl
    | @after mid later move _ _ plays moved ih =>
      cases move with
      | endTurn => exact absurd rfl plays
      | land =>
        cases moved
        rfl
      | cast =>
        cases moved
        exact ih
  intro legal
  rw [(State.legal_land legal).1] at stays
  cases stays

/-- Spec: TURN-5.1, "every play takes a card from the mover's hand".
Why: with it a turn cannot go on for ever. -/
theorem turn_5_1 : Spec.TURN_5_1 := by
  intro state move card legal plays
  obtain ⟨next, applied, hand, _⟩ := State.play_takes legal plays
  exact ⟨next, applied, hand⟩

/-- Spec: TURN-6.1, "a legal play is of a card the mover holds".
Why: a strategy can only choose a legal move, so it cannot play what it does not hold. -/
theorem turn_6_1 : Spec.TURN_6_1 := by
  intro state move card legal plays
  cases move with
  | endTurn => cases plays
  | land =>
    cases plays
    exact (State.legal_land legal).2
  | cast =>
    cases plays
    exact ((state.cast_mem _ _).mp legal).1

/-- Spec: TURN-6.2, "a creature held may be cast with exactly the sets of untapped lands that pay
its cost".
Why: the rules leave the choice to the player, so no paying set may be missing, and no other set
may pass. -/
theorem turn_6_2 : Spec.TURN_6_2 := by
  intro state card tapped held creature
  constructor
  · rintro ⟨listed, legal, same⟩
    obtain ⟨⟨left, within⟩, length, given⟩ := mem_payments ((state.cast_mem _ _).mp legal).2.2
    exact ⟨⟨left, (same.symm.append_right left).trans within⟩,
      same.length_eq.symm.trans length, given.perm same⟩
  · rintro ⟨⟨left, within⟩, pays⟩
    obtain ⟨listed, among, same⟩ := payments_complete within pays
    exact ⟨listed, (state.cast_mem _ _).mpr ⟨held, creature, among⟩, same⟩

end Mtg
