import Mtg.Invariant
import Mtg.ManaLemmas
import Mtg.CheckLemmas

/-! The proofs of the statements in `Mtg/Spec.lean`, each under its clause's name. Checked by
Lean; nothing here needs review. -/

namespace Mtg

open TurnGame

/-- Spec: chapter 6, "activated abilities".
Why: a legal activation can be done: `apply` never leaves the state as it was for want of a way
to pay. -/
theorem State.activate_some {state : State} {number : Nat} {ability : Ability}
    {spent : List Color} {target : Option Target}
    (legal : .activate number ability spent target ∈ state.moves) :
    ∃ permanent used, lookup (state.player state.acting).battlefield number = some permanent ∧
      useAbility (state.player state.acting).battlefield (state.player state.acting).pool number
        ability spent = some used := by
  obtain ⟨_, used_⟩ := State.activate_mem legal
  obtain ⟨permanent, _, paid, _, found, _, among, same, _⟩ := State.uses_shape used_
  cases same
  obtain ⟨way, chosen⟩ : ∃ way, (pay ability.cost (some permanent)
      (state.player state.acting).pool).find? (·.spent = paid.spent) = some way :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨paid, among, decide_eq_true rfl⟩)
  cases some : useAbility (state.player state.acting).battlefield
      (state.player state.acting).pool number ability paid.spent with
  | some used => exact ⟨permanent, used, found, rfl⟩
  | none =>
    unfold useAbility at some
    simp only [found, Option.bind_eq_bind, Option.bind_some] at some
    rw [chosen] at some
    cases way.source.isNone <;> cases source : way.source <;> simp [source] at some

/-! ## Draws, turns and games -/

/-- Spec: DECK-1.1, "a draw takes one card from the library and no other".
Why: a draw that lost or copied a card would change every later draw, and so the win rate. -/
theorem deck_1_1 : Spec.DECK_1_1 := by
  intro player card rest front
  refine ⟨_, player.draw_cons card rest front, fun other => ?_⟩
  show player.library.cards.count other = rest.count other + if card = other then 1 else 0
  rw [front]
  simp [List.count_cons]

/-- Spec: DECK-1.2, "the card drawn joins the drawer's hand, and the draw changes nothing else".
Why: DECK-1.1 covers the library; this covers where the card goes. -/
theorem deck_1_2 : Spec.DECK_1_2 := Player.draw_cons

/-- Spec: chapter 6, "moves".
Why: what every move does: it stays in the step, or ends it from a state no different in what
the clauses count. -/
theorem State.apply_cases {state next : State} {move : Move}
    (moved : state.apply move = .next next) :
    Within state next move.landed (move ∈ state.moves) ∨
      ∃ before, Within state before 0 (move ∈ state.moves) ∧ before.stack = state.stack ∧
        Spec.following before = Spec.following state ∧ Advanced before next ∧ move.landed = 0 ∧
        (move = .pass ∨ move = .done ∨ ∃ card, move = .discard card) ∧
        (move = .pass → before = state) := by
  rcases State.apply_step moved with within | ⟨before, advanced, from_⟩
  · exact .inl within
  refine .inr ⟨before, ?_⟩
  have advanced := State.advance_advanced advanced
  rcases from_ with ⟨rfl, kind⟩ | ⟨⟨card, rfl⟩, within, stack, follows⟩
  · refine ⟨.of_kept rfl rfl rfl rfl fun _ => .refl _, rfl, rfl, advanced, ?_, ?_, fun _ => rfl⟩
    · rcases kind with rfl | rfl <;> rfl
    · rcases kind with same | same
      · exact .inl same
      · exact .inr (.inl same)
  · exact ⟨within, stack, follows, advanced, rfl, .inr (.inr ⟨card, rfl⟩), nofun⟩

/-- Spec: GAME-1.1, "after a turn that does not end the game, the other player moves".
Why: a player taking two turns in a row would be another game. -/
theorem game_1_1 : Spec.GAME_1_1 := by
  intro state next move moved
  rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _⟩
  · exact ⟨fun _ => within.active, fun differs => absurd within.turn differs⟩
  rcases advanced.turn with ⟨turn, active, _⟩ | ⟨turn, active, acting, _⟩
  · exact ⟨fun _ => active.trans within.active,
      fun differs => absurd (turn.trans within.turn) differs⟩
  · refine ⟨fun same => ?_, fun _ => ⟨by rw [active, within.active], acting⟩⟩
    have := within.turn
    omega

/-- Spec: GAME-1.2, "no turn after the first is a first turn".
Why: a later turn that drew nothing would never run a library out. -/
theorem game_1_2 : Spec.GAME_1_2 := by
  intro state next move moved upkeep draw later
  rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _⟩
  · rw [within.phase, upkeep] at draw
    cases draw
  obtain ⟨card, library, _⟩ := advanced.drawn (within.phase.trans upkeep) draw
    (within.turn ▸ later)
  rw [within.active, within.library] at library
  exact ⟨card, library⟩

/-- Spec: GAME-1.3, "the first turn takes no card from a library".
Why: the player who opens would otherwise have a card too many. -/
theorem game_1_3 : Spec.GAME_1_3 := by
  constructor
  · intro first mine theirs
    cases first <;> exact ⟨rfl, rfl, rfl⟩
  intro state next move moved early side
  rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _⟩
  · exact within.library side
  rw [advanced.library (by rwa [within.phase, within.turn]), within.library]

/-- Spec: GAME-1.4, "every later turn takes the front card of the mover's library".
Why: which card is drawn decides games. -/
theorem game_1_4 : Spec.GAME_1_4 := by
  intro state next card rest moved upkeep draw later front
  rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _, _, same⟩
  · rw [within.phase, upkeep] at draw
    cases draw
  obtain rfl := same rfl
  obtain ⟨drawn, library, hand⟩ := advanced.drawn upkeep draw later
  rw [front] at library
  cases library
  exact ⟨rfl, hand⟩

/-- Spec: GAME-2.1, "a player who must draw from an empty library loses at once".
Why: it is how a game of libraries ends. -/
theorem game_2_1 : Spec.GAME_2_1 := by
  intro state upkeep later priority stack empty
  have drawing : ¬state.turn ≤ 1 := Nat.not_le.mpr later
  have none : ((state.enter .draw).player (state.enter .draw).active).draw = none := by
    refine Player.draw_nil _ ?_
    rw [State.enter_player]
    exact empty
  have turn : ¬(state.enter .draw).turn ≤ 1 := drawing
  show state.pass = .won state.active.other
  simp only [State.pass, priority, stack, State.advance, upkeep, State.following, State.begin,
    reduceCtorEq, ↓reduceIte, turn, none]
  rfl

/-- Spec: PLAY-1.1, "each step of a game applies one of the legal moves of its state".
Why: a strategy must not be able to win by a move the rules do not allow. -/
theorem play_1_1 : Spec.PLAY_1_1 := by
  intro State Move View Event game strategies state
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
  intro State Move View Event game strategies state
  fun_induction game.play strategies state with
  | case1 _ _ moved => exact .won moved
  | case2 _ _ moved ih => exact .next moved ih

/-- Spec: GAME-3.1, "playing turn after turn reaches a winner, the one the program reports".
Why: PLAY-2.2 for this game, whatever the strategies, the program's among them. -/
theorem game_3_1 : Spec.GAME_3_1 := play_2_2 _ _ _ _ creatureGame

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

/-! ## What a player knows -/

/-- The state as far as a view tells it: nothing of the libraries, the opponent's hand or the
number of the next permanent. -/
noncomputable def View.state (view : View) : State :=
  let me : Player := ⟨view.life, view.hand, view.battlefield, view.pool, view.allowance,
    view.landsPlayed, .ofList [], view.graveyard⟩
  let them : Player := ⟨view.theirLife, [], view.theirBattlefield, view.theirPool, 0, 0,
    .ofList [], view.theirGraveyard⟩
  { turn := view.turn, phase := view.phase, active := view.active, acting := view.side
    stage := view.stage, stack := view.stack, attackers := view.attackers, blocks := view.blocks
    assigned := view.assigned, number := 0
    a := match view.side with | .a => me | .b => them
    b := match view.side with | .a => them | .b => me }

/-- Spec: PLAY-3.1, "what a player sees".
Why: the legal moves are a matter of what the view tells and nothing else. -/
theorem State.moves_view (state : State) : state.moves = state.view.state.moves := by
  obtain ⟨turn, phase, active, acting, stage, stack, attackers, blocks, assigned, number, a,
    b⟩ := state
  cases acting <;> cases active <;> rfl

/-- Spec: PLAY-3.1, "what a player sees does not change with the order of either library or the
cards the opponent holds, as many".
Why: a strategy is given the view and the legal moves alone, so if neither changes, no strategy
can act on what is hidden. -/
theorem play_3_1 : Spec.PLAY_3_1 := by
  intro state mine theirs hidden own their many other
  have view : other.view = state.view := by
    obtain ⟨turn, phase, active, acting, stage, stack, attackers, blocks, assigned, number, a,
      b⟩ := state
    cases acting <;>
      simp only [State.player, Side.other] at own their many <;>
      simp only [other, State.view, State.update, State.player, Side.other, Library.ofList,
        a.library.sized, b.library.sized, own, their, List.map_const', many]
  refine ⟨view, ?_⟩
  show other.moves = state.moves
  rw [State.moves_view other, State.moves_view state]
  exact congrArg (fun view => view.state.moves) view

/-- Spec: PLAY-3.2, "two games that agree on what a player knows give the same choice".
Why: a strategy that saw the opponent's deck, hand or the order of a library would report win
rates no player could get. -/
theorem play_3_2 : Spec.PLAY_3_2 := by
  intro deckA deckB otherA otherB state other same
  simp only [Spec.knowledge, Spec.Knowledge.mk.injEq] at same
  obtain ⟨mover, deck, turn, phase, active, stage, stack, attackers, blocks, assigned, life,
    hand, battlefield, pool, allowance, landsPlayed, graveyard, librarySize, theirLife,
    theirBattlefield, theirPool, theirGraveyard, theirHand, theirLibrarySize⟩ := same
  have hidden : ∀ hand : List Card,
      (hand.map fun _ => HandCard.unknown) = List.replicate hand.length .unknown :=
    fun _ => List.map_const' ..
  have view : state.view = other.view := by
    simp only [State.view, (state.player state.acting).library.sized,
      (state.player state.acting.other).library.sized,
      (other.player other.acting).library.sized,
      (other.player other.acting.other).library.sized, hidden]
    rw [mover] at life hand battlefield pool allowance landsPlayed graveyard librarySize
    rw [mover] at theirLife theirBattlefield theirPool theirGraveyard theirHand theirLibrarySize
    simp only [mover, turn, phase, active, stage, stack, attackers, blocks, assigned, life, hand,
      battlefield, pool, allowance, landsPlayed, graveyard, librarySize, theirLife,
      theirBattlefield, theirPool, theirGraveyard, theirHand, theirLibrarySize]
  have moves : state.moves = other.moves := by
    rw [State.moves_view state, State.moves_view other, view]
  have strategy : strategies deckA deckB state.acting
      = strategies otherA otherB other.acting := by
    rw [← mover]
    cases side : state.acting <;> rw [← mover, side] at deck <;>
      simp only [strategies, spellsOf, deck]
  have chooses : ∀ (strategy : Strategy View Move) (view : View) (first second : List Move)
      (some : first ≠ []) (also : second ≠ []), first = second →
      (strategy view first some).val = (strategy view second also).val := by
    intro strategy view first second some also same
    subst same
    rfl
  show (strategies deckA deckB state.acting state.view state.moves state.some_move).val
    = (strategies otherA otherB other.acting other.view other.moves other.some_move).val
  rw [strategy, view]
  exact chooses _ _ _ _ _ _ moves

/-- Spec: SAMPLE-1.1, "in a run of any length, entry n is the winner of game n".
Why: asking for more games must extend the sample, never change games already in it. -/
theorem sample_1_1 : Spec.SAMPLE_1_1 := by
  intro deckA deckB seed games number played
  simp [winners, played]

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

/-- Spec: SAMPLE-1.2, "the order a deck's entries are written in changes nothing".
Why: two ways of writing one deck must give the same estimate. -/
theorem sample_1_2 : Spec.SAMPLE_1_2 := fun catalog _ _ => Deck.ofTexts?_perm catalog

/-! ## The card file -/

/-- Spec: CARDS-1, "card names in a catalog are non-empty".
Why: CARDS-1.1 needs it of each card that is read. -/
theorem Card.named {data : Data} {card : Card} (read : Card.ofData? data = some card) :
    card.name ≠ "" := by
  unfold Card.ofData? at read
  simp only [Option.bind_eq_bind] at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨name, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, guarded, read⟩ := Option.bind_eq_some_iff.mp read
  have kept : name ≠ "" := by
    simp only [guard, failure] at guarded
    split at guarded
    · rename_i both
      exact both.1
    · cases guarded
  have same : card.name = name := by
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨kind, _, read⟩ := Option.bind_eq_some_iff.mp read
    iterate 3 obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    all_goals
      iterate 7 obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
      cases kind <;> dsimp only at read
    all_goals
      first
        | (cases read; rfl)
        | (simp only [Option.bind_eq_some_iff] at read
           obtain ⟨_, _, read⟩ := read
           first
             | (cases read; rfl)
             | (obtain ⟨_, _, _, _, _, _, _, _, read⟩ := read; cases read; rfl))
  exact same ▸ kept

/-- Spec: CARDS-1.1.
Why: every card of an accepted file was read from one of its tables. -/
theorem source_of_mapM {α β : Type} (f : α → Option β) {inputs : List α}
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
  intro data catalog accepted
  unfold Catalog.ofData? at accepted
  simp only [guard, failure, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, items, _, cards, read, _, unique, sorted⟩ := accepted
  have distinct : (cards.map (·.name)).Nodup := by
    by_cases h : (cards.map (·.name)).Nodup
    · exact h
    · simp [h] at unique
  cases sorted
  have perm := List.mergeSort_perm cards Card.le
  refine ⟨fun card member => ?_, (perm.map _).nodup_iff.mpr distinct⟩
  obtain ⟨item, parsed⟩ := source_of_mapM Card.ofData? read card (perm.mem_iff.mp member)
  exact Card.named parsed

/-- Spec: CARDS-2.1, "reordering a card file's cards, abilities, cost items or keys changes
nothing".
Why: two ways of writing one file must play the same games. -/
theorem cards_2_1 : Spec.CARDS_2_1 := by
  intro first second same
  have refl : ∀ (key : String) (v : Data),
      (if key = "card" then Spec.AnyOrder Spec.SameCard else Eq) v v := by
    intro key v
    split
    · exact .inl rfl
    · rfl
  refine bind_rel (Spec.Keys.entries refl same _) fun x y fields => ?_
  have cards : Option.Rel List.Perm
      ((fieldOr x "card" (.list [])).list?.bind (·.mapM Card.ofData?))
      ((fieldOr y "card" (.list [])).list?.bind (·.mapM Card.ofData?)) := by
    have related := fields.field "card"
    simp only [↓reduceIte] at related
    unfold fieldOr
    revert related
    generalize field? x "card" = left
    generalize field? y "card" = right
    intro related
    cases related with
    | none => exact .some .nil
    | some alike => exact AnyOrder.read (fun _ _ h => Card.ofData?_same h) alike
  have assoc : ∀ (items : Option (List Data)) (rest : List Card → Option (List Card)),
      (items.bind fun l => (l.mapM Card.ofData?).bind rest)
        = (items.bind (·.mapM Card.ofData?)).bind rest := by
    intro items rest
    cases items <;> rfl
  simp only [Option.bind_eq_bind, assoc]
  refine bind_rel cards fun a b perm => ?_
  have names : (a.map (·.name)).Nodup ↔ (b.map (·.name)).Nodup := (perm.map _).nodup_iff
  by_cases distinct : (a.map (·.name)).Nodup
  · have sorted : a.mergeSort Card.le = b.mergeSort Card.le := by
      refine sorted_same_of_perm Card.le_total Card.le_trans (fun one inA two inB up down => ?_)
        perm
      exact same_of_name distinct inA (perm.mem_iff.mpr inB)
        (Card.le_antisymm_name one two up down)
    simp [distinct, names.mp distinct, sorted]
  · simp [distinct, mt names.mpr distinct, guard, failure]

/-- Spec: CARDS-3.1, "reordering the colour letters in a line changes nothing".
Why: a cost or a colour is a matter of which letters and how many. -/
theorem cards_3_1 : Spec.CARDS_3_1 := by
  intro number letters others digits none perm
  exact ⟨ManaCost.parse?_perm digits none perm, letters_read perm⟩

/-! ## The deal and the zones -/

/-- Spec: DECK-2.1, "each player's hand and library together hold each card as often as their
deck".
Why: a deal that lost or copied a card would play another deck. -/
theorem deck_2_1 : Spec.DECK_2_1 := by
  intro deckA deckB seed number state deck order
  refine ⟨rfl, rfl, fun side => ?_⟩
  have dealt : ∀ side, ((Player.deal (library deckA deckB seed number side)).hand
      ++ (Player.deal (library deckA deckB seed number side)).library.cards).Perm
      (deck side).cards := by
    intro side
    simp only [Player.deal, Library.ofList, List.take_append_drop]
    cases side <;> exact SeededShuffle.shuffle_perm ..
  have same : state.player side = .deal (library deckA deckB seed number side) := by
    simp only [state, opening, State.start]
    cases opener number <;> cases side <;> rfl
  rw [same]
  exact ⟨rfl, rfl, dealt side⟩

/-- Spec: DECK-3.1, "each player's library, hand, spells on the stack, permanents and graveyard
together hold each card as often as their deck, throughout".
Why: a move that lost or copied a card would play another deck. -/
theorem deck_3_1 : Spec.DECK_3_1 := by
  intro deckA deckB seed number state reached deck side
  induction reached with
  | start =>
    have dealt := ((deck_2_1 deckA deckB seed number).2.2 side).2.2
    have nothing : Spec.held (opening deckA deckB seed number) side
        = ((opening deckA deckB seed number).player side).library.cards
          ++ ((opening deckA deckB seed number).player side).hand := by
      have empty : ((opening deckA deckB seed number).player side).graveyard = [] ∧
          ((opening deckA deckB seed number).player side).battlefield = [] := by
        cases side <;> exact ⟨rfl, rfl⟩
      simp only [Spec.held, empty.1, empty.2, List.append_nil, List.map_nil]
      exact List.append_nil _
    rw [nothing]
    exact List.perm_append_comm.trans dealt
  | move _ legal moved ih =>
    refine .trans ?_ ih
    rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _⟩
    · exact within.held legal side
    refine .trans ?_ (within.held legal side)
    rw [held_eq, held_eq, advanced.stack]
    exact (advanced.cards side).append_right _

/-! ## Mana -/

/-- Spec: chapter 6, "legal moves".
Why: what a legal cast takes from the pool is one of the ways of paying its cost. -/
theorem State.cast_spends {state : State} {card : Card} {spent : List Color}
    {target : Option Target} (legal : .cast card spent target ∈ state.moves) :
    spent ∈ spends (state.castCost card target) (state.player state.acting).pool := by
  obtain ⟨_, _, _, casting⟩ := State.cast_mem legal
  obtain ⟨_, _, same, spending, _⟩ := State.casts_shape casting
  cases same
  exact spending

/-- Spec: MANA-1.1, "a legal cast spends from the pool as much mana as the cost's total".
Why: a cheaper payment would let a player cast what they cannot afford. -/
theorem mana_1_1 : Spec.MANA_1_1 := by
  intro state card spent target legal
  obtain ⟨within, length, _⟩ := mem_spends_sound (State.cast_spends legal)
  exact ⟨length, within⟩

/-- Spec: MANA-1.2, "each colour letter of the cost is paid with its own mana of that colour from
the pool".
Why: the right amount of mana of the wrong colours must not pay. -/
theorem mana_1_2 : Spec.MANA_1_2 := fun _ _ _ _ legal =>
  (mem_spends_sound (State.cast_spends legal)).2.2

/-- Spec: MANA-1.3, "every creature the strategy chooses is cast: no mana it makes for one leaves
a later one unpayable".
Why: the strategy chooses creatures by what can be paid together, so making mana must not undo
that. -/
theorem mana_1_3 : Spec.MANA_1_3 := by
  intro own state next inert
  have ready : Ready state := ⟨next.phase, next.own, next.priority, next.stack, next.alive,
    next.settled, next.single, next.names, next.distinct, next.numbered, next.sturdy, inert, next.harmless⟩
  rw [← ready.chosen_eq]
  have drained := next.pool
  clear next inert
  -- With the first creature's lands played or not needed, mana is made and the rest follow.
  have cast : ∀ (cards : List Card) (state : State), Ready state →
      chosen .nothing state.view = cards →
      payable (combined cards) (state.player state.acting).pool
        (offers (sources (state.player state.acting).battlefield)) = true →
      Spec.Casts own state cards := by
    intro cards
    induction cards with
    | nil => exact fun state _ _ _ => .done _
    | cons card rest ih => exact fun state => makes_and_casts ih state
  generalize same : chosen .nothing state.view = cards
  cases cards with
  | nil => exact .done _
  | cons card rest =>
    have together : counts state.view (sources state.view.battlefield)
        (combined (card :: rest)) = true := by
      have all := pick_payable (counts state.view (sources state.view.battlefield)) []
        ((creatureCards state.view).mergeSort castsFirst)
        (counts_now (payable_nothing _ _))
      rwa [← ready.chosen_eq, same, List.nil_append] at all
    obtain ⟨now, onward, ready', first, affords⟩ :=
      lands_first (own := own) ready same drained together
    exact onward _ (cast _ now ready' first affords)

/-- Spec: MANA-2.1, "the mana a cast does not spend stays in the pool, and a cast taps nothing".
Why: ties the spending of the clauses above to what casting does. -/
theorem mana_2_1 : Spec.MANA_2_1 := by
  intro state next card spent target settled legal cast
  obtain ⟨⟨left, within⟩, _⟩ := mem_spends_sound (State.cast_spends legal)
  obtain ⟨_, _, rfl, _⟩ := State.granted cast
  have swept : ∀ side : Side, ∀ player : Player, player.battlefield
        = (state.player side).battlefield → player.sweep.battlefield = player.battlefield := by
    intro side player same
    refine List.filter_eq_self.mpr fun permanent member => ?_
    have : permanent ∈ Spec.permanents state := by
      rw [same] at member
      cases side
      · exact List.mem_append_left _ member
      · exact List.mem_append_right _ member
    simp [settled permanent this]
  refine ⟨?_, fun side => ?_, ?_⟩
  · have pooled := ((erased_perm within).append_left spent).trans within
    cases acting : state.acting <;> rw [acting] at pooled <;>
      simpa [State.both, State.update, State.player, Player.sweep, acting] using pooled
  · cases side <;> cases acting : state.acting <;>
      first | exact swept .a _ rfl | exact swept .b _ rfl
  · cases acting : state.acting <;>
      simp [State.both, State.update, State.player, Side.other, Player.sweep, acting]

/-- Spec: MANA-3.1, "the pool is empty after the step or phase changes".
Why: mana carried over would pay for what it was not made for. -/
theorem mana_3_1 : Spec.MANA_3_1 := by
  intro state next move moved changed
  rcases State.apply_cases moved with within | ⟨before, _, _, _, advanced, _⟩
  · exact absurd within.phase changed
  exact ⟨advanced.pool .a, advanced.pool .b⟩

/-- Spec: MANA-4.1, "an ability is legal only when every part of its cost can be paid; activating
it pays exactly those parts".
Why: it holds of any cost list, so a later card's ability is paid by the same rule. -/
theorem pay_parts (cost : Cost) (permanent : Permanent) (pool : List Color) (paid : Paid)
    (member : paid ∈ pay cost (some permanent) pool) :
    (.tap ∈ cost → permanent.canTap = true ∧ cost.count .tap = 1) ∧
      (.sacrifice ∈ cost → cost.count .sacrifice = 1) ∧
      paid.source = (if .sacrifice ∈ cost then none
        else if .tap ∈ cost then some { permanent with tapped := true } else some permanent) ∧
      (paid.spent ++ paid.pool).Perm pool ∧
      paid.spent.length = (Cost.mana cost).total ∧
      ∀ color, (Cost.mana cost).colored.count color ≤ paid.spent.count color := by
  obtain ⟨taken, all, pooled, size, colors, tapping, sacrificing, source⟩ :=
    payFrom_parts _ _ _ member
  rw [List.nil_append] at all
  subst all
  refine ⟨fun tapped => ?_, fun sacrificed => (sacrificing sacrificed).2, source, pooled, size,
    colors⟩
  obtain ⟨⟨other, same, ready⟩, once⟩ := tapping tapped
  cases same
  exact ⟨ready, once⟩

/-- Spec: chapter 6, "resolve".
Why: resolving an object adds no mana to a pool, unless it has an effect that does. -/
theorem State.resolve_pool (state : State) (object : Object) (side : Side)
    (quiet : object.mana = []) :
    ((state.resolve object).player side).pool.length = (state.player side).pool.length := by
  have updated : ∀ (from_ : State) (controller : Side) (change : Player → Player),
      (∀ player, (change player).pool = player.pool) →
      ((from_.update controller change).player side).pool = (from_.player side).pool := by
    intro from_ controller change keeps
    rw [State.update_player]
    split
    · rename_i mine
      rw [keeps, ← mine]
    · rfl
  have tried : ∀ controller (traits : List Keyword) (effects : List Effect) target,
      effects.flatMap Effect.adds = [] →
      ((state.attempt controller traits effects target).player side).pool.length
        = (state.player side).pool.length := by
    intro controller traits effects target silent
    refine State.attempt_induct
      (fun after => (after.player side).pool.length = (state.player side).pool.length)
      controller traits ?_ state effects target ?_ rfl
    · intro s effect target _ same
      rw [((State.affect_kept _ _ effect target).2.2.2.2 side).pool]
      cases controller <;> cases side <;> exact same
    · intro s colors among same
      have none : colors = [] := List.flatMap_eq_nil_iff.mp silent _ among
      rw [State.update_player]
      split
      · rename_i mine
        rw [← mine, none]
        exact (sorted_same _).length_eq.trans same
      · exact same
  unfold State.resolve
  cases object with
  | ability controller source effects target => exact tried _ _ _ _ quiet
  | spell controller card target =>
    simp only
    split
    · have := updated state controller (fun player => player.enter state.number card)
        fun _ => rfl
      cases side <;> exact congrArg List.length this
    · refine (congrArg List.length (updated _ controller (fun player => { player with
        graveyard := player.graveyard ++ [card] }) fun _ => rfl)).trans ?_
      exact tried _ _ _ _ quiet

/-- Spec: MANA-4, "mana is made only by paying an ability's cost".
Why: a move that is no mana ability's use leaves no pool larger. -/
theorem State.pool_shrinks {state next : State} {move : Move}
    (moved : state.apply move = .next next)
    (other : ∀ number ability spent target, move = .activate number ability spent target →
      ability.isMana = false)
    (quiet : move = .pass → ∀ object rest, state.stack = object :: rest → object.mana = [])
    (side : Side) :
    (next.player side).pool.length ≤ (state.player side).pool.length := by
  have stays : ∀ {before : State} {to : Side} {passed : Bool},
      (before.player side).pool.length ≤ (state.player side).pool.length →
      before.grant to passed = .next next →
      (next.player side).pool.length ≤ (state.player side).pool.length := by
    intro before to passed less done
    obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next done
    rw [players]
    exact less
  have ended : ∀ {before : State}, before.advance = .next next →
      (next.player side).pool.length ≤ (state.player side).pool.length := by
    intro before done
    rw [(State.advance_advanced done).pool side]
    exact Nat.zero_le _
  have dealt : ∀ {before : State} {to : Side} {passed : Bool},
      (before.player side).pool = (state.player side).pool →
      before.deal.grant to passed = .next next →
      (next.player side).pool.length ≤ (state.player side).pool.length := by
    intro before to passed same done
    refine stays (Nat.le_of_eq ?_) done
    rw [((State.deal_next before).2.2.2.2.2.2.2 side).pool, same]
  have here : (state.player side).pool.length ≤ (state.player side).pool.length := Nat.le_refl _
  have updated : ∀ (change : Player → Player),
      (∀ player, (change player).pool.length ≤ player.pool.length) →
      ((state.update state.acting change).player side).pool.length
        ≤ (state.player side).pool.length := by
    intro change less
    rw [State.update_player]
    split
    · rename_i mine
      rw [mine]
      exact less _
    · exact here
  cases move with
  | land card =>
    refine stays ?_ moved
    have := updated (fun player => { player.enter state.number card with
      hand := player.hand.erase card
      landsPlayed := player.landsPlayed + 1 }) fun _ => Nat.le_refl _
    cases side <;> exact this
  | cast card spent target =>
    refine stays ?_ moved
    have fewer : ∀ spent pool : List Color, (spent.foldl List.erase pool).length ≤ pool.length := by
      intro spent
      induction spent with
      | nil => exact fun _ => Nat.le_refl _
      | cons color spent ih => exact fun pool => Nat.le_trans (ih _) List.length_erase_le
    have := updated (fun player => { player with
      hand := player.hand.erase card
      pool := spent.foldl List.erase player.pool }) fun player => fewer _ _
    cases side <;> exact this
  | activate number ability spent target =>
    have silent := other number ability spent target rfl
    simp only [State.apply] at moved
    split at moved
    case h_2 =>
      cases moved
      exact here
    rename_i permanent used found done
    refine stays ?_ moved
    obtain ⟨_, _, _, paid, _, _, among, _, pooled, _⟩ := useAbility_some done
    have shorter : used.pool.length ≤ (state.player state.acting).pool.length := by
      have same : used.pool = paid.pool := by
        rw [pooled, silent]
        rfl
      have := (pay_parts _ _ _ _ among).2.2.2.1.length_eq
      rw [List.length_append] at this
      rw [same]
      omega
    have : ((state.update state.acting fun player => { player with
          battlefield := used.battlefield
          graveyard := player.graveyard ++ used.buried
          pool := used.pool }).player side).pool.length ≤ (state.player side).pool.length := by
      rw [State.update_player]
      split
      · rename_i mine
        rw [mine]
        exact shorter
      · exact here
    simp only [silent, Bool.false_eq_true, ↓reduceIte]
    cases side <;> exact this
  | pass =>
    simp only [State.apply, State.pass] at moved
    split at moved
    · exact stays here moved
    · split at moved
      · rename_i top rest stacked
        refine stays (Nat.le_of_eq ?_) moved
        rw [State.resolve_pool _ _ _ (quiet rfl top rest stacked)]
        cases side <;> rfl
      · exact ended moved
    · cases moved
      exact here
  | attack number =>
    cases moved
    have := updated (·.change number Permanent.onAttack) fun _ => Nat.le_refl _
    cases side <;> exact this
  | block blocker attacker =>
    cases moved
    cases side <;> exact here
  | done =>
    simp only [State.apply] at moved
    cases now : state.stage <;> rw [now] at moved <;> simp only at moved
    case attacking => exact stays here moved
    case blocking => exact stays here moved
    case dividing => exact dealt rfl moved
    case discarding => exact ended moved
    case keeping => exact ended moved
    case priority =>
      cases moved
      exact here
  | keep number =>
    simp only [State.apply] at moved
    split at moved
    · refine stays ?_ moved
      have := updated (·.keep number) fun player => by
        rw [(Kept.keep player number).pool]
        exact Nat.le_refl _
      cases side <;> exact this
    · cases moved
      exact here
  | assign blocker =>
    simp only [State.apply] at moved
    split at moved
    · exact dealt (by cases side <;> rfl) moved
    · cases moved
      cases side <;> exact here
  | discard card =>
    simp only [State.apply] at moved
    split at moved
    · cases moved
      exact updated _ fun _ => Nat.le_refl _
    · exact ended moved

/-- Spec: chapter 7, "several effects".
Why: a list has a target exactly when one of its effects needs one. -/
theorem State.aims_none (state : State) {effects : List Effect} {target : Option Target}
    (aimed : target ∈ state.aims effects) : target = none ↔ manaOnly effects = true := by
  have silent : manaOnly effects = true ↔ effects.filter Effect.targeted = [] := by
    simp [manaOnly, List.filter_eq_nil_iff]
  rw [silent]
  unfold State.aims at aimed
  split at aimed <;> rename_i found
  · simp [found, List.mem_singleton.mp aimed]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp aimed
    simp [found]

/-- Spec: MANA-4.1.
Why: one effect adds its own mana to its controller alone, so a list adds the sum. -/
private theorem State.act_pool (state : State) (controller side : Side) (traits : List Keyword)
    (target : Option Target) (effect : Effect) (color : Color) :
    ((State.act controller traits target state effect).player side).pool.count color =
      (state.player side).pool.count color +
        (if side = controller then effect.adds.count color else 0) := by
  have kept : ∀ (state : State) (effect : Effect) (aim : Target),
      (((state.linked controller traits effect).affect traits effect aim).player side).pool =
        (state.player side).pool := by
    intro state effect aim
    have linked : ((state.linked controller traits effect).player side).pool =
        (state.player side).pool := by
      cases controller <;> cases side <;> rfl
    rw [← linked]
    generalize state.linked controller traits effect = after
    cases effect <;> cases aim <;> simp only [State.affect]
    all_goals try rfl
    all_goals try split
    all_goals try rfl
    all_goals cases side <;> simp only [State.update, State.both, State.player, Player.change,
      Player.bury] <;> (try split) <;> (try rfl) <;> (cases ‹Side›) <;> rfl
  cases effect with
  | addMana colors =>
    have sorted : (Color.sorted (colors ++ (state.player controller).pool)).count color =
        colors.count color + (state.player controller).pool.count color := by
      rw [← List.count_append]
      cases color <;> simp [Color.sorted, Color.all, List.count_replicate]
    cases controller <;> cases side <;>
      simp only [State.act, State.update, State.player, Effect.adds, reduceCtorEq, ↓reduceIte,
        Nat.add_zero] <;>
      (simp only [State.player] at sorted; omega)
  | _ =>
    simp only [State.act, Effect.adds, List.count_nil, ite_self, Nat.add_zero]
    split
    · split
      · rw [kept]
      · rfl
    · rfl

/-- Spec: MANA-4.1, and MANA-4, "mana is made only by paying an ability's cost".
Why: mana from anywhere else, or for less than its cost, would be free. -/
theorem mana_4_1 : Spec.MANA_4_1 := by
  refine ⟨?_, ?_⟩
  · intro state next top rest last stacked passed side
    simp only [State.apply, State.pass, last, stacked] at passed
    obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next passed
    rw [players, ← last]
    rfl
  refine ⟨pay_parts, ?_, ?_, ?_, ?_⟩
  · intro state next number ability spent target settled single legal moved me
    obtain ⟨_, used_⟩ := State.activate_mem legal
    obtain ⟨permanent, _, _, _, found, has, _, same, aimed⟩ := State.uses_shape used_
    injection same with _ sameAbility _ sameTarget
    subst sameAbility sameTarget
    have targeted : target = none ↔ ability.isMana = true := State.aims_none state aimed
    obtain ⟨_, used, found', done⟩ := State.activate_some legal
    rw [found] at found'
    cases found'
    simp only [State.apply] at moved
    rw [found, done] at moved
    have unfolded := done
    unfold useAbility at unfolded
    simp only [found, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at unfolded
    obtain ⟨paid, chosen, result⟩ := unfolded
    have among := List.mem_of_find?_eq_some chosen
    have paid_spent : paid.spent = spent := of_decide_eq_true
      (List.find?_some (p := fun paid : Paid => decide (paid.spent = spent)) chosen)
    have left : used.battlefield = (match paid.source with
          | some after => me.battlefield.set (place me.battlefield number) after
          | none => me.battlefield.eraseIdx (place me.battlefield number)) ∧
        used.buried = (if paid.source.isNone then [permanent.card] else []) ∧
        used.pool = (if ability.isMana then
          Color.sorted (ability.effects.flatMap Effect.adds ++ paid.pool)
        else paid.pool) := by
      cases source : paid.source <;> rw [source] at result <;> cases result <;>
        exact ⟨rfl, rfl, rfl⟩
    have old : ∀ side, ∀ p ∈ (state.player side).battlefield, p.dies = false := by
      intro side p member
      refine settled p ?_
      cases side
      · exact List.mem_append_left _ member
      · exact List.mem_append_right _ member
    have new : ∀ p ∈ used.battlefield, p.dies = false := by
      intro p member
      obtain ⟨before, permanent', after, paid', split, found', among', _, _, cases⟩ :=
        useAbility_some done
      rcases cases with ⟨_, battlefield, _⟩ | ⟨now, source, battlefield, _⟩ <;>
        rw [battlefield] at member
      · refine old state.acting p (split ▸ ?_)
        rcases List.mem_append.mp member with early | late
        · exact List.mem_append_left _ early
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ late)
      · rcases List.mem_append.mp member with early | late
        · exact old state.acting p (split ▸ List.mem_append_left _ early)
        rcases List.mem_cons.mp late with rfl | later
        · have dies : p.dies = permanent'.dies := by
            obtain ⟨_, _, _, _, _, _, _, shape⟩ := payFrom_parts _ _ _ among'
            rw [source] at shape
            split at shape
            · cases shape
            · split at shape <;> (cases shape; rfl)
          rw [dies]
          exact old state.acting permanent' (split ▸ List.mem_append_right _
            List.mem_cons_self)
        · exact old state.acting p (split ▸ List.mem_append_right _
            (List.mem_cons_of_mem _ later))
    have swept : ∀ player : Player, (∀ p ∈ player.battlefield, p.dies = false) →
        player.sweep = player := by
      intro player all
      have kept : player.battlefield.filter (!·.dies) = player.battlefield :=
        List.filter_eq_self.mpr fun p member => by simp [all p member]
      have none : player.battlefield.filter Permanent.dies = [] :=
        List.filter_eq_nil_iff.mpr fun p member => by simp [all p member]
      simp [Player.sweep, kept, none]
    let mine : Player := { me with
      battlefield := used.battlefield
      graveyard := me.graveyard ++ used.buried
      pool := used.pool }
    obtain ⟨turned, phased, _, _, stacked, _, _, _, _, players⟩ := State.grant_next moved
    have each : next.player state.acting = mine ∧
        next.player state.acting.other = state.player state.acting.other ∧
        next.turn = state.turn ∧ next.phase = state.phase := by
      have theirs := swept (state.player state.acting.other) (old _)
      have ours := swept mine new
      rw [players, players]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine Eq.trans (congrArg Player.sweep ?_) ours
        cases mana : ability.isMana <;> cases side : state.acting <;> simp [mine, me, State.update,
          State.player, side]
      · refine Eq.trans (congrArg Player.sweep ?_) theirs
        cases mana : ability.isMana <;> cases side : state.acting <;> simp [State.update,
          State.player, Side.other, side]
      · rw [turned]
        cases ability.isMana <;> exact (State.update_rest state _ _).1
      · rw [phased]
        cases ability.isMana <;> exact (State.update_rest state _ _).2.1
    obtain ⟨ours, theirs, turn, phase⟩ := each
    have acting : next.acting = state.acting := by
      refine (State.grant_priority moved ?_).1
      refine List.find?_eq_none.mpr fun side _ => Bool.not_eq_true _ ▸ ?_
      have after : (next.player side).conflicted = false := by
        have other : ∀ side : Side, side ≠ state.acting → side = state.acting.other := by
          intro side
          cases side <;> cases state.acting <;> simp [Side.other]
        by_cases mine_ : side = state.acting
        · rw [mine_, ours]
          refine Player.conflicted_sublist ?_ (single state.acting)
          show (used.battlefield.map (·.card)).Sublist _
          exact useAbility_cards done
        · rw [other side mine_, theirs]
          exact single _
      rw [players] at after
      cases side <;> exact after
    refine ⟨permanent, paid, found, has, among, paid_spent, ?_, ?_, ?_, ?_, targeted, ?_, ?_,
      ?_, ?_, theirs, turn, phase, acting⟩
    · rw [ours]
      exact left.1
    · rw [ours, ← left.2.1]
    · rw [ours]
      show used.pool.Perm _
      rw [left.2.2]
      cases ability.isMana <;> first | exact sorted_same _ | exact .rfl
    · cases mana : ability.isMana <;> simp only [mana, Bool.false_eq_true, ↓reduceIte] at stacked ⊢
      · exact stacked.trans (congrArg (_ :: ·) (State.update_rest state _ _).2.2.2.2.2.1)
      · exact stacked.trans (State.update_rest state _ _).2.2.2.2.2.1
    all_goals rw [ours]
  · intro state next move moved other quiet
    exact Nat.add_le_add (State.pool_shrinks moved other quiet .a)
      (State.pool_shrinks moved other quiet .b)
  · intro state controller card target spell
    simp [State.resolve, spell]
  · intro state controller traits effects target
    refine ⟨fun legal side color => ?_, fun illegal => by simp [State.attempt, illegal]⟩
    simp only [State.attempt, legal, ↓reduceIte]
    clear legal
    suffices ∀ (state : State),
        ((effects.foldl (State.act controller traits target) state).player side).pool.count color =
          (state.player side).pool.count color +
            (if side = controller then (effects.flatMap Effect.adds).count color else 0) from
      this state
    induction effects with
    | nil => simp
    | cons effect rest ih =>
      intro state
      rw [List.foldl_cons, ih, State.act_pool, List.flatMap_cons, List.count_append]
      split <;> omega

/-! ## Turns and plays -/
/-- Spec: TURN-1.1, "the turn number rises by one when a turn ends, and at no other time".
Why: the number is what a player sees of how long the game has run. -/
theorem turn_1_1 : Spec.TURN_1_1 := by
  intro state next move moved started
  rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, _⟩
  · exact .inl ⟨within.turn, fun upkeep => within.phase ▸ upkeep⟩
  rcases advanced.turn with ⟨turn, _, phase, during⟩ | ⟨turn, _, _, upkeep, from_⟩
  · refine .inl ⟨turn.trans within.turn, fun upkeep => ?_⟩
    rw [phase] at upkeep
    unfold Spec.following at upkeep
    rw [within.phase] at upkeep during
    cases now : state.phase <;> rw [now] at upkeep <;> simp only at upkeep
    case untap => exact absurd now started
    case cleanup => exact absurd now during
    all_goals (first | cases upkeep | (split at upkeep <;> cases upkeep))
  · rw [within.turn] at turn
    rw [within.phase] at from_
    exact .inr ⟨turn, upkeep, from_⟩

/-- Spec: TURN-3.1, "playing a card adds no card to a hand".
Why: nothing but a draw does. -/
theorem turn_3_1 : Spec.TURN_3_1 := by
  intro state next move passes done discards moved side
  rcases State.apply_cases moved with within | ⟨_, _, _, _, _, _, kind, _⟩
  · exact within.hand side
  rcases kind with same | same | ⟨card, same⟩
  · exact absurd same passes
  · exact absurd same done
  · exact absurd same (discards card)

/-- Spec: TURN-4.1, "no more lands are played in a turn than the allowance".
Why: a land too many is mana a player should not have. -/
theorem turn_4_1 : Spec.TURN_4_1 := by
  refine ⟨fun state card legal => (State.land_mem legal).2.2.2.2.1, ?_⟩
  intro state next move moved same side
  have key : (next.player side).allowance = (state.player side).allowance ∧
      (next.player side).landsPlayed = (state.player side).landsPlayed
        + if side = state.acting then move.landed else 0 := by
    rcases State.apply_cases moved with within | ⟨before, within, _, _, advanced, none, _⟩
    · exact ⟨within.allowance side, within.landsPlayed side⟩
    refine ⟨(advanced.allowance side).trans (within.allowance side), ?_⟩
    have turn : next.turn = before.turn := same.trans within.turn.symm
    rw [advanced.landsPlayed turn, within.landsPlayed, none]
  cases move <;> simpa [Move.landed] using key

/-- Spec: TURN-5.1, "every move but passing and declaring done uses something that was there".
Why: a move that used nothing could be made for ever. -/
theorem turn_5_1 : Spec.TURN_5_1 := by
  intro state next move settled placed legal passes done moved me after
  have old : ∀ side, ∀ p ∈ (state.player side).battlefield, p.dies = false := by
    intro side p member
    refine settled p ?_
    cases side
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have swept : ∀ battlefield : List Permanent, (∀ p ∈ battlefield, p.dies = false) →
      battlefield.filter (!·.dies) = battlefield := fun _ all =>
    List.filter_eq_self.mpr fun p member => by simp [all p member]
  -- A card that leaves the hand, after state-based actions.
  have held : ∀ (card : Card) (before : State), card ∈ me.hand →
      (before.player state.acting).hand = me.hand.erase card →
      before.grant state.acting false = .next next → (card :: after.hand).Perm me.hand := by
    intro card before has erased done
    obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next done
    show (card :: (next.player state.acting).hand).Perm me.hand
    rw [players]
    show (card :: (before.player state.acting).hand).Perm me.hand
    rw [erased]
    exact (List.perm_cons_erase has).symm
  cases move with
  | pass => exact absurd rfl passes
  | keep number =>
    obtain ⟨⟨side, stage⟩, offered⟩ := State.keep_mem legal
    refine .inr (.inr (.inr (.inr (.inr (.inr ⟨number, rfl, ?_⟩)))))
    -- Another permanent shares the kept one's name, and keeping removes it.
    have shorter : (me.keep number).battlefield.length < me.battlefield.length := by
      obtain ⟨_, shares⟩ := List.mem_filter.mp offered
      change (lookup me.battlefield number).any me.shares = true at shares
      cases found : lookup me.battlefield number with
      | none => simp [found] at shares
      | some kept =>
        simp only [found, Option.any_some, Player.shares, Bool.and_eq_true,
          decide_eq_true_eq] at shares
        obtain ⟨front, back, split, at_, _⟩ := lookup_split found
        have first : me.battlefield.take (place me.battlefield number) = front := by
          rw [at_, split, List.take_left]
        have rest : me.battlefield.drop (place me.battlefield number + 1) = back := by
          rw [at_, split, ← List.drop_drop, List.drop_left]
          rfl
        have twin : ∃ p, (p ∈ front ∨ p ∈ back) ∧ p.card = kept.card := by
          have two := shares.2
          rw [split, List.map_append, List.map_cons, List.count_append, List.count_cons_self] at two
          have some_ : 0 < (front.map (·.card)).count kept.card
              ∨ 0 < (back.map (·.card)).count kept.card := by omega
          rcases some_ with some_ | some_
          all_goals
            obtain ⟨p, member, same⟩ := List.mem_map.mp (List.count_pos_iff.mp some_)
          · exact ⟨p, .inl member, same⟩
          · exact ⟨p, .inr member, same⟩
        obtain ⟨p, member, same⟩ := twin
        simp only [Player.keep, found, first, rest]
        conv => rhs; rw [split]
        simp only [List.length_append, List.length_cons]
        have fewer : ∀ part : List Permanent, p ∈ part →
            (part.filter fun q => decide (q.card ≠ kept.card)).length < part.length := by
          intro part among
          exact List.length_filter_lt_length_iff_exists.mpr ⟨p, among, by simp [same]⟩
        have left := List.length_filter_le (fun q : Permanent => decide (q.card ≠ kept.card)) front
        have right := List.length_filter_le (fun q : Permanent => decide (q.card ≠ kept.card)) back
        rcases member with member | member
        · have := fewer _ member
          omega
        · have := fewer _ member
          omega
    simp only [State.apply, stage] at moved
    obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next moved
    show (next.player state.acting).battlefield.length < me.battlefield.length
    rw [players]
    refine Nat.lt_of_le_of_lt (List.length_filter_le ..) ?_
    have kept : (state.update state.acting (·.keep number)).player state.acting = me.keep number := by
      cases side_ : state.acting <;> simp [me, State.update, State.player, side_]
    rw [kept]
    exact shorter
  | done => exact absurd rfl ‹_›
  | land card =>
    obtain ⟨_, _, _, _, _, has, _⟩ := State.land_mem legal
    refine .inl ⟨card, held card _ has ?_ moved⟩
    cases side : state.acting <;> simp [me, State.update, State.player, side]
  | cast card spent target =>
    obtain ⟨_, has, _⟩ := State.cast_mem legal
    refine .inl ⟨card, held card _ has ?_ moved⟩
    cases side : state.acting <;> simp [me, State.update, State.player, side]
  | activate number ability spent target =>
    obtain ⟨permanent, used, found, done⟩ := State.activate_some legal
    simp only [State.apply] at moved
    rw [found, done] at moved
    obtain ⟨front, permanent', back, paid, split, found', among, _, _, cases⟩ :=
      useAbility_some done
    rw [found] at found'
    cases found'
    have now : after.battlefield = used.battlefield.filter (!·.dies) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next moved
      show (next.player state.acting).battlefield = _
      rw [players]
      show List.filter _ _ = _
      congr 1
      cases mana : ability.isMana <;> cases side : state.acting <;>
        simp [State.update, State.player, side]
    have has : permanent ∈ me.battlefield := by
      show permanent ∈ (state.player state.acting).battlefield
      rw [split]
      exact List.mem_append_right _ List.mem_cons_self
    have others : ∀ p, p ∈ front ∨ p ∈ back → p.dies = false := by
      intro p member
      refine old state.acting p (split ▸ ?_)
      rcases member with early | late
      · exact List.mem_append_left _ early
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ late)
    rcases pay_spends ability.spends among with gone | ⟨untapped, tapped⟩
    · rcases cases with ⟨_, battlefield, _⟩ | ⟨_, source, _⟩
      · refine .inr (.inr (.inl ?_))
        rw [now, battlefield, swept _ fun p member =>
          others p (List.mem_append.mp member)]
        show _ = me.battlefield.length
        rw [show me.battlefield = front ++ permanent :: back from split]
        simp
        omega
      · rw [gone] at source
        cases source
    · rcases cases with ⟨source, _⟩ | ⟨fresh, source, battlefield, _⟩
      · rw [tapped] at source
        cases source
      rw [tapped] at source
      cases source
      refine .inr (.inl ⟨permanent, has, untapped, ?_⟩)
      rw [now, battlefield]
      refine List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self, ?_⟩
      show (!permanent.dies) = true
      simp [old state.acting permanent has]
  | attack number =>
    obtain ⟨_, _, _, _, _, fresh⟩ := State.attack_mem legal
    cases moved
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨number, fresh, rfl⟩)))))
  | block blocker attacker =>
    cases moved
    exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))
  | assign blocker =>
    simp only [State.apply] at moved
    refine .inr (.inr (.inr (.inl ⟨blocker, ?_⟩)))
    split at moved
    · rename_i last
      exact .inr ⟨List.isEmpty_iff.mp last, moved⟩
    · cases moved
      exact .inl rfl
  | discard card =>
    obtain ⟨stage, has⟩ := State.discard_mem legal
    refine .inl ⟨card, ?_⟩
    have erased : ((state.update state.acting fun player => { player with
        hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }).player
          state.acting).hand = me.hand.erase card := by
      cases side : state.acting <;> simp [me, State.update, State.player, side]
    have same : after.hand = me.hand.erase card := by
      simp only [State.apply] at moved
      split at moved
      · cases moved
        exact erased
      have advanced := State.advance_advanced moved
      have phase := (State.update_rest state state.acting fun player => { player with
        hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }).2.1
      exact (advanced.hand (phase.trans (placed stage)) state.acting).trans erased
    rw [same]
    exact (List.perm_cons_erase has).symm

/-- Spec: TURN-6.1, "a card is played or discarded only from the hand".
Why: a card from anywhere else would be one too many. -/
theorem turn_6_1 : Spec.TURN_6_1 := by
  rintro state card (land | discard | ⟨spent, target, cast⟩)
  · exact (State.land_mem land).2.2.2.2.2.1
  · exact (State.discard_mem discard).2
  · exact (State.cast_mem cast).2.1

/-- Spec: TURN-6.2, "a creature held may be cast exactly when the pool can pay its cost".
Why: a way of paying left out of the moves would be a play no strategy could make. -/
theorem turn_6_2 : Spec.TURN_6_2 := by
  intro state card spent priority main own stack held creature
  obtain ⟨passed, stage⟩ := priority
  have notLand : card.isLand = false := by
    have := creature
    unfold Card.isCreature at this
    unfold Card.isLand
    cases kind : card.kind <;> simp [kind] at this ⊢
  constructor
  · rintro ⟨listed, legal, same⟩
    obtain ⟨⟨left, within⟩, length, colors⟩ := mem_spends_sound (State.cast_spends legal)
    exact ⟨⟨left, (same.symm.append_right _).trans within⟩, same.length_eq ▸ length,
      fun color => same.count_eq color ▸ colors color⟩
  · intro pays
    obtain ⟨listed, among, same⟩ := spends_complete pays
    refine ⟨listed, ?_, same⟩
    unfold State.moves
    rw [stage]
    refine State.mem_priorityMoves.mpr (.inr (.inl ⟨card, held, notLand, ?_⟩))
    have sorcery : (decide (state.acting = state.active) && state.phase.isMain &&
        state.stack.isEmpty) = true := by
      simp [own, main, stack]
    unfold State.casts
    simp only [creature, sorcery, ↓reduceIte]
    exact List.mem_map.mpr ⟨listed, among, rfl⟩

/-- Spec: TURN-7.1, "a turn goes through its steps and phases in order, skipping declare blockers
and combat damage only when nothing attacks, and no player has priority in untap or cleanup".
Why: what may be done when is the order of the turn. -/
theorem turn_7_1 : Spec.TURN_7_1 := by
  refine ⟨fun state now some_ => by simp [State.following, now, List.isEmpty_iff, some_], ?_⟩
  constructor
  · intro state next move _ moved changed
    rcases State.apply_cases moved with within | ⟨before, within, _, follows, advanced, _⟩
    · exact absurd within.phase changed
    rcases advanced.turn with ⟨_, _, phase, _⟩ | ⟨_, _, _, upkeep, ending | cleanup⟩
    · exact .inl (phase.trans follows)
    · exact .inr ⟨within.phase ▸ ending, upkeep⟩
    · rw [within.phase] at cleanup
      exact .inl (by simp [Spec.following, cleanup, upkeep])
  · intro first mine theirs
    exact ⟨rfl, fun state reached => ⟨(Inv.reached reached).untap, (Inv.reached reached).cleanup⟩⟩

/-- Spec: TURN-7.2, "lands and creatures are played only in the player's own main phases with the
stack empty".
Why: an instant is what may be cast at other times. -/
theorem turn_7_2 : Spec.TURN_7_2 := by
  intro state card played
  have main : state.phase.isMain = true →
      state.phase = .firstMain ∨ state.phase = .secondMain := by
    cases state.phase <;> simp [Phase.isMain]
  rcases played with land | ⟨creature, spent, target, cast⟩
  · obtain ⟨_, own, phase, stack, _⟩ := State.land_mem land
    exact ⟨main phase, own, stack⟩
  · obtain ⟨_, _, _, casting⟩ := State.cast_mem cast
    obtain ⟨_, _, _, _, sorcery, _⟩ := State.casts_shape casting
    have now := (sorcery creature).1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at now
    exact ⟨main now.1.2, now.1.1, now.2⟩

/-- Spec: TURN-7.3, "a creature attacks only if it has been its controller's since their turn
began".
Why: a creature that could attack as it arrived would be another game. -/
theorem turn_7_3 : Spec.TURN_7_3 := by
  refine ⟨fun state number legal => ?_,
    fun state stage permanent member creature defender untapped since fresh companion => ?_,
    fun _ _ => rfl⟩
  obtain ⟨_, permanent, has, named, attacks, _⟩ := State.attack_mem legal
  simp only [Permanent.attacks, Bool.and_eq_true, Bool.not_eq_true'] at attacks
  exact ⟨permanent, has, named, attacks.1.1.1, attacks.2, attacks.1.2⟩
  have attacks : permanent.mayDeclare state.attackers = true := by
    simp [Permanent.mayDeclare, Permanent.attacks, creature, defender, untapped, since, fresh]
  have option : Move.attack permanent.number ∈ state.attackOptions :=
    List.mem_map.mpr ⟨permanent, List.mem_filter.mpr ⟨member, attacks⟩, rfl⟩
  simp only [State.moves, stage]
  unfold State.declare
  split
  · rename_i empty
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨option, companion empty⟩))
  · split
    · cases h : state.attackOptions with
      | nil => rw [h] at option; cases option
      | cons => rw [h] at option; exact option
    · exact List.mem_append.mpr (.inl option)
  · exact List.mem_append.mpr (.inl option)

/-! ## Combat -/

/-- Spec: KEY-1.11.
Why: a lone creature that asked for a companion leaves its declaration open. -/
private theorem State.done_waits {state : State} {declared : Nat} {other : Move}
    {options : List Move} (shape : state.moves = state.declare [declared] options)
    (needs : state.needsCompanion declared = true) (member : other ∈ options)
    (undone : .done ∉ options) : .done ∉ state.moves := by
  rw [shape]
  unfold State.declare
  simp only [needs, ↓reduceIte]
  cases options with
  | nil => cases member
  | cons => simpa [orDone] using undone

/-- Spec: KEY-1.11.
Why: attack and block declarations share the same distinct-participant check. -/
theorem key_1_11 : Spec.KEY_1_11 := by
  have offered : ∀ (state : State) (options : List Move) (move other : Move) (n m : Nat),
      move ∈ options → move.participant = some n → other ∈ options →
      other.participant = some m → n ≠ m → move ∈ state.declare [] options := by
    intro state options move other n m first named second also apart
    refine List.mem_append_left _ (List.mem_filter.mpr ⟨first, ?_⟩)
    simp only [named, Option.any_some, State.canStart, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨other, second, by simpa [also] using apart.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro state first second stage none_ here there one two apart
    have option : ∀ p ∈ (state.player state.acting).battlefield, p.attacks = true →
        Move.attack p.number ∈ state.attackOptions := by
      intro p member may
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨member, by
        simp [Permanent.mayDeclare, may, none_]⟩, rfl⟩
    simp only [State.moves, stage, none_]
    exact offered state _ _ _ _ _ (option first here one) rfl (option second there two) rfl apart
  · intro state blocker partner attacker other stage none_ first second apart creatures
    have option : ∀ pair, pair = (blocker, attacker) ∨ pair = (partner, other) →
        pair.2 ∈ state.attacking →
        Move.block pair.1.number pair.2.number ∈ state.blockOptions := by
      intro pair which attacking
      obtain ⟨member, creature, untapped, reaches⟩ := creatures pair which
      refine List.mem_flatMap.mpr ⟨pair.1, List.mem_filter.mpr ⟨member, by
        simp [creature, untapped, none_]⟩, List.mem_map.mpr ⟨pair.2,
          List.mem_filter.mpr ⟨attacking, decide_eq_true reaches⟩, rfl⟩⟩
    simp only [State.moves, stage, none_, List.map_nil]
    exact offered state _ _ _ _ _ (option (blocker, attacker) (.inl rfl) first) rfl
      (option (partner, other) (.inr rfl) second) rfl apart
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro state number stage none_ legal needs
    simp only [State.moves, stage, none_, State.declare, List.mem_append, List.mem_filter,
      List.mem_singleton, reduceCtorEq, or_false] at legal
    obtain ⟨_, allowed⟩ := legal
    simp [Move.participant, State.canStart, needs] at allowed
    obtain ⟨other, found, distinct⟩ := allowed
    unfold State.attackOptions at found
    obtain ⟨partner, has, rfl⟩ := List.mem_map.mp found
    obtain ⟨member, may⟩ := List.mem_filter.mp has
    simp only [Permanent.mayDeclare, Bool.and_eq_true] at may
    exact ⟨partner, member, may.1, by simpa [Move.participant] using distinct⟩
  · intro state number attacker stage none_ legal needs
    simp only [State.moves, stage, none_, List.map_nil, State.declare, List.mem_append,
      List.mem_filter, List.mem_singleton, reduceCtorEq, or_false] at legal
    obtain ⟨_, allowed⟩ := legal
    simp [Move.participant, State.canStart, needs] at allowed
    obtain ⟨other, found, distinct⟩ := allowed
    unfold State.blockOptions at found
    obtain ⟨partner, has, mapped⟩ := List.mem_flatMap.mp found
    obtain ⟨member, may⟩ := List.mem_filter.mp has
    obtain ⟨target, reached, rfl⟩ := List.mem_map.mp mapped
    obtain ⟨attacking, reaches⟩ := List.mem_filter.mp reached
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at may
    exact ⟨partner, member, may.1.1, may.1.2, by simpa [Move.participant] using distinct,
      target, attacking, reaches⟩
  · intro state choices n needs
    constructor
    · intro m member participant
      simp only [State.declare, List.mem_append, List.mem_filter, List.mem_singleton] at member
      rcases member with ⟨_, allowed⟩ | rfl
      · simp [participant, State.canStart, needs] at allowed
        obtain ⟨other, found, distinct⟩ := allowed
        refine ⟨other, found, ?_⟩
        cases h : other.participant with
        | none => simp [h] at distinct
        | some k => exact ⟨k, rfl, by simpa [h] using distinct⟩
      · cases participant
    · intro nonempty absent
      cases choices with
      | nil => exact absurd rfl nonempty
      | cons => simpa [State.declare, needs, orDone] using absent
  · intro state next number stage none_ legal needs moved
    have offered := legal
    simp only [State.moves, stage, none_, State.declare, List.mem_append, List.mem_filter,
      List.mem_singleton, reduceCtorEq, or_false] at offered
    obtain ⟨_, allowed⟩ := offered
    simp [Move.participant, State.canStart, needs] at allowed
    obtain ⟨other, found, distinct⟩ := allowed
    unfold State.attackOptions at found
    obtain ⟨partner, has, rfl⟩ := List.mem_map.mp found
    obtain ⟨member, may⟩ := List.mem_filter.mp has
    have apart : partner.number ≠ number := by simpa [Move.participant] using distinct
    cases moved
    have kept : partner ∈ ((state.update state.acting
        (·.change number Permanent.onAttack)).player state.acting).battlefield := by
      have : partner ∈ ((state.player state.acting).change number Permanent.onAttack).battlefield :=
        List.mem_map.mpr ⟨partner, member, by simp [apart]⟩
      cases side : state.acting <;> rw [side] at this <;> exact this
    have again : Move.attack partner.number ∈
        ((state.update state.acting (·.change number Permanent.onAttack)).player state.acting
          |>.battlefield.filter (Permanent.mayDeclare (number :: state.attackers))).map
            (.attack ·.number) := by
      refine List.mem_map.mpr ⟨partner, List.mem_filter.mpr ⟨kept, ?_⟩, rfl⟩
      simp only [Permanent.mayDeclare, Bool.and_eq_true, decide_eq_true_eq] at may ⊢
      exact ⟨may.1, by simp [none_, apart]⟩
    have still : ∀ n, (state.update state.acting
        (·.change number Permanent.onAttack)).needsCompanion n = state.needsCompanion n := by
      intro n
      unfold State.needsCompanion
      cases side : state.acting <;>
        simp only [State.update, State.player, side, Player.change, List.any_map] <;>
        congr 1 <;> funext q <;> by_cases h : q.number = number <;>
        simp [h, Function.comp, Permanent.onAttack]
    have acts : (state.update state.acting (·.change number Permanent.onAttack)).acting
        = state.acting ∧ (state.update state.acting
          (·.change number Permanent.onAttack)).stage = state.stage := by
      cases side : state.acting <;> simp [State.update, side]
    generalize shaped : ({ state.update state.acting (·.change number Permanent.onAttack) with
      attackers := number :: state.attackers } : State) = after
    have acting : after.acting = state.acting := by rw [← shaped]; exact acts.1
    have at_ : after.stage = .attacking := by rw [← shaped]; exact acts.2.trans stage
    have declared : after.attackers = [number] := by rw [← shaped, none_]
    refine State.done_waits (state := after) (declared := number) (options := after.attackOptions)
      (other := .attack partner.number) ?_ ?_ ?_ ?_
    · simp only [State.moves, at_, declared]
    · rw [← shaped]; exact (still number).trans needs
    · have same : after.player state.acting = (state.update state.acting
          (·.change number Permanent.onAttack)).player state.acting := by
        rw [← shaped]
        cases state.acting <;> rfl
      unfold State.attackOptions
      rw [acting, declared, same, ← none_]
      simpa only [none_] using again
    · intro member
      obtain ⟨_, _, same⟩ := List.mem_map.mp member
      cases same
  · intro state next blocker attacker stage none_ legal needs moved
    have offered := legal
    simp only [State.moves, stage, none_, List.map_nil, State.declare, List.mem_append,
      List.mem_filter, List.mem_singleton, reduceCtorEq, or_false] at offered
    obtain ⟨_, allowed⟩ := offered
    simp [Move.participant, State.canStart, needs] at allowed
    obtain ⟨other, found, distinct⟩ := allowed
    cases moved
    have again : other ∈ ({ state with blocks := (blocker, attacker) :: state.blocks }
        : State).blockOptions := by
      unfold State.blockOptions at found ⊢
      obtain ⟨partner, has, mapped⟩ := List.mem_flatMap.mp found
      obtain ⟨member, may⟩ := List.mem_filter.mp has
      obtain ⟨target, reached, rfl⟩ := List.mem_map.mp mapped
      have apart : partner.number ≠ blocker := by simpa [Move.participant] using distinct
      refine List.mem_flatMap.mpr ⟨partner, List.mem_filter.mpr ⟨member, ?_⟩, mapped⟩
      simp only [none_, List.any_nil, Bool.not_false, Bool.and_true] at may
      simp [may, none_, Ne.symm apart]
    have shaped : ∃ a b, other = .block a b := by
      unfold State.blockOptions at found
      obtain ⟨_, _, mapped⟩ := List.mem_flatMap.mp found
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
      exact ⟨_, _, rfl⟩
    have still : ({ state with blocks := (blocker, attacker) :: state.blocks }
        : State).needsCompanion blocker = true := needs
    exact State.done_waits (state := { state with blocks := (blocker, attacker) :: state.blocks })
      (declared := blocker) (other := other)
      (by simp only [State.moves, stage, none_, List.map_cons, List.map_nil]) still again (by
        obtain ⟨_, _, rfl⟩ := shaped
        intro member
        unfold State.blockOptions at member
        obtain ⟨_, _, mapped⟩ := List.mem_flatMap.mp member
        obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
        cases same)

/-- Spec: KEY-1.12.
Why: the second step is decided by who strikes early as the first begins. -/
theorem key_1_12 : Spec.KEY_1_12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state next passed first moved given
    simp only [State.apply, State.pass, first] at moved
    obtain ⟨_, phase, _, who, _⟩ := State.grant_next moved
    rcases who with ⟨acting, stage, _⟩ | keeping
    · rw [stage] at given
      cases given
      exact ⟨rfl, acting, phase⟩
    · rw [keeping] at given
      cases given
  · intro state
    simp only [State.hasEarly, Permanent.strikes, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, beq_iff_eq, or_comm]
  · intro state
    refine ⟨fun now some_ => ?_, fun now => ?_, fun now => ?_⟩
    · simp [State.following, now, some_]
    · simp [State.following, now]
    · simp [State.following, now]
  · intro state next side granted
    unfold State.grant at granted
    split at granted
    · cases granted
    split at granted
    · cases granted
    dsimp only at granted
    split at granted <;> cases granted
    · exact ⟨by simp [State.both], .inr rfl⟩
    · exact ⟨by simp [State.both], .inl rfl⟩
  · intro state early priority empty open_ follows entered
    simp only [State.apply, State.pass, priority, empty, State.advance, open_, ↓reduceIte, follows,
      State.begin, entered]
  · intro state dividing
    refine ⟨by simp only [State.apply, dividing], fun blocker done => ?_⟩
    simp only [State.apply, done, ↓reduceIte]

/-- Spec: KEY-1.13.
Why: a grant joins the printed keywords, and cleanup takes every grant away. -/
theorem key_1_13 : Spec.KEY_1_13 := by
  refine ⟨?_, fun p keyword granted => List.mem_append_right _ granted, fun _ _ _ _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state traits effect target side q member
    have kept : ∀ p ∈ (state.player side).battlefield, ∃ o ∈ (state.player side).battlefield,
        o.number = p.number ∧ o.card = p.card ∧ o.struckEarly = p.struckEarly ∧
          ∀ keyword ∈ o.granted, keyword ∈ p.granted :=
      fun p here => ⟨p, here, rfl, rfl, rfl, fun _ has => has⟩
    have changed : ∀ (number : Nat) (change : Permanent → Permanent),
        (∀ p, (change p).number = p.number ∧ (change p).card = p.card ∧
          (change p).struckEarly = p.struckEarly ∧ ∀ keyword ∈ p.granted,
            keyword ∈ (change p).granted) →
        q ∈ ((state.player side).change number change).battlefield →
        ∃ p ∈ (state.player side).battlefield, p.number = q.number ∧ p.card = q.card ∧
          p.struckEarly = q.struckEarly ∧ ∀ keyword ∈ p.granted, keyword ∈ q.granted := by
      intro number change same member
      obtain ⟨p, here, rfl⟩ := List.mem_map.mp member
      refine ⟨p, here, ?_⟩
      split
      · obtain ⟨number_, card, struck, granted⟩ := same p
        exact ⟨number_.symm, card.symm, struck.symm, granted⟩
      · exact ⟨rfl, rfl, rfl, fun _ has => has⟩
    cases effect <;> cases target <;> simp only [State.affect] at member
    all_goals
      first
        | (cases side <;> exact kept q member)
        | skip
    case damage.player amount target =>
      cases target <;> cases side <;> exact kept q member
    case damage.permanent amount number =>
      refine changed number (fun p => { p with
        damage := p.damage + amount
        touched := p.touched || decide (0 < amount ∧ .deathtouch ∈ traits) })
        (fun _ => ⟨rfl, rfl, rfl, fun _ has => has⟩) ?_
      cases side <;> exact member
    case pump.permanent power toughness number =>
      refine changed number (fun p => { p with
        bonusPower := p.bonusPower + power
        bonusToughness := p.bonusToughness + toughness })
        (fun _ => ⟨rfl, rfl, rfl, fun _ has => has⟩) ?_
      cases side <;> exact member
    case grant.permanent trait number =>
      refine changed number (fun p => { p with granted := trait :: p.granted })
        (fun _ => ⟨rfl, rfl, rfl, fun _ has => List.mem_cons_of_mem _ has⟩) ?_
      cases side <;> exact member
    case destroy.permanent number =>
      split at member
      · exact kept q member
      · refine kept q (List.Sublist.mem (l₁ := ((state.player side).bury number).battlefield)
          (by cases side <;> exact member) ?_)
        unfold Player.bury
        split
        · exact .refl _
        · exact List.eraseIdx_sublist ..
  · intro state traits trait source
    simp [State.affect, State.sourceTraits]
  · intro state traits effect target grant held
    cases effect <;> cases target <;> simp only [State.affect]
    all_goals
      first
        | exact held
        | exact List.mem_cons_of_mem _ held
        | (split <;> exact held)
        | (cases ‹Side› <;> exact held)
  · intro state next side passed granted
    unfold State.grant at granted
    by_cases one : state.a.life = 0
    · simp [one] at granted
    by_cases two : state.b.life = 0
    · simp [one, two] at granted
    simp only [one, two, ↓reduceIte] at granted
    split at granted <;> cases granted <;> rfl
  · intro state traits trait number side p member named
    refine ⟨{ p with granted := trait :: p.granted }, ?_, named,
      List.mem_append_right _ (List.mem_cons_self ..)⟩
    have changed : { p with granted := trait :: p.granted } ∈
        ((state.player side).change number fun p =>
          { p with granted := trait :: p.granted }).battlefield :=
      List.mem_map.mpr ⟨p, member, by simp [named]⟩
    cases side <;> exact changed
  · intro p keyword printed
    exact List.mem_append_left _ printed
  · intro state next finished
    unfold State.finishTurn at finished
    dsimp only at finished
    unfold State.grant at finished
    split at finished
    · cases finished
    split at finished
    · cases finished
    have healed : ∀ (player : Player), ∀ p ∈ player.heal.battlefield, p.granted = [] := by
      intro player p member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl
    have untapped : ∀ (player : Player), (∀ p ∈ player.battlefield, p.granted = []) →
        ∀ p ∈ player.untap.battlefield, p.granted = [] := by
      intro player clean p member
      obtain ⟨q, found, rfl⟩ := List.mem_map.mp member
      exact clean q found
    have swept : ∀ (player : Player), (∀ p ∈ player.battlefield, p.granted = []) →
        ∀ p ∈ player.sweep.battlefield, p.granted = [] :=
      fun player clean p member => clean p (List.mem_filter.mp member).1
    dsimp only at finished
    split at finished <;> cases finished <;>
      (refine ⟨rfl, fun p member => ?_⟩
       cases side : state.active <;>
         simp only [Spec.permanents, State.enter, State.both, State.update, Side.other,
           side, List.mem_append] at member <;>
         rcases member with member | member <;>
         first
           | exact swept _ (healed _) p member
           | exact swept _ (untapped _ (healed _)) p member)

/-- Spec: KEY-1.14.
Why: one test of the restrictions serves casting and resolution. -/
theorem key_1_14 : Spec.KEY_1_14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state controller effects target
    simp only [State.legalAim, List.all_eq_true, List.mem_filter, and_imp]
  · intro state controller card number p nonblack nonartifact limit spell listed found mortal
      legal side
    have aimed : state.legalAim controller card.effects (.permanent number) = true := by
      simp [State.legalAim, listed, Effect.targeted, legal]
    have there : state.present (.permanent number) = true := by simp [State.present, found]
    simp only [State.resolve, spell, Bool.false_eq_true, ↓reduceIte, State.attempt, Option.all_some,
      aimed]
    rw [listed]
    simp only [List.foldl_cons, List.foldl_nil, State.act, there, ↓reduceIte]
    -- Destroying gains no life, so the state is as it was.
    have unlinked : state.linked controller card.keywords
        (.destroy nonblack nonartifact limit) = state := by
      cases controller <;> rfl
    rw [unlinked]
    simp only [State.affect, found, Option.any_some, decide_eq_true_eq, mortal, ↓reduceIte]
    cases controller <;> cases side <;> rfl
  · intro state controller nonblack nonartifact limit number
    cases found : state.find number with
    | none => simp [State.legal, found]
    | some p =>
      simp only [State.legal, found, Effect.reaches, Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq,
        exists_eq_left', List.any_eq_false, beq_iff_eq, decide_eq_true_eq, not_and]
      cases nonblack <;> cases nonartifact <;> cases limit <;>
        simp [and_assoc]
  · intro state controller traits effects target illegal
    simp [State.attempt, illegal]
  · intro state traits number p _ _ _ found vulnerable
    simp [State.affect, found, vulnerable]
  · intro state controller traits effects target legal
    simp [State.attempt, legal]
  · intro state controller traits number p nonblack nonartifact limit found mortal
    have there : state.present (.permanent number) = true := by simp [State.present, found]
    have unlinked : state.linked controller traits
        (.destroy nonblack nonartifact limit) = state := by
      cases controller <;> rfl
    simp [State.act, there, unlinked, State.affect, found, mortal]
  · intro state card spent target offered effect listed aimed
    obtain ⟨_, _, _, cast⟩ := State.cast_mem offered
    have aims : some target ∈ state.aims card.effects := by
      unfold State.casts at cast
      dsimp only at cast
      split at cast
      · split at cast
        · obtain ⟨_, _, same⟩ := List.mem_map.mp cast
          cases same
        · cases cast
      · obtain ⟨aim, inside, mapped⟩ := List.mem_flatMap.mp cast
        obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
        cases same
        exact inside
    have among : effect ∈ card.effects.filter Effect.targeted :=
      List.mem_filter.mpr ⟨listed, aimed⟩
    unfold State.aims at aims
    split at aims
    · rename_i none_
      rw [none_] at among
      cases among
    · rename_i first rest shape
      rw [shape] at among
      obtain ⟨chosen, inside, same⟩ := List.mem_map.mp aims
      cases same
      obtain ⟨here, others⟩ := List.mem_filter.mp inside
      have target_of : target ∈ state.targets effect := by
        rcases List.mem_cons.mp among with rfl | later
        · exact here
        · exact of_decide_eq_true (List.all_eq_true.mp others effect later)
      exact (List.mem_filter.mp target_of).2

/-- Spec: KEY-1.15.
Why: only the generic part of a price is discounted. -/
theorem key_1_15 : Spec.KEY_1_15 := by
  constructor
  · intro state card spent target priority held spell notLand aimed pays
    obtain ⟨passed, stage⟩ := priority
    obtain ⟨listed, among, same⟩ := spends_complete pays
    refine ⟨listed, ?_, same⟩
    unfold State.moves
    rw [stage]
    refine State.mem_priorityMoves.mpr (.inr (.inl ⟨card, held, notLand, ?_⟩))
    unfold State.casts
    simp only [spell, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_flatMap.mpr ⟨some target, aimed, List.mem_map.mpr ⟨listed, among, rfl⟩⟩
  intro state card target
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨number, p, rfl, found, tapped⟩
    rw [State.find] at found
    simp [State.castCost, Card.price, found, tapped]
  · intro untapped
    have no : (target.any fun
        | .permanent number =>
          ((lookup state.a.battlefield number).or (lookup state.b.battlefield number)).any
            (·.tapped)
        | .player _ => false) = false := by
      cases target with
      | none => rfl
      | some target =>
        cases target with
        | player => rfl
        | permanent number =>
          cases found : state.find number with
          | none => rw [State.find] at found; simp [found]
          | some p =>
            have : p.tapped = false := by
              cases t : p.tapped
              · rfl
              · exact absurd ⟨number, p, rfl, found, t⟩ untapped
            rw [State.find] at found
            simp [found, this]
    show card.cost.generic - _ = _
    erw [no]
    simp

/-- A card the strategy may mean to cast: an instant held, or one not left out as a legend
already controlled. -/
private def Planned (view : View) (card : Card) : Prop :=
  card ∈ instants view ∨ card ∈ view.candidates

private def Sound (view : View) (aim : Aim) : Prop :=
  ∀ card spent target, aim.is (.cast card spent target) = true → Planned view card

private def Allowed (view : View) (use : Use) : Prop :=
  ∀ card target, use = .spell card target → Planned view card

/-- Spec: KEY-1.16.
Why: a move that casts nothing needs nothing shown. -/
private theorem sound_make {view : View} {move : Move}
    (other : ∀ card spent target, move ≠ .cast card spent target) : Sound view (.make move) := by
  intro card spent target is
  exact absurd (of_decide_eq_true is).symm (other card spent target)

/-- Spec: KEY-1.16.
Why: the only cast a use performs is the spell it names. -/
private theorem sound_perform {view : View} {use : Use} {spent : List Color}
    (allowed : Allowed view use) : Sound view (.perform use spent) := by
  intro card paid target is
  cases use with
  | ability => simp [Aim.is] at is
  | spell held aimed =>
    simp only [Aim.is, decide_eq_true_eq] at is
    exact is.1 ▸ allowed held aimed rfl

/-- Spec: KEY-1.16.
Why: mana set aside first does not change what is cast. -/
private theorem sound_setAside {view : View} {use : Use} (allowed : Allowed view use)
    (others : ManaCost) (from_ : List Permanent) (letters : List Color) (generic : Nat)
    (pool spent : List Color) :
    Sound view (setAside others from_ use letters generic pool spent) := by
  fun_induction setAside others from_ use letters generic pool spent
  all_goals first
    | assumption
    | exact sound_perform allowed
    | exact sound_make (fun _ _ _ same => by cases same)

/-- Spec: KEY-1.16.
Why: playing a land or making mana casts nothing else. -/
private theorem sound_toward {view : View} {use : Use} (allowed : Allowed view use)
    (others : ManaCost) (lands : List Card) : Sound view (toward others view use lands) := by
  cases lands with
  | nil => simp only [toward]; exact sound_setAside allowed _ _ _ _ _ _
  | cons => exact sound_make (fun _ _ _ same => by cases same)

/-- Spec: KEY-1.16.
Why: an attempt casts only one of the uses it was given. -/
private theorem sound_attempt {view : View} {hold : ManaCost} {uses : List Use} {aim : Aim}
    (found : attempt hold view uses = some aim) (allowed : ∀ use ∈ uses, Allowed view use) :
    Sound view aim := by
  unfold attempt at found
  obtain ⟨use, member, done⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨lands, _, rfl⟩ := Option.map_eq_some_iff.mp done
  exact sound_toward (allowed use member) _ _

/-- Spec: KEY-1.16.
Why: each spell these steps offer is held in hand as an instant. -/
private theorem allowed_instant {view : View} {card : Card} {target : Option Target}
    (held : card ∈ instants view) : Allowed view (.spell card target) := by
  intro other aimed same
  cases same
  exact .inl held

/-- Spec: KEY-1.16.
Why: the urgent steps cast only instants. -/
private theorem allowed_urgent (view : View) : ∀ use ∈ urgent view, Allowed view use := by
  intro use member card target same
  subst same
  have instant : ∀ {cards : List Card} {targets : Card → List Target},
      Use.spell card target ∈
        cards.flatMap (fun held => (targets held).map (.spell held <| some ·)) → card ∈ cards := by
    intro cards targets found
    obtain ⟨held, has, mapped⟩ := List.mem_flatMap.mp found
    obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
    cases same
    exact has
  simp only [urgent, List.mem_append] at member
  rcases member with member | member
  · simp only [finishes, List.mem_append] at member
    rcases member with member | member
    · exact .inl (instant member)
    · obtain ⟨_, _, mapped⟩ := List.mem_flatMap.mp member
      obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
      cases same
  · split at member
    · simp only [answers, List.mem_append] at member
      rcases member with member | member
      · exact .inl (instant member)
      · obtain ⟨_, _, mapped⟩ := List.mem_flatMap.mp member
        split at mapped
        · obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
          cases same
        · cases mapped
    · cases member

/-- Spec: KEY-1.16.
Why: pumping casts only instants. -/
private theorem allowed_pumps (view : View) : ∀ use ∈ pumps view, Allowed view use := by
  intro use member card target same
  subst same
  unfold pumps at member
  obtain ⟨_, member⟩ := List.mem_ite_nil_right.mp member
  · obtain ⟨held, has, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
    cases same
    exact .inl (List.mem_filter.mp has).1

/-- Spec: KEY-1.16.
Why: burning casts only instants. -/
private theorem allowed_burns (view : View) : ∀ use ∈ burns view, Allowed view use := by
  intro use member card target same
  subst same
  unfold burns at member
  obtain ⟨_, member⟩ := List.mem_ite_nil_right.mp member
  · obtain ⟨held, has, mapped⟩ := List.mem_flatMap.mp member
    split at mapped
    · obtain ⟨_, _, same⟩ := List.mem_map.mp mapped
      cases same
      exact .inl has
    · cases mapped

/-- Spec: KEY-1.16.
Why: a mana spell is an instant. -/
private theorem allowed_manaSpells {view : View} {hold keep : ManaCost} {use : Use}
    (member : (use, keep) ∈ manaSpells hold view) : Allowed view use := by
  unfold manaSpells at member
  obtain ⟨_, member⟩ := List.mem_ite_nil_right.mp member
  · obtain ⟨held, has, mapped⟩ := List.mem_flatMap.mp member
    obtain ⟨target, _, found⟩ := List.mem_filterMap.mp mapped
    obtain ⟨creature, _, chosen⟩ := List.exists_of_findSome?_eq_some found
    dsimp only at chosen
    split at chosen
    · cases chosen
      exact allowed_instant (List.mem_filter.mp has).1
    · cases chosen

/-- Spec: KEY-1.16.
Why: choosing creatures invents no card. -/
private theorem pick_sub (can : ManaCost → Bool) (cards : List Card) :
    ∀ (before : List Card), ∀ card ∈ pick can before cards, card ∈ cards := by
  induction cards with
  | nil => simp [pick]
  | cons first rest ih =>
    intro before card member
    unfold pick at member
    split at member
    · rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ card member)
    · exact List.mem_cons_of_mem _ (ih _ card member)

/-- Spec: KEY-1.16.
Why: each creature planned was one of those offered. -/
private theorem planned_chosen {view : View} {hold : ManaCost} {card : Card}
    (member : card ∈ chosen hold view) : Planned view card := by
  unfold chosen at member
  obtain ⟨_, member⟩ := List.mem_ite_nil_right.mp member
  split at member
  · cases member
  · exact .inr (List.mem_filter.mp
      (List.mem_mergeSort.mp (pick_sub _ _ _ card member))).1

/-- Spec: KEY-1.16.
Why: every step with priority keeps to the cards allowed. -/
private theorem sound_priority (own : List Card) (hold : ManaCost) (view : View)
    (moves : List Move) : Sound view (priorityAim own hold view moves) := by
  unfold priorityAim
  split
  · exact sound_make (fun _ _ _ same => by cases same)
  split
  · rename_i found
    exact sound_attempt found (allowed_urgent view)
  split
  · exact sound_make (fun _ _ _ same => by cases same)
  split
  · rename_i found
    cases pumped : attempt hold view (pumps view) with
    | some first =>
      rw [pumped] at found
      cases found
      exact sound_attempt pumped (allowed_pumps view)
    | none =>
      rw [pumped] at found
      replace found : (manaSpells hold view).findSome?
          (fun (use, keep) => attempt keep view [use]) = some _ := found
      obtain ⟨⟨use, keep⟩, member, done⟩ := List.exists_of_findSome?_eq_some found
      refine sound_attempt done fun other same => ?_
      rw [List.mem_singleton.mp same]
      exact allowed_manaSpells member
  split
  · rename_i card rest found
    refine sound_toward (fun other target same => ?_) _ _
    cases same
    exact planned_chosen (found ▸ List.mem_cons_self ..)
  split
  · rename_i found
    exact sound_attempt found (allowed_burns view)
  · refine sound_make fun card spent target same => ?_
    cases found : landMove own view moves with
    | none => rw [found] at same; cases same
    | some move =>
      rw [found] at same
      cases same
      unfold landMove at found
      obtain ⟨_, found⟩ := Option.ite_none_right_eq_some.mp found
      have member := List.mem_mergeSort.mp (List.mem_of_head? found)
      cases (List.mem_filter.mp member).2

/-- Spec: KEY-1.16.
Why: a legend already controlled is never offered for casting. -/
private theorem available_unseen (cards : List Card) :
    ∀ (seen : List Card), ∀ card ∈ available seen cards, card.legendary = true → card ∉ seen := by
  induction cards with
  | nil => simp [available]
  | cons first rest ih =>
    intro seen card member legend found
    have later : card ∈ available (first :: seen) rest → False := fun member =>
      ih _ card member legend (List.mem_cons_of_mem _ found)
    unfold available at member
    dsimp only at member
    split at member
    · exact later member
    · rename_i kept
      rcases List.mem_cons.mp member with rfl | member
      · exact kept ⟨legend, found⟩
      · exact later member

/-- Spec: KEY-1.16.
Why: every spell the strategy plans is an instant or a card left after the legends it has. -/
theorem key_1_16 : Spec.KEY_1_16 := by
  intro own state card spent target chosen creature legend
  have played : (strategy own .nothing state.view state.moves
      (creatureGame.some_move state)).val = .cast card spent target := chosen
  have member : .cast card spent target ∈ state.moves :=
    played ▸ (strategy own .nothing state.view state.moves (creatureGame.some_move state)).property
  obtain ⟨⟨passed, now⟩, _⟩ := State.cast_mem member
  have pass : .pass ∈ state.moves := by
    simp only [State.moves, now]
    exact State.mem_priorityMoves.mpr (.inr (.inr (.inr rfl)))
  have viewed : state.view.stage = .priority passed := now
  have is : (aim own .nothing state.view state.moves).is (.cast card spent target) = true := by
    unfold strategy at played
    dsimp only at played
    split at played
    · rename_i move found
      subst played
      rcases Option.or_eq_some_iff.mp found with found | ⟨_, found⟩
      · have := List.find?_some found
        simp only [Bool.and_eq_true] at this
        exact this.1
      · exact absurd (List.find?_some found) (by simp)
    · rename_i none_
      rcases Option.or_eq_none_iff.mp none_ with ⟨_, noPass⟩
      exact absurd (List.find?_eq_none.mp noPass .pass pass) (by simp)
  have planned : Planned state.view card := by
    refine sound_priority own .nothing state.view state.moves card spent target ?_
    simpa only [aim, viewed] using is
  rcases planned with instant | candidate
  · have kind := (List.mem_filter.mp (List.mem_mergeSort.mp instant)).2
    revert creature kind
    unfold Card.isCreature
    cases card.kind <;> simp
  · intro found
    exact available_unseen _ _ card candidate legend found

/-- Spec: KEY-1.1, "a block of a flying attacker".
Why: the filter on the actual pair must rule out ground blockers without reach. -/
theorem key_1_1 : Spec.KEY_1_1 := by
  refine ⟨?_, ?_⟩
  · intro state blocker attacker legal
    obtain ⟨_, _, _, target, has, named, source, member, number, reaches⟩ :=
      State.block_mem legal
    exact ⟨target, has, named, source, member, number, of_decide_eq_true reaches⟩
  · intro state blocker attacker stage member creature untapped free needs attacking flies
    have reaches : blocker.canReach attacker = true := decide_eq_true flies
    have option : Move.block blocker.number attacker.number ∈ state.blockOptions := by
      refine List.mem_flatMap.mpr ⟨blocker, List.mem_filter.mpr ⟨member, ?_⟩,
        List.mem_map.mpr ⟨attacker, List.mem_filter.mpr ⟨attacking, reaches⟩, rfl⟩⟩
      simp only [creature, untapped, Bool.not_false, Bool.and_true, Bool.true_and,
        Bool.not_eq_true', List.any_eq_false]
      intro pair found same
      have named : pair.1 = blocker.number := by simpa using same
      exact free pair.2 (by rw [← named]; exact found)
    unfold State.moves
    simp only [stage]
    unfold State.declare
    split
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨option, by
        simp [Move.participant, State.canStart, needs]⟩)
    · split
      · revert option
        cases state.blockOptions with
        | nil => simp
        | cons => simp [orDone]
      · exact List.mem_append_left _ option
    · exact List.mem_append_left _ option

/-- Spec: KEY-1.2, "a creature with defender is never a legal attacker".
Why: even a ready untapped defender stays out of the attack declaration. -/
theorem key_1_2 : Spec.KEY_1_2 := by
  intro state number legal
  obtain ⟨_, permanent, member, named, attacks, _⟩ := State.attack_mem legal
  simp only [Permanent.attacks, Bool.and_eq_true, decide_eq_true_eq] at attacks
  exact ⟨permanent, member, named, attacks.1.1.2⟩

/-- Spec: KEY-1.3, "attacking taps a creature exactly when it lacks vigilance".
Why: an attacker remains on the field and vigilance preserves its ability to tap. -/
theorem key_1_3 : Spec.KEY_1_3 := by
  intro state next number legal moved
  obtain ⟨_, permanent, has, named, attacks, _⟩ := State.attack_mem legal
  cases moved
  simp only [Permanent.attacks, Bool.and_eq_true, Bool.not_eq_true'] at attacks
  have kept : permanent.onAttack ∈
      ((state.player state.acting).change number Permanent.onAttack).battlefield :=
    List.mem_map.mpr ⟨permanent, has, by simp [named]⟩
  refine ⟨permanent, has, named, permanent.onAttack, ?_, named, by
    simp [Permanent.onAttack, attacks.2]⟩
  cases side : state.acting <;> rw [side] at kept <;> exact kept

/-- Spec: COMBAT-1.1, "only an untapped creature of the defending player blocks, one attacker,
once".
Why: a creature that blocked twice would stop two attacks. -/
theorem combat_1_1 : Spec.COMBAT_1_1 := by
  intro first mine theirs state reached blocker attacker legal
  obtain ⟨stage, blocks, free, attacking⟩ := State.block_mem legal
  rw [(Inv.reached reached).blocking stage] at blocks
  obtain ⟨target, has, named, _⟩ := attacking
  refine ⟨blocks, fun other member => ?_, target, has, named⟩
  have : state.blocks.any (·.1 = blocker) = true :=
    List.any_eq_true.mpr ⟨_, member, decide_eq_true rfl⟩
  rw [free] at this
  cases this

/-- Spec: COMBAT-2.1, "creatures that die do so together, and nothing arrives with them".
Why: a number gone and a number come in one move would be a creature replaced. -/
theorem combat_2_1 : Spec.COMBAT_2_1 := by
  rintro state next move settled legal moved ⟨gone, was, _, missing⟩ permanent here
  have old : ∀ side, ∀ p ∈ (state.player side).battlefield, p.dies = false := by
    intro side p member
    refine settled p ?_
    cases side
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have members : ∀ (of : State) (p : Permanent),
      p ∈ Spec.permanents of ↔ ∃ side, p ∈ (of.player side).battlefield := by
    intro of p
    refine List.mem_append.trans ⟨?_, fun ⟨side, member⟩ => ?_⟩
    · exact fun member => member.elim (⟨.a, ·⟩) (⟨.b, ·⟩)
    · cases side
      · exact .inl member
      · exact .inr member
  -- Either no number is new, or every permanent stays.
  have either : (∀ side, ((next.player side).battlefield.map (·.number)).Sublist
        ((state.player side).battlefield.map (·.number))) ∨
      ∀ side, ∀ p ∈ (state.player side).battlefield, p ∈ (next.player side).battlefield := by
    have granted : ∀ {before : State} {to : Side} {passed : Bool},
        before.grant to passed = .next next →
        ∀ side, next.player side = (before.player side).sweep := by
      intro before to passed done
      obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next done
      exact players
    have fewer : ∀ {before : State} {to : Side} {passed : Bool},
        before.grant to passed = .next next →
        (∀ side, ((before.player side).battlefield.map (·.number)).Sublist
          ((state.player side).battlefield.map (·.number))) →
        ∀ side, ((next.player side).battlefield.map (·.number)).Sublist
          ((state.player side).battlefield.map (·.number)) := by
      intro before to passed done less side
      rw [granted done side]
      exact (List.filter_sublist.map _).trans (less side)
    have stay : ∀ {before : State} {to : Side} {passed : Bool},
        before.grant to passed = .next next →
        (∀ side, ∀ p ∈ (state.player side).battlefield, p ∈ (before.player side).battlefield) →
        ∀ side, ∀ p ∈ (state.player side).battlefield, p ∈ (next.player side).battlefield := by
      intro before to passed done more side p member
      rw [granted done side]
      exact List.mem_filter.mpr ⟨more side p member, by simp [old side p member]⟩
    have ended : ∀ {before : State},
        (∀ side, (before.player side).battlefield = (state.player side).battlefield) →
        before.advance = .next next →
        ∀ side, ((next.player side).battlefield.map (·.number)).Sublist
          ((state.player side).battlefield.map (·.number)) := by
      intro before same done side
      rw [← same side]
      exact (State.advance_advanced done).numbers side
    have dealt : ∀ {before : State} {to : Side} {passed : Bool},
        (∀ side, (before.player side).battlefield = (state.player side).battlefield) →
        before.deal.grant to passed = .next next →
        ∀ side, ((next.player side).battlefield.map (·.number)).Sublist
          ((state.player side).battlefield.map (·.number)) := by
      intro before to passed same done
      refine fewer done fun side => ?_
      obtain ⟨_, _, _, _, _, _, _, players⟩ := State.deal_next before
      rw [← same side]
      exact (players side).numbers
    have retained {player : Player} {p : Permanent} {number : Nat} {card : Card}
        (h : p ∈ player.battlefield) : p ∈ (player.enter number card).battlefield := by
      exact List.mem_append_left _ h
    cases move with
    | land card =>
      refine .inr (stay moved fun side p member => ?_)
      cases side <;> cases acting : state.acting <;>
        simp [State.update, State.player, acting] at member ⊢ <;>
        first | exact member | exact retained member
    | cast card spent target =>
      refine .inl (fewer moved fun side => .of_eq ?_)
      cases side <;> cases acting : state.acting <;> simp [State.update, State.player, acting]
    | activate number ability spent target =>
      obtain ⟨permanent, used, found, done⟩ := State.activate_some legal
      simp only [State.apply] at moved
      rw [found, done] at moved
      refine .inl (fewer moved fun side => ?_)
      have numbers : (used.battlefield.map (·.number)).Sublist
          ((state.player state.acting).battlefield.map (·.number)) := by
        obtain ⟨front, permanent', back, paid, split, _, among, _, _, cases⟩ :=
          useAbility_some done
        rw [split]
        rcases cases with ⟨_, battlefield, _⟩ | ⟨now, source, battlefield, _⟩
        · rw [battlefield]
          exact ((List.sublist_cons_self ..).append_left _).map _
        · have named : now.number = permanent'.number := by
            obtain ⟨_, _, _, _, _, _, _, shape⟩ := payFrom_parts _ _ _ among
            rw [source] at shape
            split at shape
            · cases shape
            · split at shape <;> (cases shape; rfl)
          rw [battlefield]
          exact .of_eq (by simp [named])
      cases mana : ability.isMana <;> cases side <;> cases acting : state.acting <;>
        simp only [State.update, State.player, acting, Bool.false_eq_true, ↓reduceIte]
          at numbers ⊢ <;>
        first | exact numbers | exact .refl _
    | keep number =>
      simp only [State.apply] at moved
      split at moved
      · refine .inl (fewer moved fun side => ?_)
        rw [State.update_player]
        split
        · rename_i mine
          rw [mine]
          exact (Kept.keep _ number).numbers
        · exact .refl _
      · cases moved
        exact .inl fun _ => .refl _
    | pass =>
      simp only [State.apply, State.pass] at moved
      split at moved
      · exact .inl (fewer moved fun _ => .refl _)
      · split at moved
        · rename_i top rest _
          have kept : ∀ (controller : Side) (traits : List Keyword)
              (effects : List Effect) (target : Option Target) (side : Side),
              ((({ state with stack := rest } : State).attempt controller traits effects
                target).player side).battlefield.map (·.number) |>.Sublist
                  ((state.player side).battlefield.map (·.number)) := by
            intro controller traits effects target side
            have := ((State.attempt_kept { state with stack := rest } controller traits effects
              target).2.2.2.2 side).numbers
            cases side <;> exact this
          cases top with
          | ability controller source effects target =>
            exact .inl (fewer moved (kept controller (({ state with stack := rest } : State).sourceTraits source) effects target))
          | spell controller card target =>
            simp only [State.resolve] at moved
            split at moved
            · refine .inr (stay moved fun side p member => ?_)
              cases side <;> cases controller <;>
                simp [State.update, State.player] at member ⊢ <;>
                first | exact member | exact retained member
            · refine .inl (fewer moved fun side => ?_)
              have buried : ∀ after : State, ((after.player side).battlefield.map (·.number)).Sublist
                    ((state.player side).battlefield.map (·.number)) →
                  (((after.update controller fun player => { player with
                        graveyard := player.graveyard ++ [card] }).player side).battlefield.map
                      (·.number)).Sublist ((state.player side).battlefield.map (·.number)) := by
                intro after less
                rw [State.update_player]
                split
                · rename_i mine
                  rw [← mine]
                  exact less
                · exact less
              exact buried _ (kept controller _ _ _ side)
        · exact .inl (ended (fun _ => rfl) moved)
      · cases moved
        exact .inl fun _ => .refl _
    | attack number =>
      cases moved
      refine .inl fun side => .of_eq ?_
      have same : ∀ battlefield : List Permanent, (battlefield.map fun p =>
          if p.number = number then p.onAttack else p).map (·.number)
            = battlefield.map (·.number) := by
        intro battlefield
        rw [List.map_map]
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply]
        split <;> rfl
      cases side <;> cases acting : state.acting <;>
        simp [State.update, State.player, Player.change, acting, same]
    | block blocker attacker =>
      cases moved
      exact .inl fun side => by cases side <;> exact .refl _
    | done =>
      simp only [State.apply] at moved
      cases now : state.stage <;> rw [now] at moved <;> simp only at moved
      case attacking => exact .inl (fewer moved fun _ => .refl _)
      case blocking => exact .inl (fewer moved fun _ => .refl _)
      case dividing => exact .inl (dealt (fun _ => rfl) moved)
      case discarding => exact .inl (ended (fun _ => rfl) moved)
      case keeping => exact .inl (ended (fun _ => rfl) moved)
      case priority =>
        cases moved
        exact .inl fun _ => .refl _
    | assign blocker =>
      simp only [State.apply] at moved
      split at moved
      · exact .inl (dealt (fun side => by cases side <;> rfl) moved)
      · cases moved
        exact .inl fun side => by cases side <;> exact .refl _
    | discard card =>
      have same : ∀ side, ((state.update state.acting fun player => { player with
          hand := player.hand.erase card, graveyard := player.graveyard ++ [card] }).player
            side).battlefield = (state.player side).battlefield := by
        intro side
        rw [State.update_player]
        split
        · rename_i mine
          rw [mine]
        · rfl
      simp only [State.apply] at moved
      split at moved
      · cases moved
        exact .inl fun side => .of_eq (congrArg _ (same side))
      · exact .inl (ended same moved)
  rcases either with fewer | stay
  · obtain ⟨side, member⟩ := (members next permanent).mp here
    obtain ⟨before, inside, same⟩ := List.mem_map.mp
      ((fewer side).subset (List.mem_map_of_mem (f := (·.number)) member))
    exact List.mem_map.mpr ⟨before, (members state before).mpr ⟨side, inside⟩, same⟩
  · obtain ⟨side, member⟩ := (members state gone).mp was
    exact absurd (List.mem_map_of_mem (f := (·.number))
      ((members next gone).mpr ⟨side, stay side gone member⟩)) missing

/-- Spec: COMBAT-3.1.
Why: zero toughness always kills, but lethal damage requires a destructible creature. -/
theorem combat_3_1 : Spec.COMBAT_3_1 := by
  intro first mine theirs state reached permanent member creature
  have alive := (Inv.reached reached).settled permanent member
  simp only [Permanent.dies, creature, Bool.true_and, decide_eq_false_iff_not] at alive
  exact ⟨Nat.pos_of_ne_zero (fun zero => alive (.inl zero)),
    fun destructible => Nat.lt_of_not_le (fun lethal => alive (.inr ⟨.inl lethal, destructible⟩))⟩

/-- Spec: KEY-1.4.
Why: a creature outside its damage step contributes no power. -/
theorem key_1_4 : Spec.KEY_1_4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro state p member
    have changed : p.mark state.phase (state.toAttacker p) ∈
        ((state.player state.active).battlefield.map fun q => q.mark state.phase (state.toAttacker q)) :=
      List.mem_map_of_mem (f := fun q => q.mark state.phase (state.toAttacker q)) member
    unfold State.deal
    cases side : state.active <;> rw [side] at changed <;> exact changed
  · intro state p member
    have changed : p.mark state.phase (state.toBlocker p) ∈
        ((state.player state.active.other).battlefield.map fun q => q.mark state.phase (state.toBlocker q)) :=
      List.mem_map_of_mem (f := fun q => q.mark state.phase (state.toBlocker q)) member
    unfold State.deal
    cases side : state.active <;> rw [side] at changed <;> exact changed
  · intro state attacker blocker attacking blocks
    constructor
    · intro strikes
      refine List.mem_filterMap.mpr ⟨attacker, attacking, ?_⟩
      have among : (state.blockersOf attacker.number).any
          (fun x => decide (x.number = blocker.number)) = true :=
        List.any_eq_true.mpr ⟨blocker, blocks, by simp⟩
      simp [strikes, among]
    · intro creature
      have declared : attacker.number ∈ state.attackers := by
        have both := (List.mem_filter.mp attacking).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at both
        exact both.2
      simp only [State.toAttacker, creature, declared, decide_true, Bool.and_self, ↓reduceIte]
      exact List.mem_map_of_mem (f := fun p => (p, p.combatPower state.phase)) blocks
  refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · by_cases first : .firstStrike ∈ p.keywords <;>
      by_cases twice : .doubleStrike ∈ p.card.keywords <;>
      simp [Permanent.combatPower, Permanent.strikes, first, twice]
  · intro hits later same marked
    have struck : later.struckEarly = p.strikes true := by simpa [Permanent.mark, Permanent.note] using marked
    by_cases first : .firstStrike ∈ p.keywords <;>
      by_cases twice : .doubleStrike ∈ p.card.keywords <;>
      simp [Permanent.combatPower, Permanent.strikes, same, struck, first, twice]
  · intro state attacker free
    have unblocked : state.blocks.any (·.2 = attacker.number) = false := by
      simpa [List.any_eq_false] using fun a b found => free (a, b) found
    simp [State.toPlayer, unblocked]

/-- Spec: KEY-1.5.
Why: one positive strike is enough, even when several blockers deal damage together, and a
permanent that dies is gone before anyone has priority. -/
theorem key_1_5 : Spec.KEY_1_5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro p source phase amount hits creature vulnerable member positive deadly
    have touched : (p.mark phase hits).touched = true :=
      List.any_eq_true.mpr ⟨(source, amount), member, by simp [positive, deadly]⟩
    have same : (p.mark phase hits).card = p.card := rfl
    have traits : (p.mark phase hits).keywords = p.keywords := rfl
    simp [Permanent.dies, same, traits, creature, vulnerable, touched]
  · intro state traits amount number side p member named deadly positive
    have changed : { p with damage := p.damage + amount, touched := true } ∈
        ((state.player side).change number fun permanent =>
          { permanent with
            damage := permanent.damage + amount
            touched := permanent.touched || decide (0 < amount ∧ .deathtouch ∈ traits) }
          ).battlefield :=
      List.mem_map.mpr ⟨p, member, by simp [named, positive, deadly]⟩
    cases side <;> exact changed
  · intro first mine theirs state reached _ _ permanent member creature vulnerable
    have alive := (Inv.reached reached).settled permanent member
    simp only [Permanent.dies, creature, Bool.true_and, decide_eq_false_iff_not] at alive
    cases touched : permanent.touched with
    | false => rfl
    | true => exact absurd (.inr ⟨.inr touched, vulnerable⟩) alive

/-- Spec: KEY-1.6.
Why: every surviving blocker witnesses the block and must have a lethal assignment, and the
strategy stops assigning once none is required. -/
theorem key_1_6 : Spec.KEY_1_6 := by
  refine ⟨fun state attacker blocker => by simp [State.lethal], ?_, ?_⟩
  · intro state attacker blocked no
    simp [State.toPlayer, blocked, no]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro state attacker blocker member positive
    have pair := (List.mem_filter.mp member).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pair
    have blocked : state.blocks.any (·.2 = attacker.number) = true :=
      List.any_eq_true.mpr ⟨(blocker.number, attacker.number), pair.2, by simp⟩
    simp only [State.toPlayer, blocked, ↓reduceIte] at positive
    split at positive
    · rename_i allowed
      exact ⟨allowed.1, List.all_eq_true.mp allowed.2 blocker member⟩
    · omega
  · intro state attacker blocked tramples lethal
    have all : (state.blockersOf attacker.number).all (state.lethal attacker) = true :=
      List.all_eq_true.mpr lethal
    simp [State.toPlayer, State.owed, blocked, tramples, all]
  · intro state number
    simp only [State.required, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Bool.and_eq_false_imp, decide_eq_true_eq]
  · intro own state blocker stage chosen
    have moves : state.moves = state.divisionMoves := by
      simp only [State.moves, stage]
    have wanted : aim own .nothing state.view state.moves = .make .done := by
      have : state.view.stage = .dividing := stage
      simp only [aim, this]
    by_cases any : ∃ move ∈ state.moves,
        (aim own .nothing state.view state.moves).is move = true
    · obtain ⟨_, found⟩ := choice_wanted any
      rw [chosen, wanted] at found
      simp [Aim.is] at found
    · have none_ : state.moves.find? (fun move =>
          (aim own .nothing state.view state.moves).is move
            && keeps .nothing state.view move) = none := by
        refine List.find?_eq_none.mpr fun move member => ?_
        simp only [Bool.and_eq_true, not_and]
        exact fun is => absurd ⟨move, member, is⟩ any
      have noPass : state.moves.find? (· = .pass) = none := by
        refine List.find?_eq_none.mpr fun move member => ?_
        rw [moves] at member
        unfold State.divisionMoves orDone at member
        rcases List.mem_append.mp member with member | member
        · split at member
          · simp only [List.mem_singleton] at member
            subst member
            simp
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
            simp
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
          simp
      have first : ∃ n rest, state.moves = .assign n :: rest ∧ state.required n = true := by
        cases required : state.divisions.filter state.required with
        | nil =>
          refine absurd ⟨.done, ?_, by rw [wanted]; simp [Aim.is]⟩ any
          rw [moves]
          simp [State.divisionMoves, required, orDone]
        | cons n others =>
          refine ⟨n, _, by rw [moves]; simp [State.divisionMoves, required, orDone]; rfl, ?_⟩
          exact (List.mem_filter.mp (required ▸ List.mem_cons_self .. :
            n ∈ state.divisions.filter state.required)).2
      obtain ⟨n, rest, shape, needed⟩ := first
      have head : Spec.played own state = .assign n := by
        show (strategy own .nothing state.view state.moves _).val = .assign n
        unfold strategy
        dsimp only
        split
        · rename_i found
          rw [none_, noPass] at found
          cases found
        · simp [shape]
      rw [head] at chosen
      injection chosen with same
      exact same ▸ needed

/-- Spec: KEY-1.7.
Why: gains from both armies use damage before any casualties leave the battlefield. -/
theorem key_1_7 : Spec.KEY_1_7 := by
  refine ⟨?_, ?_⟩
  · intro state
    refine ⟨fun p member => List.mem_map_of_mem (f := fun q => (q, state.toPlayer q)) member, ?_⟩
    have dealt : state.attackerHits = state.playerHits ++
        (state.player state.active.other).battlefield.flatMap state.toBlocker := rfl
    have returned : state.blockerHits =
        (state.player state.active).battlefield.flatMap state.toAttacker := rfl
    simp only [← dealt, ← returned]
    change _ ∧ _
    unfold State.deal lifelinkGain
    cases side : state.active <;> exact ⟨rfl, rfl⟩
  · intro state controller traits amount target linked present
    simp only [State.act, present, ↓reduceIte]
    cases target with
    | player side =>
      cases controller <;> cases side <;>
        simp [State.linked, linked, State.affect, State.update, State.player]
    | permanent number =>
      cases controller <;>
        simp [State.linked, linked, State.affect, State.update, State.both, State.player,
          Player.change]

/-- Spec: KEY-1.8.
Why: sweeping keeps a positive-toughness indestructible permanent with all its damage, and a
destroy effect leaves it where it is. -/
theorem key_1_8 : Spec.KEY_1_8 := by
  refine ⟨?_, ?_⟩
  · intro player p present protectedCard positive
    exact ⟨p, List.mem_filter.mpr ⟨present, by
      simp [Permanent.dies, protectedCard, Nat.ne_of_gt positive]⟩, rfl⟩
  · intro state traits number p _ _ _ found protectedCard
    simp [State.affect, found, protectedCard]

/-- Spec: KEY-1.10.
Why: priority is given only once nobody has two legends of a name, and whoever chooses may keep
any of theirs. -/
theorem key_1_10 : Spec.KEY_1_10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro player number kept found distinct
    obtain ⟨front, back, split, at_, named⟩ := lookup_split found
    have apart : ∀ p, p ∈ front ∨ p ∈ back → p.number ≠ number := by
      rw [split, List.map_append, List.map_cons] at distinct
      intro p member same
      obtain ⟨_, tail, disjoint⟩ := List.nodup_append.mp distinct
      rcases member with member | member
      · exact disjoint _ (List.mem_map_of_mem member) _ List.mem_cons_self
          (same.trans named.symm)
      · exact (List.nodup_cons.mp tail).1 (named ▸ same ▸ List.mem_map_of_mem member)
    have before := fun p member => apart p (.inl member)
    have later := fun p member => apart p (.inr member)
    have first : player.battlefield.take (place player.battlefield number) = front := by
      rw [at_, split, List.take_left]
    have rest : player.battlefield.drop (place player.battlefield number + 1) = back := by
      rw [at_, split, ← List.drop_drop, List.drop_left]
      rfl
    constructor
    · simp only [Player.keep, found, first, rest]
      conv => rhs; rw [split, List.filter_append, List.filter_cons_of_pos (by simp [named])]
      congr 1
      · exact List.filter_congr fun p member => by simp [before p member]
      · congr 1
        exact List.filter_congr fun p member => by simp [later p member]
    · simp only [Player.keep, found, first, rest]
      conv => rhs; rw [split, List.filter_append, List.filter_cons_of_neg (by simp [named])]
      congr 2
      congr 1
      · exact List.filter_congr fun p member => by simp [before p member]
      · exact List.filter_congr fun p member => by simp [later p member]
  · intro state side number now
    simp [State.apply, now]
  · intro first mine theirs state reached passed now side legend legendary
    have clean := (Inv.reached reached).single ⟨passed, now⟩ side
    simp only [Player.conflicted, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      not_and] at clean
    by_cases member : legend ∈ (state.player side).battlefield.map (·.card)
    · have := clean legend member legendary
      omega
    · simp [List.count_eq_zero.mpr member]
  · intro state side permanent now distinct member shared
    have offered : permanent.number ∈ (state.player state.acting).keepable :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem member, by
        rw [lookup_of_mem distinct member]
        simpa using shared⟩
    unfold State.moves
    rw [now]
    simp only
    cases held : (state.player state.acting).keepable with
    | nil =>
      rw [held] at offered
      cases offered
    | cons first rest =>
      rw [held] at offered
      exact List.mem_map_of_mem (f := Move.keep) offered

/-! ## Spells -/

/-- Spec: SPELL-1.1, "with something on the stack, two passes resolve it and the step goes on".
Why: a step that ended with a spell unresolved would lose it. -/
theorem spell_1_1 : Spec.SPELL_1_1 := by
  intro state next top rest priority stack moved
  simp only [State.apply, State.pass, priority, stack] at moved
  have within := (State.resolve_within (state := { state with stage := .priority true }) stack
    (legal := True)).granted moved
  exact ⟨within.turn, within.phase⟩

/-- Spec: SPELL-2.1 and KEY-1.9.
Why: spells and abilities select from the same filtered target list. -/
private theorem aimed_target {state : State} {target : Target} (aimed : Spec.aimedAt state target) :
    ∃ effect, target ∈ state.targets effect := by
  have among : ∀ effects : List Effect, some target ∈ state.aims effects →
      ∃ effect, target ∈ state.targets effect := by
    intro effects aimed
    unfold State.aims at aimed
    split at aimed
    · cases List.mem_singleton.mp aimed
    · rename_i first _ _
      obtain ⟨_, inside, same⟩ := List.mem_map.mp aimed
      cases same
      exact ⟨first, (List.mem_filter.mp inside).1⟩
  rcases aimed with ⟨card, spent, legal⟩ | ⟨number, ability, spent, legal⟩
  · obtain ⟨_, _, _, casting⟩ := State.cast_mem legal
    obtain ⟨_, _, same, _, creature, other⟩ := State.casts_shape casting
    cases same
    cases kind : card.isCreature
    · exact among _ (other kind)
    · cases (creature kind).2
  · obtain ⟨_, used⟩ := State.activate_mem legal
    obtain ⟨_, ability', _, _, _, _, _, same, aimed⟩ := State.uses_shape used
    cases same
    exact among _ aimed

/-- Spec: SPELL-2.1, "a target is a player or a permanent on the battlefield".
Why: nothing else can be aimed at. -/
theorem spell_2_1 : Spec.SPELL_2_1 := by
  intro state target aimed
  obtain ⟨effect, member⟩ := aimed_target aimed
  rcases List.mem_append.mp (List.mem_filter.mp member).1 with player | permanent
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at player
    rcases player with rfl | rfl <;> exact .inl ⟨_, rfl⟩
  · obtain ⟨p, inside, rfl⟩ := List.mem_map.mp permanent
    exact .inr ⟨p, inside, rfl⟩

/-- Spec: KEY-1.9.
Why: a protected opposing permanent fails the target filter for every effect. -/
theorem key_1_9 : Spec.KEY_1_9 := by
  constructor
  · intro state controller effect number legal q member named hexproof
    unfold State.legal at legal
    cases found : state.find number with
    | none => simp [found] at legal
    | some p =>
      simp only [found, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at legal
      exact legal.2 q member (by simp [named, hexproof])
  intro state p present protectedCard aimed
  obtain ⟨effect, member⟩ := aimed_target aimed
  have legal := (List.mem_filter.mp member).2
  have blocked : (state.player state.acting.other).battlefield.any (fun q =>
      q.number == p.number && decide (.hexproof ∈ q.keywords)) = true :=
    List.any_eq_true.mpr ⟨p, present, by simp [protectedCard]⟩
  simp only [State.legal] at legal
  split at legal <;> simp [blocked] at legal

/-- Spec: SPELL-3.1 and SPELL-3.2.
Why: what each legal move does to the stack. -/
theorem State.stack_moves {state next : State} {move : Move}
    (moved : state.apply move = .next next) :
    next.stack = state.stack ∨ (∃ object, next.stack = object :: state.stack) ∨
      (move = .pass ∧ state.stage = .priority true ∧ ∃ top, state.stack = top :: next.stack) := by
  have granted : ∀ {before : State} {side : Side} {passed : Bool},
      before.grant side passed = .next next → next.stack = before.stack := by
    intro before side passed done
    obtain ⟨_, _, _, _, stack, _⟩ := State.grant_next done
    exact stack
  have dealt : ∀ {before : State} {side : Side} {passed : Bool},
      before.stack = state.stack → before.deal.grant side passed = .next next →
      next.stack = state.stack := fun same done =>
    (granted done).trans ((State.deal_next _).2.2.2.1.trans same)
  have ended : ∀ {before : State}, before.stack = state.stack → before.advance = .next next →
      next.stack = state.stack := fun same done =>
    (State.advance_advanced done).stack.trans same
  have updated := fun side change => (State.update_rest state side change).2.2.2.2.2.1
  cases move with
  | land card =>
    exact .inl ((granted moved).trans (updated _ _))
  | cast card spent target => exact .inr (.inl ⟨_, granted moved⟩)
  | activate number ability spent target =>
    simp only [State.apply] at moved
    split at moved
    · cases mana : ability.isMana <;> simp only [mana, Bool.false_eq_true, ↓reduceIte] at moved
      · exact .inr (.inl ⟨_, (granted moved).trans (congrArg (_ :: ·) (updated _ _))⟩)
      · exact .inl ((granted moved).trans (updated _ _))
    · cases moved
      exact .inl rfl
  | pass =>
    simp only [State.apply, State.pass] at moved
    split at moved
    · exact .inl (granted moved)
    · rename_i priority
      split at moved
      · rename_i top rest stacked
        refine .inr (.inr ⟨rfl, priority, top, ?_⟩)
        rw [stacked, granted moved]
        congr 1
        exact (State.resolve_keeps { state with stack := rest } top).2.2.2.1.symm
      · exact .inl (ended rfl moved)
    · cases moved
      exact .inl rfl
  | attack number =>
    cases moved
    exact .inl (updated _ _)
  | block blocker attacker =>
    cases moved
    exact .inl rfl
  | done =>
    simp only [State.apply] at moved
    cases now : state.stage <;> rw [now] at moved <;> simp only at moved
    case attacking => exact .inl (granted moved)
    case blocking => exact .inl (granted moved)
    case dividing => exact .inl (dealt rfl moved)
    case discarding => exact .inl (ended rfl moved)
    case keeping => exact .inl (ended rfl moved)
    case priority =>
      cases moved
      exact .inl rfl
  | keep number =>
    simp only [State.apply] at moved
    split at moved
    · exact .inl ((granted moved).trans (updated _ _))
    · cases moved
      exact .inl rfl
  | assign blocker =>
    simp only [State.apply] at moved
    split at moved
    · exact .inl (dealt (before := { state with assigned := blocker :: state.assigned }) rfl
        moved)
    · cases moved
      exact .inl rfl
  | discard card =>
    simp only [State.apply] at moved
    split at moved
    · cases moved
      exact .inl (updated _ _)
    · exact .inl (ended (updated _ _) moved)

/-- Spec: SPELL-3.1, "the last spell or ability put on the stack resolves first".
Why: it is what answering one is. -/
theorem spell_3_1 : Spec.SPELL_3_1 := by
  constructor
  · intro state next move _ moved
    rcases State.stack_moves moved with same | pushed | ⟨_, _, popped⟩
    · exact .inl same
    · exact .inr (.inl pushed)
    · exact .inr (.inr popped)
  · intro state top rest priority stack
    show state.pass = _
    simp only [State.pass, priority, stack]

/-- Spec: SPELL-3.2, "nothing resolves until both players have passed in turn".
Why: each must have had the chance to answer. -/
theorem spell_3_2 : Spec.SPELL_3_2 := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro state next move _ moved shorter
    rcases State.stack_moves moved with same | ⟨object, pushed⟩ | ⟨pass, priority, _⟩
    · rw [same] at shorter
      exact absurd shorter (Nat.lt_irrefl _)
    · rw [pushed, List.length_cons] at shorter
      omega
    · exact ⟨pass, priority⟩
  intro state next move legal moved passed
  have granted : ∀ {before : State} {side : Side},
      before.grant side false = .next next → False := by
    intro before side done
    obtain ⟨_, _, _, shape, _⟩ := State.grant_next done
    rcases shape with ⟨_, stage, _⟩ | stage <;> rw [stage] at passed <;> cases passed
  have ended : ∀ {before : State}, before.advance = .next next → False :=
    fun done => (State.advance_advanced done).unpassed passed
  have kept : state.stage ≠ .priority true → next.stage = state.stage → False :=
    fun differs same => differs (same.symm.trans passed)
  cases move with
  | land card => exact (granted moved).elim
  | cast card spent target => exact (granted moved).elim
  | activate number ability spent target =>
    obtain ⟨_, _, found, done⟩ := State.activate_some legal
    simp only [State.apply] at moved
    rw [found, done] at moved
    exact (granted moved).elim
  | pass =>
    refine ⟨rfl, ?_⟩
    obtain ⟨⟨before, stage⟩, _⟩ :=
      State.priority_of_mem legal (.inr (.inr (.inr rfl)))
    simp only [State.apply, State.pass, stage] at moved
    cases before with
    | false =>
      obtain ⟨_, _, _, shape, _⟩ := State.grant_next moved
      rcases shape with ⟨acting, _⟩ | staged
      · exact ⟨stage, acting⟩
      · rw [staged] at passed
        cases passed
    | true =>
      simp only at moved
      split at moved
      · exact (granted moved).elim
      · exact (ended moved).elim
  | attack number =>
    obtain ⟨stage, _⟩ := State.attack_mem legal
    cases moved
    refine (kept (by rw [stage]; nofun) ?_).elim
    exact (State.update_rest state _ _).2.2.2.2.1
  | block blocker attacker =>
    obtain ⟨stage, _⟩ := State.block_mem legal
    cases moved
    exact (kept (by rw [stage]; nofun) rfl).elim
  | done =>
    simp only [State.apply] at moved
    cases stage : state.stage <;> rw [stage] at moved <;> simp only at moved
    case attacking => exact (granted moved).elim
    case blocking => exact (granted moved).elim
    case dividing => exact (granted moved).elim
    case discarding => exact (ended moved).elim
    case keeping => exact (ended moved).elim
    case priority =>
      unfold State.moves at legal
      rw [stage] at legal
      simp only at legal
      rcases State.mem_priorityMoves.mp legal with ⟨_, same, _⟩ | ⟨_, _, _, cast⟩ |
        ⟨_, _, used⟩ | pass
      · cases same
      · obtain ⟨_, _, same, _⟩ := State.casts_shape cast
        cases same
      · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := State.uses_shape used
        cases same
      · cases pass
  | keep number =>
    obtain ⟨⟨side, stage⟩, _⟩ := State.keep_mem legal
    simp only [State.apply, stage] at moved
    obtain ⟨_, _, _, shape, _⟩ := State.grant_next moved
    rcases shape with ⟨_, later, _⟩ | later <;> rw [later] at passed <;> cases passed
  | assign blocker =>
    obtain ⟨stage, _⟩ := State.assign_mem legal
    simp only [State.apply] at moved
    split at moved
    · exact (granted moved).elim
    · cases moved
      exact (kept (by rw [stage]; nofun) rfl).elim
  | discard card =>
    obtain ⟨stage, _⟩ := State.discard_mem legal
    simp only [State.apply] at moved
    split at moved
    · cases moved
      refine (kept (by rw [stage]; nofun) ?_).elim
      exact (State.update_rest state _ _).2.2.2.2.1
    · exact (ended moved).elim

/-- Spec: SPELL-4.1, "a spell or ability whose target is no longer legal does nothing".
Why: a creature that has gone cannot be damaged. -/
theorem spell_4_1 : Spec.SPELL_4_1 := by
  intro state source controller card effects target illegal
  have nothing : ∀ traits, state.attempt controller traits effects (some target) = state := by
    intro traits
    obtain ⟨effect, among, aimed, no⟩ := illegal
    refine ite_eq_right fun legal => ?_
    simp only [Option.all_some, State.legalAim, List.all_eq_true] at legal
    have := legal effect (List.mem_filter.mpr ⟨among, aimed⟩)
    rw [no] at this
    cases this
  refine ⟨nothing _, fun noncreature has => ?_⟩
  simp only [State.resolve, noncreature, Bool.false_eq_true, ↓reduceIte, has, nothing]

/-! ## Holding mana -/

/-- Spec: HOLD-1.1, "a strategy that holds mana makes no move that leaves it unpayable".
Why: held mana that could be spent is not held. -/
theorem hold_1_1 : Spec.HOLD_1_1 := by
  intro own hold state next settled move spends moved me after payable_before
  have legal : move ∈ state.moves := Subtype.property _
  have priority : ∃ passed, state.stage = .priority passed := by
    rcases spends with ⟨card, spent, target, same⟩ | ⟨number, ability, spent, target, same⟩
    · exact (State.cast_mem (same ▸ legal)).1
    · exact (State.activate_mem (same ▸ legal)).1
  have kept : keeps hold state.view move = true := by
    have pass : .pass ∈ state.moves := by
      obtain ⟨passed, stage⟩ := priority
      unfold State.moves
      rw [stage]
      exact State.mem_priorityMoves.mpr (.inr (.inr (.inr rfl)))
    have notPass : move ≠ .pass := by
      rcases spends with ⟨_, _, _, same⟩ | ⟨_, _, _, _, same⟩ <;> rw [same] <;> nofun
    have choice : (strategy own hold state.view state.moves state.some_move).val = move := rfl
    unfold strategy at choice
    dsimp only at choice
    split at choice
    · rename_i chosen found
      simp only at choice
      subst choice
      rcases Option.or_eq_some_iff.mp found with found | ⟨_, found⟩
      · have both := List.find?_some found
        simp only [Bool.and_eq_true] at both
        exact both.2
      · exact absurd (of_decide_eq_true (List.find?_some
          (p := fun move : Move => decide (move = .pass)) found)) notPass
    · rename_i found
      rw [Option.or_eq_none_iff] at found
      exact absurd (decide_eq_true (rfl : Move.pass = .pass))
        (List.find?_eq_none.mp found.2 .pass pass)
  -- State-based actions take nothing when nothing was due to die.
  have finished : ∀ (before : State) (battlefield : List Permanent) (pool : List Color),
      (before.player state.acting).battlefield = battlefield →
      (before.player state.acting).pool = pool → (∀ p ∈ battlefield, p.dies = false) →
      before.grant state.acting false = .next next →
      payable hold pool (offers (sources battlefield)) = true →
        payable hold after.pool (offers (sources after.battlefield)) = true := by
    intro before battlefield pool field pooled fine done can
    obtain ⟨_, _, _, _, _, _, _, _, _, players⟩ := State.grant_next done
    have now : after = (before.player state.acting).sweep := players _
    have kept : (before.player state.acting).battlefield.filter (!·.dies) = battlefield := by
      rw [field]
      exact List.filter_eq_self.mpr fun p member => by simp [fine p member]
    rw [now]
    show payable hold (before.player state.acting).pool
      (offers (sources ((before.player state.acting).battlefield.filter _))) = true
    rw [kept, pooled]
    exact can
  have mine : ∀ p ∈ me.battlefield, p.dies = false := fun p member =>
    settled p (by
      show p ∈ state.a.battlefield ++ state.b.battlefield
      cases side : state.acting <;> simp only [me, side, State.player] at member
      · exact List.mem_append_left _ member
      · exact List.mem_append_right _ member)
  unfold keeps at kept
  rw [show state.view.battlefield = me.battlefield from rfl,
    show state.view.pool = me.pool from rfl, payable_before] at kept
  rcases spends with ⟨card, spent, target, same⟩ | ⟨number, ability, spent, target, same⟩
  · rw [same] at kept moved
    simp only [Bool.not_true, Bool.false_or] at kept
    refine finished _ me.battlefield (spent.foldl List.erase me.pool) ?_ ?_ mine moved kept
    · cases side : state.acting <;> simp [me, State.update, State.player, side]
    · cases side : state.acting <;> simp [me, State.update, State.player, side]
  · rw [same] at kept moved
    simp only [Bool.not_true, Bool.false_or] at kept
    simp only [State.apply] at moved
    split at moved
    case h_2 =>
      cases moved
      exact payable_before
    rename_i permanent used found done
    rw [show useAbility me.battlefield me.pool number ability spent = some used from done] at kept
    refine finished _ used.battlefield used.pool ?_ ?_ ?_ moved kept
    · cases mana : ability.isMana <;> cases side : state.acting <;>
        simp [State.update, State.player, side]
    · cases mana : ability.isMana <;> cases side : state.acting <;>
        simp [State.update, State.player, side]
    · obtain ⟨front, old, back, paid, split, _, among, _, _, left⟩ :=
        useAbility_some (show useAbility me.battlefield me.pool number ability spent = some used
          from done)
      have others : ∀ p ∈ front ++ back, p.dies = false := fun p member => mine p (by
        rw [split]
        rcases List.mem_append.mp member with early | late
        · exact List.mem_append_left _ early
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ late))
      rcases left with ⟨_, field, _⟩ | ⟨now, source, field, _⟩
      · rw [field]
        exact others
      · rw [field]
        intro p member
        rcases List.mem_append.mp member with early | late
        · exact others p (List.mem_append_left _ early)
        rcases List.mem_cons.mp late with rfl | later
        · have was := mine old (split ▸ List.mem_append_right _ List.mem_cons_self)
          have shape := (pay_parts _ _ _ _ among).2.2.1
          rw [source] at shape
          split at shape
          · cases shape
          split at shape <;> cases shape <;> exact was
        · exact others p (List.mem_append_right _ later)

/-! ## Events -/

/-- Spec: LOG-1.1.
Why: what a move reports is all it does, so a game can be shown or resumed from its events. -/
theorem log_1_1 : Spec.LOG_1_1 := by
  have alone : ∀ (state : State) (event : Event), state.rebuild [event] ≠ none →
      state.fits {} event = true := by
    intro state event ok
    unfold State.rebuild at ok
    split at ok
    · rename_i fits
      simp only [State.check, Bool.and_eq_true] at fits
      exact fits.1
    · exact absurd rfl ok
  refine ⟨fun _ _ _ _ reached move legal => ?_, fun state side number card ability target ok => ?_,
    fun state side card ok => ?_, fun state side card number ok => ?_,
    fun state side stage ok => ?_, fun state turn side ok => ?_, fun state side ok => ?_,
    fun state side passed ok => ?_, fun state side amount ok => ?_,
    fun state side amount ok => ?_⟩
  · have tidy := Tidy.reachable reached
    refine ⟨rfl, ?_⟩
    show (if _ then _ else none) = _
    rw [ite_eq_left (State.checked_events tidy (Inv.reached reached).single legal).1]
    exact State.replay_events tidy legal
  · unfold State.rebuild at ok
    split at ok
    · rename_i fits
      simp only [State.check, Bool.and_eq_true] at fits
      have named := fits.1
      simp only [State.fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at named
      obtain ⟨⟨acts, there | gone⟩, held⟩ := named
      · refine ⟨acts, held, ?_⟩
        cases found : lookup (state.player side).battlefield number with
        | none => rw [found] at there; cases there
        | some p =>
          rw [found] at there
          exact ⟨p, rfl, by simpa using there⟩
      · cases gone
    · exact absurd rfl ok
  · unfold State.rebuild at ok
    split at ok
    · rename_i fits
      simp only [State.check, Bool.and_eq_true] at fits
      simpa [State.fits] using fits.1
    · exact absurd rfl ok
  · unfold State.rebuild at ok
    split at ok
    · rename_i fits
      simp only [State.check, Bool.and_eq_true] at fits
      have later := fits.2
      cases stack : state.stack with
      | nil => exact absurd (by simp [State.replay, State.record, stack]) ok
      | cons top rest =>
        simp only [State.record, stack, State.fits, Memory.note, List.head?_cons,
          Bool.and_eq_true] at later
        have spell := later.1
        cases top with
        | ability => simp [Memory.spell] at spell
        | spell controller cast target =>
          simp only [Memory.spell, Bool.and_eq_true, decide_eq_true_eq] at spell
          exact ⟨target, rest, by rw [spell.1, spell.2]⟩
    · exact absurd rfl ok
  · have fits := alone _ _ ok
    cases stage <;> simp_all [State.fits]
  · simpa [State.fits] using alone _ _ ok
  · simpa [State.fits] using alone _ _ ok
  · simpa [State.fits] using alone _ _ ok
  · unfold State.rebuild at ok
    split at ok
    · rename_i fits
      simp only [State.check, Bool.and_eq_true] at fits
      have later := fits.2
      cases stack : state.stack with
      | nil => exact absurd (by simp [State.replay, State.record, stack]) ok
      | cons object rest =>
        simp only [State.record, stack, State.fits, Memory.note, List.head?_cons,
          Bool.and_eq_true] at later
        have gains := later.1
        refine ⟨object, rest, rfl, ?_⟩
        cases object <;> simpa [Object.controller] using gains
    · exact absurd rfl ok
  · have fits := alone _ _ ok
    simp only [State.fits, State.lifelinking, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at fits
    obtain ⟨p, member, linked, there⟩ := fits
    refine ⟨p, member, linked, ?_⟩
    split
    · rename_i mine
      simpa [mine] using there
    · rename_i theirs
      simpa [theirs] using there

/-- Spec: LOG-1.2.
Why: a whole game, replayed from its start. -/
theorem log_1_2 : Spec.LOG_1_2 := by
  intro first mine theirs start
  constructor
  · intro state reached
    induction reached with
    | start => exact ⟨[], .start⟩
    | move _ legal applied ih =>
      obtain ⟨events, logged⟩ := ih
      exact ⟨_, .move logged legal applied⟩
  intro state events logged
  have whole : Spec.Reachable start state ∧ start.replay events = some (.next state) ∧
      ∃ memory, start.Checked {} events memory ∧ memory = {} := by
    induction logged with
    | start => exact ⟨.start, rfl, _, start.checked_nil _, rfl⟩
    | move _ legal applied ih =>
      obtain ⟨reached, replayed, _, checked, rfl⟩ := ih
      have tidy := Tidy.reachable reached
      have done := State.replay_events tidy legal
      rw [applied] at done
      exact ⟨.move reached legal applied, by rw [State.replay_append _ replayed, done], _,
        State.checked_append replayed checked
          (State.checked_events tidy (Inv.reached reached).single legal), rfl⟩
  obtain ⟨reached, replayed, _, checked, rfl⟩ := whole
  refine ⟨?_, fun move legal winner won => ?_⟩
  · unfold State.rebuild
    rw [ite_eq_left checked.1, replayed]
  · have tidy := Tidy.reachable reached
    have both := State.checked_append replayed checked
      (State.checked_events tidy (Inv.reached reached).single legal)
    unfold State.rebuild
    rw [ite_eq_left both.1, State.replay_append _ replayed, State.replay_events tidy legal, won]

/-- Spec: LOG-1.3.
Why: replay alone would not notice an event that changes nothing, or one out of place. -/
theorem log_1_3 : Spec.LOG_1_3 := by
  refine ⟨fun state side passed => ⟨fun dead => ?_, fun alive dead => ?_, fun one two => ?_⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun state number ability spent target permanent used found can => ?_,
    fun state stage => ?_, fun state top rest stage stack => ?_, fun state stage stack => ?_,
    fun state going => ?_, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => rfl,
    fun state controller source traits target effect other => ?_,
    fun state _ _ _ _ _ _ _ number _ _ _ _ => ⟨rfl, rfl, rfl, ?_⟩,
    fun side source to amount keywords => ?_,
    fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun state stage => ?_, fun state either => ?_,
    fun state side number stage => ?_, fun state number kept found => ?_, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl,
    fun state source to amount deathtouch member => ?_⟩
  · exact ite_eq_left dead
  · rw [State.grantEvents, ite_eq_right alive, ite_eq_left dead]
  · rw [State.grantEvents, ite_eq_right one, ite_eq_right two]
    rfl
  · refine ⟨?_, ?_⟩ <;> simp only [State.apply, State.events, State.activateEvents, found, can]
  · simp [State.events, State.passEvents, stage]
  · simp [State.events, State.passEvents, stage, stack]
  · simp [State.events, State.passEvents, stage, stack]
  · exact ite_eq_right going
  · cases effect with
    | addMana colors => exact absurd rfl (other colors)
    | _ => rfl
  · simp only [State.affectEvents, Spec.destroyed]
    cases lookup (state.player .a).battlefield number <;>
      cases lookup (state.player .b).battlefield number <;> simp
  · by_cases none : amount = 0
    · simp [gained, dealt, none]
    · simp [gained, dealt, none, Nat.pos_of_ne_zero none]
  · simp [State.events, State.strikeEvents, stage]
  · rcases either with stage | stage <;> simp [State.events, stage]
  · simp [State.events, stage]
  · simp [State.keepEvents, found]
  · unfold State.dealEvents at member
    dsimp only at member
    rw [List.append_assoc _ (state.attacking.flatMap _), ← State.damageEvents] at member
    rcases List.mem_append.mp member with early | damage
    · have gain : ∀ (side : Side) (count : Nat),
          Event.damage source to amount deathtouch ∉ gained side count := by
        intro side count among
        unfold gained at among
        split at among <;> simp at among
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at early
      rcases early with one | two
      · exact absurd one (gain _ _)
      · exact absurd two (gain _ _)
    · obtain ⟨_, _, _, _, same, positive⟩ := state.damage_only _ damage
      cases same
      exact positive

/-- Spec: LOG-1.4.
Why: the events say why, and what they say is so. -/
theorem log_1_4 : Spec.LOG_1_4 := by
  refine ⟨fun _ _ _ _ reached _ legal => Right.events (Tidy.reachable reached) legal,
    fun state controller card target source to amount deathtouch member => ?_,
    fun state controller own effects target source to amount deathtouch member => ?_,
    fun state source to amount deathtouch member => ?_⟩
  · unfold State.resolveEvents at member
    dsimp only at member
    split at member
    · simp at member
    · rcases List.mem_append.mp member with tried | last
      · exact State.attempt_source tried
      · simp at last
  · exact State.attempt_source member
  · exact State.deal_source member

end Mtg
