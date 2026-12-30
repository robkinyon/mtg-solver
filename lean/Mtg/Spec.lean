import Mtg.Game

/-! The clauses of `spec/goals.md`, as statements without proofs. People review this file;
`Mtg/Guarantees.lean` proves each one. -/

namespace Mtg.Spec

open TurnGame

/-! ## Words the clauses use -/

/-- What a game is: the move chosen is made, again and again, until one has a winner. -/
inductive Reaches {State Move View : Type} (game : Game State Move View)
    (strategies : Side → Strategy View Move) : State → Side → Prop where
  | won {state winner} : game.apply state (game.choice strategies state) = .won winner →
      Reaches game strategies state winner
  | next {state next winner} : game.apply state (game.choice strategies state) = .next next →
      Reaches game strategies next winner → Reaches game strategies state winner

/-- The states that legal moves lead to from `start`, `start` among them. "Reached from the
deal" is `Reachable (State.start ..)`. -/
inductive Reachable (start : State) : State → Prop where
  | start : Reachable start start
  | move {state next move} : Reachable start state → move ∈ state.moves →
      state.apply move = .next next → Reachable start next

/-- Every permanent on either battlefield. -/
noncomputable def permanents (state : State) : List Permanent := state.a.battlefield ++ state.b.battlefield

/-- No creature is due to die. COMBAT-3.1 shows it of every state where someone has priority,
and its proof of every state reached from the deal. -/
def Settled (state : State) : Prop := ∀ permanent ∈ permanents state, permanent.dies = false

/-- Everything of one side's: library, hand, graveyard, permanents and spells on the stack. -/
noncomputable def held (state : State) (side : Side) : List Card :=
  let player := state.player side
  player.library.cards ++ player.hand ++ player.graveyard ++ player.battlefield.map (·.card)
    ++ state.stack.filterMap fun
      | .spell controller card _ => if controller = side then some card else none
      | .ability .. => none

/-- The mana `spent` is of the pool and pays the cost: as much as its total, and for each colour
at least as much as the cost has letters of it. -/
def Pays (cost : ManaCost) (pool spent : List Color) : Prop :=
  (∃ left, (spent ++ left).Perm pool) ∧ spent.length = cost.total ∧
    ∀ color, cost.colored.count color ≤ spent.count color

/-- The step or phase that follows the one the state is in (chapter 6, "Turns"). Declare blockers
and combat damage are skipped when no creature was declared as an attacker (CR 508.8). -/
noncomputable def following (state : State) : Phase :=
  match state.phase with
  | .untap => .upkeep
  | .upkeep => .draw
  | .draw => .firstMain
  | .firstMain => .beginCombat
  | .beginCombat => .attackers
  | .attackers => if state.attackers = [] then .endCombat else .blockers
  | .blockers => if state.attackers = [] then .endCombat else .damage state.hasEarly
  | .damage early => if early then .damage false else .endCombat
  | .endCombat => .secondMain
  | .secondMain => .ending
  | .ending => .cleanup
  | .cleanup => .upkeep

/-! ## What a player knows -/

/-- What the player to move knows (chapters 5 and 6, "What a player knows"), the card file
aside: which player they are, their own deck's list and what they can see. It is listed apart
from `View`, so that a view showing more than this breaks PLAY-3.2. -/
structure Knowledge where
  mover : Side
  deck : List Card
  turn : Nat
  phase : Phase
  active : Side
  stage : Stage
  stack : List Object
  attackers : List Nat
  blocks : List (Nat × Nat)
  assigned : List Nat
  life : Nat
  hand : List Card
  battlefield : List Permanent
  pool : List Color
  allowance : Nat
  landsPlayed : Nat
  graveyard : List Card
  librarySize : Nat
  theirLife : Nat
  theirBattlefield : List Permanent
  theirPool : List Color
  theirGraveyard : List Card
  theirHand : List HandCard
  theirLibrarySize : Nat

/-- What the player to move knows in the game between these decks, at `state`. -/
noncomputable def knowledge (deckA deckB : Deck) (state : State) : Knowledge :=
  let me := state.player state.acting
  let them := state.player state.acting.other
  { mover := state.acting
    deck := match state.acting with
      | .a => deckA.cards
      | .b => deckB.cards
    turn := state.turn
    phase := state.phase
    active := state.active
    stage := state.stage
    stack := state.stack
    attackers := state.attackers
    blocks := state.blocks
    assigned := state.assigned
    life := me.life
    hand := me.hand
    battlefield := me.battlefield
    pool := me.pool
    allowance := me.allowance
    landsPlayed := me.landsPlayed
    graveyard := me.graveyard
    librarySize := me.library.cards.length
    theirLife := them.life
    theirBattlefield := them.battlefield
    theirPool := them.pool
    theirGraveyard := them.graveyard
    theirHand := List.replicate them.hand.length .unknown
    theirLibrarySize := them.library.cards.length }

/-! ## Draws, turns and games -/

def DECK_1_1 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    ∃ after, player.draw = some after ∧
      ∀ other, player.library.cards.count other
        = after.library.cards.count other + if card = other then 1 else 0

def DECK_1_2 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    player.draw = some { player with library := .ofList rest, hand := card :: player.hand }

/-- The turn passes to the other player, who then has priority. -/
def GAME_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    (next.turn = state.turn → next.active = state.active) ∧
    (next.turn ≠ state.turn → next.active = state.active.other ∧
      (next.acting = next.active ∨ next.stage = .keeping next.active))

/-- A turn after the first takes a card on the way to its draw step. -/
def GAME_1_2 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next → state.phase = .upkeep →
    next.phase = .draw → 1 < state.turn →
      ∃ card, (state.player state.active).library.cards
        = card :: (next.player state.active).library.cards

/-- No library loses a card at the deal beyond the hand, nor afterwards except on the way from
a later turn's upkeep to its draw step. -/
def GAME_1_3 : Prop :=
  (∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).turn = 1 ∧
      ((State.start first mine theirs).player first).library.cards = mine.drop handSize ∧
      ((State.start first mine theirs).player first.other).library.cards
        = theirs.drop handSize) ∧
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    ¬(state.phase = .upkeep ∧ next.phase = .draw ∧ 1 < state.turn) →
      ∀ side, (next.player side).library = (state.player side).library

def GAME_1_4 : Prop :=
  ∀ (state next : State) (card : Card) (rest : List Card),
    state.apply .pass = .next next → state.phase = .upkeep → next.phase = .draw →
    1 < state.turn → (state.player state.active).library.cards = card :: rest →
      (next.player state.active).library.cards = rest ∧
        (next.player state.active).hand = card :: (state.player state.active).hand

/-- The last pass of a later turn's upkeep, with nothing to draw. -/
def GAME_2_1 : Prop :=
  ∀ state : State, state.phase = .upkeep → 1 < state.turn → state.stage = .priority true →
    state.stack = [] → (state.player state.active).library.cards = [] →
      state.apply .pass = .won state.active.other

def GAME_3_1 : Prop :=
  ∀ (strategies : Side → Strategy View Move) (state : State),
    Reaches creatureGame strategies state (creatureGame.play strategies state)

def GAME_3_2 : Prop :=
  ∀ (strategies : Side → Strategy View Move) (state : State) (first second : Side),
    Reaches creatureGame strategies state first →
      Reaches creatureGame strategies state second → first = second

def SAMPLE_1_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (games number : Nat), number < games →
    (winners deckA deckB seed games)[number]? = some (game deckA deckB seed number)

def SAMPLE_1_2 : Prop :=
  ∀ (catalog : List Card) (first second : List String), first.Perm second →
    Deck.ofTexts? catalog first = Deck.ofTexts? catalog second

def PLAY_1_1 : Prop :=
  ∀ (State Move View : Type) (game : Game State Move View)
    (strategies : Side → Strategy View Move) (state : State),
    game.choice strategies state ∈ game.moves state ∧
      game.play strategies state
        = match game.apply state (game.choice strategies state) with
          | .won winner => winner
          | .next next => game.play strategies next

/-- The count is four numbers, compared first to last (`State.measure`). -/
def PLAY_2_1 : Prop :=
  ∀ (state : State) (move : Move) (next : State), move ∈ state.moves →
    state.apply move = .next next →
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))
        next.measure state.measure

def PLAY_2_2 : Prop :=
  ∀ (State Move View : Type) (game : Game State Move View)
    (strategies : Side → Strategy View Move) (state : State),
    Reaches game strategies state (game.play strategies state)

def PLAY_3_1 : Prop :=
  ∀ (state : State) (mine theirs hidden : List Card),
    mine.length = (state.player state.acting).library.cards.length →
    theirs.length = (state.player state.acting.other).library.cards.length →
    hidden.length = (state.player state.acting.other).hand.length →
      let other : State :=
        (state.update state.acting fun me => { me with library := .ofList mine }).update
          state.acting.other fun them => { them with hand := hidden, library := .ofList theirs }
      creatureGame.view other = creatureGame.view state ∧
        creatureGame.moves other = creatureGame.moves state

def PLAY_3_2 : Prop :=
  ∀ (deckA deckB otherA otherB : Deck) (state other : State),
    knowledge deckA deckB state = knowledge otherA otherB other →
      creatureGame.choice (strategies deckA deckB) state
        = creatureGame.choice (strategies otherA otherB) other

/-! ## The card file

The clauses are of `Data`, the tree the TOML reader gives. -/

def CARDS_1_1 : Prop :=
  ∀ (data : Data) (catalog : List Card), Catalog.ofData? data = some catalog →
    (∀ card ∈ catalog, card.name ≠ "") ∧ (catalog.map (·.name)).Nodup

/-- Two lists alike item by item. -/
inductive Each {α : Type} (alike : α → α → Prop) : List α → List α → Prop where
  | nil : Each alike [] []
  | cons {a b as bs} : alike a b → Each alike as bs → Each alike (a :: as) (b :: bs)

/-- The same value, or tables with the same keys in any order, the value of each key alike. -/
def Keys (value : String → Data → Data → Prop) (first second : Data) : Prop :=
  first = second ∨ ∃ entries others reordered, first = .table entries ∧ second = .table others ∧
    entries.Perm reordered ∧
      Each (fun one two => one.1 = two.1 ∧ value one.1 one.2 two.2) reordered others

/-- The same value, or lists whose items are alike, in the order written. -/
def InOrder (item : Data → Data → Prop) (first second : Data) : Prop :=
  first = second ∨ ∃ items others, first = .list items ∧ second = .list others ∧
    Each item items others

/-- The same value, or lists whose items are alike in some order. -/
def AnyOrder (item : Data → Data → Prop) (first second : Data) : Prop :=
  first = second ∨ ∃ items others reordered, first = .list items ∧ second = .list others ∧
    items.Perm reordered ∧ Each item reordered others

/-- An item of a cost, or an effect: its keys may be reordered. -/
def SameItem : Data → Data → Prop := Keys fun _ => Eq

/-- An ability: its keys, the items of its cost and theirs. Effects happen in the order
written. -/
def SameAbility : Data → Data → Prop :=
  Keys fun key =>
    if key = "cost" then AnyOrder SameItem
    else if key = "effect" then InOrder SameItem
    else Eq

/-- A card: its keys, its abilities and what is in them. -/
def SameCard : Data → Data → Prop :=
  Keys fun key =>
    if key = "ability" then AnyOrder SameAbility
    else if key = "effect" then InOrder SameItem
    else Eq

/-- A card file: its cards and what is in them. -/
def SameFile : Data → Data → Prop :=
  Keys fun key => if key = "card" then AnyOrder SameCard else Eq

def CARDS_2_1 : Prop :=
  ∀ first second : Data, SameFile first second →
    Catalog.ofData? first = Catalog.ofData? second

/-- The letters of a mana cost, of `colors` and of `add_mana`. -/
def CARDS_3_1 : Prop :=
  ∀ (number letters others : List Char),
    (∀ c ∈ number, c.isDigit) → (∀ c ∈ letters, ¬ c.isDigit) → letters.Perm others →
      ManaCost.parse? (.ofList (number ++ letters))
        = ManaCost.parse? (.ofList (number ++ others)) ∧
      colors? (.ofList letters) = colors? (.ofList others) ∧
      mana? (.ofList letters) = mana? (.ofList others)

/-! ## The deal and the zones -/

def DECK_2_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (number : Nat),
    let state := opening deckA deckB seed number
    let deck : Side → Deck
      | .a => deckA
      | .b => deckB
    let order : Side → List Card
      | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
      | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short
    state.turn = 1 ∧ state.active = (if number % 2 = 0 then .a else .b) ∧
      ∀ side, (state.player side).hand = (order side).take 7 ∧
        (state.player side).library.cards = (order side).drop 7 ∧
        ((state.player side).hand ++ (state.player side).library.cards).Perm (deck side).cards

def DECK_3_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (number : Nat) (state : State),
    Reachable (opening deckA deckB seed number) state →
      let deck : Side → Deck
        | .a => deckA
        | .b => deckB
      ∀ side, (held state side).Perm (deck side).cards

/-! ## Mana -/

noncomputable def _root_.Mtg.Object.mana : Object → List Color
  | .spell _ card _ => card.spellMana
  | .ability _ _ effects _ => effects.flatMap Effect.adds

def MANA_1_1 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color) (target : Option Target),
    .cast card spent target ∈ state.moves →
      spent.length = (state.castCost card target).total ∧
        ∃ left, (spent ++ left).Perm (state.player state.acting).pool

def MANA_1_2 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color) (target : Option Target),
    .cast card spent target ∈ state.moves →
      ∀ color, card.cost.colored.count color ≤ spent.count color

/-- The move the strategy of a player with the spells `own`, holding nothing, makes. -/
noncomputable def played (own : List Card) (state : State) : Move :=
  creatureGame.choice (fun _ => strategy own .nothing) state

/-- From `state`, the strategy casts these creatures, one after another, with nothing but mana
abilities used before each, and lands played only while the pool is empty, never between the mana
for a creature and its cast. The lands they need are among these. Each is left to resolve: the strategy passes, and so, it is
supposed, does the opponent. -/
inductive Casts (own : List Card) : State → List Card → Prop where
  | done (state : State) : Casts own state []
  | make {state next cards number ability spent} :
      played own state = .activate number ability spent none →
      state.apply (.activate number ability spent none) = .next next → Casts own next cards →
      Casts own state cards
  | land {state next cards card} :
      (state.player state.acting).pool = [] → played own state = .land card →
      state.apply (.land card) = .next next → Casts own next cards → Casts own state cards
  | cast {state put passed next card rest spent} :
      played own state = .cast card spent none →
      state.apply (.cast card spent none) = .next put →
      played own put = .pass → put.apply .pass = .next passed →
      passed.apply .pass = .next next → Casts own next rest →
      Casts own state (card :: rest)

/-- The start of a second main's creatures, as far as MANA-1.3 asks: the player's own turn with
the stack empty and no mana made, nobody dead or dying, a card file's names unique, permanents
numbered as the rules number them, no creature held that dies as it arrives, and nothing held or
on the battlefield that could finish the opponent, which would come first. That every state of a
game numbers its permanents so is not proved. -/
structure CreaturesNext (state : State) : Prop where
  phase : state.phase = .secondMain
  own : state.acting = state.active
  priority : ∃ passed, state.stage = .priority passed
  stack : state.stack = []
  alive : state.a.life ≠ 0 ∧ state.b.life ≠ 0
  settled : Settled state
  single : ∀ side, (state.player side).conflicted = false
  pool : (state.player state.acting).pool = []
  names : ∀ first ∈ (state.player state.acting).hand,
    ∀ second ∈ (state.player state.acting).hand, first.name = second.name → first = second
  distinct : ((state.player state.acting).battlefield.map (·.number)).Nodup
  numbered : ∀ permanent ∈ (state.player state.acting).battlefield,
    permanent.number < state.number
  sturdy : ∀ card ∈ (state.player state.acting).hand, card.isCreature = true →
    card.toughness ≠ 0
  harmless : ∀ card ∈ (state.player state.acting).hand
      ++ (state.player state.acting).battlefield.map (·.card),
    ∀ effects, (effects = card.effects ∨ ∃ ability ∈ card.abilities, effects = ability.effects) →
      0 < damageTotal effects → damageTotal effects < (state.player state.acting.other).life

/-- No instant held adds mana: one that did would be cast first, and could change the choice. -/
def MANA_1_3 : Prop :=
  ∀ (own : List Card) (state : State), CreaturesNext state →
    (∀ card ∈ (state.player state.acting).hand, card.spellMana = []) →
      Casts own state (pick (counts state.view (sources state.view.battlefield)) []
        ((creatureCards state.view).mergeSort castsFirst))

/-- The battlefields are as they were: a state where creatures were due to die would lose them
here (`Settled`). -/
def MANA_2_1 : Prop :=
  ∀ (state next : State) (card : Card) (spent : List Color) (target : Option Target),
    Settled state → .cast card spent target ∈ state.moves →
    state.apply (.cast card spent target) = .next next →
      (spent ++ (next.player state.acting).pool).Perm (state.player state.acting).pool ∧
        (∀ side, (next.player side).battlefield = (state.player side).battlefield) ∧
        (next.player state.acting.other).pool = (state.player state.acting.other).pool

/-- Every change of step or phase, whatever the move. -/
def MANA_3_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.phase ≠ state.phase → next.a.pool = [] ∧ next.b.pool = []

/-- First, what paying any cost list comes to: every part is paid, and no more. Then, what a
legal use of an ability does. The last part is MANA-4: no other move adds mana, but for the resolving of a mana spell. -/
def MANA_4_1 : Prop :=
  (∀ (cost : Cost) (permanent : Permanent) (pool : List Color) (paid : Paid),
    paid ∈ pay cost (some permanent) pool →
      (.tap ∈ cost → permanent.canTap = true ∧ cost.count .tap = 1) ∧
      (.sacrifice ∈ cost → cost.count .sacrifice = 1) ∧
      paid.source = (if .sacrifice ∈ cost then none
        else if .tap ∈ cost then some { permanent with tapped := true } else some permanent) ∧
      (paid.spent ++ paid.pool).Perm pool ∧
      paid.spent.length = (Cost.mana cost).total ∧
      ∀ color, (Cost.mana cost).colored.count color ≤ paid.spent.count color) ∧
  (∀ (state next : State) (number : Nat) (ability : Ability) (spent : List Color)
      (target : Option Target), Settled state → (∀ side, (state.player side).conflicted = false) →
    .activate number ability spent target ∈ state.moves →
    state.apply (.activate number ability spent target) = .next next →
      let me := state.player state.acting
      ∃ permanent paid, lookup me.battlefield number = some permanent ∧
        ability ∈ permanent.card.abilities ∧
        paid ∈ pay ability.cost (some permanent) me.pool ∧ paid.spent = spent ∧
        -- The permanent is tapped, or gone to the graveyard.
        (next.player state.acting).battlefield = (match paid.source with
          | some after => me.battlefield.set (place me.battlefield number) after
          | none => me.battlefield.eraseIdx (place me.battlefield number)) ∧
        (next.player state.acting).graveyard = me.graveyard
          ++ (if paid.source.isNone then [permanent.card] else []) ∧
        (next.player state.acting).pool.Perm
          ((if ability.isMana then ability.effects.flatMap Effect.adds else []) ++ paid.pool) ∧
        -- A mana ability has no target; another goes on the stack.
        next.stack = (if ability.isMana then state.stack
          else .ability state.acting (permanent.number, permanent.card.keywords) ability.effects
            target :: state.stack) ∧
        (target = none ↔ ability.isMana = true) ∧
        -- Nothing else changes.
        (next.player state.acting).hand = me.hand ∧
        (next.player state.acting).life = me.life ∧
        (next.player state.acting).library = me.library ∧
        (next.player state.acting).landsPlayed = me.landsPlayed ∧
        next.player state.acting.other = state.player state.acting.other ∧
        next.turn = state.turn ∧ next.phase = state.phase ∧ next.acting = state.acting) ∧
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    (∀ number ability spent target, move = .activate number ability spent target →
      ability.isMana = false) →
    -- Nor does the move resolve a spell or ability that adds mana.
    (move = .pass → ∀ object rest, state.stack = object :: rest → object.mana = []) →
      next.a.pool.length + next.b.pool.length ≤ state.a.pool.length + state.b.pool.length

/-! ## Turns and plays -/

def TURN_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next → state.phase ≠ .untap →
    (next.turn = state.turn ∧ (next.phase = .upkeep → state.phase = .upkeep)) ∨
      (next.turn = state.turn + 1 ∧ next.phase = .upkeep ∧
        (state.phase = .ending ∨ state.phase = .cleanup))

/-- Playing a card, or any move but those that can end a step, adds no card to a hand. -/
def TURN_3_1 : Prop :=
  ∀ (state next : State) (move : Move), move ≠ .pass → move ≠ .done →
    (∀ card, move ≠ .discard card) → state.apply move = .next next →
    ∀ side, (next.player side).hand.Sublist (state.player side).hand

def TURN_4_1 : Prop :=
  (∀ (state : State) (card : Card), .land card ∈ state.moves →
    (state.player state.acting).landsPlayed < (state.player state.acting).allowance) ∧
  ∀ (state next : State) (move : Move), state.apply move = .next next → next.turn = state.turn →
    ∀ side, (next.player side).allowance = (state.player side).allowance ∧
      (next.player side).landsPlayed = (state.player side).landsPlayed +
        match move with
        | .land _ => if side = state.acting then 1 else 0
        | _ => 0

/-- Every `Card` has only abilities that tap or sacrifice (`Ability.spends`), as a card file's
do. A sacrifice leaves one permanent fewer; a tap leaves the permanent tapped. Discards are
awaited in cleanup only, which TURN-7.1 shows of every state reached from the deal. -/
def TURN_5_1 : Prop :=
  ∀ (state next : State) (move : Move), Settled state →
    (state.stage = .discarding → state.phase = .cleanup) → move ∈ state.moves → move ≠ .pass →
    move ≠ .done → state.apply move = .next next →
      let me := state.player state.acting
      let after := next.player state.acting
      (∃ card, (card :: after.hand).Perm me.hand) ∨
      (∃ permanent ∈ me.battlefield, permanent.tapped = false ∧
        { permanent with tapped := true } ∈ after.battlefield) ∨
      after.battlefield.length + 1 = me.battlefield.length ∨
      (∃ blocker, next.assigned = blocker :: state.assigned) ∨
      (∃ pair, next.blocks = pair :: state.blocks) ∨
      (∃ number, number ∉ state.attackers ∧ next.attackers = number :: state.attackers) ∨
      ∃ number, move = .keep number

def TURN_6_1 : Prop :=
  ∀ (state : State) (card : Card), (.land card ∈ state.moves ∨ .discard card ∈ state.moves ∨
    ∃ spent target, .cast card spent target ∈ state.moves) →
      card ∈ (state.player state.acting).hand

def TURN_6_2 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color), (∃ passed, state.stage = .priority passed) →
    state.phase.isMain → state.acting = state.active → state.stack = [] →
    card ∈ (state.player state.acting).hand → card.isCreature = true →
      ((∃ listed, .cast card listed none ∈ state.moves ∧ listed.Perm spent) ↔
        Pays card.cost (state.player state.acting).pool spent)

/-- A move that changes the step or phase goes to the following one, or through a cleanup with
nothing to discard to the next upkeep. In states reached from the deal nobody is in untap, and
cleanup holds discards only. -/
def TURN_7_1 : Prop :=
  (∀ (state next : State) (move : Move), move ∈ state.moves → state.apply move = .next next →
    next.phase ≠ state.phase →
      next.phase = following state ∨ (state.phase = .ending ∧ next.phase = .upkeep)) ∧
  ∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).phase = .upkeep ∧
      ∀ state, Reachable (State.start first mine theirs) state →
        state.phase ≠ .untap ∧ (state.phase = .cleanup ↔ state.stage = .discarding)

def TURN_7_2 : Prop :=
  ∀ (state : State) (card : Card), (.land card ∈ state.moves ∨
    (card.isCreature = true ∧ ∃ spent target, .cast card spent target ∈ state.moves)) →
      (state.phase = .firstMain ∨ state.phase = .secondMain) ∧ state.acting = state.active ∧
        state.stack = []

/-- A card arrives not yet held since the turn began. -/
def TURN_7_3 : Prop :=
  (∀ (state : State) (number : Nat), .attack number ∈ state.moves →
    ∃ permanent ∈ (state.player state.acting).battlefield, permanent.number = number ∧
      permanent.card.isCreature = true ∧ permanent.tapped = false ∧ permanent.since = true) ∧
  (∀ state : State, state.stage = .attacking →
    ∀ permanent ∈ (state.player state.acting).battlefield, permanent.card.isCreature = true →
      .defender ∉ permanent.card.keywords → permanent.tapped = false → permanent.since = true →
      permanent.number ∉ state.attackers →
      (state.attackers = [] → state.canStart state.attackOptions permanent.number = true) →
      .attack permanent.number ∈ state.moves) ∧
  ∀ (number : Nat) (card : Card), (Permanent.entering number card).since = false

/-! ## Combat -/

def KEY_1_3 : Prop :=
  ∀ (state next : State) (number : Nat), .attack number ∈ state.moves →
    state.apply (.attack number) = .next next →
    ∃ p ∈ (state.player state.acting).battlefield, p.number = number ∧
      { p with tapped := decide (.vigilance ∉ p.keywords) } ∈
        (next.player state.acting).battlefield

def KEY_1_1 : Prop :=
  ∀ (state : State) (blocker attacker : Nat), .block blocker attacker ∈ state.moves →
    ∃ target ∈ state.attacking, target.number = attacker ∧
      ∃ source ∈ (state.player state.acting).battlefield, source.number = blocker ∧
        (.flying ∈ target.card.keywords → .flying ∈ source.card.keywords ∨ .reach ∈ source.card.keywords)

def KEY_1_2 : Prop :=
  ∀ (state : State) (number : Nat), .attack number ∈ state.moves →
    ∃ permanent ∈ (state.player state.acting).battlefield, permanent.number = number ∧
      .defender ∉ permanent.card.keywords

def COMBAT_1_1 : Prop :=
  ∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state →
    ∀ blocker attacker : Nat, .block blocker attacker ∈ state.moves →
      (∃ permanent ∈ (state.player state.active.other).battlefield,
        permanent.number = blocker ∧ permanent.card.isCreature = true ∧
          permanent.tapped = false) ∧
      (∀ other, (blocker, other) ∉ state.blocks) ∧
      ∃ permanent ∈ state.attacking, permanent.number = attacker

/-- A permanent is named by its number: one is gone when its number is, and a new one would
bring a number not there before. -/
def COMBAT_2_1 : Prop :=
  ∀ (state next : State) (move : Move), Settled state → move ∈ state.moves →
    state.apply move = .next next →
    (∃ gone ∈ permanents state, gone.card.isCreature = true ∧
      gone.number ∉ (permanents next).map (·.number)) →
      ∀ permanent ∈ permanents next, permanent.number ∈ (permanents state).map (·.number)

def COMBAT_3_1 : Prop :=
  ∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state → ∀ passed, state.stage = .priority passed →
      ∀ permanent ∈ permanents state, permanent.card.isCreature = true →
        0 < permanent.toughness ∧
          (.indestructible ∉ permanent.keywords → permanent.damage < permanent.toughness)

def KEY_1_4 : Prop :=
  ∀ p : Permanent,
    (.firstStrike ∉ p.keywords → .doubleStrike ∉ p.card.keywords →
      p.combatPower (.damage true) = 0) ∧
    (.firstStrike ∈ p.keywords → .doubleStrike ∉ p.card.keywords →
      ∀ hits, (p.mark hits).combatPower (.damage false) = 0)

def KEY_1_5 : Prop :=
  ∀ (p source : Permanent) (amount : Nat) (hits : Strikes),
    p.card.isCreature = true → .indestructible ∉ p.keywords →
    (source, amount) ∈ hits → 0 < amount → .deathtouch ∈ source.keywords →
    (p.mark hits).dies = true

def KEY_1_6 : Prop :=
  ∀ (state : State) (attacker blocker : Permanent),
    blocker ∈ state.blockersOf attacker.number → 0 < state.toPlayer attacker →
    .trample ∈ attacker.keywords ∧ state.lethal attacker blocker = true

def KEY_1_7 : Prop :=
  ∀ state : State,
    (state.deal.player state.active).life =
      (state.player state.active).life + lifelinkGain state.attackerHits ∧
    (state.deal.player state.active.other).life =
      (state.player state.active.other).life + lifelinkGain state.blockerHits -
        (state.playerHits.map Prod.snd).sum

def KEY_1_8 : Prop :=
  ∀ (player : Player) (p : Permanent), p ∈ player.battlefield →
    .indestructible ∈ p.keywords → 0 < p.toughness → p ∈ player.sweep.battlefield

/-- CARDS-1 makes each name identify one card. Where a player has two legends of a name, they may
keep any of them before anyone receives priority. -/
def KEY_1_10 : Prop :=
  (∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state → ∀ passed, state.stage = .priority passed →
      ∀ (side : Side) (legend : Card), legend.legendary = true →
        ((state.player side).battlefield.map (·.card)).count legend ≤ 1) ∧
  ∀ (state : State) (side : Side) (permanent : Permanent), state.stage = .keeping side →
    ((state.player state.acting).battlefield.map (·.number)).Nodup →
    permanent ∈ (state.player state.acting).battlefield →
    (state.player state.acting).shares permanent = true →
      .keep permanent.number ∈ state.moves

/-- A dependent creature can start only with a distinct partner available,
and cannot finish a declaration while that partner remains to be declared. -/
def KEY_1_11 : Prop :=
  ∀ (state : State) (choices : List Move) (n : Nat), state.needsCompanion n = true →
    (∀ m ∈ state.declare [] choices, m.participant = some n →
      ∃ other ∈ choices, ∃ k, other.participant = some k ∧ k ≠ n) ∧
    (choices ≠ [] → .done ∉ choices → .done ∉ state.declare [n] choices)

/-! ## Spells -/

/-- The last pass, with something on the stack. -/
def SPELL_1_1 : Prop :=
  ∀ (state next : State) (top : Object) (rest : List Object), state.stage = .priority true →
    state.stack = top :: rest → state.apply .pass = .next next →
      next.turn = state.turn ∧ next.phase = state.phase

def aimedAt (state : State) (target : Target) : Prop :=
  (∃ card spent, .cast card spent (some target) ∈ state.moves) ∨
  ∃ number ability spent, .activate number ability spent (some target) ∈ state.moves

def SPELL_2_1 : Prop :=
  ∀ (state : State) (target : Target), aimedAt state target →
    (∃ side, target = .player side) ∨
      ∃ permanent ∈ permanents state, target = .permanent permanent.number

def KEY_1_9 : Prop :=
  ∀ (state : State) (p : Permanent), p ∈ (state.player state.acting.other).battlefield →
    .hexproof ∈ p.keywords → ¬ aimedAt state (.permanent p.number)

/-- The stack grows and shrinks at its front, and the object that resolves is the one there. -/
def SPELL_3_1 : Prop :=
  (∀ (state next : State) (move : Move), move ∈ state.moves → state.apply move = .next next →
    next.stack = state.stack ∨ (∃ object, next.stack = object :: state.stack) ∨
      ∃ top, state.stack = top :: next.stack) ∧
  ∀ (state : State) (top : Object) (rest : List Object), state.stage = .priority true →
    state.stack = top :: rest →
      state.apply .pass
        = (({ state with stack := rest } : State).resolve top).grant state.active false

/-- Something leaves the stack only by a pass after a pass, and the first of the two was the
other player's. -/
def SPELL_3_2 : Prop :=
  (∀ (state next : State) (move : Move), move ∈ state.moves → state.apply move = .next next →
    next.stack.length < state.stack.length → move = .pass ∧ state.stage = .priority true) ∧
  (∀ (state next : State) (move : Move), move ∈ state.moves → state.apply move = .next next →
    next.stage = .priority true →
      move = .pass ∧ state.stage = .priority false ∧ next.acting = state.acting.other) ∧
  ∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).stage = .priority false

/-- Resolving is done to the state with the object already off the stack. -/
def SPELL_4_1 : Prop :=
  ∀ (state : State) (source : Nat × List Keyword) (controller : Side) (card : Card)
      (effects : List Effect) (target : Target),
    (∃ effect ∈ effects, effect.targeted = true ∧ state.legal controller effect target = false) →
      state.resolve (.ability controller source effects (some target)) = state ∧
      (card.isCreature = false → card.effects = effects →
        state.resolve (.spell controller card (some target))
          = state.update controller fun player =>
              { player with graveyard := player.graveyard ++ [card] })

/-! ## Holding mana -/

/-- What can still be paid is what the pool and the sources can give (`payable`). The creatures
among the sources are still there afterwards when none was due to die (`Settled`). -/
def HOLD_1_1 : Prop :=
  ∀ (own : List Card) (hold : ManaCost) (state next : State), Settled state →
    let move := creatureGame.choice (fun _ => strategy own hold) state
    ((∃ card spent target, move = .cast card spent target) ∨
      ∃ number ability spent target, move = .activate number ability spent target) →
    state.apply move = .next next →
      let me := state.player state.acting
      let after := next.player state.acting
      payable hold me.pool (offers (sources me.battlefield)) = true →
        payable hold after.pool (offers (sources after.battlefield)) = true

end Mtg.Spec
