import Mtg.Game
import Mtg.Events

/-! The clauses of `spec/goals.md`, as statements without proofs. People review this file;
`Mtg/Guarantees.lean` proves each one. -/

namespace Mtg.Spec

open TurnGame

/-! ## Words the clauses use -/

/-- What a game is: the move chosen is made, again and again, until one has a winner. -/
inductive Reaches {State Move View Event : Type} (game : Game State Move View Event)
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
  ∀ (State Move View Event : Type) (game : Game State Move View Event)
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
  ∀ (State Move View Event : Type) (game : Game State Move View Event)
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
  -- The pass that resolves leaves each pool as the object leaves it.
  (∀ (state next : State) (top : Object) (rest : List Object), state.stage = .priority true →
    state.stack = top :: rest → state.apply .pass = .next next →
    ∀ side, (next.player side).pool =
      ((({ state with stack := rest } : State).resolve top).player side).pool) ∧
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
  (∀ (state next : State) (move : Move), state.apply move = .next next →
    (∀ number ability spent target, move = .activate number ability spent target →
      ability.isMana = false) →
    -- Nor does the move resolve a spell or ability that adds mana.
    (move = .pass → ∀ object rest, state.stack = object :: rest → object.mana = []) →
      next.a.pool.length + next.b.pool.length ≤ state.a.pool.length + state.b.pool.length) ∧
  -- A spell that is no creature resolves as its list does, and goes to the graveyard.
  (∀ (state : State) (controller : Side) (card : Card) (target : Option Target),
    card.isCreature = false → state.resolve (.spell controller card target)
      = (state.attempt controller card.keywords card.effects target).update controller fun player =>
          { player with graveyard := player.graveyard ++ [card] }) ∧
  -- A list that resolves adds exactly its mana to its controller, and nothing if its target is
  -- illegal.
  ∀ (state : State) (controller : Side) (traits : List Keyword) (effects : List Effect)
    (target : Option Target),
    (target.all (state.legalAim controller effects) = true → ∀ (side : Side) (color : Color),
      ((state.attempt controller traits effects target).player side).pool.count color =
        (state.player side).pool.count color +
          (if side = controller then (effects.flatMap Effect.adds).count color else 0)) ∧
    (target.all (state.legalAim controller effects) = false →
      state.attempt controller traits effects target = state)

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
      -- A point given; after the last the damage is dealt, and no division is left.
      (∃ blocker, let divided := { state with assigned := blocker :: state.assigned }
        next.assigned = divided.assigned ∨
          divided.divisions = [] ∧ divided.deal.grant state.active false = .next next) ∨
      (∃ pair, next.blocks = pair :: state.blocks) ∨
      (∃ number, number ∉ state.attackers ∧ next.attackers = number :: state.attackers) ∨
      ∃ number, move = .keep number ∧ after.battlefield.length < me.battlefield.length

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
  -- A declaration alone decides, whatever is left on the battlefield.
  (∀ state : State, state.phase = .attackers → state.attackers ≠ [] →
    state.following = .blockers) ∧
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
      ∃ q ∈ (next.player state.acting).battlefield, q.number = number ∧
        q.tapped = decide (.vigilance ∉ p.keywords)

/-- A block of a flyer is offered to flyers and reach and to no other; a pair that is legal is
offered, where no companion is asked for. -/
def KEY_1_1 : Prop :=
  (∀ (state : State) (blocker attacker : Nat), .block blocker attacker ∈ state.moves →
    ∃ target ∈ state.attacking, target.number = attacker ∧
      ∃ source ∈ (state.player state.acting).battlefield, source.number = blocker ∧
        (.flying ∈ target.card.keywords → .flying ∈ source.card.keywords ∨ .reach ∈ source.card.keywords)) ∧
  ∀ (state : State) (blocker attacker : Permanent), state.stage = .blocking →
    blocker ∈ (state.player state.acting).battlefield → blocker.card.isCreature = true →
    blocker.tapped = false → (∀ other, (blocker.number, other) ∉ state.blocks) →
    state.needsCompanion blocker.number = false → attacker ∈ state.attacking →
    (.flying ∈ attacker.card.keywords →
      .flying ∈ blocker.card.keywords ∨ .reach ∈ blocker.card.keywords) →
    .block blocker.number attacker.number ∈ state.moves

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
    Reachable (State.start first mine theirs) state →
      ∀ permanent ∈ permanents state, permanent.card.isCreature = true →
        0 < permanent.toughness ∧
          (.indestructible ∉ permanent.keywords → permanent.damage < permanent.toughness)

/-- In the first damage step first and double strikers deal their power and others nothing; in
the second, double strikers and those that had neither as the first began. An unblocked attacker
deals it to the player. -/
def KEY_1_4 : Prop :=
  -- The step itself marks each permanent with what its opponents deal it.
  (∀ (state : State) (p : Permanent), p ∈ (state.player state.active).battlefield →
    p.mark state.phase (state.toAttacker p) ∈ (state.deal.player state.active).battlefield) ∧
  (∀ (state : State) (p : Permanent), p ∈ (state.player state.active.other).battlefield →
    p.mark state.phase (state.toBlocker p) ∈ (state.deal.player state.active.other).battlefield) ∧
  (∀ (state : State) (attacker blocker : Permanent), attacker ∈ state.attacking →
    blocker ∈ state.blockersOf attacker.number →
    (attacker.strikes (decide (state.phase = .damage true)) = true →
      (attacker, if (state.blockersOf attacker.number).length = 1 ∧ .trample ∉ attacker.keywords
        then attacker.power else state.assigned.count blocker.number)
          ∈ state.toBlocker blocker) ∧
    (attacker.card.isCreature = true →
      (blocker, blocker.combatPower state.phase) ∈ state.toAttacker attacker)) ∧
  (∀ p : Permanent,
    p.combatPower (.damage true) =
      (if .firstStrike ∈ p.keywords ∨ .doubleStrike ∈ p.card.keywords then p.power else 0) ∧
    ∀ (hits : Strikes) (later : Permanent), later.card = p.card →
      later.struckEarly = (p.mark (.damage true) hits).struckEarly →
      later.combatPower (.damage false) =
        (if .doubleStrike ∈ p.card.keywords ∨ .firstStrike ∉ p.keywords then later.power else 0)) ∧
  ∀ (state : State) (attacker : Permanent), (∀ pair ∈ state.blocks, pair.2 ≠ attacker.number) →
    state.toPlayer attacker = attacker.combatPower state.phase

/-- Deathtouch damage, in combat or not, removes what is not indestructible before anyone has
priority again. -/
def KEY_1_5 : Prop :=
  (∀ (p source : Permanent) (phase : Phase) (amount : Nat) (hits : Strikes),
    p.card.isCreature = true → .indestructible ∉ p.keywords →
    (source, amount) ∈ hits → 0 < amount → .deathtouch ∈ source.keywords →
    (p.mark phase hits).dies = true) ∧
  (∀ (state : State) (traits : List Keyword) (amount number : Nat) (side : Side) (p : Permanent),
    p ∈ (state.player side).battlefield → p.number = number → .deathtouch ∈ traits → 0 < amount →
    { p with damage := p.damage + amount, touched := true } ∈
      ((state.affect traits (.damage amount) (.permanent number)).player side).battlefield) ∧
  ∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state → ∀ passed, state.stage = .priority passed →
      ∀ permanent ∈ permanents state, permanent.card.isCreature = true →
        .indestructible ∉ permanent.keywords → permanent.touched = false

/-- A trampler gives the player what its blockers are not given, and nothing while one lacks
lethal damage; the strategy gives a blocker only what is required. -/
def KEY_1_6 : Prop :=
  (∀ (state : State) (attacker blocker : Permanent), state.lethal attacker blocker = true ↔
    blocker.toughness ≤ blocker.damage + state.assigned.count blocker.number ∨
      (.deathtouch ∈ attacker.keywords ∧ 0 < state.assigned.count blocker.number)) ∧
  (∀ (state : State) (attacker : Permanent), state.blocks.any (·.2 = attacker.number) = true →
    .trample ∉ attacker.keywords → state.toPlayer attacker = 0) ∧
  (∀ (state : State) (attacker blocker : Permanent),
    blocker ∈ state.blockersOf attacker.number → 0 < state.toPlayer attacker →
    .trample ∈ attacker.keywords ∧ state.lethal attacker blocker = true) ∧
  (∀ (state : State) (attacker : Permanent), state.blocks.any (·.2 = attacker.number) = true →
    .trample ∈ attacker.keywords →
    (∀ blocker ∈ state.blockersOf attacker.number, state.lethal attacker blocker = true) →
    state.toPlayer attacker = attacker.combatPower state.phase -
      state.assigned.countP (· ∈ (state.blockersOf attacker.number).map (·.number))) ∧
  -- A blocker is required while an attacker it blocks still needs damage on it: any blocker of
  -- one without trample, and one lacking lethal damage of a trampler.
  (∀ (state : State) (number : Nat), state.required number = true ↔
    ∃ attacker ∈ state.attacking, ∃ blocker ∈ state.blockersOf attacker.number,
      blocker.number = number ∧
        (.trample ∈ attacker.keywords → state.lethal attacker blocker = false)) ∧
  ∀ (own : List Card) (state : State) (blocker : Nat), state.stage = .dividing →
    played own state = .assign blocker → state.required blocker = true

/-- Lifelink gains what is dealt, in combat and by a spell or ability, whether or not its source
is still there. -/
def KEY_1_7 : Prop :=
  (∀ state : State,
    let gain := fun hits : Strikes =>
      ((hits.filter fun hit => .lifelink ∈ hit.1.keywords).map Prod.snd).sum
    let dealt := state.playerHits ++
      (state.player state.active.other).battlefield.flatMap state.toBlocker
    let returned := (state.player state.active).battlefield.flatMap state.toAttacker
    (∀ p ∈ state.attacking, (p, state.toPlayer p) ∈ state.playerHits) ∧
    (state.deal.player state.active).life = (state.player state.active).life + gain dealt ∧
    (state.deal.player state.active.other).life =
      (state.player state.active.other).life + gain returned -
        (state.playerHits.map Prod.snd).sum) ∧
  ∀ (state : State) (controller : Side) (traits : List Keyword) (amount : Nat) (target : Target),
    .lifelink ∈ traits → state.present target = true →
    ((State.act controller traits (some target) state (.damage amount)).player controller).life =
      (state.player controller).life + amount -
        (if target = .player controller then amount else 0)

/-- An indestructible creature survives damage and destroy effects; zero toughness still
removes it. -/
def KEY_1_8 : Prop :=
  (∀ (player : Player) (p : Permanent), p ∈ player.battlefield →
    .indestructible ∈ p.keywords → 0 < p.toughness →
    ∃ q ∈ player.sweep.battlefield, q.number = p.number) ∧
  ∀ (state : State) (traits : List Keyword) (number : Nat) (p : Permanent)
    (nonblack nonartifact : Bool) (limit : Option Nat),
    state.find number = some p → .indestructible ∈ p.keywords →
    state.affect traits (.destroy nonblack nonartifact limit) (.permanent number) = state

/-- CARDS-1 makes each name identify one card. Where a player has two legends of a name, they may
keep any of them before anyone receives priority. -/
def KEY_1_10 : Prop :=
  -- The kept permanent stays, and the others with its name go to the graveyard.
  (∀ (player : Player) (number : Nat) (kept : Permanent),
    lookup player.battlefield number = some kept → (player.battlefield.map (·.number)).Nodup →
    (player.keep number).battlefield =
      player.battlefield.filter (fun p => decide (p.number = number ∨ p.card ≠ kept.card)) ∧
    (player.keep number).graveyard = player.graveyard ++
      (player.battlefield.filter fun p => decide (p.number ≠ number ∧ p.card = kept.card)).map
        (·.card)) ∧
  (∀ (state : State) (side : Side) (number : Nat), state.stage = .keeping side →
    state.apply (.keep number) = (state.update state.acting (·.keep number)).grant side false) ∧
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
  -- With a partner to hand, a first attacker or blocker is offered whatever it requires.
  (∀ (state : State) (first second : Permanent), state.stage = .attacking → state.attackers = [] →
    first ∈ (state.player state.acting).battlefield →
    second ∈ (state.player state.acting).battlefield → first.attacks = true →
    second.attacks = true → first.number ≠ second.number →
    .attack first.number ∈ state.moves) ∧
  (∀ (state : State) (blocker partner attacker other : Permanent), state.stage = .blocking →
    state.blocks = [] → attacker ∈ state.attacking → other ∈ state.attacking →
    blocker.number ≠ partner.number →
    (∀ pair, pair = (blocker, attacker) ∨ pair = (partner, other) →
      pair.1 ∈ (state.player state.acting).battlefield ∧ pair.1.card.isCreature = true ∧
        pair.1.tapped = false ∧ (.flying ∈ pair.2.card.keywords →
          .flying ∈ pair.1.card.keywords ∨ .reach ∈ pair.1.card.keywords)) →
    .block blocker.number attacker.number ∈ state.moves) ∧
  -- And none is offered that requires a partner no distinct creature can be.
  (∀ (state : State) (number : Nat), state.stage = .attacking → state.attackers = [] →
    .attack number ∈ state.moves → state.needsCompanion number = true →
    ∃ p ∈ (state.player state.acting).battlefield, p.attacks = true ∧ p.number ≠ number) ∧
  (∀ (state : State) (number attacker : Nat), state.stage = .blocking → state.blocks = [] →
    .block number attacker ∈ state.moves → state.needsCompanion number = true →
    ∃ p ∈ (state.player state.acting).battlefield, p.card.isCreature = true ∧
      p.tapped = false ∧ p.number ≠ number ∧ ∃ other ∈ state.attacking, p.canReach other = true) ∧
  (∀ (state : State) (choices : List Move) (n : Nat), state.needsCompanion n = true →
    (∀ m ∈ state.declare [] choices, m.participant = some n →
      ∃ other ∈ choices, ∃ k, other.participant = some k ∧ k ≠ n) ∧
    (choices ≠ [] → .done ∉ choices → .done ∉ state.declare [n] choices)) ∧
  (∀ (state next : State) (number : Nat), state.stage = .attacking → state.attackers = [] →
    .attack number ∈ state.moves → state.needsCompanion number = true →
    state.apply (.attack number) = .next next → .done ∉ next.moves) ∧
  ∀ (state next : State) (blocker attacker : Nat), state.stage = .blocking → state.blocks = [] →
    .block blocker attacker ∈ state.moves → state.needsCompanion blocker = true →
    state.apply (.block blocker attacker) = .next next → .done ∉ next.moves

/-- A second combat damage step follows exactly when a creature in combat has first or double
strike as the first begins, and each step gives priority unless damage is still to be divided or
a legend chosen. -/
def KEY_1_12 : Prop :=
  -- The first pass hands priority over, so each player has it between the two steps.
  (∀ (state next : State) (passed : Bool), state.stage = .priority false →
    state.apply .pass = .next next → next.stage = .priority passed →
    passed = true ∧ next.acting = state.acting.other ∧ next.phase = state.phase) ∧
  (∀ state : State, state.hasEarly = true ↔
    (∃ p ∈ state.attacking, .firstStrike ∈ p.keywords ∨ .doubleStrike ∈ p.card.keywords) ∨
      ∃ p ∈ (state.player state.active.other).battlefield,
        (.firstStrike ∈ p.keywords ∨ .doubleStrike ∈ p.card.keywords) ∧
          ∃ pair ∈ state.blocks, pair.1 = p.number) ∧
  (∀ state : State, (state.phase = .blockers → state.attackers ≠ [] →
      state.following = .damage state.hasEarly) ∧
    (state.phase = .damage true → state.following = .damage false) ∧
    (state.phase = .damage false → state.following = .endCombat)) ∧
  (∀ (state next : State) (side : Side), state.grant side false = .next next →
    next.phase = state.phase ∧
      (next.stage = .priority false ∨ next.stage = .keeping side)) ∧
  -- The second pass on an empty stack ends the step, and a damage step begins with its damage,
  -- or with the division of it.
  (∀ (state : State) (early : Bool), state.stage = .priority true → state.stack = [] →
    state.phase ≠ .cleanup → state.following = .damage early →
    let entered := state.enter (.damage early)
    state.apply .pass = if entered.divisions.isEmpty then entered.deal.grant entered.active false
      else entered.await entered.active .dividing) ∧
  -- A division that is complete is dealt before anyone has priority.
  ∀ (state : State), state.stage = .dividing →
    state.apply .done = state.deal.grant state.active false ∧
    ∀ blocker, ({ state with assigned := blocker :: state.assigned } : State).divisions.isEmpty →
      state.apply (.assign blocker)
        = ({ state with assigned := blocker :: state.assigned } : State).deal.grant
            state.active false

/-- A granted keyword acts as a printed one until cleanup and is then gone; a printed one
stays. -/
def KEY_1_13 : Prop :=
  -- No effect takes a granted keyword or an early strike from what is still there.
  (∀ (state : State) (traits : List Keyword) (effect : Effect) (target : Target) (side : Side),
    ∀ q ∈ ((state.affect traits effect target).player side).battlefield,
      ∃ p ∈ (state.player side).battlefield, p.number = q.number ∧ p.card = q.card ∧
        p.struckEarly = q.struckEarly ∧ ∀ keyword ∈ p.granted, keyword ∈ q.granted) ∧
  (∀ (p : Permanent) (keyword : Keyword), keyword ∈ p.granted → keyword ∈ p.keywords) ∧
  -- A pending ability has its source's keywords as it resolves, those granted included, and
  -- keeps them when the source is gone.
  (∀ (state : State) (controller : Side) (source : Nat × List Keyword) (effects : List Effect)
    (target : Option Target), state.resolve (.ability controller source effects target) =
      state.attempt controller (state.sourceTraits source) effects target) ∧
  (∀ (state : State) (traits : List Keyword) (trait : Keyword) (source : Nat × List Keyword),
    trait ∈ (state.affect traits (.grant trait) (.permanent source.1)).sourceTraits source) ∧
  (∀ (state : State) (traits : List Keyword) (effect : Effect) (target : Target),
    ∀ grant ∈ state.grants, grant ∈ (state.affect traits effect target).grants) ∧
  (∀ (state next : State) (side : Side) (passed : Bool), state.grant side passed = .next next →
    next.grants = state.grants) ∧
  (∀ (state : State) (traits : List Keyword) (trait : Keyword) (number : Nat) (side : Side)
    (p : Permanent), p ∈ (state.player side).battlefield → p.number = number →
    ∃ q ∈ ((state.affect traits (.grant trait) (.permanent number)).player side).battlefield,
      q.number = number ∧ trait ∈ q.keywords) ∧
  (∀ (p : Permanent) (keyword : Keyword), keyword ∈ p.card.keywords → keyword ∈ p.keywords) ∧
  ∀ (state next : State), state.finishTurn = .next next →
    next.grants = [] ∧ ∀ p ∈ permanents next, p.granted = []

/-- A destroy effect takes a target meeting its restrictions, checked when it is chosen and as
resolution begins, and destroys it unless it is indestructible. -/
def KEY_1_14 : Prop :=
  -- One effect that may not aim there stops the whole list.
  (∀ (state : State) (controller : Side) (effects : List Effect) (target : Target),
    state.legalAim controller effects target = true ↔
      ∀ effect ∈ effects, effect.targeted = true → state.legal controller effect target = true) ∧
  -- A legal destroy spell that resolves destroys.
  (∀ (state : State) (controller : Side) (card : Card) (number : Nat) (p : Permanent)
    (nonblack nonartifact : Bool) (limit : Option Nat), card.isCreature = false →
    card.effects = [.destroy nonblack nonartifact limit] → state.find number = some p →
    .indestructible ∉ p.keywords →
    state.legal controller (.destroy nonblack nonartifact limit) (.permanent number) = true →
    ∀ side,
      let resolved := state.resolve (.spell controller card (some (.permanent number)))
      (resolved.player side).battlefield = ((state.player side).bury number).battlefield) ∧
  (∀ (state : State) (controller : Side) (nonblack nonartifact : Bool) (limit : Option Nat)
    (number : Nat),
    state.legal controller (.destroy nonblack nonartifact limit) (.permanent number) = true ↔
      ∃ p, state.find number = some p ∧ p.card.isCreature = true ∧
        (nonblack = true → .black ∉ p.card.colors) ∧
        (nonartifact = true → p.card.artifact = false) ∧
        (∀ bound ∈ limit, p.toughness ≤ bound) ∧
        ∀ q ∈ (state.player controller.other).battlefield, q.number = number →
          .hexproof ∉ q.keywords) ∧
  (∀ (state : State) (controller : Side) (traits : List Keyword) (effects : List Effect)
    (target : Target), state.legalAim controller effects target = false →
    state.attempt controller traits effects (some target) = state) ∧
  (∀ (state : State) (traits : List Keyword) (number : Nat) (p : Permanent)
    (nonblack nonartifact : Bool) (limit : Option Nat),
    state.find number = some p → .indestructible ∉ p.keywords →
    state.affect traits (.destroy nonblack nonartifact limit) (.permanent number) =
      state.both (·.bury number)) ∧
  -- A list that resolves does each of its effects in turn, and a destroy among them destroys.
  (∀ (state : State) (controller : Side) (traits : List Keyword) (effects : List Effect)
    (target : Option Target), target.all (state.legalAim controller effects) = true →
    state.attempt controller traits effects target
      = effects.foldl (State.act controller traits target) state) ∧
  (∀ (state : State) (controller : Side) (traits : List Keyword) (number : Nat) (p : Permanent)
    (nonblack nonartifact : Bool) (limit : Option Nat),
    state.find number = some p → .indestructible ∉ p.keywords →
    State.act controller traits (some (.permanent number)) state
      (.destroy nonblack nonartifact limit) = state.both (·.bury number)) ∧
  -- Every cast offered at a target may take it, whatever lists the targets.
  ∀ (state : State) (card : Card) (spent : List Color) (target : Target),
    .cast card spent (some target) ∈ state.moves →
    ∀ effect ∈ card.effects, effect.targeted = true → state.legal state.acting effect target = true

/-- A spell costs its printed cost, less its discount in generic mana while its target is
tapped. -/
def KEY_1_15 : Prop :=
  -- An instant the pool can pay for at that price is offered.
  (∀ (state : State) (card : Card) (spent : List Color) (target : Target),
    (∃ passed, state.stage = .priority passed) →
    card ∈ (state.player state.acting).hand → card.isCreature = false → card.isLand = false →
    some target ∈ state.aims card.effects →
    Pays (state.castCost card (some target)) (state.player state.acting).pool spent →
    ∃ listed, .cast card listed (some target) ∈ state.moves ∧ listed.Perm spent) ∧
  ∀ (state : State) (card : Card) (target : Option Target),
    let tapped := ∃ number p, target = some (.permanent number) ∧ state.find number = some p ∧
      p.tapped = true
    (state.castCost card target).colored = card.cost.colored ∧
    (tapped → (state.castCost card target).generic = card.cost.generic - card.discount) ∧
    (¬ tapped → (state.castCost card target).generic = card.cost.generic)

/-- The default strategy casts no legendary creature it already controls. -/
def KEY_1_16 : Prop :=
  ∀ (own : List Card) (state : State) (card : Card) (spent : List Color)
    (target : Option Target), played own state = .cast card spent target →
    card.isCreature = true → card.legendary = true →
    card ∉ (state.player state.acting).battlefield.map (·.card)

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
  -- Nor may one aim at it on resolving.
  (∀ (state : State) (controller : Side) (effect : Effect) (number : Nat),
    state.legal controller effect (.permanent number) = true →
    ∀ q ∈ (state.player controller.other).battlefield, q.number = number →
      .hexproof ∉ q.keywords) ∧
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

/-! ## Events (events.md) -/

/-- The states a game passes through, each with the events reported up to it. -/
inductive Logged (start : State) : State → List Event → Prop where
  | start : Logged start start []
  | move {state next events move} : Logged start state events → move ∈ state.moves →
      state.apply move = .next next → Logged start next (events ++ state.events move)

/-- Every change to a game is made by a move. The call that makes it gives its events with the
result, and a legal move's events, applied to the state it is made in, give that same result:
the same state, or the same winner. Of states reached from the deal, where no two permanents
share a number. Replay refuses an event that disagrees with the state on who acts, draws, is
awaited, receives priority, gains life or empties a pool, whose turn begins, which permanent or
ability is used, or which spell resolves. -/
def LOG_1_1 : Prop :=
  (∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state → ∀ move ∈ state.moves,
      creatureGame.make state move = (state.apply move, state.events move) ∧
        creatureGame.replay (state.events move) state = some (state.apply move)) ∧
  (∀ (state : State) (side : Side) (number : Nat) (card : Card) (ability : Ability)
      (target : Option Target),
    state.rebuild [.activate side number card ability target] ≠ none →
      side = state.acting ∧ ability ∈ card.abilities ∧
        ∃ p, lookup (state.player side).battlefield number = some p ∧ p.card = card) ∧
  (∀ (state : State) (side : Side) (card : Card),
    state.rebuild [.draw side card] ≠ none → side = state.active) ∧
  (∀ (state : State) (side : Side) (card : Card) (number : Nat),
    state.rebuild [.resolve, .enter side card number] ≠ none →
      ∃ target rest, state.stack = .spell side card target :: rest) ∧
  -- The player an event names is the one the state calls for.
  (∀ (state : State) (side : Side) (stage : Stage), state.rebuild [.await side stage] ≠ none →
    match stage with
    | .attacking | .dividing | .discarding => side = state.active
    | .blocking => side = state.active.other
    | .keeping _ => state.chooser = some side
    | .priority _ => False) ∧
  (∀ (state : State) (turn : Nat) (side : Side),
    state.rebuild [.turn turn side] ≠ none → side = state.active.other) ∧
  (∀ (state : State) (side : Side),
    state.rebuild [.empty side] ≠ none → (state.player side).pool ≠ []) ∧
  (∀ (state : State) (side : Side) (passed : Bool),
    state.rebuild [.priority side passed] ≠ none →
      side = if passed then state.acting.other else state.holder {}) ∧
  (∀ (state : State) (side : Side) (amount : Nat),
    state.rebuild [.resolve, .gain side amount] ≠ none →
      ∃ object rest, state.stack = object :: rest ∧ side = object.controller) ∧
  -- A gain in combat is of a player with a creature there with lifelink.
  (∀ (state : State) (side : Side) (amount : Nat), state.rebuild [.gain side amount] ≠ none →
    ∃ p ∈ (state.player side).battlefield, .lifelink ∈ p.keywords ∧
      if side = state.active then p.number ∈ state.attackers
      else ∃ pair ∈ state.blocks, pair.1 = p.number)

/-- The events of all a game's moves, applied in order to its start, give each state it passes
through, and its winner. -/
def LOG_1_2 : Prop :=
  ∀ (first : Side) (mine theirs : List Card),
    let start := State.start first mine theirs
    (∀ state, Reachable start state → ∃ events, Logged start state events) ∧
    ∀ state events, Logged start state events →
      start.rebuild events = some (.next state) ∧
        ∀ move ∈ state.moves, ∀ winner, state.apply move = .won winner →
          start.rebuild (events ++ state.events move) = some (.won winner)

/-- A die for each of a player's creatures that is due, in the order they entered. -/
noncomputable def dying (state : State) (side : Side) : List Event :=
  ((state.player side).battlefield.filter Permanent.dies).map fun p =>
    .die side p.number p.card (if p.toughness = 0 then .toughness else .damage)

/-- What destroying this number reports of one side's permanent: nothing of an indestructible
one. -/
noncomputable def destroyed (state : State) (side : Side) (number : Nat) : List Event :=
  match lookup (state.player side).battlefield number with
  | some p => if .indestructible ∈ p.keywords then [] else [.destroy side number p.card]
  | none => []

/-- The order of events.md, bullet by bullet: priority, then the moves, resolving and combat
damage. `after` is the state the move has made before priority is given. -/
def LOG_1_3 : Prop :=
  -- Priority, wherever it is received.
  (∀ (state : State) (side : Side) (passed : Bool),
    (state.a.life = 0 → state.grantEvents side passed = [.lose .a .noLife]) ∧
    (state.a.life ≠ 0 → state.b.life = 0 → state.grantEvents side passed = [.lose .b .noLife]) ∧
    (state.a.life ≠ 0 → state.b.life ≠ 0 →
      state.grantEvents side passed = dying state .a ++ dying state .b ++
        [match (state.both Player.sweep).chooser with
          | some owner => .await owner (.keeping side)
          | none => .priority side passed])) ∧
  -- Land and cast.
  (∀ (state : State) (card : Card),
    let after : State :=
      { state.update state.acting (fun player =>
          { player.enter state.number card with
            hand := player.hand.erase card
            landsPlayed := player.landsPlayed + 1 }) with
        number := state.number + 1 }
    state.apply (.land card) = after.grant state.acting false ∧
    state.events (.land card)
      = .land state.acting card state.number :: after.grantEvents state.acting false) ∧
  (∀ (state : State) (card : Card) (spent : List Color) (target : Option Target),
    let after : State :=
      { state.update state.acting (fun player =>
          { player with
            hand := player.hand.erase card
            pool := spent.foldl List.erase player.pool }) with
        stack := .spell state.acting card target :: state.stack }
    state.apply (.cast card spent target) = after.grant state.acting false ∧
    state.events (.cast card spent target) = .cast state.acting card target
      :: .spend state.acting spent :: after.grantEvents state.acting false) ∧
  -- Activate.
  (∀ (state : State) (number : Nat) (ability : Ability) (spent : List Color)
      (target : Option Target) (permanent : Permanent) (used : Used),
    lookup (state.player state.acting).battlefield number = some permanent →
    useAbility (state.player state.acting).battlefield (state.player state.acting).pool number
        ability spent = some used →
      let paid := state.update state.acting fun player =>
        { player with
          battlefield := used.battlefield
          graveyard := player.graveyard ++ used.buried
          pool := used.pool }
      let after := if ability.isMana then paid else
        { paid with
          stack := .ability state.acting (permanent.number, permanent.card.keywords)
            ability.effects target :: paid.stack }
      state.apply (.activate number ability spent target) = after.grant state.acting false ∧
      state.events (.activate number ability spent target)
        = (if ability.cost.any Component.isMana then [.spend state.acting spent] else [])
          ++ (if .tap ∈ ability.cost then [.tap number] else [])
          ++ (if .sacrifice ∈ ability.cost then
              [.sacrifice state.acting number permanent.card] else [])
          ++ (if ability.isMana then
              ability.effects.map fun effect => .mana state.acting effect.adds
            else [.activate state.acting number permanent.card ability target])
          ++ after.grantEvents state.acting false) ∧
  -- The two passes.
  (∀ (state : State), state.stage = .priority false →
    state.events .pass = state.grantEvents state.acting.other true) ∧
  (∀ (state : State) (top : Object) (rest : List Object), state.stage = .priority true →
    state.stack = top :: rest →
      let popped : State := { state with stack := rest }
      state.events .pass = .resolve :: popped.resolveEvents top
        ++ (popped.resolve top).grantEvents state.active false) ∧
  (∀ (state : State), state.stage = .priority true → state.stack = [] →
    state.events .pass = state.advanceEvents) ∧
  -- What a step ends with and what the next begins with.
  (∀ (state : State), state.phase ≠ .cleanup →
    let next := state.enter state.following
    state.advanceEvents = state.enterEvents state.following ++
      match state.following with
      | .draw =>
        if next.turn ≤ 1 then next.grantEvents next.active false
        else
          match (next.player next.active).library.cards, (next.player next.active).draw with
          | card :: _, some drawn => .draw next.active card ::
              (next.update next.active fun _ => drawn).grantEvents next.active false
          | _, _ => [.lose next.active .emptyLibrary]
      | .attackers => [.await next.active .attacking]
      | .blockers => [.await next.active.other .blocking]
      | .damage _ =>
        if next.divisions.isEmpty then next.dealEvents ++ next.deal.grantEvents next.active false
        else [.await next.active .dividing]
      | .secondMain => .endCombat ::
          ({ next with attackers := [], blocks := [], assigned := [] } : State).grantEvents
            next.active false
      | .cleanup =>
        if handSize < (next.player next.active).hand.length then
          [.await next.active .discarding]
        else next.finishTurnEvents
      | _ => next.grantEvents next.active false) ∧
  (∀ (state : State) (phase : Phase), state.enterEvents phase
    = (if state.a.pool.isEmpty then [] else [.empty .a]) ++
      (if state.b.pool.isEmpty then [] else [.empty .b]) ++ [.step phase]) ∧
  -- The end of a turn.
  (∀ (state : State),
    let healed := (state.both Player.heal).update state.active.other Player.untap
    let next : State :=
      { healed with turn := state.turn + 1, active := state.active.other, grants := [] }
    state.finishTurn = (next.enter .upkeep).grant next.active false ∧
    state.finishTurnEvents
      = [.cleanup, .turn (state.turn + 1) state.active.other, .untap state.active.other]
        ++ next.enterEvents .upkeep ++ (next.enter .upkeep).grantEvents next.active false) ∧
  -- Resolving.
  (∀ (state : State) (controller : Side) (card : Card) (target : Option Target),
    state.resolveEvents (.spell controller card target) =
      if card.isCreature then [.enter controller card state.number]
      else state.attemptEvents controller (.spell card) card.keywords card.effects target
        ++ [.graveyard controller card]) ∧
  (∀ (state : State) (controller : Side) (source : Nat × List Keyword) (effects : List Effect)
      (target : Option Target),
    state.resolveEvents (.ability controller source effects target) =
      state.attemptEvents controller (.permanent source.1) (state.sourceTraits source) effects
        target) ∧
  (∀ (state : State) (controller : Side) (source : Source) (traits : List Keyword)
      (effects : List Effect) (target : Option Target),
    state.attemptEvents controller source traits effects target =
      if target.all (state.legalAim controller effects) then
        state.effectEvents controller source traits target effects
      else [.illegalTarget]) ∧
  -- Effects, in the order of the list.
  (∀ (state : State) (controller : Side) (source : Source) (traits : List Keyword)
      (target : Option Target) (effect : Effect) (rest : List Effect),
    state.effectEvents controller source traits target [] = [] ∧
    state.effectEvents controller source traits target (effect :: rest)
      = state.actEvents controller source traits target effect
        ++ (state.act controller traits target effect).effectEvents controller source traits
          target rest) ∧
  (∀ (state : State) (controller : Side) (source : Source) (traits : List Keyword)
      (target : Option Target) (colors : List Color),
    state.actEvents controller source traits target (.addMana colors)
      = [.mana controller colors]) ∧
  (∀ (state : State) (controller : Side) (source : Source) (traits : List Keyword)
      (target : Option Target) (effect : Effect), (∀ colors, effect ≠ .addMana colors) →
    state.actEvents controller source traits target effect
      = match target with
        | some aimed =>
          if state.present aimed then state.affectEvents controller source traits effect aimed
          else []
        | none => []) ∧
  (∀ (state : State) (controller : Side) (source : Source) (traits : List Keyword)
      (target : Target) (amount power toughness number : Nat) (trait : Keyword)
      (nonblack nonartifact : Bool) (most : Option Nat),
    state.affectEvents controller source traits (.damage amount) target
      = gained controller (if .lifelink ∈ traits then amount else 0)
        ++ dealt source target amount traits ∧
    state.affectEvents controller source traits (.pump power toughness) (.permanent number)
      = [.pump number power toughness] ∧
    state.affectEvents controller source traits (.grant trait) (.permanent number)
      = [.grant number trait] ∧
    state.affectEvents controller source traits (.destroy nonblack nonartifact most)
        (.permanent number)
      = destroyed state .a number ++ destroyed state .b number) ∧
  (∀ (side : Side) (source : Source) (to : Target) (amount : Nat) (keywords : List Keyword),
    gained side amount = (if 0 < amount then [.gain side amount] else []) ∧
    dealt source to amount keywords = if 0 < amount then
      [.damage source to amount (decide (.deathtouch ∈ keywords))] else []) ∧
  -- The other moves.
  (∀ (state : State) (number blocker attacker : Nat) (card : Card),
    state.events (.attack number)
      = (if (state.find number).any (fun p => decide (.vigilance ∈ p.keywords)) then []
          else [.tap number]) ++ [.attack number] ∧
    state.events (.block blocker attacker) = [.block blocker attacker] ∧
    (let after : State := { state with assigned := blocker :: state.assigned };
      state.events (.assign blocker) = .assign blocker ::
        if after.divisions.isEmpty then
          after.dealEvents ++ after.deal.grantEvents after.active false
        else []) ∧
    (let after := state.update state.acting fun player =>
        { player with hand := player.hand.erase card, graveyard := player.graveyard ++ [card] };
      state.events (.discard card) = .discard state.acting card ::
        if handSize < (after.player state.acting).hand.length then []
        else after.advanceEvents)) ∧
  (∀ (state : State), state.stage = .dividing →
    state.events .done = state.dealEvents ++ state.deal.grantEvents state.active false) ∧
  (∀ (state : State), (state.stage = .attacking ∨ state.stage = .blocking) →
    state.events .done = state.grantEvents state.active false) ∧
  (∀ (state : State) (side : Side) (number : Nat), state.stage = .keeping side →
    state.events (.keep number) = state.keepEvents number
      ++ (state.update state.acting (·.keep number)).grantEvents side false) ∧
  (∀ (state : State) (number : Nat) (kept : Permanent),
    lookup (state.player state.acting).battlefield number = some kept →
    state.keepEvents number
      = ((state.player state.acting).battlefield.filter
          fun p => p.card = kept.card ∧ p.number ≠ number).map
        fun p => .die state.acting p.number p.card .legend) ∧
  -- Combat damage.
  (∀ (state : State), state.dealEvents =
    [.combatDamage]
      ++ gained .a (lifelinkGain
        (if Side.a = state.active then state.attackerHits else state.blockerHits))
      ++ gained .b (lifelinkGain
        (if Side.b = state.active then state.attackerHits else state.blockerHits))
      ++ state.attacking.flatMap state.attackerEvents
      ++ (state.player state.active.other).battlefield.flatMap state.blockerEvents) ∧
  -- One hit for each positive share: to its blockers in their order, then to the player.
  (∀ (state : State) (attacker : Permanent),
    state.attackerEvents attacker =
      ((state.blockersOf attacker.number).flatMap fun blocker =>
          (state.toBlocker blocker).flatMap fun hit =>
            if hit.1.number = attacker.number then
              dealt (.permanent attacker.number) (.permanent blocker.number) hit.2
                attacker.keywords
            else [])
        ++ dealt (.permanent attacker.number) (.player state.active.other)
          (state.toPlayer attacker) attacker.keywords) ∧
  (∀ (state : State) (blocker : Permanent),
    state.blockerEvents blocker =
      state.attacking.flatMap fun attacker =>
        (state.toAttacker attacker).flatMap fun hit =>
          if hit.1.number = blocker.number then
            dealt (.permanent blocker.number) (.permanent attacker.number) hit.2 hit.1.keywords
          else []) ∧
  (∀ (state : State) (source : Source) (to : Target) (amount : Nat) (deathtouch : Bool),
    .damage source to amount deathtouch ∈ state.dealEvents → 0 < amount)

/-- What must be true, where it is reported, of an event that says why. -/
def Justified (state : State) : Event → Prop
  | .die side number card rule => ∃ p ∈ (state.player side).battlefield,
      p.number = number ∧ p.card = card ∧
        match rule with
        | .toughness => card.isCreature = true ∧ p.toughness = 0
        | .damage => card.isCreature = true ∧ 0 < p.toughness ∧
            (p.toughness ≤ p.damage ∨ p.touched = true) ∧ .indestructible ∉ p.keywords
        | .legend => card.legendary = true ∧
            1 < ((state.player side).battlefield.map (·.card)).count card
  | .destroy side number card => ∃ p ∈ (state.player side).battlefield,
      p.number = number ∧ p.card = card ∧ .indestructible ∉ p.keywords
  | .lose side .noLife => (state.player side).life = 0
  | .lose side .emptyLibrary => (state.player side).library.cards = []
  | _ => True

/-- The rule a `die`, `destroy` or `lose` reports applies where it is reported. The source of
resolving damage is the instant, or the permanent whose ability it is; that of combat damage is a
creature on the battlefield, and `deathtouch` says whether it has it. -/
def LOG_1_4 : Prop :=
  (∀ (first : Side) (mine theirs : List Card) (state : State),
    Reachable (State.start first mine theirs) state → ∀ move ∈ state.moves,
      ∀ before event after, state.events move = before ++ event :: after →
        ∃ mid, state.replay before = some (.next mid) ∧ Justified mid event) ∧
  (∀ (state : State) (controller : Side) (card : Card) (target : Option Target)
      (source : Source) (to : Target) (amount : Nat) (deathtouch : Bool),
    .damage source to amount deathtouch ∈ state.resolveEvents (.spell controller card target) →
      source = .spell card ∧ deathtouch = decide (.deathtouch ∈ card.keywords)) ∧
  (∀ (state : State) (controller : Side) (own : Nat × List Keyword) (effects : List Effect)
      (target : Option Target) (source : Source) (to : Target) (amount : Nat) (deathtouch : Bool),
    .damage source to amount deathtouch
        ∈ state.resolveEvents (.ability controller own effects target) →
      source = .permanent own.1 ∧
        deathtouch = decide (.deathtouch ∈ state.sourceTraits own)) ∧
  (∀ (state : State) (source : Source) (to : Target) (amount : Nat) (deathtouch : Bool),
    .damage source to amount deathtouch ∈ state.dealEvents →
      ∃ p ∈ permanents state, p.card.isCreature = true ∧ source = .permanent p.number ∧
        deathtouch = decide (.deathtouch ∈ p.keywords))

end Mtg.Spec
