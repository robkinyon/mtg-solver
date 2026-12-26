import Mtg.Game

/-! The clauses of `spec/goals.md`, as statements without proofs. People review this file;
`Mtg/Guarantees.lean` proves each one. -/

namespace Mtg.Spec

open TurnGame

/-- What a game is: the move chosen is made, again and again, until one has a winner. -/
inductive Reaches {State Move View : Type} (game : Game State Move View)
    (strategies : Side → Strategy View Move) : State → Side → Prop where
  | won {state winner} : game.apply state (game.choice strategies state) = .won winner →
      Reaches game strategies state winner
  | next {state next winner} : game.apply state (game.choice strategies state) = .next next →
      Reaches game strategies next winner → Reaches game strategies state winner

/-- What the player to move knows, after chapter 5's "What a player knows", the card file aside:
which player they are, their own deck's list and what they can see. It is listed apart from
`View`, so that a view showing more than this breaks PLAY-3.2. -/
structure Knowledge where
  mover : Side
  deck : List Card
  turn : Nat
  phase : Phase
  life : Nat
  hand : List Card
  battlefield : List Permanent
  pool : List Color
  allowance : Nat
  landsPlayed : Nat
  librarySize : Nat
  theirLife : Nat
  theirBattlefield : List Permanent
  theirPool : List Color
  theirHand : List HandCard
  theirLibrarySize : Nat

/-- What the player to move knows in the game between these decks, at `state`. -/
noncomputable def knowledge (deckA deckB : Deck) (state : State) : Knowledge :=
  { mover := state.mover
    deck := match state.mover with
      | .a => deckA.cards
      | .b => deckB.cards
    turn := state.turn
    phase := state.phase
    life := state.me.life
    hand := state.me.hand
    battlefield := state.me.battlefield
    pool := state.me.pool
    allowance := state.me.allowance
    landsPlayed := state.me.landsPlayed
    librarySize := state.me.library.cards.length
    theirLife := state.them.life
    theirBattlefield := state.them.battlefield
    theirPool := state.them.pool
    theirHand := List.replicate state.them.hand.length .unknown
    theirLibrarySize := state.them.library.cards.length }

/-- The mana parts of a cost. -/
noncomputable def manaParts (cost : Cost) : List ManaCost :=
  cost.filterMap fun
    | .mana mana => some mana
    | .tap => none

/-- The mana `spent` is of the pool and pays the cost: as much as its total, and for each colour
at least as much as the cost has letters of it. -/
def Pays (cost : ManaCost) (pool spent : List Color) : Prop :=
  (∃ left, (spent ++ left).Perm pool) ∧ spent.length = cost.total ∧
    ∀ color, cost.colored.count color ≤ spent.count color

/-- From `state`, the strategy of a player with the creature cards `own` casts these cards, one
after another, with nothing but abilities used before each. -/
inductive Casts (own : List Card) : State → List Card → Prop where
  | done (state : State) : Casts own state []
  | make {state next cards place ability spent} :
      creatureGame.choice (fun _ => strategy own) state = .activate place ability spent →
      state.apply (.activate place ability spent) = .next next → Casts own next cards →
      Casts own state cards
  | cast {state next card rest spent} :
      creatureGame.choice (fun _ => strategy own) state = .cast card spent →
      state.apply (.cast card spent) = .next next → Casts own next rest →
      Casts own state (card :: rest)

/-- The player of this side. -/
noncomputable def playerOf (state : State) (side : Side) : Player :=
  match side, state.mover with
  | .a, .a | .b, .b => state.me
  | _, _ => state.them

/-- Whether the move ends the turn: a pass in the end phase. -/
def EndsTurn (state : State) (move : Move) : Prop := move = .pass ∧ state.phase = .ending

noncomputable instance (state : State) (move : Move) : Decidable (EndsTurn state move) :=
  match move, h : state.phase with
  | .pass, .ending => isTrue ⟨rfl, h⟩
  | .pass, .untap | .pass, .upkeep | .pass, .draw | .pass, .firstMain | .pass, .combat
  | .pass, .secondMain => isFalse fun ends => by simp [ends.2] at h
  | .land _, _ | .activate .., _ | .cast .., _ => isFalse fun ends => nomatch ends.1

def DECK_1_1 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    ∃ after, player.draw = some after ∧
      ∀ other, player.library.cards.count other
        = after.library.cards.count other + if card = other then 1 else 0

def DECK_1_2 : Prop :=
  ∀ (player : Player) (card : Card) (rest : List Card), player.library.cards = card :: rest →
    player.draw = some ({ player with library := .ofList rest }.take card)

def GAME_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.mover = if EndsTurn state move then state.mover.other else state.mover

/-- A turn after the first takes a card as its upkeep is passed. -/
def GAME_1_2 : Prop :=
  ∀ state next : State, state.phase = .upkeep → 1 < state.turn →
    state.apply .pass = .next next →
      ∃ card, state.me.library.cards = card :: next.me.library.cards

def GAME_1_3 : Prop :=
  (∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).turn = 1 ∧
      (State.start first mine theirs).me.library.cards = mine.drop handSize ∧
      (State.start first mine theirs).them.library.cards = theirs.drop handSize) ∧
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    move ≠ .pass ∨ state.turn = 1 ∨ state.phase ≠ .upkeep →
      ∀ side, (playerOf next side).library = (playerOf state side).library

def GAME_1_4 : Prop :=
  ∀ (state next : State) (card : Card) (rest : List Card), state.phase = .upkeep →
    1 < state.turn → state.me.library.cards = card :: rest → state.apply .pass = .next next →
      next = { state with
        phase := .draw
        me := { state.me with pool := [], library := .ofList rest }.take card
        them := { state.them with pool := [] } }

def GAME_2_1 : Prop :=
  ∀ state : State, state.phase = .upkeep → 1 < state.turn → state.me.library.cards = [] →
    state.apply .pass = .won state.mover.other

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

def PLAY_2_1 : Prop :=
  ∀ (state : State) (move : Move) (next : State), move ∈ state.moves →
    state.apply move = .next next → next.count < state.count

def PLAY_2_2 : Prop :=
  ∀ (State Move View : Type) (game : Game State Move View)
    (strategies : Side → Strategy View Move) (state : State),
    Reaches game strategies state (game.play strategies state)

def PLAY_3_1 : Prop :=
  ∀ (state : State) (mine theirs held : List Card),
    mine.length = state.me.library.cards.length →
    theirs.length = state.them.library.cards.length →
    held.length = state.them.hand.length →
      let other : State := { state with
        me := { state.me with library := .ofList mine }
        them := { state.them with hand := held, library := .ofList theirs } }
      creatureGame.view other = creatureGame.view state ∧
        creatureGame.moves other = creatureGame.moves state

def PLAY_3_2 : Prop :=
  ∀ (deckA deckB otherA otherB : Deck) (state other : State),
    knowledge deckA deckB state = knowledge otherA otherB other →
      creatureGame.choice (strategies deckA deckB) state
        = creatureGame.choice (strategies otherA otherB) other

def CARDS_1_1 : Prop :=
  ∀ (text : String) (catalog : List Card), Catalog.parse? text = some catalog →
    (∀ card ∈ catalog, card.name ≠ "") ∧ (catalog.map (·.name)).Nodup

def CARDS_2_1 : Prop :=
  ∀ (first : String) (rows others : List String), rows.Perm others →
    Catalog.ofLines? (first :: rows) = Catalog.ofLines? (first :: others)

/-- A line's fields. The cost is a number, which may be empty, then colour letters. -/
def CARDS_3_1 : Prop :=
  ∀ (name type power toughness : String)
    (number letters letters' tap tap' colors colors' : List Char),
    (∀ c ∈ number, c.isDigit) → (∀ c ∈ letters, ¬ c.isDigit) → letters.Perm letters' →
    tap.Perm tap' → colors.Perm colors' →
      Card.ofFields? [name, type, .ofList (number ++ letters), .ofList tap, power, toughness,
          .ofList colors]
        = Card.ofFields? [name, type, .ofList (number ++ letters'), .ofList tap', power, toughness,
          .ofList colors']

def DECK_2_1 : Prop :=
  ∀ (deckA deckB : Deck) (seed : UInt64) (number : Nat),
    let state := opening deckA deckB seed number
    let deck : Side → Deck
      | .a => deckA
      | .b => deckB
    let order : Side → List Card
      | .a => SeededShuffle.shuffle deckA.cards seed (UInt64.ofNat (2 * number)) deckA.short
      | .b => SeededShuffle.shuffle deckB.cards seed (UInt64.ofNat (2 * number + 1)) deckB.short
    let exactDeal := fun (player : Player) (side : Side) =>
      player.hand = (order side).take 7 ∧ player.library.cards = (order side).drop 7 ∧
        (player.hand ++ player.library.cards).Perm (deck side).cards
    state.turn = 1 ∧ state.mover = (if number % 2 = 0 then .a else .b) ∧
      exactDeal state.me state.mover ∧ exactDeal state.them state.mover.other

def MANA_1_1 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color), .cast card spent ∈ state.moves →
    spent.length = card.cost.total ∧ ∃ left, (spent ++ left).Perm state.me.pool

def MANA_1_2 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color), .cast card spent ∈ state.moves →
    ∀ color, card.cost.colored.count color ≤ spent.count color

/-- The hypotheses hold in every game at the start of a main phase's creatures: a card file's
names are unique, no mana has been made yet, and the land step is over. -/
def MANA_1_3 : Prop :=
  ∀ (own : List Card) (state : State),
    (∀ first ∈ state.me.hand, ∀ second ∈ state.me.hand, first.name = second.name →
      first = second) →
    state.me.pool = [] →
    (∀ land, creatureGame.choice (fun _ => strategy own) state ≠ .land land) →
      let mana := state.view.pool.map ([·]) ++ sources (untappedLands state.view)
      let queue := (looked state.view).mergeSort castsFirst
      Casts own state (pick mana [] queue)

def MANA_2_1 : Prop :=
  ∀ (state next : State) (card : Card) (spent : List Color), .cast card spent ∈ state.moves →
    state.apply (.cast card spent) = .next next →
      (spent ++ next.me.pool).Perm state.me.pool ∧
        next.me.battlefield = state.me.battlefield ++ [.entering card] ∧ next.them = state.them

/-- Every change of phase, whatever the move. -/
def MANA_3_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.phase ≠ state.phase → next.me.pool = [] ∧ next.them.pool = []

/-- First, what paying any cost list comes to: every part is paid, and no more. Then, what a
legal ability does. The last part is MANA-4: no other move adds mana. -/
def MANA_4_1 : Prop :=
  (∀ (cost : Cost) (permanent : Permanent) (pool : List Color) (paid : Paid),
    paid ∈ pay cost (some permanent) pool →
      (.tap ∈ cost → permanent.tapped = false ∧ cost.count .tap = 1) ∧
      paid.source = some (if .tap ∈ cost then { permanent with tapped := true } else permanent) ∧
      (paid.spent ++ paid.pool).Perm pool ∧
      paid.spent.length = ((manaParts cost).map (·.total)).sum ∧
      ∀ color, ((manaParts cost).map (·.colored.count color)).sum ≤ paid.spent.count color) ∧
  (∀ (state next : State) (place : Nat) (ability : Ability) (spent : List Color),
    .activate place ability spent ∈ state.moves →
    state.apply (.activate place ability spent) = .next next →
      ∃ permanent paid after, state.me.battlefield[place]? = some permanent ∧
        ability ∈ permanent.card.abilities ∧
        paid ∈ pay ability.cost (some permanent) state.me.pool ∧ paid.spent = spent ∧
        paid.source = some after ∧ next.me.pool.Perm (ability.adds :: paid.pool) ∧
        next = { state with me := { state.me with
          battlefield := state.me.battlefield.set place after
          pool := next.me.pool } }) ∧
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    (∀ place ability spent, move ≠ .activate place ability spent) →
      next.me.pool.length + next.them.pool.length
        ≤ state.me.pool.length + state.them.pool.length

noncomputable def playsLand : Move → Bool
  | .land _ => true
  | _ => false

def TURN_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.turn = if EndsTurn state move then state.turn + 1 else state.turn

def TURN_2_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    ∀ side, (playerOf next side).life ≤ (playerOf state side).life

def TURN_3_1 : Prop :=
  ∀ (state next : State) (move : Move), move ≠ .pass → state.apply move = .next next →
    next.me.hand.Sublist state.me.hand ∧ next.them.hand = state.them.hand

def TURN_4_1 : Prop :=
  (∀ (state : State) (card : Card), .land card ∈ state.moves →
    state.me.landsPlayed < state.me.allowance) ∧
  ∀ (state next : State) (move : Move), ¬EndsTurn state move → state.apply move = .next next →
    next.me.allowance = state.me.allowance ∧
      next.me.landsPlayed = state.me.landsPlayed + if playsLand move then 1 else 0

/-- Every `Card` has only the abilities a card file can give it, so no hypothesis says so. -/
def TURN_5_1 : Prop :=
  ∀ (state : State) (move : Move), move ∈ state.moves → move ≠ .pass →
    ∃ next, state.apply move = .next next ∧
      ((∃ card, move.card? = some card ∧ (card :: next.me.hand).Perm state.me.hand) ∨
        ∃ place permanent, state.me.battlefield[place]? = some permanent ∧
          permanent.tapped = false ∧
          next.me.battlefield = state.me.battlefield.set place { permanent with tapped := true })

def TURN_6_1 : Prop :=
  ∀ (state : State) (move : Move) (card : Card), move ∈ state.moves → move.card? = some card →
    card ∈ state.me.hand

def TURN_6_2 : Prop :=
  ∀ (state : State) (card : Card) (spent : List Color), state.phase.isMain → card ∈ state.me.hand →
    card.isLand = false →
      ((∃ listed, .cast card listed ∈ state.moves ∧ listed.Perm spent) ↔
        Pays card.cost state.me.pool spent)

/-- The order of the phases; after the end comes the next turn, whose untap is done on the way to
its upkeep. No move leads to the untap, and a game starts past it. -/
def TURN_7_1 : Prop :=
  (∀ state next : State, state.apply .pass = .next next →
    next.phase = match state.phase with
      | .untap => .upkeep
      | .upkeep => .draw
      | .draw => .firstMain
      | .firstMain => .combat
      | .combat => .secondMain
      | .secondMain => .ending
      | .ending => .upkeep) ∧
  (∀ state next : State, state.phase = .ending → state.apply .pass = .next next →
    next.me = { state.them.untap with pool := [] } ∧ next.them = { state.me with pool := [] }) ∧
  (∀ (state next : State) (move : Move), state.apply move = .next next →
    state.phase ≠ .untap → next.phase ≠ .untap) ∧
  ∀ (first : Side) (mine theirs : List Card), (State.start first mine theirs).phase = .upkeep

def TURN_7_2 : Prop :=
  ∀ (state : State) (card : Card), (.land card ∈ state.moves ∨
    ∃ spent, .cast card spent ∈ state.moves) → state.phase = .firstMain ∨ state.phase = .secondMain

/-- Every eligible creature attacks on entering combat, with lethal damage ending the game. -/
def TURN_7_3 : Prop :=
  (∀ state : State, state.phase = .firstMain →
    let eligible := fun p : Permanent => !p.card.isLand && p.since && !p.tapped
    let tapped := fun p : Permanent => if eligible p then { p with tapped := true } else p
    let damage := ((state.me.battlefield.filter eligible).map (·.card.power)).sum
    state.apply .pass = if state.them.life ≤ damage then .won state.mover else
      .next { state with
        phase := .combat
        me := { state.me with pool := [], battlefield := state.me.battlefield.map tapped }
        them := { state.them with pool := [], life := state.them.life - damage } }) ∧
  ∀ card : Card, (Permanent.entering card).since = false

end Mtg.Spec
