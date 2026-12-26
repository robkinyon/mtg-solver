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

/-- `later` is `state` after any number of legal moves, none of them ending the turn. -/
inductive LaterInTurn (state : State) : State → Prop where
  | now : LaterInTurn state state
  | after {mid later move} : LaterInTurn state mid → move ∈ mid.moves → move ≠ .endTurn →
      mid.apply move = .next later → LaterInTurn state later

/-- What the player to move knows, after chapter 5's "What a player knows", the card file aside:
which player they are, their own deck's list and what they can see. It is listed apart from
`View`, so that a view showing more than this breaks PLAY-3.2. -/
structure Knowledge where
  mover : Side
  deck : List Card
  turn : Nat
  landPlayed : Bool
  life : Nat
  hand : List Card
  lands : List Card
  untapped : List Card
  creatures : List Card
  librarySize : Nat
  theirLife : Nat
  theirLands : List Card
  theirUntapped : List Card
  theirCreatures : List Card
  theirHandSize : Nat
  theirLibrarySize : Nat

/-- What the player to move knows in the game between these decks, at `state`. -/
noncomputable def knowledge (deckA deckB : Deck) (state : State) : Knowledge :=
  { mover := state.mover
    deck := match state.mover with
      | .a => deckA.cards
      | .b => deckB.cards
    turn := state.turn
    landPlayed := state.landPlayed
    life := state.me.life
    hand := state.me.hand
    lands := state.me.lands
    untapped := state.me.untapped
    creatures := state.me.creatures
    librarySize := state.me.library.cards.length
    theirLife := state.them.life
    theirLands := state.them.lands
    theirUntapped := state.them.untapped
    theirCreatures := state.them.creatures
    theirHandSize := state.them.hand.length
    theirLibrarySize := state.them.library.cards.length }

/-- Each colour letter can be given its own land of `lands` that makes that colour. -/
inductive Given : List Color → List Card → Prop where
  | none (spare : List Card) : Given [] spare
  | one {color colored land rest lands} : color ∈ land.makes → Given colored rest →
      lands.Perm (land :: rest) → Given (color :: colored) lands

/-- The set of lands `tapped` pays the cost. -/
def Pays (cost : Cost) (tapped : List Card) : Prop :=
  tapped.length = cost.total ∧ Given cost.colored tapped

/-- From `state`, the strategy of a player with the creature cards `own` casts these cards, one
after another. -/
inductive Casts (own : List Card) : State → List Card → Prop where
  | done (state : State) : Casts own state []
  | cast {state next card rest tapped} :
      creatureGame.choice (fun _ => strategy own) state = .cast card tapped →
      state.apply (.cast card tapped) = .next next → Casts own next rest →
      Casts own state (card :: rest)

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
    next.mover = match move with
      | .endTurn => state.mover.other
      | _ => state.mover

def GAME_1_2 : Prop :=
  ∀ state next : State, state.apply .endTurn = .next next →
    ∃ card, state.them.library.cards = card :: next.me.library.cards

def GAME_1_3 : Prop :=
  (∀ (first : Side) (mine theirs : List Card),
    (State.start first mine theirs).me.library.cards = mine.drop handSize ∧
      (State.start first mine theirs).them.library.cards = theirs.drop handSize) ∧
  ∀ (state : State) (move : Move), move ≠ .endTurn → ∃ next, state.apply move = .next next ∧
    next.me.library = state.me.library ∧ next.them.library = state.them.library

def GAME_1_4 : Prop :=
  ∀ (state next : State) (card : Card) (rest : List Card),
    state.them.library.cards = card :: rest → state.apply .endTurn = .next next →
      next.me = { state.them with untapped := state.them.lands, library := .ofList rest }.take card

def GAME_2_1 : Prop :=
  ∀ state : State, state.them.library.cards = [] → state.apply .endTurn = .won state.mover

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
    (state.me.hand ++ state.me.library.cards).Perm (deck state.mover).cards ∧
      (state.them.hand ++ state.them.library.cards).Perm (deck state.mover.other).cards

def MANA_1_1 : Prop :=
  ∀ (state : State) (card : Card) (tapped : List Card), .cast card tapped ∈ state.moves →
    tapped.length = card.cost.total ∧ ∃ left, (tapped ++ left).Perm state.me.untapped

def MANA_1_2 : Prop :=
  ∀ (state : State) (card : Card) (tapped : List Card), .cast card tapped ∈ state.moves →
    Given card.cost.colored tapped

/-- The hypotheses hold in every game: a card file's names are unique, and no more lands are
untapped than are on the battlefield. The last says the land step is over. -/
def MANA_1_3 : Prop :=
  ∀ (own : List Card) (state : State),
    (∀ first ∈ state.me.hand, ∀ second ∈ state.me.hand, first.name = second.name →
      first = second) →
    state.me.untapped.length ≤ state.me.lands.length →
    (∀ land, creatureGame.choice (fun _ => strategy own) state ≠ .land land) →
      Casts own state (chosen state.view)

def MANA_2_1 : Prop :=
  ∀ (state next : State) (card : Card) (tapped : List Card), .cast card tapped ∈ state.moves →
    state.apply (.cast card tapped) = .next next →
      (tapped ++ next.me.untapped).Perm state.me.untapped ∧ next.me.lands = state.me.lands ∧
        next.them = state.them

def TURN_1_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    next.turn = match move with
      | .endTurn => state.turn + 1
      | _ => state.turn

def TURN_2_1 : Prop :=
  ∀ (state next : State) (move : Move), state.apply move = .next next →
    match move with
    | .endTurn => next.me.life ≤ state.them.life ∧ next.them.life ≤ state.me.life
    | _ => next.me.life ≤ state.me.life ∧ next.them.life ≤ state.them.life

def TURN_3_1 : Prop :=
  ∀ (state next : State) (move : Move), move ≠ .endTurn → state.apply move = .next next →
    next.me.hand.Sublist state.me.hand ∧ next.them.hand = state.them.hand

def TURN_4_1 : Prop :=
  ∀ (state next later : State) (card : Card), state.apply (.land card) = .next next →
    LaterInTurn next later → ∀ other, .land other ∉ later.moves

def TURN_5_1 : Prop :=
  ∀ (state : State) (move : Move) (card : Card), move ∈ state.moves → move.card? = some card →
    ∃ next, state.apply move = .next next ∧ (card :: next.me.hand).Perm state.me.hand

def TURN_6_1 : Prop :=
  ∀ (state : State) (move : Move) (card : Card), move ∈ state.moves → move.card? = some card →
    card ∈ state.me.hand

def TURN_6_2 : Prop :=
  ∀ (state : State) (card : Card) (tapped : List Card), card ∈ state.me.hand →
    card.isLand = false →
      ((∃ listed, .cast card listed ∈ state.moves ∧ listed.Perm tapped) ↔
        (∃ left, (tapped ++ left).Perm state.me.untapped) ∧ Pays card.cost tapped)

end Mtg.Spec
