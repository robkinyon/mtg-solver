// The shared clauses of spec/goals.md, the game's rules, as statements without
// proofs. People review this file; SharedGuarantees.dfy refines it and may not
// add preconditions.
include "MatchSample.dfy"
include "CardCatalog.dfy"

abstract module SharedStatements {
  import opened Decks
  import opened MatchPlay
  import opened Mana
  import TurnEngine
  import CardCatalog
  import CatalogOrder
  import MatchSample
  import Shuffle
  import Deal

  // A state and the card it draws, as a turn accepts them.
  ghost predicate Takes(state: MatchState, cards: seq<TurnEngine.EngineCard>, draw: nat)
  {
    PlayerWidth(state.a, |cards|) && PlayerWidth(state.b, |cards|) &&
    (state.skipDraw || DeckSize(Seat(state, state.active).library) == 0 ||
      (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0))
  }

  lemma DECK_1_1(library: Deck, card: nat)
    requires card < |library.counts| && library.counts[card] > 0
    ensures RemoveAvailableCard(library, card).counts == library.counts[card := library.counts[card] - 1]

  lemma DECK_1_2(state: TurnEngine.GameState, card: nat)
    requires card < |state.hand|
    ensures TurnEngine.AddDrawnCardToHand(state, card) == state.(hand := state.hand[card := state.hand[card] + 1])

  lemma GAME_1_1(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw)
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> step.state.active == Opponent(state.active)

  lemma GAME_1_2(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw)
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> !step.state.skipDraw

  lemma GAME_1_3(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && state.skipDraw
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> Seat(step.state, state.active).library == Seat(state, state.active).library

  lemma GAME_1_4(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && !state.skipDraw
    ensures var step := TakeMatchTurn(state, cards, seats, draw);
      step.Continues? ==> (draw < |cards| && Seat(state, state.active).library.counts[draw] > 0 &&
        Seat(step.state, state.active).library == RemoveAvailableCard(Seat(state, state.active).library, draw))

  lemma GAME_2_1(state: MatchState, cards: seq<TurnEngine.EngineCard>, seats: Seats, draw: nat)
    requires Takes(state, cards, draw) && !state.skipDraw
    requires DeckSize(Seat(state, state.active).library) == 0
    ensures TakeMatchTurn(state, cards, seats, draw) == Won(Opponent(state.active))

  // Milestone 5. Dafny has no list of legal moves: a legal play is one
  // PlayCard accepts, and the match's own combat turn is not spoken of.

  // A creature or land with nothing but what chapter 5 reads.
  ghost predicate Plain(card: TurnEngine.EngineCard)
  {
    (card.kind == TurnEngine.Creature || card.kind == TurnEngine.Land) &&
    card.ability == TurnEngine.NoActivation && card.traits == TurnEngine.NoTraits &&
    card.castDamage == 0 && card.pump == 0 && !card.destroy
  }

  // A play the rules accept.
  ghost predicate Legal(cards: seq<TurnEngine.EngineCard>, i: nat, state: TurnEngine.GameState)
  {
    i < |cards| && |state.hand| == |state.permanents| == |cards| &&
    TurnEngine.InPlayPhase(cards[i], state) && TurnEngine.CanBePlayed(cards, i, state)
  }

  // One entry for each untapped source: its card and the colors it makes.
  ghost function Units(sources: seq<TapSource>): seq<(nat, seq<Color>)>
  {
    if |sources| == 0 then [] else
      seq(sources[0].copies, _ => (sources[0].index, sources[0].colors)) + Units(sources[1..])
  }

  // A source tapped, and the color it was tapped for.
  type Pick = ((nat, seq<Color>), Color)

  ghost function Tapped(picks: seq<Pick>): seq<(nat, seq<Color>)>
  { if |picks| == 0 then [] else [picks[0].0] + Tapped(picks[1..]) }

  ghost function Yield(picks: seq<Pick>): ManaPool
  { if |picks| == 0 then EmptyMana else AddMana(ManaOf(picks[0].1, 1), Yield(picks[1..])) }

  // Each pick is a different untapped source, tapped for a color it makes.
  ghost predicate Available(sources: seq<TapSource>, picks: seq<Pick>)
  {
    (forall p | p in picks :: p.1 in p.0.1) && multiset(Tapped(picks)) <= multiset(Units(sources))
  }

  // These picks, and no other sources, were tapped between the two.
  ghost predicate Taps(before: seq<TapSource>, picks: seq<Pick>, after: seq<TapSource>)
  {
    Available(before, picks) && multiset(Units(after)) + multiset(Tapped(picks)) == multiset(Units(before))
  }

  // Some untapped sources make the cost.
  ghost predicate Payable(sources: seq<TapSource>, cost: ManaCost)
  { exists picks: seq<Pick> :: Available(sources, picks) && CanPay(Yield(picks), cost) }

  lemma CARDS_1_1(definitions: seq<CardCatalog.CardDefinition>)
    requires CardCatalog.ValidDefinitions(definitions)
    ensures CardCatalog.ValidDefinitions(
      CatalogOrder.Sort(CardCatalog.Normalized(definitions), CardCatalog.PriorityKey))

  lemma CARDS_2_1(a: seq<CardCatalog.CardDefinition>, b: seq<CardCatalog.CardDefinition>)
    requires multiset(a) == multiset(b)
    ensures CardCatalog.ValidDefinitions(a) <==> CardCatalog.ValidDefinitions(b)
    ensures CardCatalog.ValidDefinitions(a) ==>
      CatalogOrder.Sort(CardCatalog.Normalized(a), CardCatalog.PriorityKey) ==
        CatalogOrder.Sort(CardCatalog.Normalized(b), CardCatalog.PriorityKey)

  lemma CARDS_3_1(a: seq<CardCatalog.CardDefinition>, b: seq<CardCatalog.CardDefinition>)
    requires |a| == |b|
    requires forall i | 0 <= i < |a| :: a[i] == b[i].(tap := a[i].tap, colors := a[i].colors)
    requires forall i, c: Color | 0 <= i < |a| ::
      (c in a[i].tap <==> c in b[i].tap) && (c in a[i].colors <==> c in b[i].colors)
    ensures CardCatalog.Normalized(a) == CardCatalog.Normalized(b)

  lemma DECK_2_1(deck: Deck, order: seq<CardIndex>, draws: nat)
    requires Shuffle.Arranges(order, deck) && draws <= |order|
    ensures var dealt := MatchSample.DealHand(Deal.Undealt(deck), order, draws).0;
      forall c | 0 <= c < |deck.counts| :: dealt.hand[c] + dealt.library.counts[c] == deck.counts[c]

  // A cast pays from the pool in one fixed way here; the chapter allows any.
  lemma MANA_1_1(pool: ManaPool, cost: ManaCost)
    requires CanPay(pool, cost)
    ensures TotalMana(PayMana(pool, cost)) + TotalCost(cost) == TotalMana(pool)

  lemma MANA_1_2(pool: ManaPool, cost: ManaCost)
    requires CanPay(pool, cost)
    ensures Covers(pool, cost.colored) && Covers(SubtractMana(pool, cost.colored), PayMana(pool, cost))

  lemma MANA_1_3(state: TurnEngine.GameState, cost: ManaCost, held: ManaCost)
    requires state.mana == EmptyMana && FundCost(state.mana, state.sources, cost, held).ok
    ensures TurnEngine.CanFund(state, cost)
    ensures TurnEngine.CanFund(TurnEngine.PayCost(state, cost, held), held)

  lemma MANA_2_1(state: TurnEngine.GameState, cost: ManaCost)
    requires CanPay(state.mana, cost)
    ensures TurnEngine.CanFund(state, cost)
    ensures TurnEngine.PayCost(state, cost) == state.(mana := PayMana(state.mana, cost))
    ensures Covers(state.mana, TurnEngine.PayCost(state, cost).mana)

  lemma MANA_3_1(state: TurnEngine.GameState, after: TurnEngine.GameState,
      cards: seq<TurnEngine.EngineCard>, strategy: TurnEngine.Strategy)
    ensures TurnEngine.StartTurn(state, cards, strategy).mana == EmptyMana
    ensures TurnEngine.FinishLandPhase(state, after, cards, strategy).mana == EmptyMana

  // Dafny has no ability to activate: a source is tapped while a cost is funded.
  lemma MANA_4_1(sources: seq<TapSource>, cost: ManaCost)
    requires FundCost(EmptyMana, sources, cost).ok
    ensures var paid := FundCost(EmptyMana, sources, cost);
      exists picks: seq<Pick> :: Taps(sources, picks, paid.sources) && paid.pool == Yield(picks)

  lemma TURN_1_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>,
      strategy: TurnEngine.Strategy, i: nat)
    ensures TurnEngine.RunTurn(state, cards, strategy).turn == state.turn + 1
    ensures Legal(cards, i, state) ==> TurnEngine.PlayCard(cards, i, state).turn == state.turn

  lemma TURN_2_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>,
      strategy: TurnEngine.Strategy, i: nat)
    ensures TurnEngine.RunTurn(state, cards, strategy).life <= state.life
    ensures Legal(cards, i, state) ==> TurnEngine.PlayCard(cards, i, state).life <= state.life

  lemma TURN_3_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, i: nat)
    requires Legal(cards, i, state) && Plain(cards[i])
    ensures var next := TurnEngine.PlayCard(cards, i, state);
      forall c | 0 <= c < |cards| :: next.hand[c] <= state.hand[c]

  // The land allowance is one.
  lemma TURN_4_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, i: nat)
    requires Legal(cards, i, state) && cards[i].kind == TurnEngine.Land
    ensures state.landPlaysThisTurn < 1
    ensures TurnEngine.PlayCard(cards, i, state).landPlaysThisTurn == state.landPlaysThisTurn + 1

  lemma TURN_5_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, i: nat)
    requires Legal(cards, i, state) && Plain(cards[i])
    ensures TurnEngine.PlayCard(cards, i, state).hand == state.hand[i := state.hand[i] - 1]

  lemma TURN_6_1(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, i: nat)
    requires Legal(cards, i, state)
    ensures state.hand[i] > 0

  // Dafny also counts a creature payable from lands still untapped.
  lemma TURN_6_2(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, i: nat)
    requires i < |cards| == |state.hand| == |state.permanents|
    requires Plain(cards[i]) && cards[i].kind == TurnEngine.Creature && state.hand[i] > 0
    ensures |state.sources| == 0 ==>
      (TurnEngine.CanBePlayed(cards, i, state) <==> CanPay(state.mana, cards[i].cost))
    ensures state.mana == EmptyMana ==>
      (TurnEngine.CanBePlayed(cards, i, state) <==> Payable(state.sources, cards[i].cost))

  lemma PLAY_3_2(state: TurnEngine.GameState, cards: seq<TurnEngine.EngineCard>, seats: Seats,
      own: Deck, other: Deck, another: Deck)
    ensures TurnEngine.PolicyMove(state, cards, Playing(Listing(seats, cards, own, other), A)) ==
      TurnEngine.PolicyMove(state, cards, Playing(Listing(seats, cards, own, another), A))
    ensures TurnEngine.PolicyMove(state, cards, Playing(Listing(seats, cards, other, own), B)) ==
      TurnEngine.PolicyMove(state, cards, Playing(Listing(seats, cards, another, own), B))
}
