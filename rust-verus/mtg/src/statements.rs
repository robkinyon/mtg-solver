//! What is claimed, apart from why it holds (`proofs.rs`). Each statement is
//! named for its guarantee or clause.

#![allow(non_snake_case)]

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
#[cfg(verus_only)]
use turn_game::spec::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

verus! {

// ---- Shuffles. ----
// A list in memory has at most `u64::MAX` cards, which the shuffle's statements
// therefore suppose.

/// SHUFFLE-1: a shuffle lists exactly the cards it was given, each as often.
pub open spec fn SHUFFLE_1<C>() -> bool {
    forall|cards: Seq<C>, seed: u64, stream: u64|
        cards.len() <= u64::MAX ==> (#[trigger] shuffled(cards, seed, stream)).to_multiset()
            == cards.to_multiset()
}

/// Draws for a whole shuffle of `n` positions, the `i`th under `n - i`.
pub open spec fn whole(d: Seq<nat>, n: nat) -> bool {
    d.len() == n && draws_fit(d, n)
}

/// SHUFFLE-3: given uniform draws, every ordering of positions is equally
/// likely. First: each of the `n!` orderings comes from exactly one sequence of
/// draws.
pub open spec fn SHUFFLE_3_DRAWS() -> bool {
    &&& forall|n: nat, d: Seq<nat>, e: Seq<nat>|
        whole(d, n) && whole(e, n) && #[trigger] swapped(positions(n), d) == #[trigger] swapped(
            positions(n),
            e,
        ) ==> d == e
    &&& forall|n: nat, order: Seq<int>|
        #![trigger positions(n), order.to_multiset()]
        order.to_multiset() == positions(n).to_multiset() ==> exists|d: Seq<nat>|
            #![trigger swapped(positions(n), d)]
            whole(d, n) && swapped(positions(n), d) == order
}

/// SHUFFLE-3, second: `below` is unbiased. The words it accepts divide evenly
/// among the numbers under the bound.
pub open spec fn SHUFFLE_3_BELOW() -> bool {
    forall|bound: u64, r: int|
        #![trigger accepted(bound, r)]
        0 <= r < bound ==> accepted(bound, r).len() == words() / (bound as int)
}

/// The words `below(bound)` accepts and turns into `r`.
pub open spec fn accepted(bound: u64, r: int) -> Set<int> {
    set_int_range(rejected(bound) as int, words()).filter(|w: int| w % (bound as int) == r)
}

/// SHUFFLE-4: which positions move depends only on the seed, the stream and the
/// number of cards. Card `k` of the result is the card that was at the position
/// that lands at `k` when the positions themselves are shuffled.
pub open spec fn SHUFFLE_4<C>() -> bool {
    forall|cards: Seq<C>, seed: u64, stream: u64, k: int|
        0 <= k < cards.len() <= u64::MAX ==> {
            let from = #[trigger] shuffled(positions(cards.len()), seed, stream)[k];
            &&& 0 <= from < cards.len()
            &&& shuffled(cards, seed, stream).len() == cards.len()
            &&& shuffled(cards, seed, stream)[k] == cards[from]
        }
}

// ---- The card file. ----

/// CARDS-1.1: a card file that is accepted gives cards with non-empty names, no
/// two alike.
pub open spec fn CARDS_1_1() -> bool {
    forall|text: Seq<u8>|
        #[trigger] catalog(text) matches Some(cards) ==> {
            &&& forall|c: int| 0 <= c < cards.len() ==> (#[trigger] cards[c]).name.len() > 0
            &&& forall|c: int, d: int|
                0 <= c < d < cards.len() ==> (#[trigger] cards[c]).name != (#[trigger] cards[d]).name
        }
}

/// CARDS-2.1: reordering a card file's rows changes nothing: the same cards in
/// the same order, or a refusal. `catalog` reads the lines under the header with
/// `load`.
pub open spec fn CARDS_2_1() -> bool {
    forall|x: Seq<Seq<u8>>, y: Seq<Seq<u8>>|
        #![trigger x.to_multiset(), y.to_multiset()]
        x.to_multiset() == y.to_multiset() ==> load(x) == load(y)
}

/// Whether `f` and `g` are the fields of two lines that differ only in the order
/// of colour letters: in the cost after its number, the mana made and the colors.
pub open spec fn letters_reordered(f: Seq<Seq<u8>>, g: Seq<Seq<u8>>) -> bool {
    &&& f.len() == g.len() == 7
    &&& f[0] == g[0] && f[1] == g[1] && f[4] == g[4] && f[5] == g[5]
    &&& exists|number: Seq<u8>, x: Seq<u8>, y: Seq<u8>|
        {
            &&& number.all(|byte: u8| is_digit(byte))
            &&& x.all(|byte: u8| is_letter(byte))
            &&& y.all(|byte: u8| is_letter(byte))
            &&& x.to_multiset() == y.to_multiset()
            &&& f[2] == #[trigger] (number + x)
            &&& g[2] == #[trigger] (number + y)
        }
    &&& f[3].to_multiset() == g[3].to_multiset()
    &&& f[6].to_multiset() == g[6].to_multiset()
}

/// CARDS-3.1: reordering the colour letters in a line changes nothing read from
/// it.
pub open spec fn CARDS_3_1() -> bool {
    forall|f: Seq<Seq<u8>>, g: Seq<Seq<u8>>|
        #[trigger] letters_reordered(f, g) ==> read(f) == read(g)
}

// ---- Decks and draws. ----

/// DECK-1.1: a draw takes one copy of the card drawn from the drawer's library;
/// every other card keeps its count.
pub open spec fn DECK_1_1() -> bool {
    forall|s: State, card: nat|
        s.me.library.len() > 0 ==> #[trigger] draw(s).me.library.to_multiset().count(card)
            + if card == s.me.library[0] {
            1nat
        } else {
            0
        } == s.me.library.to_multiset().count(card)
}

/// DECK-1.2: the card drawn joins the drawer's hand, and the draw changes
/// nothing else.
pub open spec fn DECK_1_2() -> bool {
    forall|s: State|
        s.me.library.len() > 0 ==> {
            let after = #[trigger] draw(s);
            &&& after.me.hand == s.me.hand.push(HandCard::Known(s.me.library[0]))
            &&& after == State {
                me: Player { hand: after.me.hand, library: after.me.library, ..s.me },
                ..s
            }
        }
}

/// Whether `p` holds, in hand and library together, each card as often as its
/// deck says.
pub open spec fn whole_deck(p: Player) -> bool {
    forall|card: nat|
        card < p.deck.len() ==> #[trigger] copies_in(p.hand, card) + p.library.to_multiset().count(
            card,
        ) == p.deck[card as int]
}

/// The first seven cards (or the whole shorter deck) are known and the rest
/// stay in the order given by this player's stream.
pub open spec fn exact_deal(p: Player, seed: u64, stream: u64) -> bool {
    let order = shuffled(card_order(p.deck), seed, stream);
    let count = if order.len() < 7 { order.len() } else { 7 };
    &&& p.hand == order.take(count as int).map_values(|card: nat| HandCard::Known(card))
    &&& p.library == order.skip(count as int)
}

/// DECK-2.1: at the deal, each player's hand and library together hold each card
/// as often as their deck.
pub open spec fn DECK_2_1() -> bool {
    forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        total(a) <= MOST_CARDS && total(b) <= MOST_CARDS ==> {
            let s = #[trigger] opening(cards, a, b, seed, g);
            &&& s.turn == 1 && s.mover == if g % 2 == 0 { Side::A } else { Side::B }
            &&& exact_deal(s.me, seed, (2 * g + g % 2) as u64)
            &&& exact_deal(s.them, seed, (2 * g + 1 - g % 2) as u64)
            &&& whole_deck(s.me) && whole_deck(s.them)
            &&& (s.me.deck, s.them.deck) == if s.mover == Side::A {
                (a, b)
            } else {
                (b, a)
            }
        }
}

// ---- Turns. ----

/// Whether passing here ends the turn.
pub open spec fn ends_turn(s: State, m: Move) -> bool {
    m is Pass && s.phase is End
}

/// GAME-1.1: after a turn that does not end the game, the other player moves;
/// within a turn the mover stays.
pub open spec fn GAME_1_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.mover == if ends_turn(
            s,
            m,
        ) {
            s.mover.spec_other()
        } else {
            s.mover
        })
}

/// GAME-1.2: no turn after the first is a first turn: each that begins has a
/// number above one, and its upkeep is followed by a draw or a loss.
pub open spec fn GAME_1_2() -> bool {
    &&& forall|s: State|
        s.turn >= 1 && s.phase is End ==> (#[trigger] apply(s, Move::Pass) matches Step::Next(t)
            && t.turn > 1 && t.phase is Upkeep)
    &&& forall|s: State|
        s.turn > 1 && s.phase is Upkeep ==> (#[trigger] apply(s, Move::Pass) matches Step::Next(t)
            ==> t.me.library.len() + 1 == s.me.library.len())
}

/// GAME-1.3: the first turn takes no card from a library: a game starts in the
/// first turn with each library as dealt, and no move of that turn takes a card.
pub open spec fn GAME_1_3() -> bool {
    &&& forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        {
            let s = #[trigger] opening(cards, a, b, seed, g);
            let (first, second) = if s.mover == Side::A {
                (s.me, s.them)
            } else {
                (s.them, s.me)
            };
            &&& s.turn == 1 && s.phase is Upkeep
            &&& first == deal(a, shuffled(card_order(a), seed, (2 * g) as u64))
            &&& second == deal(b, shuffled(card_order(b), seed, (2 * g + 1) as u64))
        }
    &&& forall|s: State, m: Move|
        s.turn == 1 && legal(s, m) && !ends_turn(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t)
            ==> t.me.library == s.me.library && t.them.library == s.them.library)
}

/// GAME-1.4: every later turn takes the front card of the mover's library.
pub open spec fn GAME_1_4() -> bool {
    forall|s: State|
        s.turn > 1 && s.phase is Upkeep && s.me.library.len() > 0 ==> (#[trigger] apply(
            s,
            Move::Pass,
        ) matches Step::Next(t) && t.me.hand == s.me.hand.push(HandCard::Known(s.me.library[0]))
            && t.me.library == s.me.library.drop_first() && t.them.library == s.them.library)
}

/// GAME-2.1: a turn after the first, with an empty library, is won by the
/// opponent.
pub open spec fn GAME_2_1() -> bool {
    forall|s: State|
        s.turn > 1 && s.phase is Upkeep && s.me.library.len() == 0 ==> #[trigger] apply(
            s,
            Move::Pass,
        ) == Step::<State>::Won(s.mover.spec_other())
}

/// The winner the program reports for a game at `s`.
pub open spec fn reported(s: State) -> Side {
    winner::<Magic, Greedy, Greedy>(s, Greedy, Greedy)
}

/// GAME-3.1: playing on from any state play can come to reaches a winner, the one
/// the program reports; a card file's games start in such a state.
pub open spec fn GAME_3_1() -> bool {
    &&& forall|s: State|
        playable(s) ==> reaches::<Magic, Greedy, Greedy>(s, Greedy, Greedy, #[trigger] reported(s))
    &&& forall|text: Seq<u8>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        catalog(text) is Some ==> playable(
            #[trigger] opening(catalog(text)->0, a, b, seed, g),
        )
}

/// GAME-3.2: no state and libraries lead to two different winners, whatever the
/// strategies, which are fixed.
pub open spec fn GAME_3_2<A: Strategy<Magic>, B: Strategy<Magic>>() -> bool {
    forall|s: State, a: A, b: B, x: Side, y: Side|
        playable(s) && #[trigger] reaches::<Magic, A, B>(s, a, b, x) && #[trigger] reaches::<
            Magic,
            A,
            B,
        >(s, a, b, y) ==> x == y
}

// ---- Turn games, and this one. ----

/// The first move of the game played out from `s` applies a legal move of it.
pub open spec fn steps_legally<G: Game, A: Strategy<G>, B: Strategy<G>>(
    s: G::Model,
    a: A,
    b: B,
) -> bool {
    exists|m: <G::Move as View>::V|
        G::legal(s, m) && played::<G, A, B>(Step::Next(s), a, b, 1) == #[trigger] G::after(s, m)
}

/// PLAY-1.1: each step of a game applies a legal move of its state.
pub open spec fn PLAY_1_1<G: Game, A: Strategy<G>, B: Strategy<G>>() -> bool {
    forall|s: G::Model, a: A, b: B| G::inv(s) ==> #[trigger] steps_legally::<G, A, B>(s, a, b)
}

/// PLAY-2.1: in this game, every legal move that does not end it lowers the
/// count, and leaves a state play can come to.
pub open spec fn PLAY_2_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> count(t)
            < count(s) && playable(t))
}

/// PLAY-2.2: making the chosen moves reaches a winner, the one reported.
pub open spec fn PLAY_2_2<A: Strategy<Magic>, B: Strategy<Magic>>() -> bool {
    forall|s: State, a: A, b: B|
        playable(s) ==> reaches::<Magic, A, B>(s, a, b, #[trigger] winner::<Magic, A, B>(s, a, b))
}

/// `s` with the libraries `mine` and `theirs`, and the opponent holding `hand`.
pub open spec fn unseen(
    s: State,
    mine: Seq<nat>,
    theirs: Seq<nat>,
    hand: Seq<HandCard<nat>>,
) -> State {
    State {
        me: Player { library: mine, ..s.me },
        them: Player { library: theirs, hand, ..s.them },
        ..s
    }
}

/// PLAY-3.1: what a player sees, and may do, does not change when either library
/// is reordered or the opponent holds as many other cards.
pub open spec fn PLAY_3_1() -> bool {
    forall|s: State, mine: Seq<nat>, theirs: Seq<nat>, hand: Seq<HandCard<nat>>|
        mine.to_multiset() == s.me.library.to_multiset() && theirs.to_multiset()
            == s.them.library.to_multiset() && hand.len() == s.them.hand.len() ==> {
            let t = #[trigger] unseen(s, mine, theirs, hand);
            &&& view(t) == view(s)
            &&& forall|m: Move| #[trigger] legal(t, m) == legal(s, m)
        }
}

/// Whether two states agree on what the player to move knows: everything but the
/// opponent's deck, which cards they hold, and the order of either library.
pub open spec fn agree(s: State, t: State) -> bool {
    &&& s.cards == t.cards && s.turn == t.turn && s.phase == t.phase
    &&& s.me == Player { library: s.me.library, ..t.me }
    &&& s.me.library.len() == t.me.library.len()
    &&& s.them == Player {
        deck: s.them.deck,
        hand: s.them.hand,
        library: s.them.library,
        ..t.them
    }
    &&& s.them.hand.len() == t.them.hand.len()
    &&& s.them.library.len() == t.them.library.len()
}

/// PLAY-3.2: two games that agree on what a player knows give the same choice.
pub open spec fn PLAY_3_2() -> bool {
    forall|s: State, t: State| #[trigger] agree(s, t) ==> choice(view(s)) == choice(view(t))
}

// ---- Mana. ----

/// MANA-1.1: a legal cast spends from the pool as much mana as the cost's total.
pub open spec fn MANA_1_1() -> bool {
    forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) ==> (#[trigger] apply(s, Move::Cast(card, spend)) matches Step::Next(
            t,
        ) && mana_total(t.me.pool) + s.cards[card as int].cost.total() == mana_total(s.me.pool))
}

/// MANA-1.2: each colour letter of the cost is paid with its own mana of that
/// colour from the pool.
pub open spec fn MANA_1_2() -> bool {
    forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) ==> (#[trigger] apply(s, Move::Cast(card, spend)) matches Step::Next(
            t,
        ) && forall|k: int|
            0 <= k < 5 ==> s.cards[card as int].cost.pips.at(k) + #[trigger] t.me.pool.at(k)
                <= s.me.pool.at(k))
}

/// The creatures cast from `s` while the program's choice is followed, until it
/// passes.
pub open spec fn cast_by(s: State) -> Seq<nat>
    decreases count(s),
{
    let m = choice(view(s));
    if m is Pass {
        Seq::empty()
    } else {
        match apply(s, m) {
            Step::Next(t) => if count(t) < count(s) {
                let now = match m {
                    Move::Cast(card, _) => seq![card],
                    _ => Seq::empty(),
                };
                now + cast_by(t)
            } else {
                Seq::empty()
            },
            Step::Won(_) => Seq::empty(),
        }
    }
}

/// MANA-1.3: from an empty pool, every creature the strategy chooses is cast, in
/// the order chosen. (It chooses them in the second main phase, after any land.)
pub open spec fn MANA_1_3() -> bool {
    forall|s: State|
        playable(s) && s.phase is SecondMain && s.me.pool == no_mana() && !(choice(
            view(s),
        ) is PlayLand) ==> #[trigger] cast_by(s) == walk(
            s.cards, untapped_lands(s.cards, s.me.battlefield), no_mana(),
            candidates(s.cards, s.me.hand), Seq::empty(),
        )
}

/// MANA-2.1: the mana a cast does not spend stays in the pool, and a cast taps
/// nothing.
pub open spec fn MANA_2_1() -> bool {
    forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) ==> (#[trigger] apply(s, Move::Cast(card, spend)) matches Step::Next(
            t,
        ) && (forall|k: int|
            0 <= k < 5 ==> #[trigger] t.me.pool.at(k) + spend.at(k) == s.me.pool.at(k))
            && t.me.battlefield == s.me.battlefield.push(arriving(card)) && t.them == s.them)
}

/// MANA-3.1: the pool is empty after the phase changes.
pub open spec fn MANA_3_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> (t.phase != s.phase
            ==> t.me.pool == no_mana() && t.them.pool == no_mana()))
}

/// MANA-4.1: an ability is legal only when every part of its cost can be paid;
/// activating it pays exactly those parts and adds its mana, and changes nothing
/// else. No other move adds mana.
pub open spec fn MANA_4_1() -> bool {
    &&& forall|s: State, place: nat, colour: nat, spend: Five<nat>|
        #[trigger] legal(s, Move::Activate(place, colour, spend)) ==> {
            &&& ability(s, place as int, colour as int) matches Some(cost)
            &&& pays_mana(s.me.pool, spend, mana_in(cost))
            &&& taps_in(cost) == 0 || (taps_in(cost) == 1 && untapped_at(s, place as int))
            &&& apply(s, Move::Activate(place, colour, spend)) matches Step::Next(t)
            &&& t == State {
                me: Player {
                    pool: five(
                        |k: int|
                            (s.me.pool.at(k) - spend.at(k) + if k == colour {
                                1int
                            } else {
                                0
                            }) as nat,
                    ),
                    battlefield: if taps_in(cost) == 0 {
                        s.me.battlefield
                    } else {
                        s.me.battlefield.update(
                            place as int,
                            Permanent { tapped: true, ..s.me.battlefield[place as int] },
                        )
                    },
                    ..s.me
                },
                ..s
            }
        }
    &&& forall|s: State, m: Move|
        legal(s, m) && !(m is Activate) ==> (#[trigger] apply(s, m) matches Step::Next(t)
            ==> t.me.pool == no_mana() || forall|k: int|
            0 <= k < 5 ==> #[trigger] t.me.pool.at(k) <= s.me.pool.at(k))
}

// ---- What a turn may do. ----

/// TURN-1.1: passing in the end phase, when the game goes on, raises the turn
/// number by one; no other move changes it.
pub open spec fn TURN_1_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.turn == s.turn
            + if ends_turn(s, m) {
            1nat
        } else {
            0
        })
}

/// TURN-2.1: no move raises a life total.
pub open spec fn TURN_2_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> if t.mover == s.mover {
            t.me.life <= s.me.life && t.them.life <= s.them.life
        } else {
            t.me.life <= s.them.life && t.them.life <= s.me.life
        })
}

/// TURN-3.1: playing a card adds no card to a hand. Nor does anything but a pass.
pub open spec fn TURN_3_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) && !(m is Pass) ==> (#[trigger] apply(s, m) matches Step::Next(t)
            && t.me.hand.to_multiset().subset_of(s.me.hand.to_multiset()) && t.them.hand
            == s.them.hand)
}

/// TURN-4.1: a land play is legal only while fewer lands have been played this
/// turn than the player's allowance, and each counts.
pub open spec fn TURN_4_1() -> bool {
    forall|s: State, card: nat|
        #[trigger] legal(s, Move::PlayLand(card)) ==> s.me.lands_played < s.me.land_allowance && (
        apply(s, Move::PlayLand(card)) matches Step::Next(t) && t.me.lands_played
            == s.me.lands_played + 1 && t.me.land_allowance == s.me.land_allowance)
}

/// TURN-5.1: with cards from a card file, every move but a pass takes a card from
/// the mover's hand or taps an untapped permanent.
pub open spec fn TURN_5_1() -> bool {
    forall|text: Seq<u8>, s: State, m: Move|
        #![trigger catalog(text), legal(s, m)]
        catalog(text) == Some(s.cards) && legal(s, m) && !(m is Pass) ==> (
        apply(s, m) matches Step::Next(t) && (t.me.hand.len() + 1 == s.me.hand.len() || (
        exists|place: int|
            #[trigger] untapped_at(s, place) && t.me.battlefield == s.me.battlefield.update(
                place,
                Permanent { tapped: true, ..s.me.battlefield[place] },
            ))))
}

/// TURN-6.1: a legal play is of a card the mover holds.
pub open spec fn TURN_6_1() -> bool {
    &&& forall|s: State, card: nat|
        #[trigger] legal(s, Move::PlayLand(card)) ==> copies_in(s.me.hand, card) > 0
    &&& forall|s: State, card: nat, spend: Five<nat>|
        #[trigger] legal(s, Move::Cast(card, spend)) ==> copies_in(s.me.hand, card) > 0
}

/// TURN-6.2: in a main phase, a creature held may be cast exactly when the pool
/// can pay its cost, with each way of paying it.
pub open spec fn TURN_6_2() -> bool {
    forall|s: State, card: nat|
        main_phase(s.phase) && #[trigger] holds(s, card, false) ==> {
            let cost = s.cards[card as int].cost;
            &&& forall|spend: Five<nat>|
                #[trigger] legal(s, Move::Cast(card, spend)) <==> pays_mana(s.me.pool, spend, cost)
            &&& (exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend))) <==> {
                &&& cost.total() <= mana_total(s.me.pool)
                &&& forall|k: int| 0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= s.me.pool.at(k)
            }
        }
}

/// The phase that follows. The untap of the next turn is passed through by the
/// pass that ends this one.
pub open spec fn following(phase: Phase) -> Phase {
    match phase {
        Phase::Untap => Phase::Upkeep,
        Phase::Upkeep => Phase::Draw,
        Phase::Draw => Phase::FirstMain,
        Phase::FirstMain => Phase::Combat,
        Phase::Combat => Phase::SecondMain,
        Phase::SecondMain => Phase::End,
        Phase::End => Phase::Upkeep,
    }
}

/// TURN-7.1: a turn goes through untap, upkeep, draw, first main, combat, second
/// main and end, in that order, and no move is made in untap.
pub open spec fn TURN_7_1() -> bool {
    &&& forall|s: State|
        #[trigger] apply(s, Move::Pass) matches Step::Next(t) ==> t.phase == following(s.phase)
    &&& forall|s: State, m: Move|
        legal(s, m) && !(m is Pass) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.phase
            == s.phase)
    &&& forall|s: State, m: Move| s.phase is Untap ==> !#[trigger] legal(s, m)
    // The pass that ends a turn untaps the next player's permanents.
    &&& forall|s: State|
        s.phase is End ==> (#[trigger] apply(s, Move::Pass) matches Step::Next(t)
            && t.me.battlefield == s.them.battlefield.map_values(
            |p: Permanent<nat>| Permanent { tapped: false, since_turn_began: true, ..p },
        ) && t.me.lands_played == 0)
}

/// TURN-7.2: lands are played and creatures cast only in a main phase.
pub open spec fn TURN_7_2() -> bool {
    forall|s: State, m: Move|
        #[trigger] legal(s, m) && (m is PlayLand || m is Cast) ==> main_phase(s.phase)
}

/// TURN-7.3: a creature attacks only if it is untapped and its player has had it
/// since the turn began: passing from the first main phase taps those attacking,
/// and takes exactly their power, ending the game if it is lethal.
pub open spec fn TURN_7_3() -> bool {
    &&& forall|cards: Seq<Face>, p: Permanent<nat>|
        #[trigger] attacks(cards, p) <==> (p.card < cards.len() && !cards[p.card as int].land
            && !p.tapped && p.since_turn_began)
    &&& forall|s: State|
        s.phase is FirstMain ==> (#[trigger] apply(s, Move::Pass) matches Step::Next(t) ==> {
            &&& t.me.battlefield.len() == s.me.battlefield.len()
            &&& forall|i: int|
                0 <= i < s.me.battlefield.len() ==> #[trigger] t.me.battlefield[i] == if attacks(
                    s.cards,
                    s.me.battlefield[i],
                ) {
                    Permanent { tapped: true, ..s.me.battlefield[i] }
                } else {
                    s.me.battlefield[i]
                }
            &&& t.them.life > 0
            &&& t.them.life + strength(s.cards, s.me.battlefield) == s.them.life
        })
    &&& forall|s: State|
        s.phase is FirstMain && strength(s.cards, s.me.battlefield) >= s.them.life
            ==> #[trigger] apply(s, Move::Pass) == Step::Won(s.mover)
}

// ---- Sampling. ----

/// SAMPLE-1.1: in a run of any length, entry `g` is the winner of game `g`.
pub open spec fn SAMPLE_1_1() -> bool {
    forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat|
        {
            let winners = #[trigger] run(cards, a, b, seed, games);
            &&& winners.len() == games
            &&& forall|g: int|
                0 <= g < games ==> #[trigger] winners[g] == game(cards, a, b, seed, g as nat)
        }
}

/// SAMPLE-1.2: the order a deck's entries are written in changes nothing.
pub open spec fn SAMPLE_1_2() -> bool {
    forall|cards: Seq<Face>, x: Seq<(Seq<u8>, nat)>, y: Seq<(Seq<u8>, nat)>|
        #![trigger valid(cards, x), y.to_multiset()]
        x.to_multiset() == y.to_multiset() ==> valid(cards, x) == valid(cards, y) && deck_of(
            cards,
            x,
        ) == deck_of(cards, y)
}

} // verus!
