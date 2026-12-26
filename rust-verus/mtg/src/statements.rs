//! What is claimed, apart from why it holds (`proofs.rs`). Each statement is
//! named for its guarantee or clause.

#![allow(non_snake_case)]

#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::Creatures;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use turn_game::spec::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

verus! {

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
            &&& after.me.hand == s.me.hand.insert(s.me.library[0])
            &&& after == State {
                me: Player { hand: after.me.hand, library: after.me.library, ..s.me },
                ..s
            }
        }
}

/// GAME-1.1: after a turn that does not end the game, the other player moves. A
/// turn is moves up to `End`; a play keeps the mover.
pub open spec fn GAME_1_1() -> bool {
    forall|s: State, m: Move|
        #[trigger] apply(s, m) matches Step::Next(t) ==> t.mover == if m is End {
            s.mover.spec_other()
        } else {
            s.mover
        }
}

/// GAME-1.2: no turn after the first is a first turn: every turn that `End`
/// begins draws.
pub open spec fn GAME_1_2() -> bool {
    forall|s: State|
        #[trigger] apply(s, Move::End) matches Step::Next(t) ==> t.me.library.len() + 1
            == s.them.library.len()
}

/// GAME-1.3: the first turn takes no card from a library: a game starts with
/// each library as dealt, and no play takes a card.
pub open spec fn GAME_1_3() -> bool {
    &&& forall|a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        {
            let s = #[trigger] opening(a, b, seed, g);
            let (first, second) = if s.mover == Side::A {
                (s.me, s.them)
            } else {
                (s.them, s.me)
            };
            &&& first == deal(shuffled(card_order(a), seed, (2 * g) as u64))
            &&& second == deal(shuffled(card_order(b), seed, (2 * g + 1) as u64))
        }
    &&& forall|s: State, power: u8|
        #[trigger] apply(s, Move::Play(power)) matches Step::Next(t) ==> t.me.library
            == s.me.library && t.them.library == s.them.library
}

/// GAME-1.4: every later turn takes the front card of the mover's library.
pub open spec fn GAME_1_4() -> bool {
    forall|s: State|
        #[trigger] apply(s, Move::End) matches Step::Next(t) ==> {
            &&& s.them.library.len() > 0
            &&& t.me.hand == s.them.hand.insert(s.them.library[0])
            &&& t.me.library == s.them.library.drop_first()
            &&& t.them.library == s.me.library
        }
}

/// GAME-2.1: a turn after the first, with an empty library, is won by the
/// opponent: here, the player who ends the turn before it.
pub open spec fn GAME_2_1() -> bool {
    forall|s: State|
        s.them.library.len() == 0 ==> #[trigger] apply(s, Move::End) == Step::<State>::Won(s.mover)
}

/// The winner the program reports for a game at `s`.
pub open spec fn reported(s: State) -> Side {
    winner::<Creatures, Greedy, Greedy>(s, Greedy, Greedy)
}

/// GAME-3.1: playing turn after turn from any state reaches a winner, the one
/// the program reports.
pub open spec fn GAME_3_1() -> bool {
    forall|s: State| reaches::<Creatures, Greedy, Greedy>(s, Greedy, Greedy, #[trigger] reported(s))
}

/// GAME-3.2: no state and libraries lead to two different winners, whatever the
/// strategies, which are fixed.
pub open spec fn GAME_3_2<A: Strategy<Creatures>, B: Strategy<Creatures>>() -> bool {
    forall|s: State, a: A, b: B, x: Side, y: Side|
        #[trigger] reaches::<Creatures, A, B>(s, a, b, x) && #[trigger] reaches::<Creatures, A, B>(
            s,
            a,
            b,
            y,
        ) ==> x == y
}

/// Whether `step` is where one of the legal moves of `s` leads.
pub open spec fn by_a_legal_move<G: Game>(s: G::Model, step: Step<G::Model>) -> bool {
    exists|i: int| 0 <= i < G::legal(s).len() && step == G::after(s, #[trigger] G::legal(s)[i])
}

/// PLAY-1.1: each step of a game applies one of the legal moves of its state.
pub open spec fn PLAY_1_1<G: Game, A: Strategy<G>, B: Strategy<G>>() -> bool {
    forall|s: G::Model, a: A, b: B|
        by_a_legal_move::<G>(s, #[trigger] played::<G, A, B>(Step::Next(s), a, b, 1))
}

/// PLAY-2.1: in the creature game, every legal move that does not end it lowers
/// the count.
pub open spec fn PLAY_2_1() -> bool {
    forall|s: State, m: Move|
        legal(s).contains(m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> count(t) < count(
            s,
        ))
}

/// PLAY-2.2: making the chosen moves from any state reaches a winner, the one
/// reported.
pub open spec fn PLAY_2_2<A: Strategy<Creatures>, B: Strategy<Creatures>>() -> bool {
    forall|s: State, a: A, b: B|
        reaches::<Creatures, A, B>(s, a, b, #[trigger] winner::<Creatures, A, B>(s, a, b))
}

/// PLAY-3.1: what a player sees, and may do, does not change with the order of
/// either library.
pub open spec fn PLAY_3_1() -> bool {
    forall|s: State, mine: Seq<nat>, theirs: Seq<nat>|
        mine.to_multiset() == s.me.library.to_multiset() && theirs.to_multiset()
            == s.them.library.to_multiset() ==> {
            let t = #[trigger] reordered(s, mine, theirs);
            view(t) == view(s) && legal(t) == legal(s)
        }
}

/// `s` with the libraries `mine` and `theirs`.
pub open spec fn reordered(s: State, mine: Seq<nat>, theirs: Seq<nat>) -> State {
    State {
        me: Player { library: mine, ..s.me },
        them: Player { library: theirs, ..s.them },
        ..s
    }
}

/// SAMPLE-1.1: in a run of any length, entry `g` is the winner of game `g`.
pub open spec fn SAMPLE_1_1() -> bool {
    forall|a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat|
        {
            let winners = #[trigger] run(a, b, seed, games);
            &&& winners.len() == games
            &&& forall|g: int| 0 <= g < games ==> #[trigger] winners[g] == game(a, b, seed, g as nat)
        }
}

/// SAMPLE-1.2: the order a deck's entries are written in changes nothing.
pub open spec fn SAMPLE_1_2() -> bool {
    forall|x: Seq<(u8, usize)>, y: Seq<(u8, usize)>|
        #![trigger x.to_multiset(), y.to_multiset()]
        x.to_multiset() == y.to_multiset() ==> valid(x) == valid(y) && deck_of(x) == deck_of(y)
}

} // verus!
