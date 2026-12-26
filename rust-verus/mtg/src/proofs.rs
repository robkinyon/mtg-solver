//! Proofs of `statements.rs`, one `proof fn` for each statement.

#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::*;
#[cfg(verus_only)]
use seeded_shuffle::proofs::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
#[cfg(verus_only)]
use turn_game::proofs::*;
#[cfg(verus_only)]
use turn_game::spec::*;
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_only)]
use vstd::multiset::Multiset;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// Spec: SAFE-1, no index is out of range.
// Why: the swaps need each draw to stay among the cards left.
/// The draws a generator makes are always ones a shuffle can use.
proof fn lemma_generator_draws(state: u64, n: nat, count: nat)
    requires
        count <= n <= u64::MAX,
    ensures
        draws(state, n, count).0.len() == count,
        draws_fit(draws(state, n, count).0, n),
    decreases count,
{
    if count > 0 {
        let c = (count - 1) as nat;
        lemma_generator_draws(state, n, c);
        let (drawn, at) = draws(state, n, c);
        let bound = (n - c) as u64;
        lemma_below_is_under(at, bound);
        let e = draws(state, n, count).0;
        assert forall|i: int| 0 <= i < e.len() implies #[trigger] e[i] < n - i by {
            if i < c {
                assert(e[i] == drawn[i]);
            }
        }
    }
}

// Spec: SHUFFLE-1, a shuffle lists exactly the cards it was given.
// Why: shuffling is swapping by the generator's draws.
pub proof fn shuffle_1<C>()
    ensures SHUFFLE_1::<C>(),
{
    assert forall|cards: Seq<C>, seed: u64, stream: u64|
        cards.len() <= u64::MAX implies (#[trigger] shuffled(cards, seed, stream)).to_multiset()
        == cards.to_multiset() by {
        lemma_generator_draws(start(seed, stream), cards.len(), cards.len());
        lemma_swapped_multiset(cards, draws(start(seed, stream), cards.len(), cards.len()).0);
    }
}

// Spec: SHUFFLE-3, every ordering of positions is equally likely.
// Why: draws and orderings correspond one to one.
pub proof fn shuffle_3_draws()
    ensures SHUFFLE_3_DRAWS(),
{
    assert forall|n: nat, d: Seq<nat>, e: Seq<nat>|
        whole(d, n) && whole(e, n) && #[trigger] swapped(positions(n), d) == #[trigger] swapped(
            positions(n),
            e,
        ) implies d == e by {
        lemma_draws_distinct(n, d, e, n as int);
        assert(d.take(n as int) == d);
        assert(e.take(n as int) == e);
    }
    assert forall|n: nat, order: Seq<int>|
        #![trigger positions(n), order.to_multiset()]
        order.to_multiset() == positions(n).to_multiset() implies exists|d: Seq<nat>|
        #![trigger swapped(positions(n), d)]
        whole(d, n) && swapped(positions(n), d) == order by {
        broadcast use group_to_multiset_ensures;

        assert(order.len() == order.to_multiset().len());
        assert(positions(n).len() == positions(n).to_multiset().len());
        lemma_draws_reach(order, n);
        let d = draws_for(order, n);
        lemma_swapped_len(positions(n), d);
        assert(swapped(positions(n), d) =~= order);
        assert(whole(d, n));
    }
}

// Spec: SHUFFLE-3, `below` is unbiased.
// Why: the words it accepts are a whole number of blocks of `bound` words.
pub proof fn shuffle_3_below()
    ensures SHUFFLE_3_BELOW(),
{
    assert forall|bound: u64, r: int|
        #![trigger accepted(bound, r)]
        0 <= r < bound implies accepted(bound, r).len() == words() / (bound as int) by {
        let b = bound as int;
        let n = (words() / b) as nat;
        lemma_fundamental_div_mod(words(), b);
        lemma_mod_bound(words(), b);
        assert(rejected(bound) + n * b == words()) by (nonlinear_arith)
            requires
                words() == b * (words() / b) + words() % b,
                rejected(bound) == words() % b,
                n == words() / b,
        ;
        lemma_residues(rejected(bound) as int, n, b, r);
        assert(accepted(bound, r) == residue_class(
            rejected(bound) as int,
            rejected(bound) + n * b,
            b,
            r,
        ));
    }
}

// Spec: SHUFFLE-4, which positions move does not depend on the cards.
// Why: lists of one length get the same draws.
pub proof fn shuffle_4<C>()
    ensures SHUFFLE_4::<C>(),
{
    assert forall|cards: Seq<C>, seed: u64, stream: u64, k: int|
        0 <= k < cards.len() <= u64::MAX implies {
        let from = #[trigger] shuffled(positions(cards.len()), seed, stream)[k];
        &&& 0 <= from < cards.len()
        &&& shuffled(cards, seed, stream).len() == cards.len()
        &&& shuffled(cards, seed, stream)[k] == cards[from]
    } by {
        let n = cards.len();
        assert(positions(n).len() == n);
        lemma_generator_draws(start(seed, stream), n, n);
        lemma_swapped_natural(cards, draws(start(seed, stream), n, n).0);
    }
}

// ---- The rules obey the layer's. ----

// Spec: PLAY-2, every game ends.
// Why: the layer needs every legal move to lower the count.
pub proof fn lemma_move_counts(s: State, m: Move)
    ensures
        legal(s).len() > 0,
        legal(s).contains(m) ==> (apply(s, m) matches Step::Next(t) ==> count(t) < count(s)),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    if legal(s).contains(m) {
        match m {
            Move::Play(power) => lemma_legal_play(s, power),
            Move::End => {
                if s.them.library.len() > 0 {
                    lemma_creatures_insert(s.them.hand, s.them.library[0]);
                }
            },
        }
    }
}

// Spec: PLAY-1, only legal moves are made.
// Why: a legal play is of a creature held.
pub proof fn lemma_legal_play(s: State, power: u8)
    requires
        legal(s).contains(Move::Play(power)),
    ensures
        1 <= power <= MOST_POWER,
        s.me.hand.count(power as nat) > 0,
        creatures(s.me.hand.remove(power as nat)) + 1 == creatures(s.me.hand),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let i = choose|i: int| 0 <= i < legal(s).len() && legal(s)[i] == Move::Play(power);
    assert(plays(s.me.hand, MOST_POWER as nat)[i] == Move::Play(power));
    lemma_plays(s.me.hand, MOST_POWER as nat, i);
    let rest = s.me.hand.remove(power as nat);
    assert(rest.insert(power as nat) =~= s.me.hand);
    lemma_creatures_insert(rest, power as nat);
}

// Spec: PLAY-1, only legal moves are made.
// Why: each play listed is of a power held.
proof fn lemma_plays(hand: Multiset<nat>, most: nat, i: int)
    requires
        most <= MOST_POWER,
        0 <= i < plays(hand, most).len(),
    ensures
        plays(hand, most)[i] matches Move::Play(power) && 1 <= power <= most && hand.count(
            power as nat,
        ) > 0,
    decreases most,
{
    if most > 0 {
        let lower = plays(hand, (most - 1) as nat);
        if hand.count(most) > 0 {
            if i > 0 {
                assert(plays(hand, most)[i] == lower[i - 1]);
                lemma_plays(hand, (most - 1) as nat, i - 1);
            }
        } else {
            lemma_plays(hand, (most - 1) as nat, i);
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: a card drawn adds at most one creature to a hand.
proof fn lemma_creatures_insert(hand: Multiset<nat>, card: nat)
    ensures
        creatures(hand.insert(card)) == creatures(hand) + if card == 0 {
            0nat
        } else {
            1nat
        },
{
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(hand.count(0) <= hand.len());
}

// ---- Decks. ----

// Spec: SAFE-1, no count goes wrong.
// Why: a deck starts with no cards.
pub proof fn lemma_no_entries(deck: Seq<nat>)
    requires
        deck.len() == MOST_POWER + 1,
        forall|p: int| 0 <= p < deck.len() ==> deck[p] == 0,
    ensures
        card_order(deck).len() == 0,
{
    lemma_descending_empty(deck, MOST_POWER as nat);
}

// Spec: SAFE-1, no count goes wrong.
// Why: a deck of no copies has no cards.
proof fn lemma_descending_empty(deck: Seq<nat>, most: nat)
    requires
        most < deck.len(),
        forall|p: int| 0 <= p < deck.len() ==> deck[p] == 0,
    ensures
        descending(deck, most).len() == 0,
    decreases most,
{
    if most > 0 {
        lemma_descending_empty(deck, (most - 1) as nat);
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: the deck's size is the sum of its entries' counts.
pub proof fn lemma_add_copies(deck: Seq<nat>, power: nat, count: nat, most: nat)
    requires
        most < deck.len(),
        power < deck.len(),
        deck[power as int] == 0,
    ensures
        descending(deck.update(power as int, count), most).len() == descending(deck, most).len()
            + if power <= most {
            count
        } else {
            0
        },
    decreases most,
{
    if most > 0 {
        lemma_add_copies(deck, power, count, (most - 1) as nat);
    }
}

// Spec: DECK-1, a deck holds what its entries say.
// Why: the code reads the entries one at a time.
pub proof fn lemma_next_entry(entries: Seq<(u8, usize)>, i: int)
    requires
        0 <= i < entries.len(),
    ensures
        size(entries.take(i + 1)) == size(entries.take(i)) + entries[i].1,
        forall|power: nat| #[trigger]
            copies(entries.take(i + 1), power) == copies(entries.take(i), power) + if entries[i].0
                == power {
                entries[i].1 as nat
            } else {
                0
            },
{
    assert(entries.take(i + 1).drop_last() == entries.take(i));
}

// Spec: SAFE-1, no count goes wrong.
// Why: a power not yet listed has no copies.
pub proof fn lemma_absent(entries: Seq<(u8, usize)>, power: nat)
    requires
        forall|j: int| 0 <= j < entries.len() ==> (#[trigger] entries[j]).0 != power,
    ensures
        copies(entries, power) == 0,
    decreases entries.len(),
{
    if entries.len() > 0 {
        assert(entries[entries.len() - 1].0 != power);
        assert forall|j: int| 0 <= j < entries.len() - 1 implies (#[trigger] entries.drop_last()[j]).0
            != power by {
            assert(entries[j].0 != power);
        }
        lemma_absent(entries.drop_last(), power);
    }
}

// Spec: DECK-1, a deck holds what its entries say.
// Why: entries refused partway are too many as a whole.
pub proof fn lemma_size_prefix(entries: Seq<(u8, usize)>, k: int)
    requires
        0 <= k <= entries.len(),
    ensures
        size(entries.take(k)) <= size(entries),
    decreases entries.len() - k,
{
    if k < entries.len() {
        lemma_next_entry(entries, k);
        lemma_size_prefix(entries, k + 1);
    } else {
        assert(entries.take(k) == entries);
    }
}

/// The cards of `deck` with a power under `limit`, highest first.
pub open spec fn descending_below(deck: Seq<nat>, limit: nat) -> Seq<nat> {
    if limit == 0 {
        Seq::empty()
    } else {
        descending(deck, (limit - 1) as nat)
    }
}

// Spec: GAME-3, the program plays the decks it is given.
// Why: the deck is listed one power at a time, in card order.
pub proof fn lemma_next_run(deck: Seq<nat>, runs: Seq<(u8, usize)>, power: u8, count: usize)
    requires
        power <= MOST_POWER,
        deck.len() == MOST_POWER + 1,
        deck[power as int] == count,
        power == MOST_POWER ==> runs.len() == 0,
        power < MOST_POWER ==> powers(listing(runs)) + descending_below(deck, (power + 1) as nat)
            =~= card_order(deck),
    ensures
        powers(listing(runs.push((power, count)))) + descending_below(deck, power as nat)
            =~= card_order(deck),
{
    assert(runs.push((power, count)).drop_last() == runs);
    let these = Seq::new(count as nat, |i: int| power as nat);
    assert(powers(listing(runs.push((power, count)))) =~= powers(listing(runs)) + these);
    assert(descending_below(deck, (power + 1) as nat) =~= these + descending_below(
        deck,
        power as nat,
    ));
    if power == MOST_POWER {
        assert(listing(runs) =~= Seq::empty());
    }
}

// Spec: SAFE-1, no index is out of range.
// Why: a card is an index into a hand.
pub proof fn lemma_powers_in_range(cards: Seq<u8>, deck: Seq<nat>)
    requires
        powers(cards) == card_order(deck),
    ensures
        forall|i: int| 0 <= i < cards.len() ==> #[trigger] cards[i] <= MOST_POWER,
{
    lemma_descending_range(deck, MOST_POWER as nat);
    assert forall|i: int| 0 <= i < cards.len() implies #[trigger] cards[i] <= MOST_POWER by {
        assert(powers(cards)[i] == cards[i]);
    }
}

// Spec: SAFE-1, no index is out of range.
// Why: card order holds no power above the largest.
proof fn lemma_descending_range(deck: Seq<nat>, most: nat)
    ensures
        forall|i: int|
            0 <= i < descending(deck, most).len() ==> #[trigger] descending(deck, most)[i] <= most,
    decreases most,
{
    if most > 0 {
        let lower = (most - 1) as nat;
        lemma_descending_range(deck, lower);
        let these = Seq::new(deck[most as int], |i: int| most);
        assert forall|i: int| 0 <= i < descending(deck, most).len() implies #[trigger] descending(
            deck,
            most,
        )[i] <= most by {
            if i >= these.len() {
                assert(descending(deck, most)[i] == descending(deck, lower)[i - these.len()]);
            }
        }
    }
}

// ---- Hands. ----

// Spec: DECK-1, a draw adds one copy of the card drawn.
// Why: the code counts a hand by power.
pub proof fn lemma_held_count(counts: Seq<u16>, card: nat)
    ensures
        held(counts).count(card) == if card < counts.len() {
            counts[card as int] as nat
        } else {
            0
        },
{
    broadcast use vstd::multiset::group_multiset_axioms, vstd::set_lib::range_set_properties;

}

// Spec: DECK-1, a draw adds one copy of the card drawn.
// Why: raising a count is adding a card.
pub proof fn lemma_held_add(counts: Seq<u16>, card: int)
    requires
        0 <= card < counts.len(),
        counts[card] < u16::MAX,
    ensures
        held(counts.update(card, (counts[card] + 1) as u16)) == held(counts).insert(card as nat),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let raised = counts.update(card, (counts[card] + 1) as u16);
    assert forall|c: nat| held(raised).count(c) == held(counts).insert(card as nat).count(c) by {
        lemma_held_count(raised, c);
        lemma_held_count(counts, c);
    }
    assert(held(raised) =~= held(counts).insert(card as nat));
}

// Spec: SAFE-1, no count goes wrong.
// Why: a player starts with nothing in hand.
pub proof fn lemma_held_empty(counts: Seq<u16>)
    requires
        forall|i: int| 0 <= i < counts.len() ==> counts[i] == 0,
    ensures
        held(counts) == Multiset::<nat>::empty(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    assert forall|c: nat| held(counts).count(c) == 0 by {
        lemma_held_count(counts, c);
    }
    assert(held(counts) =~= Multiset::empty());
}

// Spec: SAFE-1, no sum overflows.
// Why: a drawn card adds at most its power to what can be in play.
pub proof fn lemma_power_insert(hand: Multiset<nat>, card: nat, most: nat)
    ensures
        power(hand.insert(card), most) == power(hand, most) + if 1 <= card <= most {
            card
        } else {
            0
        },
    decreases most,
{
    broadcast use vstd::multiset::group_multiset_axioms;

    if most > 0 {
        lemma_power_insert(hand, card, (most - 1) as nat);
        assert(most * hand.insert(card).count(most) == most * hand.count(most) + if card == most {
            most
        } else {
            0
        }) by (nonlinear_arith)
            requires
                hand.insert(card).count(most) == hand.count(most) + if card == most {
                    1nat
                } else {
                    0
                },
        ;
    }
}

// Spec: SAFE-1, no sum overflows.
// Why: a hand with no creature has no power.
pub proof fn lemma_power_none(hand: Multiset<nat>, most: nat)
    requires
        forall|c: nat| 1 <= c <= most ==> #[trigger] hand.count(c) == 0,
    ensures
        power(hand, most) == 0,
    decreases most,
{
    if most > 0 {
        lemma_power_none(hand, (most - 1) as nat);
        assert(hand.count(most) == 0);
    }
}

// Spec: PLAY-2, every game ends.
// Why: the code counts a hand by power, and a play lowers a count.
pub proof fn lemma_held_remove(counts: Seq<u16>, card: int)
    requires
        0 <= card < counts.len(),
        counts[card] > 0,
    ensures
        held(counts.update(card, (counts[card] - 1) as u16)) == held(counts).remove(card as nat),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let lowered = counts.update(card, (counts[card] - 1) as u16);
    assert forall|c: nat| #[trigger]
        held(lowered).count(c) == held(counts).remove(card as nat).count(c) by {
        lemma_held_count(lowered, c);
        lemma_held_count(counts, c);
    }
    assert(held(lowered) =~= held(counts).remove(card as nat));
}

// Spec: SAFE-1, no sum overflows.
// Why: playing a creature moves its power from the hand to the battlefield.
pub proof fn lemma_power_remove(hand: Multiset<nat>, card: nat, most: nat)
    requires
        1 <= card <= most,
        hand.count(card) > 0,
    ensures
        power(hand.remove(card), most) + card == power(hand, most),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(hand.remove(card).insert(card) =~= hand);
    lemma_power_insert(hand.remove(card), card, most);
}

// ---- Shuffled libraries. ----

// Spec: SHUFFLE-4, which positions move does not depend on the cards.
// Why: the program shuffles bytes and the rules shuffle powers.
pub proof fn lemma_shuffled_map<A, B>(cards: Seq<A>, f: spec_fn(A) -> B, seed: u64, stream: u64)
    requires
        cards.len() <= u64::MAX,
    ensures
        shuffled(cards.map_values(f), seed, stream) == shuffled(cards, seed, stream).map_values(f),
{
    let n = cards.len();
    let d = draws(start(seed, stream), n, n).0;
    lemma_generator_draws(start(seed, stream), n, n);
    lemma_swapped_natural(cards, d);
    lemma_swapped_natural(cards.map_values(f), d);
    let mapped = shuffled(cards.map_values(f), seed, stream);
    let after = shuffled(cards, seed, stream).map_values(f);
    assert forall|k: int| 0 <= k < n implies mapped[k] == after[k] by {
        let from = swapped(positions(n), d)[k];
        assert(cards.map_values(f)[from] == f(cards[from]));
    }
    assert(mapped =~= after);
}

// Spec: SHUFFLE-1, a shuffle lists exactly the cards it was given.
// Why: what holds of every card still holds once they are shuffled.
pub proof fn lemma_shuffled_all<A>(cards: Seq<A>, holds: spec_fn(A) -> bool, seed: u64, stream: u64)
    requires
        cards.len() <= u64::MAX,
        forall|i: int| 0 <= i < cards.len() ==> holds(#[trigger] cards[i]),
    ensures
        shuffled(cards, seed, stream).len() == cards.len(),
        forall|i: int|
            0 <= i < cards.len() ==> holds(#[trigger] shuffled(cards, seed, stream)[i]),
{
    let n = cards.len();
    let d = draws(start(seed, stream), n, n).0;
    lemma_generator_draws(start(seed, stream), n, n);
    lemma_swapped_natural(cards, d);
    assert forall|i: int| 0 <= i < n implies holds(#[trigger] shuffled(cards, seed, stream)[i]) by {
        let from = swapped(positions(n), d)[i];
        assert(holds(cards[from]));
    }
}

// ---- The clauses of the game. ----

// Spec: DECK-1.1
// Why: the draw takes the front card.
pub proof fn deck_1_1()
    ensures DECK_1_1(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    assert forall|s: State, card: nat| s.me.library.len() > 0 implies #[trigger] draw(
        s,
    ).me.library.to_multiset().count(card) + if card == s.me.library[0] {
        1nat
    } else {
        0
    } == s.me.library.to_multiset().count(card) by {
        assert(s.me.library.drop_first() =~= s.me.library.remove(0));
        assert(s.me.library.to_multiset().count(s.me.library[0]) > 0);
    }
}

// Spec: DECK-1.2
// Why: the draw changes the hand and the library only.
pub proof fn deck_1_2()
    ensures DECK_1_2(),
{
}

// Spec: GAME-1.1
// Why: ending a turn hands over to the other side.
pub proof fn game_1_1()
    ensures GAME_1_1(),
{
}

// Spec: GAME-1.2
// Why: ending a turn draws for the next.
pub proof fn game_1_2()
    ensures GAME_1_2(),
{
}

// Spec: GAME-1.3
// Why: the deal is the start, and a play touches no library.
pub proof fn game_1_3()
    ensures GAME_1_3(),
{
}

// Spec: GAME-1.4
// Why: the card drawn is the front one.
pub proof fn game_1_4()
    ensures GAME_1_4(),
{
}

// Spec: GAME-2.1
// Why: there is no card to draw.
pub proof fn game_2_1()
    ensures GAME_2_1(),
{
}

// Spec: GAME-3.1
// Why: the program's strategies are strategies of the layer.
pub proof fn game_3_1()
    ensures GAME_3_1(),
{
    assert forall|s: State|
        reaches::<Creatures, Greedy, Greedy>(s, Greedy, Greedy, #[trigger] reported(s)) by {
        lemma_reaches_winner::<Creatures, Greedy, Greedy>(s, Greedy, Greedy);
    }
}

// Spec: GAME-3.2
// Why: a move has one result.
pub proof fn game_3_2<A: Strategy<Creatures>, B: Strategy<Creatures>>()
    ensures GAME_3_2::<A, B>(),
{
    assert forall|s: State, a: A, b: B, x: Side, y: Side|
        #[trigger] reaches::<Creatures, A, B>(s, a, b, x) && #[trigger] reaches::<Creatures, A, B>(
            s,
            a,
            b,
            y,
        ) implies x == y by {
        let m = choose|moves: nat| #[trigger]
            played::<Creatures, A, B>(Step::Next(s), a, b, moves) == Step::<State>::Won(x);
        let n = choose|moves: nat| #[trigger]
            played::<Creatures, A, B>(Step::Next(s), a, b, moves) == Step::<State>::Won(y);
        lemma_only_winner::<Creatures, A, B>(s, a, b, x, m);
        lemma_only_winner::<Creatures, A, B>(s, a, b, y, n);
    }
}

// Spec: PLAY-1.1
// Why: a strategy can only point at a legal move.
pub proof fn play_1_1<G: Game, A: Strategy<G>, B: Strategy<G>>()
    ensures PLAY_1_1::<G, A, B>(),
{
    assert forall|s: G::Model, a: A, b: B|
        by_a_legal_move::<G>(s, #[trigger] played::<G, A, B>(Step::Next(s), a, b, 1)) by {
        lemma_move_lowers::<G, A, B>(s, a, b);
        reveal_with_fuel(played, 2);
        let m = chosen::<G, A, B>(s, a, b);
        let i = choose|i: int| 0 <= i < G::legal(s).len() && G::legal(s)[i] == m;
        assert(played::<G, A, B>(Step::Next(s), a, b, 1) == G::after(s, G::legal(s)[i]));
    }
}

// Spec: PLAY-2.1
// Why: it is what the layer asked of the rules.
pub proof fn play_2_1()
    ensures PLAY_2_1(),
{
    assert forall|s: State, m: Move| legal(s).contains(m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> count(t) < count(s)) by {
        lemma_move_counts(s, m);
    }
}

// Spec: PLAY-2.2
// Why: the count runs out.
pub proof fn play_2_2<A: Strategy<Creatures>, B: Strategy<Creatures>>()
    ensures PLAY_2_2::<A, B>(),
{
    assert forall|s: State, a: A, b: B|
        reaches::<Creatures, A, B>(s, a, b, #[trigger] winner::<Creatures, A, B>(s, a, b)) by {
        lemma_reaches_winner::<Creatures, A, B>(s, a, b);
    }
}

// Spec: PLAY-3.1
// Why: a view holds a library's size only.
pub proof fn play_3_1()
    ensures PLAY_3_1(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|s: State, mine: Seq<nat>, theirs: Seq<nat>|
        mine.to_multiset() == s.me.library.to_multiset() && theirs.to_multiset()
            == s.them.library.to_multiset() implies {
        let t = #[trigger] reordered(s, mine, theirs);
        view(t) == view(s) && legal(t) == legal(s)
    } by {
        assert(mine.len() == mine.to_multiset().len());
        assert(theirs.len() == theirs.to_multiset().len());
        assert(s.me.library.len() == s.me.library.to_multiset().len());
        assert(s.them.library.len() == s.them.library.to_multiset().len());
    }
}

// ---- The clauses of sampling. ----

// Spec: SAMPLE-1.1
// Why: a run is its games in order.
proof fn lemma_run(a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat)
    ensures
        run(a, b, seed, games).len() == games,
        forall|g: int|
            0 <= g < games ==> #[trigger] run(a, b, seed, games)[g] == game(a, b, seed, g as nat),
    decreases games,
{
    if games > 0 {
        lemma_run(a, b, seed, (games - 1) as nat);
    }
}

// Spec: SAMPLE-1.1
// Why: however long the run, entry `g` is game `g`.
pub proof fn sample_1_1()
    ensures SAMPLE_1_1(),
{
    assert forall|a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat|
        {
            let winners = #[trigger] run(a, b, seed, games);
            &&& winners.len() == games
            &&& forall|g: int| 0 <= g < games ==> #[trigger] winners[g] == game(a, b, seed, g as nat)
        } by {
        lemma_run(a, b, seed, games);
    }
}

// Spec: SAMPLE-1.2
// Why: a sum can leave any one entry to the end.
proof fn lemma_remove_entry(entries: Seq<(u8, usize)>, i: int)
    requires
        0 <= i < entries.len(),
    ensures
        size(entries) == size(entries.remove(i)) + entries[i].1,
        forall|power: nat| #[trigger]
            copies(entries, power) == copies(entries.remove(i), power) + if entries[i].0 == power {
                entries[i].1 as nat
            } else {
                0
            },
    decreases entries.len(),
{
    if i == entries.len() - 1 {
        assert(entries.remove(i) =~= entries.drop_last());
    } else {
        lemma_remove_entry(entries.drop_last(), i);
        assert(entries.remove(i).drop_last() =~= entries.drop_last().remove(i));
        assert(entries.remove(i).last() == entries.last());
        assert forall|power: nat| #[trigger]
            copies(entries, power) == copies(entries.remove(i), power) + if entries[i].0 == power {
                entries[i].1 as nat
            } else {
                0
            } by {
            assert(copies(entries.drop_last(), power) == copies(entries.drop_last().remove(i), power)
                + if entries[i].0 == power {
                entries[i].1 as nat
            } else {
                0
            });
        }
    }
}

// Spec: SAMPLE-1.2
// Why: the same entries in another order add up the same.
proof fn lemma_reordered_sums(x: Seq<(u8, usize)>, y: Seq<(u8, usize)>)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        size(x) == size(y),
        forall|power: nat| #[trigger] copies(x, power) == copies(y, power),
    decreases x.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(x.len() == x.to_multiset().len());
    assert(y.len() == y.to_multiset().len());
    if x.len() > 0 {
        let entry = x.last();
        assert(x.to_multiset().count(entry) > 0);
        assert(y.contains(entry));
        let j = y.index_of(entry);
        assert(x.drop_last() =~= x.remove(x.len() - 1));
        assert(x.drop_last().to_multiset() =~= y.remove(j).to_multiset());
        lemma_reordered_sums(x.drop_last(), y.remove(j));
        lemma_remove_entry(y, j);
        assert forall|power: nat| #[trigger] copies(x, power) == copies(y, power) by {
            assert(copies(x.drop_last(), power) == copies(y.remove(j), power));
        }
    }
}

// Spec: SAMPLE-1.2
// Why: whether entries make a deck does not depend on their order either.
proof fn lemma_reordered_valid(x: Seq<(u8, usize)>, y: Seq<(u8, usize)>)
    requires
        x.to_multiset() == y.to_multiset(),
        valid(x),
    ensures
        valid(y),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    lemma_reordered_sums(x, y);
    assert forall|i: int| 0 <= i < y.len() implies x.contains(#[trigger] y[i]) by {
        assert(y.to_multiset().count(y[i]) > 0);
    }
    assert(x.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < x.len() && 0 <= j < x.len() && i != j implies x[i]
            != x[j] by {
            if i < j {
                assert(x[i].0 != x[j].0);
            } else {
                assert(x[j].0 != x[i].0);
            }
        }
    }
    x.lemma_multiset_has_no_duplicates();
    y.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int| 0 <= i < j < y.len() implies (#[trigger] y[i]).0 != (
    #[trigger] y[j]).0 by {
        assert(y[i] != y[j]);
        assert(x.contains(y[i]));
        assert(x.contains(y[j]));
        let a = x.index_of(y[i]);
        let b = x.index_of(y[j]);
        if a < b {
            assert(x[a].0 != x[b].0);
        } else {
            assert(x[b].0 != x[a].0);
        }
    }
    assert forall|i: int| 0 <= i < y.len() implies (#[trigger] y[i]).0 <= MOST_POWER by {
        assert(x.contains(y[i]));
    }
}

// Spec: SAMPLE-1.2
// Why: a deck is how many copies it holds of each power.
pub proof fn sample_1_2()
    ensures SAMPLE_1_2(),
{
    assert forall|x: Seq<(u8, usize)>, y: Seq<(u8, usize)>|
        #![trigger x.to_multiset(), y.to_multiset()]
        x.to_multiset() == y.to_multiset() implies valid(x) == valid(y) && deck_of(x) == deck_of(
        y,
    ) by {
        if valid(x) {
            lemma_reordered_valid(x, y);
        }
        if valid(y) {
            lemma_reordered_valid(y, x);
        }
        lemma_reordered_sums(x, y);
        assert(deck_of(x) =~= deck_of(y));
    }
}

} // verus!
