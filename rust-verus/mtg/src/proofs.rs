//! Proofs of `statements.rs`, one `proof fn` for each statement.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::casting::*;
#[cfg(verus_only)]
use crate::catalog::*;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use crate::moves::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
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
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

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

// ---- The card file. ----

// Spec: CARDS-1.1
// Why: the cards are the lines read, each once, in another order.
pub proof fn cards_1_1()
    ensures CARDS_1_1(),
{
    assert forall|text: Seq<u8>| #[trigger] catalog(text) is Some implies {
        let cards = catalog(text)->0;
        &&& forall|c: int| 0 <= c < cards.len() ==> (#[trigger] cards[c]).name.len() > 0
        &&& forall|c: int, d: int|
            0 <= c < d < cards.len() ==> (#[trigger] cards[c]).name != (#[trigger] cards[d]).name
    } by {
        broadcast use group_to_multiset_ensures;

        let lines = split(text, 10u8).drop_first();
        let read_rows = rows(lines);
        let sorted = read_rows.sort_by(before());
        lemma_card_order();
        read_rows.lemma_sort_by_ensures(before());
        let cards = catalog(text)->0;
        assert(sorted.len() == sorted.to_multiset().len());
        assert(read_rows.len() == read_rows.to_multiset().len());
        let names = read_rows.map_values(|c: Row| c.name);
        assert(read_rows.no_duplicates()) by {
            assert forall|i: int, j: int|
                0 <= i < read_rows.len() && 0 <= j < read_rows.len() && i != j implies read_rows[i]
                != read_rows[j] by {
                assert(names[i] != names[j]);
            }
        }
        read_rows.lemma_multiset_has_no_duplicates();
        sorted.lemma_multiset_has_no_duplicates_conv();
        assert forall|c: int| 0 <= c < sorted.len() implies read_rows.contains(
            #[trigger] sorted[c],
        ) && sorted[c].name.len() > 0 by {
            assert(sorted.contains(sorted[c]));
            assert(sorted.to_multiset().count(sorted[c]) > 0);
            let i = read_rows.index_of(sorted[c]);
            let kept = card_lines(lines);
            assert(kept[i] == kept[i] && read(split(kept[i], 9u8)) is Some);
        }
        assert forall|c: int| 0 <= c < cards.len() implies (#[trigger] cards[c]).name.len() > 0 by {
            assert(cards[c] == face(sorted[c]));
        }
        assert forall|c: int, d: int| 0 <= c < d < cards.len() implies (#[trigger] cards[c]).name
            != (#[trigger] cards[d]).name by {
            assert(cards[c] == face(sorted[c]) && cards[d] == face(sorted[d]));
            assert(sorted[c] != sorted[d]);
            let i = read_rows.index_of(sorted[c]);
            let j = read_rows.index_of(sorted[d]);
            assert(read_rows.contains(sorted[c]) && read_rows.contains(sorted[d]));
            assert(names[i] != names[j]);
        }
    }
}

// Spec: CARDS-1.1
// Why: a deck names each card of a file once.
pub proof fn lemma_names_distinct(text: Seq<u8>)
    requires
        catalog(text) is Some,
    ensures
        catalog(text)->0.map_values(|c: Face| c.name).no_duplicates(),
{
    cards_1_1();
    let cards = catalog(text)->0;
    let names = cards.map_values(|c: Face| c.name);
    assert forall|i: int, j: int|
        0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
        if i < j {
            assert(cards[i].name != cards[j].name);
        } else {
            assert(cards[j].name != cards[i].name);
        }
    }
}

// Spec: CARDS-2.1
// Why: keeping some lines and reading them keeps a reordering a reordering.
proof fn lemma_reordered_kept<A, B>(x: Seq<A>, y: Seq<A>, keep: spec_fn(A) -> bool, f: spec_fn(
    A,
) -> B)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        x.filter(keep).map_values(f).to_multiset() == y.filter(keep).map_values(f).to_multiset(),
    decreases x.len(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    assert(x.len() == x.to_multiset().len());
    assert(y.len() == y.to_multiset().len());
    if x.len() == 0 {
        assert(x =~= y);
    } else {
        let last = x.last();
        assert(x.to_multiset().count(last) > 0);
        assert(y.contains(last));
        let j = y.index_of(last);
        let front = x.drop_last();
        let rest = y.take(j) + y.skip(j + 1);
        assert(x =~= front + seq![last]);
        assert(y =~= y.take(j) + seq![last] + y.skip(j + 1));
        lemma_multiset_commutative(front, seq![last]);
        lemma_multiset_commutative(y.take(j) + seq![last], y.skip(j + 1));
        lemma_multiset_commutative(y.take(j), seq![last]);
        lemma_multiset_commutative(y.take(j), y.skip(j + 1));
        assert(front.to_multiset() =~= x.to_multiset().remove(last));
        assert(rest.to_multiset() =~= y.to_multiset().remove(last));
        lemma_reordered_kept(front, rest, keep, f);
        let read = |s: Seq<A>| s.filter(keep).map_values(f);
        assert forall|a: Seq<A>, b: Seq<A>| #[trigger]
            read(a + b).to_multiset() == read(a).to_multiset().add(read(b).to_multiset()) by {
            Seq::filter_distributes_over_add(a, b, keep);
            assert(read(a + b) =~= read(a) + read(b));
            lemma_multiset_commutative(read(a), read(b));
        }
        assert(read(front + seq![last]).to_multiset() == read(front).to_multiset().add(
            read(seq![last]).to_multiset(),
        ));
        assert(read(y.take(j) + seq![last] + y.skip(j + 1)).to_multiset() == read(
            y.take(j) + seq![last],
        ).to_multiset().add(read(y.skip(j + 1)).to_multiset()));
        assert(read(y.take(j) + seq![last]).to_multiset() == read(y.take(j)).to_multiset().add(
            read(seq![last]).to_multiset(),
        ));
        assert(read(rest).to_multiset() == read(y.take(j)).to_multiset().add(
            read(y.skip(j + 1)).to_multiset(),
        ));
        assert(read(x).to_multiset() =~= read(y).to_multiset());
    }
}

// Spec: CARDS-2.1
// Why: the same rows in another order sort the same, and their names are as
// distinct.
pub proof fn cards_2_1()
    ensures CARDS_2_1(),
{
    assert forall|x: Seq<Seq<u8>>, y: Seq<Seq<u8>>|
        #![trigger x.to_multiset(), y.to_multiset()]
        x.to_multiset() == y.to_multiset() implies load(x) == load(y) by {
        broadcast use group_to_multiset_ensures;

        let long = |line: Seq<u8>| line.len() > 0;
        let read_line = |line: Seq<u8>| read(split(line, 9u8))->0;
        lemma_reordered_kept(x, y, long, read_line);
        assert(rows(x) == x.filter(long).map_values(read_line));
        assert(rows(y) == y.filter(long).map_values(read_line));
        let same = |line: Seq<u8>| line;
        lemma_reordered_kept(x, y, long, same);
        assert(x.filter(long).map_values(same) =~= card_lines(x));
        assert(y.filter(long).map_values(same) =~= card_lines(y));
        let good = |line: Seq<u8>| read(split(line, 9u8)) is Some;
        assert(card_lines(x).all(good) == card_lines(y).all(good)) by {
            let a = card_lines(x);
            let b = card_lines(y);
            assert forall|i: int| 0 <= i < a.len() implies b.contains(#[trigger] a[i]) by {
                assert(a.to_multiset().count(a[i]) > 0);
            }
            assert forall|i: int| 0 <= i < b.len() implies a.contains(#[trigger] b[i]) by {
                assert(b.to_multiset().count(b[i]) > 0);
            }
        }
        let name = |c: Row| c.name;
        let all = |c: Row| true;
        lemma_reordered_kept(rows(x), rows(y), all, name);
        lemma_filter_all(rows(x), all);
        lemma_filter_all(rows(y), all);
        let a = rows(x).map_values(name);
        let b = rows(y).map_values(name);
        assert(a.no_duplicates() == b.no_duplicates()) by {
            if a.no_duplicates() {
                a.lemma_multiset_has_no_duplicates();
                b.lemma_multiset_has_no_duplicates_conv();
            }
            if b.no_duplicates() {
                b.lemma_multiset_has_no_duplicates();
                a.lemma_multiset_has_no_duplicates_conv();
            }
        }
        lemma_card_order();
        rows(x).lemma_sort_by_ensures(before());
        rows(y).lemma_sort_by_ensures(before());
        lemma_sorted_unique(rows(x).sort_by(before()), rows(y).sort_by(before()), before());
    }
}

// Spec: CARDS-2.1
// Why: a filter that keeps everything changes nothing.
proof fn lemma_filter_all<A>(v: Seq<A>, keep: spec_fn(A) -> bool)
    requires
        forall|a: A| #[trigger] keep(a),
    ensures
        v.filter(keep) == v,
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        lemma_filter_all(v.drop_last(), keep);
        assert(v.drop_last().push(v.last()) =~= v);
    }
}

// Spec: CARDS-3.1
// Why: the number ends where the letters begin.
proof fn lemma_digits_then_letters(number: Seq<u8>, letters: Seq<u8>)
    requires
        number.all(|byte: u8| is_digit(byte)),
        letters.all(|byte: u8| is_letter(byte)),
    ensures
        digits(number + letters) == number.len(),
    decreases number.len(),
{
    if number.len() == 0 {
        assert(number + letters =~= letters);
        if letters.len() > 0 {
            assert(is_letter(letters[0]));
        }
    } else {
        assert(is_digit(number[0]));
        assert((number + letters).drop_first() =~= number.drop_first() + letters);
        assert forall|i: int| 0 <= i < number.drop_first().len() implies is_digit(
            #[trigger] number.drop_first()[i],
        ) by {
            assert(is_digit(number[i + 1]));
        }
        lemma_digits_then_letters(number.drop_first(), letters);
    }
}

// Spec: CARDS-3.1
// Why: a reordering of letters names the same colours.
proof fn lemma_same_colours(x: Seq<u8>, y: Seq<u8>)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        colours(x) == colours(y),
        (x == nought()) == (y == nought()),
        x.all(|byte: u8| is_letter(byte)) == y.all(|byte: u8| is_letter(byte)),
        x.len() == y.len(),
{
    broadcast use group_to_multiset_ensures;

    assert(x.len() == x.to_multiset().len());
    assert(y.len() == y.to_multiset().len());
    assert forall|i: int| 0 <= i < x.len() implies y.contains(#[trigger] x[i]) by {
        assert(x.to_multiset().count(x[i]) > 0);
    }
    assert forall|i: int| 0 <= i < y.len() implies x.contains(#[trigger] y[i]) by {
        assert(y.to_multiset().count(y[i]) > 0);
    }
    if x == nought() {
        assert(x[0] == 48u8);
        assert(x.contains(y[0]));
        assert(y =~= nought());
    }
    if y == nought() {
        assert(y[0] == 48u8);
        assert(y.contains(x[0]));
        assert(x =~= nought());
    }
}

// Spec: CARDS-3.1
// Why: a line is read through how many of each letter it has.
pub proof fn cards_3_1()
    ensures CARDS_3_1(),
{
    assert forall|f: Seq<Seq<u8>>, g: Seq<Seq<u8>>| #[trigger]
        letters_reordered(f, g) implies read(f) == read(g) by {
        broadcast use group_to_multiset_ensures;

        lemma_same_colours(f[3], g[3]);
        lemma_same_colours(f[6], g[6]);
        let (number, x, y) = choose|number: Seq<u8>, x: Seq<u8>, y: Seq<u8>|
            {
                &&& number.all(|byte: u8| is_digit(byte))
                &&& x.all(|byte: u8| is_letter(byte))
                &&& y.all(|byte: u8| is_letter(byte))
                &&& x.to_multiset() == y.to_multiset()
                &&& f[2] == #[trigger] (number + x)
                &&& g[2] == #[trigger] (number + y)
            };
        lemma_digits_then_letters(number, x);
        lemma_digits_then_letters(number, y);
        lemma_same_colours(x, y);
        let n = number.len() as int;
        assert((number + x).take(n) =~= number && (number + x).skip(n) =~= x);
        assert((number + y).take(n) =~= number && (number + y).skip(n) =~= y);
        assert(cost(f[2]) == cost(g[2])) by {
            let p = five(|k: int| x.to_multiset().count(letter(k)));
            assert(p =~= five(|k: int| y.to_multiset().count(letter(k))));
        }
    }
}

// ---- Decks and draws. ----

// Spec: DECK-1.1
// Why: the draw takes the front card.
pub proof fn deck_1_1()
    ensures DECK_1_1(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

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

// Spec: DECK-2.1
// Why: listing a deck lists each card as often as it holds it.
proof fn lemma_listed(deck: Seq<nat>, upto: int, card: nat)
    requires
        0 <= upto <= deck.len(),
    ensures
        listing(Seq::new(deck.len(), |c: int| (c as nat, deck[c])).take(upto)).to_multiset().count(
            card,
        ) == if card < upto {
            deck[card as int]
        } else {
            0
        },
    decreases upto,
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let runs = Seq::new(deck.len(), |c: int| (c as nat, deck[c]));
    if upto == 0 {
        assert(runs.take(0) =~= Seq::empty());
        assert(listing(runs.take(0)) =~= Seq::empty());
    } else {
        lemma_listed(deck, upto - 1, card);
        assert(runs.take(upto).drop_last() =~= runs.take(upto - 1));
        let front = listing(runs.take(upto - 1));
        let run = Seq::new(deck[upto - 1], |i: int| (upto - 1) as nat);
        lemma_multiset_commutative(front, run);
        lemma_copies_of_one(deck[upto - 1], (upto - 1) as nat, card);
    }
}

// Spec: DECK-2.1
// Why: a run of one card holds that card only.
proof fn lemma_copies_of_one(count: nat, held: nat, card: nat)
    ensures
        Seq::new(count, |i: int| held).to_multiset().count(card) == if card == held {
            count
        } else {
            0
        },
    decreases count,
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let run = Seq::new(count, |i: int| held);
    if count == 0 {
        assert(run.to_multiset().len() == 0);
    } else {
        lemma_copies_of_one((count - 1) as nat, held, card);
        assert(run =~= Seq::new((count - 1) as nat, |i: int| held).push(held));
    }
}

// Spec: DECK-2.1
// Why: a hand of known cards holds what the cards are.
proof fn lemma_known_count(cards: Seq<nat>, card: nat)
    ensures
        copies_in(cards.map_values(|c: nat| HandCard::Known(c)), card) == cards.to_multiset().count(
            card,
        ),
    decreases cards.len(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    let known = |c: nat| HandCard::Known(c);
    if cards.len() == 0 {
        assert(cards.to_multiset().len() == 0);
        assert(cards.map_values(known).to_multiset().len() == 0);
    } else {
        lemma_known_count(cards.drop_last(), card);
        assert(cards =~= cards.drop_last().push(cards.last()));
        assert(cards.map_values(known) =~= cards.drop_last().map_values(known).push(
            HandCard::Known(cards.last()),
        ));
    }
}

// Spec: DECK-2.1
// Why: a shuffle keeps each card's count, and the deal only cuts it.
proof fn lemma_dealt(deck: Seq<nat>, seed: u64, stream: u64)
    requires
        total(deck) <= MOST_CARDS,
    ensures
        whole_deck(deal(deck, shuffled(card_order(deck), seed, stream))),
{
    let runs = Seq::new(deck.len(), |c: int| (c as nat, deck[c]));
    lemma_listing_len(runs);
    assert(runs.map_values(|run: (nat, nat)| run.1) =~= deck);
    let order = shuffled(card_order(deck), seed, stream);
    shuffle_1::<nat>();
    assert(order.to_multiset() == card_order(deck).to_multiset());
    let player = deal(deck, order);
    assert forall|card: nat| card < deck.len() implies #[trigger] copies_in(player.hand, card)
        + player.library.to_multiset().count(card) == deck[card as int] by {
        lemma_listed(deck, deck.len() as int, card);
        assert(runs.take(deck.len() as int) =~= runs);
        let held = if order.len() < OPENING_HAND {
            order.len() as int
        } else {
            OPENING_HAND as int
        };
        assert(order =~= order.take(held) + order.skip(held));
        lemma_multiset_commutative(order.take(held), order.skip(held));
        broadcast use vstd::multiset::group_multiset_axioms;

        lemma_known_count(order.take(held), card);
    }
}

// Spec: DECK-2.1
// Why: each player is dealt from their own deck.
pub proof fn deck_2_1()
    ensures DECK_2_1(),
{
    assert forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        total(a) <= MOST_CARDS && total(b) <= MOST_CARDS implies {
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
    } by {
        lemma_dealt(a, seed, (2 * g) as u64);
        lemma_dealt(b, seed, (2 * g + 1) as u64);
        assert(g % 2 == 0 || g % 2 == 1);
    }
}

// ---- Turns. ----

// Spec: GAME-1.1
// Why: only the pass that ends a turn hands over.
pub proof fn game_1_1()
    ensures GAME_1_1(),
{
}

// Spec: GAME-1.2
// Why: a turn begun by a pass is numbered one more, and its upkeep draws.
pub proof fn game_1_2()
    ensures GAME_1_2(),
{
}

// Spec: GAME-1.3
// Why: in turn one the draw phase takes nothing, and no other move draws.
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
// Why: a card file's abilities tap, and its games start in the upkeep.
proof fn lemma_opening_playable(text: Seq<u8>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat)
    requires
        catalog(text) is Some,
    ensures
        playable(opening(catalog(text)->0, a, b, seed, g)),
{
    lemma_abilities_tap(text);
}

// Spec: GAME-3.1
// Why: a card file gives abilities that only tap.
proof fn lemma_abilities_tap(text: Seq<u8>)
    requires
        catalog(text) is Some,
    ensures
        every_ability_taps(catalog(text)->0),
{
    let cards = catalog(text)->0;
    let loaded = load(split(text, 10u8).drop_first())->0;
    assert forall|c: int, k: int| 0 <= c < cards.len() && 0 <= k < 5 implies (
    #[trigger] cards[c].mana.at(k) matches Some(cost) ==> taps_in(cost) > 0) by {
        assert(cards[c] == face(loaded[c]));
        lemma_tapping_cost();
    }
}

// Spec: GAME-3.1
// Why: the program's strategies are strategies of the layer.
pub proof fn game_3_1()
    ensures GAME_3_1(),
{
    assert forall|s: State| playable(s) implies reaches::<Magic, Greedy, Greedy>(
        s,
        Greedy,
        Greedy,
        #[trigger] reported(s),
    ) by {
        lemma_reaches_winner::<Magic, Greedy, Greedy>(s, Greedy, Greedy);
    }
    assert forall|text: Seq<u8>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        catalog(text) is Some implies playable(
        #[trigger] opening(catalog(text)->0, a, b, seed, g),
    ) by {
        lemma_opening_playable(text, a, b, seed, g);
    }
}

// Spec: GAME-3.2
// Why: a move has one result.
pub proof fn game_3_2<A: Strategy<Magic>, B: Strategy<Magic>>()
    ensures GAME_3_2::<A, B>(),
{
    assert forall|s: State, a: A, b: B, x: Side, y: Side|
        playable(s) && #[trigger] reaches::<Magic, A, B>(s, a, b, x) && #[trigger] reaches::<
            Magic,
            A,
            B,
        >(s, a, b, y) implies x == y by {
        let m = choose|moves: nat| #[trigger]
            played::<Magic, A, B>(Step::Next(s), a, b, moves) == Step::<State>::Won(x);
        let n = choose|moves: nat| #[trigger]
            played::<Magic, A, B>(Step::Next(s), a, b, moves) == Step::<State>::Won(y);
        lemma_only_winner::<Magic, A, B>(s, a, b, x, m);
        lemma_only_winner::<Magic, A, B>(s, a, b, y, n);
    }
}

// ---- Turn games, and this one. ----

// Spec: PLAY-1.1
// Why: a strategy comes with a proof that its choice is legal.
pub proof fn play_1_1<G: Game, A: Strategy<G>, B: Strategy<G>>()
    ensures PLAY_1_1::<G, A, B>(),
{
    assert forall|s: G::Model, a: A, b: B| G::inv(s) implies #[trigger] steps_legally::<G, A, B>(
        s,
        a,
        b,
    ) by {
        lemma_move_lowers::<G, A, B>(s, a, b);
        reveal_with_fuel(played, 2);
        let m = chosen::<G, A, B>(s, a, b);
        assert(played::<G, A, B>(Step::Next(s), a, b, 1) == G::after(s, m));
    }
}

// Spec: PLAY-2.1
// Why: it is what the layer asked of the rules.
pub proof fn play_2_1()
    ensures PLAY_2_1(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> count(t) < count(s) && playable(t)) by {
        lemma_move_counts(s, m);
    }
}

// Spec: PLAY-2.2
// Why: the count runs out.
pub proof fn play_2_2<A: Strategy<Magic>, B: Strategy<Magic>>()
    ensures PLAY_2_2::<A, B>(),
{
    assert forall|s: State, a: A, b: B| playable(s) implies reaches::<Magic, A, B>(
        s,
        a,
        b,
        #[trigger] winner::<Magic, A, B>(s, a, b),
    ) by {
        lemma_reaches_winner::<Magic, A, B>(s, a, b);
    }
}

// Spec: PLAY-3.1
// Why: a view holds a library's size only, and nothing of the other hand.
pub proof fn play_3_1()
    ensures PLAY_3_1(),
{
    broadcast use group_to_multiset_ensures;

    assert forall|s: State, mine: Seq<nat>, theirs: Seq<nat>, hand: Seq<HandCard<nat>>|
        mine.to_multiset() == s.me.library.to_multiset() && theirs.to_multiset()
            == s.them.library.to_multiset() && hand.len() == s.them.hand.len() implies {
        let t = #[trigger] unseen(s, mine, theirs, hand);
        &&& view(t) == view(s)
        &&& forall|m: Move| #[trigger] legal(t, m) == legal(s, m)
    } by {
        let t = unseen(s, mine, theirs, hand);
        assert(mine.len() == mine.to_multiset().len());
        assert(theirs.len() == theirs.to_multiset().len());
        assert(s.me.library.len() == s.me.library.to_multiset().len());
        assert(s.them.library.len() == s.them.library.to_multiset().len());
        assert(unknown(hand) =~= unknown(s.them.hand));
    }
}

// Spec: PLAY-3.2
// Why: the choice is made from the view, which is what the two agree on.
pub proof fn play_3_2()
    ensures PLAY_3_2(),
{
    assert forall|s: State, t: State| #[trigger] agree(s, t) implies choice(view(s)) == choice(
        view(t),
    ) by {
        assert(unknown(s.them.hand) =~= unknown(t.them.hand));
        assert(view(s) == view(t));
    }
}

// ---- Mana. ----

// Spec: MANA-1.1
// Why: a legal spend totals what is asked.
pub proof fn mana_1_1()
    ensures MANA_1_1(),
{
    assert forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) implies (#[trigger] apply(
        s,
        Move::Cast(card, spend),
    ) matches Step::Next(t) && mana_total(t.me.pool) + s.cards[card as int].cost.total()
        == mana_total(s.me.pool)) by {
        lemma_casting_cost(s.cards[card as int]);
        assert(spend.at(0) <= s.me.pool.at(0) && spend.at(1) <= s.me.pool.at(1));
        assert(spend.at(2) <= s.me.pool.at(2) && spend.at(3) <= s.me.pool.at(3));
        assert(spend.at(4) <= s.me.pool.at(4));
    }
}

// Spec: MANA-1.2
// Why: a legal spend covers each letter with its colour.
pub proof fn mana_1_2()
    ensures MANA_1_2(),
{
    assert forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) implies (#[trigger] apply(
        s,
        Move::Cast(card, spend),
    ) matches Step::Next(t) && forall|k: int|
        0 <= k < 5 ==> s.cards[card as int].cost.pips.at(k) + #[trigger] t.me.pool.at(k)
            <= s.me.pool.at(k)) by {
        lemma_casting_cost(s.cards[card as int]);
        let t = apply(s, Move::Cast(card, spend))->Next_0;
        assert forall|k: int| 0 <= k < 5 implies s.cards[card as int].cost.pips.at(k)
            + #[trigger] t.me.pool.at(k) <= s.me.pool.at(k) by {
            assert(spend.at(k) <= s.me.pool.at(k));
        }
    }
}

// Spec: MANA-1.3
// Why: from an empty pool the strategy's plan is what gets cast.
pub proof fn mana_1_3()
    ensures MANA_1_3(),
{
    assert forall|s: State|
        playable(s) && s.phase is SecondMain && s.me.pool == no_mana() && !(choice(
            view(s),
        ) is PlayLand) implies #[trigger] cast_by(s) == walk(
            s.cards, untapped_lands(s.cards, s.me.battlefield), no_mana(),
            candidates(s.cards, s.me.hand), Seq::empty(),
        ) by {
        lemma_casts_plan(s);
    }
}

// Spec: MANA-2.1
// Why: a cast takes what is spent and adds a creature.
pub proof fn mana_2_1()
    ensures MANA_2_1(),
{
    assert forall|s: State, card: nat, spend: Five<nat>|
        legal(s, Move::Cast(card, spend)) implies (#[trigger] apply(
        s,
        Move::Cast(card, spend),
    ) matches Step::Next(t) && (forall|k: int|
        0 <= k < 5 ==> #[trigger] t.me.pool.at(k) + spend.at(k) == s.me.pool.at(k))
        && t.me.battlefield == s.me.battlefield.push(arriving(card)) && t.them == s.them) by {
        lemma_casting_cost(s.cards[card as int]);
        let t = apply(s, Move::Cast(card, spend))->Next_0;
        assert forall|k: int| 0 <= k < 5 implies #[trigger] t.me.pool.at(k) + spend.at(k)
            == s.me.pool.at(k) by {
            assert(spend.at(k) <= s.me.pool.at(k));
        }
    }
}

// Spec: MANA-3.1
// Why: only a pass changes the phase, and entering one empties the pools.
pub proof fn mana_3_1()
    ensures MANA_3_1(),
{
}

// Spec: MANA-4.1
// Why: activating is paying and then adding one mana.
pub proof fn mana_4_1()
    ensures MANA_4_1(),
{
    assert forall|s: State, place: nat, colour: nat, spend: Five<nat>| #[trigger]
        legal(s, Move::Activate(place, colour, spend)) implies {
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
    } by {
        let cost = ability(s, place as int, colour as int)->0;
        let t = apply(s, Move::Activate(place, colour, spend))->Next_0;
        assert(spend.at(0) <= s.me.pool.at(0) && spend.at(1) <= s.me.pool.at(1));
        assert(spend.at(2) <= s.me.pool.at(2) && spend.at(3) <= s.me.pool.at(3));
        assert(spend.at(4) <= s.me.pool.at(4));
        assert(t.me.pool =~= five(
            |k: int|
                (s.me.pool.at(k) - spend.at(k) + if k == colour {
                    1int
                } else {
                    0
                }) as nat,
        ));
    }
    assert forall|s: State, m: Move| legal(s, m) && !(m is Activate) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.me.pool == no_mana() || forall|k: int|
        0 <= k < 5 ==> #[trigger] t.me.pool.at(k) <= s.me.pool.at(k)) by {
        if let Move::Cast(card, spend) = m {
            lemma_casting_cost(s.cards[card as int]);
            let t = apply(s, m)->Next_0;
            assert forall|k: int| 0 <= k < 5 implies #[trigger] t.me.pool.at(k) <= s.me.pool.at(
                k,
            ) by {
                assert(spend.at(k) <= s.me.pool.at(k));
            }
        }
    }
}

// ---- What a turn may do. ----

// Spec: TURN-1.1
// Why: only a new turn is numbered anew.
pub proof fn turn_1_1()
    ensures TURN_1_1(),
{
}

// Spec: TURN-2.1
// Why: combat lowers a life total and nothing else writes one.
pub proof fn turn_2_1()
    ensures TURN_2_1(),
{
}

// Spec: TURN-3.1
// Why: a play or a cast takes a card from the hand, and nothing adds one.
pub proof fn turn_3_1()
    ensures TURN_3_1(),
{
    assert forall|s: State, m: Move| legal(s, m) && !(m is Pass) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) && t.me.hand.to_multiset().subset_of(s.me.hand.to_multiset())
        && t.them.hand == s.them.hand) by {
        broadcast use vstd::multiset::group_multiset_axioms;

        match m {
            Move::PlayLand(card) => lemma_without(s.me.hand, card),
            Move::Cast(card, spend) => lemma_without(s.me.hand, card),
            _ => {},
        }
    }
}

// Spec: TURN-4.1
// Why: the allowance is part of what makes a land play legal.
pub proof fn turn_4_1()
    ensures TURN_4_1(),
{
}

// Spec: TURN-5.1
// Why: a card file's abilities tap.
pub proof fn turn_5_1()
    ensures TURN_5_1(),
{
    assert forall|text: Seq<u8>, s: State, m: Move|
        #![trigger catalog(text), legal(s, m)]
        catalog(text) == Some(s.cards) && legal(s, m) && !(m is Pass) implies (
    apply(s, m) matches Step::Next(t) && (t.me.hand.len() + 1 == s.me.hand.len() || (
    exists|place: int|
        #[trigger] untapped_at(s, place) && t.me.battlefield == s.me.battlefield.update(
            place,
            Permanent { tapped: true, ..s.me.battlefield[place] },
        )))) by {
        match m {
            Move::PlayLand(card) => lemma_without(s.me.hand, card),
            Move::Cast(card, spend) => lemma_without(s.me.hand, card),
            Move::Activate(place, colour, spend) => {
                lemma_abilities_tap(text);
                let card = s.me.battlefield[place as int].card;
                let cost = ability(s, place as int, colour as int)->0;
                assert(s.cards[card as int].mana.at(colour as int) == Some(cost));
                assert(untapped_at(s, place as int));
            },
            Move::Pass => {},
        }
    }
}

// Spec: TURN-6.1
// Why: holding the card is part of what makes a play legal.
pub proof fn turn_6_1()
    ensures TURN_6_1(),
{
}

// Spec: TURN-6.2
// Why: a pool that covers a cost has a way of paying it.
pub proof fn turn_6_2()
    ensures TURN_6_2(),
{
    assert forall|s: State, card: nat|
        main_phase(s.phase) && #[trigger] holds(s, card, false) implies {
        let cost = s.cards[card as int].cost;
        &&& forall|spend: Five<nat>|
            #[trigger] legal(s, Move::Cast(card, spend)) <==> pays_mana(s.me.pool, spend, cost)
        &&& (exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend))) <==> {
            &&& cost.total() <= mana_total(s.me.pool)
            &&& forall|k: int| 0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= s.me.pool.at(k)
        }
    } by {
        let cost = s.cards[card as int].cost;
        let pool = s.me.pool;
        lemma_casting_cost(s.cards[card as int]);
        assert forall|spend: Five<nat>| #[trigger]
            legal(s, Move::Cast(card, spend)) <==> pays_mana(pool, spend, cost) by {}
        if exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend)) {
            let spend = choose|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend));
            assert(spend.at(0) <= pool.at(0) && spend.at(1) <= pool.at(1));
            assert(spend.at(2) <= pool.at(2) && spend.at(3) <= pool.at(3));
            assert(spend.at(4) <= pool.at(4));
            assert forall|k: int| 0 <= k < 5 implies #[trigger] cost.pips.at(k) <= pool.at(k) by {
                assert(spend.at(k) <= pool.at(k));
            }
        }
        if cost.total() <= mana_total(pool) && forall|k: int|
            0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= pool.at(k) {
            assert(cost.pips.at(0) <= pool.at(0) && cost.pips.at(1) <= pool.at(1));
            assert(cost.pips.at(2) <= pool.at(2) && cost.pips.at(3) <= pool.at(3));
            assert(cost.pips.at(4) <= pool.at(4));
            assert(rest(cost, pool).total() == 0);
            lemma_spending(pool, cost);
            assert(legal(s, Move::Cast(card, spending(pool, cost))));
        }
    }
}

// Spec: TURN-7.1
// Why: a pass goes to the next phase, and nothing is done in the untap phase.
pub proof fn turn_7_1()
    ensures TURN_7_1(),
{
}

// Spec: TURN-7.2
// Why: the phase is part of what makes these moves legal.
pub proof fn turn_7_2()
    ensures TURN_7_2(),
{
}

// Spec: TURN-7.3
// Why: combat taps exactly what attacks.
pub proof fn turn_7_3()
    ensures TURN_7_3(),
{
}

// ---- Sampling. ----

// Spec: SAMPLE-1.1
// Why: a run is its games in order.
proof fn lemma_run(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat)
    ensures
        run(cards, a, b, seed, games).len() == games,
        forall|g: int|
            0 <= g < games ==> #[trigger] run(cards, a, b, seed, games)[g] == game(
                cards,
                a,
                b,
                seed,
                g as nat,
            ),
    decreases games,
{
    // Which side won a game does not matter here.
    hide(game);
    if games > 0 {
        lemma_run(cards, a, b, seed, (games - 1) as nat);
    }
}

// Spec: SAMPLE-1.1
// Why: however long the run, entry `g` is game `g`.
pub proof fn sample_1_1()
    ensures SAMPLE_1_1(),
{
    assert forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat|
        {
            let winners = #[trigger] run(cards, a, b, seed, games);
            &&& winners.len() == games
            &&& forall|g: int|
                0 <= g < games ==> #[trigger] winners[g] == game(cards, a, b, seed, g as nat)
        } by {
        lemma_run(cards, a, b, seed, games);
    }
}

// Spec: SAMPLE-1.2
// Why: a sum can leave any one entry to the end.
proof fn lemma_remove_entry(entries: Seq<(Seq<u8>, nat)>, i: int)
    requires
        0 <= i < entries.len(),
    ensures
        size(entries) == size(entries.remove(i)) + entries[i].1,
        forall|name: Seq<u8>| #[trigger]
            copies(entries, name) == copies(entries.remove(i), name) + if entries[i].0 == name {
                entries[i].1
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
        assert forall|name: Seq<u8>| #[trigger]
            copies(entries, name) == copies(entries.remove(i), name) + if entries[i].0 == name {
                entries[i].1
            } else {
                0
            } by {
            assert(copies(entries.drop_last(), name) == copies(entries.drop_last().remove(i), name)
                + if entries[i].0 == name {
                entries[i].1
            } else {
                0
            });
        }
    }
}

// Spec: SAMPLE-1.2
// Why: the same entries in another order add up the same.
proof fn lemma_reordered_sums(x: Seq<(Seq<u8>, nat)>, y: Seq<(Seq<u8>, nat)>)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        size(x) == size(y),
        forall|name: Seq<u8>| #[trigger] copies(x, name) == copies(y, name),
    decreases x.len(),
{
    broadcast use group_to_multiset_ensures;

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
        assert forall|name: Seq<u8>| #[trigger] copies(x, name) == copies(y, name) by {
            assert(copies(x.drop_last(), name) == copies(y.remove(j), name));
        }
    }
}

// Spec: SAMPLE-1.2
// Why: whether entries make a deck does not depend on their order either.
proof fn lemma_reordered_valid(cards: Seq<Face>, x: Seq<(Seq<u8>, nat)>, y: Seq<(Seq<u8>, nat)>)
    requires
        x.to_multiset() == y.to_multiset(),
        valid(cards, x),
    ensures
        valid(cards, y),
{
    broadcast use group_to_multiset_ensures;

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
    assert forall|i: int| 0 <= i < y.len() implies exists|c: int|
        0 <= c < cards.len() && (#[trigger] cards[c]).name == (#[trigger] y[i]).0 by {
        assert(x.contains(y[i]));
        let a = x.index_of(y[i]);
        assert(x[a] == y[i]);
    }
}

// Spec: SAMPLE-1.2
// Why: a deck is how many copies it holds of each card.
pub proof fn sample_1_2()
    ensures SAMPLE_1_2(),
{
    assert forall|cards: Seq<Face>, x: Seq<(Seq<u8>, nat)>, y: Seq<(Seq<u8>, nat)>|
        #![trigger valid(cards, x), y.to_multiset()]
        x.to_multiset() == y.to_multiset() implies valid(cards, x) == valid(cards, y) && deck_of(
        cards,
        x,
    ) == deck_of(cards, y) by {
        if valid(cards, x) {
            lemma_reordered_valid(cards, x, y);
        }
        if valid(cards, y) {
            lemma_reordered_valid(cards, y, x);
        }
        lemma_reordered_sums(x, y);
        assert(deck_of(cards, x) =~= deck_of(cards, y));
    }
}

} // verus!
