//! Proofs of `statements.rs`, one `proof fn` for each statement.

#[cfg(verus_only)]
use crate::bounds::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::catalog::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::casting::*;
#[cfg(verus_only)]
use crate::counting::*;
#[cfg(verus_only)]
use crate::deck_list::*;
#[cfg(verus_only)]
use crate::event_proofs::*;
#[cfg(verus_only)]
use crate::events::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use crate::greedy::{lemma_first, lemma_least};
#[cfg(verus_only)]
use crate::holding::*;
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::legality::*;
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::owned::*;
#[cfg(verus_only)]
use crate::reorder::*;
#[cfg(verus_only)]
use crate::statements::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::proofs::*;
#[cfg(verus_only)]
use turn_game::spec::*;
#[cfg(verus_only)]
use turn_game::{Game, Side, Step, Strategy};
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_only)]
use seeded_shuffle::proofs::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
use vstd::prelude::*;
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



// ---- A card file's cards, and its games' openings. ----

// Spec: CARDS-1.1
// Why: a deck names each card of a file once.
pub proof fn lemma_names_distinct(doc: Toml)
    requires
        catalog(doc) is Some,
    ensures
        catalog(doc)->0.map_values(|c: Face| c.name).no_duplicates(),
{
    broadcast use group_to_multiset_ensures;

    let list = card_list(doc)->0;
    let read = all_read(list, |item: Toml| card_of(item))->0;
    let name = |c: Face| c.name;
    let cards = catalog(doc)->0;
    lemma_arranged(read, |c: Face| card_key(c));
    assert(ranked_by(|c: Face| card_key(c)) =~= before());
    let names = read.map_values(name);
    assert(cards.len() == cards.to_multiset().len());
    assert(read.len() == read.to_multiset().len());
    assert(read.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < read.len() && 0 <= j < read.len() && i != j implies read[i] != read[j] by {
            assert(names[i] != names[j]);
        }
    }
    read.lemma_multiset_has_no_duplicates();
    cards.lemma_multiset_has_no_duplicates_conv();
    assert forall|i: int, j: int|
        0 <= i < cards.len() && 0 <= j < cards.len() && i != j implies cards.map_values(name)[i]
        != cards.map_values(name)[j] by {
        assert(cards.to_multiset().count(cards[i]) > 0);
        assert(cards.to_multiset().count(cards[j]) > 0);
        let x = read.index_of(cards[i]);
        let y = read.index_of(cards[j]);
        assert(cards[i] != cards[j]);
        assert(names[x] != names[y]);
    }
}

// Spec: GAME-3.1
// Why: a card file gives abilities that tap or sacrifice, and lists that name
// one target.
pub proof fn lemma_cards_sound(doc: Toml)
    requires
        catalog(doc) is Some,
    ensures
        cards_sound(catalog(doc)->0),
{
    broadcast use group_to_multiset_ensures;

    let list = card_list(doc)->0;
    let read = all_read(list, |item: Toml| card_of(item))->0;
    let cards = catalog(doc)->0;
    lemma_arranged(read, |c: Face| card_key(c));
    assert(ranked_by(|c: Face| card_key(c)) =~= before());
    assert forall|c: int, a: int|
        0 <= c < cards.len() && 0 <= a < cards[c].abilities.len() implies {
        let ability = #[trigger] cards[c].abilities[a];
        &&& taps_in(ability.cost) > 0 || sacrifices_in(ability.cost) > 0
        &&& !two_targets(ability.effects)
        &&& !boosts_and_destroys(ability.effects)
    } by {
        assert(cards.to_multiset().count(cards[c]) > 0);
        let i = read.index_of(cards[c]);
        assert(card_of(list[i]) == Some(cards[c]));
        lemma_card_abilities(list[i], a);
    }
    assert forall|c: int| 0 <= c < cards.len() implies !two_targets(
        (#[trigger] cards[c]).effects,
    ) by {
        assert(cards.to_multiset().count(cards[c]) > 0);
        let i = read.index_of(cards[c]);
        assert(card_of(list[i]) == Some(cards[c]));
    }
    assert forall|c: int| 0 <= c < cards.len() implies !boosts_and_destroys(
        (#[trigger] cards[c]).effects,
    ) by {
        assert(cards.to_multiset().count(cards[c]) > 0);
        let i = read.index_of(cards[c]);
        assert(card_of(list[i]) == Some(cards[c]));
    }
}

// Spec: GAME-3.1
// Why: each ability read was asked to tap or sacrifice, and keeps its cost's
// parts when they are put in order.
proof fn lemma_card_abilities(v: Toml, a: int)
    requires
        card_of(v) matches Some(card) && 0 <= a < card.abilities.len(),
    ensures
        ({
            let ability = card_of(v)->0.abilities[a];
            &&& taps_in(ability.cost) > 0 || sacrifices_in(ability.cost) > 0
            &&& !two_targets(ability.effects)
            &&& !boosts_and_destroys(ability.effects)
        }),
{
    broadcast use group_to_multiset_ensures;

    let entries = v->Table_0;
    let kind = kind_of(field(entries, "type"@))->0;
    let t = table_of(v, keys_of(kind))->0;
    let card = card_of(v)->0;
    let given = field(t, "ability"@);
    assert(abilities_of(given) matches Some(abilities) && card.abilities == abilities);
    let l = given->0->List_0;
    let read = all_read(l, |item: Toml| ability_of(item))->0;
    lemma_arranged(read, |a: Ability| ability_key(a));
    assert(ranked_by(|a: Ability| ability_key(a)) =~= ability_order());
    assert(card.abilities.to_multiset().count(card.abilities[a]) > 0);
    let i = read.index_of(card.abilities[a]);
    assert(ability_of(l[i]) == Some(card.abilities[a]));
    let table = table_of(l[i], seq!["cost"@, "effect"@])->0;
    let items = field(table, "cost"@)->0->List_0;
    let cost = all_read(items, |item: Toml| part_of(item))->0;
    let sorted = card.abilities[a].cost;
    assert(sorted == in_order(cost, part_order()));
    lemma_arranged(cost, |p: Part| part_key(p));
    assert(ranked_by(|p: Part| part_key(p)) =~= part_order());
    let part = if cost.contains(Part::Tap) {
        Part::Tap
    } else {
        Part::Sacrifice
    };
    assert(cost.to_multiset().count(part) > 0);
    assert(sorted.contains(part));
    lemma_part_counted(sorted, part);
}

// Spec: GAME-3.1
// Why: a part that is there is counted.
proof fn lemma_part_counted(cost: Seq<Part>, part: Part)
    requires
        cost.contains(part),
    ensures
        part == Part::Tap ==> taps_in(cost) > 0,
        part == Part::Sacrifice ==> sacrifices_in(cost) > 0,
    decreases cost.len(),
{
    if cost.last() != part {
        let i = choose|i: int| 0 <= i < cost.len() && cost[i] == part;
        assert(cost.drop_last()[i] == part);
        lemma_part_counted(cost.drop_last(), part);
    }
}

// Spec: GAME-3.1
// Why: a game starts with every card in a hand or a library, and nothing used.
pub proof fn lemma_opening(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat)
    requires
        cards_sound(cards),
        card_order(a).len() <= MOST_CARDS,
        card_order(b).len() <= MOST_CARDS,
        forall|i: int| 0 <= i < card_order(a).len() ==> #[trigger] card_order(a)[i] < cards.len(),
        forall|i: int| 0 <= i < card_order(b).len() ==> #[trigger] card_order(b)[i] < cards.len(),
    ensures
        playable(opening(cards, a, b, seed, g)),
        bounded(opening(cards, a, b, seed, g)),
{
    let n = cards.len();
    let under = |c: nat| c < n;
    let first = (2 * g) as u64;
    let second = (2 * g + 1) as u64;
    lemma_shuffled_all(card_order(a), under, seed, first);
    lemma_shuffled_all(card_order(b), under, seed, second);
    let s = opening(cards, a, b, seed, g);
    assert(numbers(s.a.battlefield) + numbers(s.b.battlefield) =~= Seq::empty());
    assert(s.stack.map_values(spell_one()) =~= Seq::empty());
    assert(s.stack.map_values(spell_of(turn_game::Side::A)) =~= Seq::empty());
    assert(s.stack.map_values(spell_of(turn_game::Side::B)) =~= Seq::empty());
    assert(s.a.battlefield.map_values(tapped_one()) =~= Seq::empty());
    assert(s.b.battlefield.map_values(tapped_one()) =~= Seq::empty());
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
// Why: a card is read only if it is well named, and names are kept apart.
pub proof fn cards_1_1()
    ensures CARDS_1_1(),
{
    broadcast use group_to_multiset_ensures;

    assert forall|doc: Toml| #[trigger] catalog(doc) is Some implies {
        let cards = catalog(doc)->0;
        &&& forall|c: int| 0 <= c < cards.len() ==> (#[trigger] cards[c]).name.len() > 0
        &&& forall|c: int, d: int|
            0 <= c < d < cards.len() ==> (#[trigger] cards[c]).name != (#[trigger] cards[d]).name
    } by {
        lemma_names_distinct(doc);
        let list = card_list(doc)->0;
        let read = all_read(list, |item: Toml| card_of(item))->0;
        let cards = catalog(doc)->0;
        lemma_arranged(read, |c: Face| card_key(c));
        assert(ranked_by(|c: Face| card_key(c)) =~= before());
        let names = cards.map_values(|c: Face| c.name);
        assert forall|c: int| 0 <= c < cards.len() implies (#[trigger] cards[c]).name.len() > 0 by {
            assert(cards.to_multiset().count(cards[c]) > 0);
            let i = read.index_of(cards[c]);
            assert(card_of(list[i]) == Some(cards[c]));
        }
        assert forall|c: int, d: int| 0 <= c < d < cards.len() implies (#[trigger] cards[c]).name
            != (#[trigger] cards[d]).name by {
            assert(names[c] != names[d]);
        }
    }
}

// Spec: CARDS-2.1
// Why: proved in `reorder.rs`.
pub proof fn cards_2_1()
    ensures CARDS_2_1(),
{
    lemma_file_moved();
}

// Spec: CARDS-3.1
// Why: the number ends where the letters begin.
proof fn lemma_digits_then_letters(number: Seq<char>, letters: Seq<char>)
    requires
        number.all(|c: char| is_digit(c)),
        letters.all(|c: char| is_letter(c)),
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
// Why: a cost and a list of colours are read through how many of each letter
// there are.
pub proof fn cards_3_1()
    ensures CARDS_3_1(),
{
    broadcast use group_to_multiset_ensures;

    assert forall|number: Seq<char>, x: Seq<char>, y: Seq<char>|
        #![trigger number + x, number + y]
        number.all(|c: char| is_digit(c)) && x.all(|c: char| is_letter(c))
            && x.to_multiset() == y.to_multiset() implies {
        &&& cost_of(number + x) == cost_of(number + y)
        &&& colours(x) == colours(y)
        &&& counted(x) == counted(y)
        &&& x.len() == y.len()
    } by {
        assert(x.len() == x.to_multiset().len());
        assert(y.len() == y.to_multiset().len());
        assert forall|i: int| 0 <= i < y.len() implies is_letter(#[trigger] y[i]) by {
            assert(y.to_multiset().count(y[i]) > 0);
            assert(x.contains(y[i]));
        }
        assert(y.all(|c: char| is_letter(c)));
        lemma_digits_then_letters(number, x);
        lemma_digits_then_letters(number, y);
        let n = number.len() as int;
        assert((number + x).take(n) =~= number && (number + x).skip(n) =~= x);
        assert((number + y).take(n) =~= number && (number + y).skip(n) =~= y);
        assert(counted(x) =~= counted(y));
        assert(five(|k: int| x.to_multiset().count(letter(k)) > 0) =~= five(
            |k: int| y.to_multiset().count(letter(k)) > 0,
        ));
    }
}

// ---- Decks and draws. ----

// Spec: DECK-1.1
// Why: the draw takes the front card.
pub proof fn deck_1_1()
    ensures DECK_1_1(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    assert forall|p: Player, card: nat| p.library.len() > 0 implies #[trigger] draw(
        p,
    ).library.to_multiset().count(card) + if card == p.library[0] {
        1nat
    } else {
        0
    } == p.library.to_multiset().count(card) by {
        assert(p.library.drop_first() =~= p.library.remove(0));
        assert(p.library.to_multiset().count(p.library[0]) > 0);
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
        &&& s.turn == 1 && s.active == if g % 2 == 0 { Side::A } else { Side::B }
        &&& exact_deal(s.a, seed, (2 * g) as u64)
        &&& exact_deal(s.b, seed, (2 * g + 1) as u64)
        &&& whole_deck(s.a) && whole_deck(s.b)
        &&& s.a.deck == a && s.b.deck == b
    } by {
        lemma_dealt(a, seed, (2 * g) as u64);
        lemma_dealt(b, seed, (2 * g + 1) as u64);
    }
}

// Spec: DECK-3.1
// Why: at the start every card is in a hand or a library; `owned.rs` follows
// each move.
pub proof fn deck_3_1()
    ensures DECK_3_1(),
{
    assert forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        total(a) <= MOST_CARDS && total(b) <= MOST_CARDS implies all_owned(
        #[trigger] opening(cards, a, b, seed, g),
    ) by {
        deck_2_1();
        broadcast use group_to_multiset_ensures;

        let s = opening(cards, a, b, seed, g);
        assert forall|side: Side, card: nat| card < s.player(side).deck.len() implies #[trigger] owned(
            s,
            side,
            card,
        ) == s.player(side).deck[card as int] by {
            reveal(Seq::filter);
            let p = s.player(side);
            assert(whole_deck(p));
            assert(spells(s.stack, side, card) == 0);
            assert(p.battlefield.map_values(|x: Permanent<nat>| x.card) =~= Seq::empty());
            assert(p.graveyard.to_multiset().count(card) == 0);
        }
    }
    assert forall|s: State, m: Move| playable(s) && all_owned(s) && legal(s, m) implies (
    #[trigger] apply(s, m) matches Step::Next(t) ==> all_owned(t) && t.a.deck == s.a.deck
        && t.b.deck == s.b.deck) by {
        lemma_keeps_cards(s, m);
    }
}

// ---- Turns. ----

// Spec: GAME-1.3
// Why: the draw step of turn one takes nothing, and no other move draws.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn game_1_3()
    ensures GAME_1_3(),
{
    hide(apply);
    assert forall|s: State, m: Move|
        playable(s) && s.turn == 1 && legal(s, m) && !ends_turn(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.a.library == s.a.library && t.b.library == s.b.library) by {
        lemma_libraries_kept(s, m);
    }
}

// Spec: GAME-1.3
// Why: each move of the first turn leaves both libraries alone.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_libraries_kept(s: State, m: Move)
    requires
        playable(s),
        s.turn == 1,
        legal(s, m),
        !ends_turn(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> t.a.library == s.a.library && t.b.library
            == s.b.library,
{
    hide(resolve);
    if resolves(s, m) {
        lemma_resolve_keeps(s);
    }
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
// Why: a deck lists as many cards as it counts, all of them cards of the file.
proof fn lemma_ordered(deck: Seq<nat>)
    ensures
        card_order(deck).len() == total(deck),
        forall|i: int| 0 <= i < card_order(deck).len() ==> #[trigger] card_order(deck)[i] < deck.len(),
{
    broadcast use group_to_multiset_ensures;

    let runs = Seq::new(deck.len(), |c: int| (c as nat, deck[c]));
    lemma_listing_len(runs);
    assert(runs.map_values(|run: (nat, nat)| run.1) =~= deck);
    assert(runs.take(deck.len() as int) =~= runs);
    assert forall|i: int| 0 <= i < card_order(deck).len() implies #[trigger] card_order(deck)[i]
        < deck.len() by {
        let card = card_order(deck)[i];
        lemma_listed(deck, deck.len() as int, card);
        assert(card_order(deck).to_multiset().count(card) > 0);
    }
}

// Spec: GAME-3.1
// Why: the program's strategies are strategies of the layer.
pub proof fn game_3_1()
    ensures GAME_3_1(),
{
    let player = Greedy::holding_nothing();
    assert forall|s: State| playable(s) implies reaches::<Magic, Greedy, Greedy>(
        s,
        Greedy::holding_nothing(),
        Greedy::holding_nothing(),
        #[trigger] reported(s),
    ) by {
        lemma_reaches_winner::<Magic, Greedy, Greedy>(s, player, player);
    }
    assert forall|doc: Toml, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        catalog(doc) matches Some(cards) && a.len() == cards.len() && b.len() == cards.len()
            && total(a) <= MOST_CARDS && total(b) <= MOST_CARDS implies playable(
        #[trigger] opening(catalog(doc)->0, a, b, seed, g),
    ) by {
        lemma_cards_sound(doc);
        lemma_ordered(a);
        lemma_ordered(b);
        lemma_opening(catalog(doc)->0, a, b, seed, g);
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
// Why: the count runs down, and the invariant is kept.
pub proof fn play_2_1()
    ensures PLAY_2_1(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> lower(count(t), count(s)) && playable(t)) by {
        lemma_move_counts(s, m);
        lemma_keeps_playable(s, m);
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
        mine.to_multiset() == s.player(s.actor()).library.to_multiset() && theirs.to_multiset()
            == s.player(s.actor().spec_other()).library.to_multiset() && hand.len() == s.player(
            s.actor().spec_other(),
        ).hand.len() implies {
        let t = #[trigger] unseen(s, mine, theirs, hand);
        &&& view(t) == view(s)
        &&& forall|m: Move| #[trigger] legal(t, m) == legal(s, m)
    } by {
        let t = unseen(s, mine, theirs, hand);
        let me = s.actor();
        assert(mine.len() == mine.to_multiset().len());
        assert(theirs.len() == theirs.to_multiset().len());
        assert(s.player(me).library.len() == s.player(me).library.to_multiset().len());
        assert(s.player(me.spec_other()).library.len() == s.player(
            me.spec_other(),
        ).library.to_multiset().len());
        assert(unknown(hand) =~= unknown(s.player(me.spec_other()).hand));
    }
}

// Spec: PLAY-3.2
// Why: the choice is made from the view, which is what the two agree on.
pub proof fn play_3_2()
    ensures PLAY_3_2(),
{
    assert forall|held: ManaCost, s: State, t: State| #[trigger] agree(s, t) implies #[trigger] choice(
        held,
        view(s),
    ) == choice(held, view(t)) by {
        let other = s.actor().spec_other();
        assert(unknown(s.player(other).hand) =~= unknown(t.player(other).hand));
        assert(view(s) == view(t));
    }
}

// ---- Mana. ----

// Spec: MANA-1.1
// Why: a legal spend totals what is asked.
pub proof fn mana_1_1()
    ensures MANA_1_1(),
{
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies (#[trigger] effect_of_move(
        s,
        Move::Cast(card, spend, target),
    ) is Next) by {}
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies forall|k: int|
        0 <= k < 5 ==> #[trigger] spend.at(k) <= s.player(s.actor()).pool.at(k) by {}
}

// Spec: MANA-1.2
// Why: a legal spend covers each letter with its colour.
pub proof fn mana_1_2()
    ensures MANA_1_2(),
{
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies (#[trigger] effect_of_move(
        s,
        Move::Cast(card, spend, target),
    ) is Next) by {}
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies forall|k: int|
        0 <= k < 5 ==> #[trigger] spend.at(k) <= s.player(s.actor()).pool.at(k) by {}
}

// Spec: MANA-2.1
// Why: a cast takes what is spent and moves a card only.
pub proof fn mana_2_1()
    ensures MANA_2_1(),
{
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies (#[trigger] effect_of_move(
        s,
        Move::Cast(card, spend, target),
    ) is Next) by {}
    assert forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) implies forall|k: int|
        0 <= k < 5 ==> #[trigger] spend.at(k) <= s.player(s.actor()).pool.at(k) by {}
}

// Spec: MANA-1.3
// Why: `casting.rs` follows the strategy's moves from an empty pool.
pub proof fn mana_1_3()
    ensures MANA_1_3(),
{
    assert forall|held: ManaCost, s: State|
        playable(s) && chooser(s) is None && s.priority == Some(s.active) && s.phase is SecondMain
            && s.stack.len() == 0 && s.player(s.active).pool == no_mana() implies #[trigger] cast_by(
        held,
        s,
    ) == walk(held, view(s), candidates(view(s)), Seq::empty()) by {
        lemma_casts_plan(held, s);
    }
}

// Spec: MANA-3.1
// Why: entering a step empties the pools, and only that changes the step.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn mana_3_1()
    ensures MANA_3_1(),
{
    hide(resolve);
    assert forall|s: State, m: Move| legal(s, m) && resolves(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.phase == s.phase) by {
        lemma_resolve_keeps(s);
    }
}

// Spec: TURN-4.1
// Why: the allowance is part of what makes a land play legal.
pub proof fn turn_4_1()
    ensures TURN_4_1(),
{
}

// Spec: TURN-6.1
// Why: holding the card is part of what makes a play legal.
pub proof fn turn_6_1()
    ensures TURN_6_1(),
{
}

// Spec: TURN-7.2
// Why: the step is part of what makes these moves legal.
pub proof fn turn_7_2()
    ensures TURN_7_2(),
{
}

// Spec: TURN-7.3
// Why: only an untapped creature had since the turn began may attack.
pub proof fn turn_7_3()
    ensures TURN_7_3(),
{
}

// Spec: KEY-1.11
// Why: the partner that let the first creature start is still able to join, so
// the declaration is not complete.
proof fn lemma_stranded(s: State, m: Move)
    requires
        m is Attack || m is Block,
        legal(s, m),
        numbered(s),
        ({
            let field = s.player(s.actor()).battlefield;
            let n = match m {
                Move::Attack(n) => n,
                Move::Block(n, _) => n,
                _ => 0,
            };
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion && !in_combat(field, i)
        }),
    ensures
        effect_of_move(s, m) matches Step::Next(t) && !legal(t, Move::Done),
{
    let side = s.actor();
    let field = s.player(side).battlefield;
    let n = match m {
        Move::Attack(n) => n,
        Move::Block(n, _) => n,
        _ => 0,
    };
    let i = find(field, n);
    lemma_find(field, n);
    assert(supported(s, field, i));
    let j = choose|j: int| 0 <= j < field.len() && j != i && can_join(s, #[trigger] field[j]);
    let t = effect_of_move(s, m)->Next_0;
    let after = t.player(side).battlefield;
    match m {
        Move::Block(blocker, a) => {
            let theirs = s.player(s.active).battlefield;
            lemma_find(theirs, a);
            lemma_find(s.a.battlefield, a);
            lemma_parts(s);
            let k = find(theirs, a);
            let q = Permanent { combat: Combat::Blocking { attacker: a, assigned: 0 }, ..field[i] };
            let u = s.with(side, Player { battlefield: field.update(i, q), ..s.player(side) });
            if side == Side::A {
                // The attacker is not among the blocker's side, before or after.
                if on_field(s.a.battlefield, a) {
                    let h = find(s.a.battlefield, a);
                    assert(numbers(s.a.battlefield)[h] == numbers(s.b.battlefield)[k]);
                    assert(false);
                }
                lemma_same_number(s.a.battlefield, i, q, a);
            }
            assert(after =~= field.update(i, q));
        },
        _ => {
            assert(after =~= field.update(i, declared_attacker(s.cards, field[i])));
        },
    }
    assert(after.len() == field.len());
    assert(after[j] == field[j]);
    assert(after[i].card == field[i].card);
    assert(!(after[i].combat is Idle));
    assert(!in_combat(after, i)) by {
        assert forall|k: int| 0 <= k < after.len() && k != i implies (#[trigger] after[k]).combat is Idle by {
            assert(after[k] == field[k]);
            assert(field[k].combat is Idle);
        }
    }
    assert(can_join(t, after[j])) by {
        let theirs = s.player(s.active).battlefield;
        let now = t.player(t.active).battlefield;
        if s.phase is DeclareBlockers {
            let k = choose|k: int| 0 <= k < theirs.len() && can_intercept(s.cards, field[j], #[trigger] theirs[k]);
            assert(can_intercept(t.cards, after[j], now[k]));
        }
    }
    assert(partner_available(t, after, i));
    assert(solo(t.cards, after, i));
    assert(!declaration_complete(t, after));
}

// Spec: KEY-1.11
// Why: the second attacker is the partner the first one requires.
proof fn lemma_first_attacker(s: State, i: int, j: int)
    requires
        s.priority is None && s.phase is DeclareAttackers && numbered(s) && s.actor() == s.active,
        0 <= i < s.player(s.actor()).battlefield.len(),
        0 <= j < s.player(s.actor()).battlefield.len(),
        i != j,
        may_attack(s.cards, s.player(s.actor()).battlefield[i]),
        may_attack(s.cards, s.player(s.actor()).battlefield[j]),
    ensures
        legal(s, Move::Attack(s.player(s.actor()).battlefield[i].number)),
{
    let field = s.player(s.actor()).battlefield;
    lemma_found(s, s.actor(), i);
    assert(can_join(s, field[j]));
}

// Spec: KEY-1.11
// Why: the second blocker is the partner the first one requires.
proof fn lemma_first_blocker(s: State, i: int, j: int, k: int, l: int)
    requires
        s.priority is None && s.phase is DeclareBlockers && numbered(s),
        s.actor() == s.active.spec_other(),
        0 <= i < s.player(s.actor()).battlefield.len(),
        0 <= j < s.player(s.actor()).battlefield.len(),
        i != j,
        0 <= k < s.player(s.active).battlefield.len(),
        s.player(s.active).battlefield[k].combat is Attacking,
        0 <= l < s.player(s.active).battlefield.len(),
        s.player(s.active).battlefield[l].combat is Attacking,
        may_block(s.cards, s.player(s.actor()).battlefield[i]),
        may_block(s.cards, s.player(s.actor()).battlefield[j]),
        can_intercept(s.cards, s.player(s.actor()).battlefield[i], s.player(s.active).battlefield[k]),
        can_intercept(s.cards, s.player(s.actor()).battlefield[j], s.player(s.active).battlefield[l]),
    ensures
        legal(s, Move::Block(s.player(s.actor()).battlefield[i].number,
            s.player(s.active).battlefield[k].number)),
{
    let field = s.player(s.actor()).battlefield;
    lemma_found(s, s.actor(), i);
    lemma_found(s, s.active, k);
    assert(can_join(s, field[j]));
}

// Spec: KEY-1.11
// Why: a move of a creature that needs a companion, or the end of a declaration,
// is legal only with a partner.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_companion_kept(s: State, m: Move)
    requires
        legal(s, m),
    ensures
        ({
            let field = s.player(s.actor()).battlefield;
            match m {
                Move::Attack(n) | Move::Block(n, _) => {
                    let i = find(field, n);
                    s.cards[field[i].card as int].keywords.needs_companion ==>
                        in_combat(field, i) || partner_available(s, field, i)
                },
                Move::Done => s.phase is DeclareAttackers || s.phase is DeclareBlockers ==>
                    declaration_complete(s, field),
                _ => true,
            }
        }),
{
}

// Spec: KEY-1.11
// Why: check distinct partners for both kinds of declaration.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_partnered()
    ensures KEY_1_11_partnered(),
{
    assert forall|s: State, m: Move| #[trigger] legal(s, m) implies {
        let field = s.player(s.actor()).battlefield;
        match m {
            Move::Attack(n) | Move::Block(n, _) => {
                let i = find(field, n);
                s.cards[field[i].card as int].keywords.needs_companion ==>
                    in_combat(field, i) || partner_available(s, field, i)
            },
            Move::Done => s.phase is DeclareAttackers || s.phase is DeclareBlockers ==>
                declaration_complete(s, field),
            _ => true,
        }
    } by {
        lemma_companion_kept(s, m);
    }
    assert forall|s: State, n: nat|
        #![trigger legal(s, Move::Attack(n))]
        legal(s, Move::Attack(n)) && numbered(s) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion && !in_combat(field, i)
        } implies (effect_of_move(s, Move::Attack(n)) matches Step::Next(t) && !legal(t, Move::Done)) by {
        lemma_stranded(s, Move::Attack(n));
    }
    assert forall|s: State, n: nat, a: nat|
        #![trigger legal(s, Move::Block(n, a))]
        legal(s, Move::Block(n, a)) && numbered(s) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion && !in_combat(field, i)
        } implies (effect_of_move(s, Move::Block(n, a)) matches Step::Next(t) && !legal(t, Move::Done)) by {
        lemma_stranded(s, Move::Block(n, a));
    }
}

// Spec: KEY-1.11
// Why: a partner to hand is what a first declaration asks for.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_attacker_offered()
    ensures KEY_1_11_attacker(),
{
    assert forall|s: State, i: int, j: int|
        #![trigger s.player(s.actor()).battlefield[i], s.player(s.actor()).battlefield[j]]
        {
            let field = s.player(s.actor()).battlefield;
            &&& s.priority is None && s.phase is DeclareAttackers && numbered(s) && s.actor() == s.active
            &&& 0 <= i < field.len() && 0 <= j < field.len() && i != j
            &&& may_attack(s.cards, field[i]) && may_attack(s.cards, field[j])
        } implies legal(s, Move::Attack(s.player(s.actor()).battlefield[i].number)) by {
        lemma_first_attacker(s, i, j);
    }
}

// Spec: KEY-1.11
// Why: the same for a first blocker.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_blocker_offered()
    ensures KEY_1_11_blocker(),
{
    assert forall|s: State, i: int, j: int, k: int, l: int|
        #![trigger s.player(s.actor()).battlefield[i], s.player(s.actor()).battlefield[j], s.player(s.active).battlefield[k], s.player(s.active).battlefield[l]]
        {
            let field = s.player(s.actor()).battlefield;
            let attackers = s.player(s.active).battlefield;
            let p = attackers[k];
            &&& s.priority is None && s.phase is DeclareBlockers && numbered(s)
            &&& s.actor() == s.active.spec_other()
            &&& 0 <= i < field.len() && 0 <= j < field.len() && i != j
            &&& 0 <= k < attackers.len() && p.combat is Attacking
            &&& 0 <= l < attackers.len() && attackers[l].combat is Attacking
            &&& fit_to_block(s.cards, field[i], p) && fit_to_block(s.cards, field[j], attackers[l])
        } implies legal(s, Move::Block(s.player(s.actor()).battlefield[i].number,
            s.player(s.active).battlefield[k].number)) by {
        lemma_first_blocker(s, i, j, k, l);
    }
}

// Spec: KEY-1.11
// Why: each part has its own proof, so that no one solver holds them all.
pub proof fn key_1_11()
    ensures KEY_1_11(),
{
    lemma_partnered();
    lemma_attacker_offered();
    lemma_blocker_offered();
}

// Spec: KEY-1.1
// Why: legal blocks check the abilities of the specific blocker and attacker.
pub proof fn key_1_1()
    ensures KEY_1_1(),
{
}

// Spec: KEY-1.2
// Why: the attacker's own card determines whether it has defender.
pub proof fn key_1_2()
    ensures KEY_1_2(),
{
}

// Spec: KEY-1.3
// Why: the declared attacker keeps its number, so it is found where it was.
proof fn lemma_tapped_attacker(s: State, number: nat)
    requires
        legal(s, Move::Attack(number)),
    ensures
        ({
            let field = s.player(s.actor()).battlefield;
            let i = find(field, number);
            effect_of_move(s, Move::Attack(number)) matches Step::Next(t) && {
                let after = t.player(s.actor()).battlefield;
                after[find(after, number)].tapped == !(s.cards[field[i].card as int].keywords.vigilance
                    || field[i].granted.vigilance)
            }
        }),
{
    let field = s.player(s.actor()).battlefield;
    let i = find(field, number);
    lemma_find(field, number);
    let after = field.update(i, declared_attacker(s.cards, field[i]));
    lemma_find(after, number);
    assert(after[i].number == number);
    assert(find(after, number) == i);
}

// Spec: KEY-1.3
// Why: look up the declared attacker in the battlefield that the move updates.
pub proof fn key_1_3()
    ensures KEY_1_3(),
{
    assert forall|s: State, number: nat|
        #[trigger] legal(s, Move::Attack(number)) implies {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, number);
            effect_of_move(s, Move::Attack(number)) matches Step::Next(t) && {
                let after = t.player(s.actor()).battlefield;
                after[find(after, number)].tapped == !(s.cards[field[i].card as int].keywords.vigilance
                    || field[i].granted.vigilance)
            }
        } by {
        lemma_tapped_attacker(s, number);
    }
}

// Spec: TURN-6.2
// Why: a pool that covers a cost has a way of paying it.
pub proof fn turn_6_2()
    ensures TURN_6_2(),
{
    assert forall|s: State, card: nat|
        s.priority is Some && !choosing(s) && own_main(s, s.actor()) && card < s.cards.len()
            && s.cards[card as int].kind is Creature && #[trigger] copies_in(
            s.player(s.actor()).hand,
            card,
        ) > 0 implies {
        let cost = s.cards[card as int].cost;
        &&& forall|spend: Five<nat>|
            #[trigger] legal(s, Move::Cast(card, spend, None)) <==> pays_mana(s.player(s.actor()).pool, spend, cost)
        &&& (exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend, None))) <==> {
            &&& cost.total() <= mana_total(s.player(s.actor()).pool)
            &&& forall|k: int| 0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= s.player(s.actor()).pool.at(k)
        }
    } by {
        let cost = s.cards[card as int].cost;
        let pool = s.player(s.actor()).pool;
        assert forall|spend: Five<nat>| #[trigger]
            legal(s, Move::Cast(card, spend, None)) <==> pays_mana(pool, spend, cost) by {}
        if exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend, None)) {
            let spend = choose|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend, None));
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
            assert(legal(s, Move::Cast(card, spending(pool, cost), None)));
        }
    }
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
proof fn lemma_remove_entry(entries: Seq<(Seq<char>, nat)>, i: int)
    requires
        0 <= i < entries.len(),
    ensures
        size(entries) == size(entries.remove(i)) + entries[i].1,
        forall|name: Seq<char>| #[trigger]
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
        assert forall|name: Seq<char>| #[trigger]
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
proof fn lemma_reordered_sums(x: Seq<(Seq<char>, nat)>, y: Seq<(Seq<char>, nat)>)
    requires
        x.to_multiset() == y.to_multiset(),
    ensures
        size(x) == size(y),
        forall|name: Seq<char>| #[trigger] copies(x, name) == copies(y, name),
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
        assert forall|name: Seq<char>| #[trigger] copies(x, name) == copies(y, name) by {
            assert(copies(x.drop_last(), name) == copies(y.remove(j), name));
        }
    }
}

// Spec: SAMPLE-1.2
// Why: whether entries make a deck does not depend on their order either.
proof fn lemma_reordered_valid(cards: Seq<Face>, x: Seq<(Seq<char>, nat)>, y: Seq<(Seq<char>, nat)>)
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
    assert forall|cards: Seq<Face>, x: Seq<(Seq<char>, nat)>, y: Seq<(Seq<char>, nat)>|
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

// ---- Holding back. ----

// Spec: HOLD-1.1
// Why: `holding.rs` follows each thing the strategy does with priority.
pub proof fn hold_1_1()
    ensures HOLD_1_1(),
{
    assert forall|held: ManaCost, s: State|
        playable(s) && s.priority is Some && #[trigger] can_hold(s, held) && (choice(
            held,
            view(s),
        ) is Cast || choice(held, view(s)) is Activate) implies (apply(
        s,
        choice(held, view(s)),
    ) matches Step::Next(t) ==> payable(sources(Sight { me: s.actor(), game: t }, None), rest(held, t.player(s.actor()).pool))) by {
        lemma_holds(s, held);
    }
}

// ---- Where a move leaves the turn. ----

// Spec: TURN-7.1
// Why: only the move that ends a turn begins another, and any other leaves the
// step or goes to the one that follows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_step(s: State, m: Move)
    requires
        legal(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> {
            &&& m is Attack ==> t.attacked
            &&& s.phase is DeclareAttackers && t.phase is DeclareAttackers && s.attacked
                ==> t.attacked
            &&& if ends_turn(s, m) {
                &&& t.turn == s.turn + 1 && t.active == s.active.spec_other() && t.phase is Upkeep
                &&& follows(s, t.phase)
            } else {
                &&& t.turn == s.turn && t.active == s.active
                &&& t.phase == s.phase || follows(s, t.phase)
            }
        },
{
    match m {
        Move::Discard(card) => {
            lemma_without(s.player(s.actor()).hand, card);
        },
        Move::Pass => {
            if s.passed && s.stack.len() == 0 {
                match s.phase {
                    Phase::DeclareBlockers | Phase::EarlyDamage => {
                        let u = enter_damage(s);
                        assert(damage_step(u).phase == u.phase);
                    },
                    _ => {},
                }
            } else if s.passed {
                lemma_resolve_keeps(s);
            }
        },
        _ => {},
    }
}

// Spec: GAME-1.1
// Why: only the move that ends a turn hands over.
pub proof fn game_1_1()
    ensures GAME_1_1(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.active == if ends_turn(s, m) {
        s.active.spec_other()
    } else {
        s.active
    }) by {
        lemma_step(s, m);
    }
}

// Spec: GAME-1.2
// Why: a new turn is numbered one more, and its upkeep draws.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn game_1_2()
    ensures GAME_1_2(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) && ends_turn(s, m) implies (
    #[trigger] apply(s, m) matches Step::Next(t) && t.turn > 1 && t.phase is Upkeep) by {
        lemma_step(s, m);
        assert(standing(s));
        let e = effect_of_move(s, m);
        assert(e matches Step::Next(u) && u.a.life == s.a.life && u.b.life == s.b.life) by {
            if m is Discard {
                lemma_without(s.player(s.actor()).hand, m->Discard_0);
            }
        }
    }
}

// Spec: TURN-1.1
// Why: only a new turn is numbered anew.
pub proof fn turn_1_1()
    ensures TURN_1_1(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.turn == s.turn + if ends_turn(s, m) {
        1nat
    } else {
        0
    }) by {
        lemma_step(s, m);
    }
}

// Spec: TURN-7.1
// Why: a turn's end untaps the next player's permanents.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn lemma_new_turn(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        ends_turn(s, m),
    ensures
        apply(s, m) matches Step::Next(t) && t.player(t.active).lands_played == 0 && forall|i: int|
            0 <= i < t.player(t.active).battlefield.len() ==> !(
            #[trigger] t.player(t.active).battlefield[i]).tapped && t.player(
                t.active,
            ).battlefield[i].since_turn_began,
{
    game_1_2();
    let u = effect_of_move(s, m)->Next_0;
    let t = apply(s, m)->Next_0;
    if m is Discard {
        lemma_without(s.player(s.actor()).hand, m->Discard_0);
    }
    let before = u.player(u.active);
    lemma_bury(u.cards, before);
    assert forall|i: int| 0 <= i < t.player(t.active).battlefield.len() implies !(
    #[trigger] t.player(t.active).battlefield[i]).tapped && t.player(
        t.active,
    ).battlefield[i].since_turn_began by {
        assert(before.battlefield.contains(bury(u.cards, before).battlefield[i]));
    }
}

// Spec: TURN-7.1
// Why: a pass goes to the next step, and nothing is done in untap or cleanup.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn turn_7_1()
    ensures TURN_7_1(),
{
    assert forall|s: State, m: Move| legal(s, m) implies (#[trigger] apply(s, m) matches Step::Next(
        t,
    ) ==> (m is Attack ==> t.attacked) && (s.phase is DeclareAttackers && t.phase is DeclareAttackers
        && s.attacked ==> t.attacked)) by {
        lemma_step(s, m);
    }
    assert forall|s: State, m: Move| legal(s, m) implies (#[trigger] apply(s, m) matches Step::Next(
        t,
    ) ==> t.phase == s.phase || follows(s, t.phase)) by {
        lemma_step(s, m);
    }
    assert forall|s: State, m: Move| playable(s) && legal(s, m) && ends_turn(s, m) implies (
    #[trigger] apply(s, m) matches Step::Next(t) && t.player(t.active).lands_played == 0
        && forall|i: int|
        0 <= i < t.player(t.active).battlefield.len() ==> !(
        #[trigger] t.player(t.active).battlefield[i]).tapped && t.player(
            t.active,
        ).battlefield[i].since_turn_began) by {
        lemma_new_turn(s, m);
    }
}

// ---- Combat. ----

// Spec: COMBAT-1.1
// Why: who blocks whom is part of what makes a block legal.
pub proof fn combat_1_1()
    ensures COMBAT_1_1(),
{
}

// Spec: COMBAT-3.1
// Why: whoever has priority, no creature is due to die.
pub proof fn combat_3_1()
    ensures COMBAT_3_1(),
{
    assert forall|s: State, side: Side, i: int|
        playable(s) && s.priority is Some && 0 <= i < s.player(side).battlefield.len() implies
            survives_damage(s.cards, #[trigger] s.player(side).battlefield[i]) by {
        assert(standing(s));
        assert(!dies(s.cards, s.player(side).battlefield[i]));
    }
}

// Spec: KEY-1.4
// Why: every combat damage calculation uses the power available in this step.
pub proof fn key_1_4()
    ensures KEY_1_4(),
{
    assert forall|s: State, i: int| 0 <= i < s.player(s.active).battlefield.len() implies {
        let p = #[trigger] s.player(s.active).battlefield[i];
        let blocking = s.player(s.active.spec_other()).battlefield;
        combat_damage(s).player(s.active).battlefield.contains(
            struck_attacker(s.phase, s.cards, blocking, p))
    } by {
        let after = combat_damage(s).player(s.active).battlefield;
        assert(after[i] == struck_attacker(s.phase, s.cards,
            s.player(s.active.spec_other()).battlefield, s.player(s.active).battlefield[i]));
    }
    assert forall|s: State, i: int| 0 <= i < s.player(s.active.spec_other()).battlefield.len() implies {
        let p = #[trigger] s.player(s.active.spec_other()).battlefield[i];
        let blocking = s.player(s.active.spec_other()).battlefield;
        combat_damage(s).player(s.active.spec_other()).battlefield.contains(
            struck_blocker(s.phase, s.cards, s.player(s.active).battlefield, blocking, p))
    } by {
        let after = combat_damage(s).player(s.active.spec_other()).battlefield;
        assert(after[i] == struck_blocker(s.phase, s.cards, s.player(s.active).battlefield,
            s.player(s.active.spec_other()).battlefield,
            s.player(s.active.spec_other()).battlefield[i]));
    }
}

// Spec: KEY-1.5
// Why: a granted deathtouch marks what a pending ability damages.
proof fn lemma_granted_touch(s: State, item: StackItem<nat>, n: nat, c: nat)
    requires
        n > 0 && source_has(s, item, Grant::Deathtouch) && on_field(s.a.battlefield, c),
    ensures
        affect(s, item, Effect::Damage(n), Target::Creature(c)).a.battlefield[find(
            s.a.battlefield,
            c,
        )].touched,
{
    lemma_find(s.a.battlefield, c);
}

// Spec: KEY-1.5
// Why: every survivor passed the simultaneous damage check.
pub proof fn key_1_5()
    ensures KEY_1_5(),
{
    assert forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        n > 0 && source_has(s, item, Grant::Deathtouch) && on_field(s.a.battlefield, c)
            implies affect(s, item, Effect::Damage(n), Target::Creature(c)).a.battlefield[find(
            s.a.battlefield,
            c,
        )].touched by {
        lemma_granted_touch(s, item, n, c);
    }
    assert forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        n > 0 && source_has(s, item, Grant::Deathtouch) && !on_field(s.a.battlefield, c)
            && on_field(s.b.battlefield, c) implies affect(s, item, Effect::Damage(n),
            Target::Creature(c)).b.battlefield[find(s.b.battlefield, c)].touched by {
        lemma_find(s.b.battlefield, c);
    }
    assert forall|cards: Seq<Face>, p: Player, i: int|
        0 <= i < bury(cards, p).battlefield.len() implies {
            let q = #[trigger] bury(cards, p).battlefield[i];
            is_creature(cards, q) && q.touched ==> (cards[q.card as int].keywords.indestructible || q.granted.indestructible)
        } by {
        lemma_bury(cards, p);
    }
    assert forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let field = s.player(side).battlefield;
            n > 0 && s.cards[item.card as int].keywords.deathtouch && on_field(field, c)
        } implies {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let t = affect(s, item, Effect::Damage(n), Target::Creature(c));
            t.player(side).battlefield[find(s.player(side).battlefield, c)].touched
        } by {
        lemma_find(s.a.battlefield, c);
        lemma_find(s.b.battlefield, c);
    }
    assert forall|s: State, side: Side, i: int|
        playable(s) && s.priority is Some && 0 <= i < s.player(side).battlefield.len() implies {
            let q = #[trigger] s.player(side).battlefield[i];
            is_creature(s.cards, q) && q.touched ==> (s.cards[q.card as int].keywords.indestructible
                || q.granted.indestructible)
        } by {
        assert(all_alive(s.cards, s.player(side).battlefield));
        assert(!dies(s.cards, s.player(side).battlefield[i]));
    }
}

// Spec: KEY-1.6
// Why: any surviving blocker makes the trampler's balance a choice to divide.
pub proof fn key_1_6()
    ensures KEY_1_6(),
{
    assert forall|field: Seq<Permanent<nat>>, n: nat, j: int|
        0 <= j < field.len() && blocks(#[trigger] field[j], n) implies
        #[trigger] blockers(field, n).len() > 0 by {
        field.lemma_filter_contains(|q: Permanent<nat>| blocks(q, n), j);
    }
    assert forall|held: ManaCost, v: Sight|
        v.game.priority is None && (v.game.phase is EarlyDamage || v.game.phase is CombatDamage)
            implies (#[trigger] choice(held, v) matches Move::Assign(b) ==> {
            let field = theirs(v).battlefield;
            exists|i: int|
                0 <= i < field.len() && (#[trigger] field[i]).number == b && needs_point(v.game, field[i])
        }) by {
        let field = theirs(v).battlefield;
        let holds = |i: int| needs_point(v.game, field[i]);
        let keys = Seq::new(field.len(), |i: int| if holds(i) { Some(Seq::<int>::empty()) } else { None });
        assert(choice(held, v) == assign(v));
        assert(first(field.len(), holds) =~= least(keys)) by {
            assert(keys =~= Seq::new(field.len(), |i: int| if holds(i) { Some(Seq::<int>::empty()) } else { None }));
        }
        lemma_least(keys);
    }
}

// Spec: KEY-1.7
// Why: apply both armies' gains before checking either player's life.
pub proof fn key_1_7()
    ensures KEY_1_7(),
{
    assert forall|s: State, item: StackItem<nat>, n: nat|
        #![trigger act(s, item, Effect::Damage(n))]
        s.cards[item.card as int].keywords.lifelink && (item.target matches Some(target)
            && still_there(s, target)) implies act(s, item, Effect::Damage(n)).player(item.controller).life
            == less_by(
            s.player(item.controller).life + n,
            if item.target == Some(Target::<nat>::Player(item.controller)) {
                n
            } else {
                0
            },
        ) by {
    }
}

// Spec: KEY-1.8
// Why: the state-based filter keeps the original creature regardless of its damage.
pub proof fn key_1_8()
    ensures KEY_1_8(),
{
    assert forall|cards: Seq<Face>, p: Player, i: int|
        0 <= i < p.battlefield.len() && toughness(cards, p.battlefield[i]) > 0
        && (cards[p.battlefield[i].card as int].keywords.indestructible || p.battlefield[i].granted.indestructible) implies
            #[trigger] stays(bury(cards, p).battlefield, p.battlefield[i]) by {
        p.battlefield.lemma_filter_contains(|x: Permanent<nat>| !dies(cards, x), i);
        let after = bury(cards, p).battlefield;
        assert(after.contains(p.battlefield[i]));
        let j = choose|j: int| 0 <= j < after.len() && after[j] == p.battlefield[i];
        assert(after[j] == p.battlefield[i]);
    }
}

// ---- Spells. ----

// Spec: SPELL-1.1
// Why: resolving takes the last object off the stack, and neither ends a step
// or a turn nor draws.
proof fn lemma_resolve_keeps(s: State)
    requires
        s.stack.len() > 0,
    ensures
        resolve(s).turn == s.turn,
        resolve(s).phase == s.phase,
        resolve(s).active == s.active,
        resolve(s).stack == s.stack.drop_last(),
        !resolve(s).passed,
        resolve(s).attacked == s.attacked,
        resolve(s).a.library == s.a.library,
        resolve(s).b.library == s.b.library,
{
    let item = s.stack.last();
    let popped = popped(s);
    lemma_run_in_step(popped, item, effects_of_item(s.cards, item));
}

// Spec: SPELL-1.1
// Why: resolving neither ends a step nor a turn.
pub proof fn spell_1_1()
    ensures SPELL_1_1(),
{
    assert forall|s: State, m: Move| legal(s, m) && resolves(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.turn == s.turn && t.phase == s.phase) by {
        lemma_resolve_keeps(s);
    }
}

// Spec: KEY-1.9
// Why: the opposing permanent's unique number identifies it in the target check.
pub proof fn key_1_9()
    ensures KEY_1_9(),
{
    assert forall|s: State, m: Move, i: int|
        numbered(s) && legal(s, m) && 0 <= i < s.player(s.actor().spec_other()).battlefield.len()
        && #[trigger] aims_at(m, s.player(s.actor().spec_other()).battlefield[i])
        implies !(s.cards[s.player(s.actor().spec_other()).battlefield[i].card as int].keywords.hexproof || s.player(s.actor().spec_other()).battlefield[i].granted.hexproof) by {
        lemma_found(s, s.actor().spec_other(), i);
    }
}

// Spec: KEY-1.12
// Why: the pass and the last point are the moves that deal.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_key_1_12_dealt()
    ensures KEY_1_12_dealt(),
{
}

// Spec: KEY-1.12
// Why: an idle creature is not counted.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_key_1_12_early()
    ensures KEY_1_12_early(),
{
}

// Spec: KEY-1.12
// Why: each damage step enters the phase the strike keywords ask for.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn key_1_12()
    ensures KEY_1_12(),
{
    assert forall|s: State|
        s.priority == Some(s.active) && !s.passed && legal(s, Move::Pass) implies (#[trigger] effect_of_move(
            s,
            Move::Pass,
        ) matches Step::Next(t) && t.priority == Some(s.active.spec_other()) && t.passed && t.phase
            == s.phase) by {
    }
    lemma_key_1_12_dealt();
    lemma_key_1_12_early();
}

// Spec: KEY-1.13
// Why: an effect changes one permanent in place, or removes it.
proof fn lemma_marks_kept(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, side: Side, j: int)
    requires
        still_there(s, target),
        0 <= j < affect(s, item, effect, target).player(side).battlefield.len(),
    ensures
        exists|i: int|
            0 <= i < s.player(side).battlefield.len() && marks_kept(
                #[trigger] s.player(side).battlefield[i],
                affect(s, item, effect, target).player(side).battlefield[j],
            ),
{
    let field = s.player(side).battlefield;
    let after = affect(s, item, effect, target).player(side).battlefield;
    let c = if let Target::Creature(c) = target { c } else { 0 };
    lemma_find(s.a.battlefield, c);
    lemma_find(s.b.battlefield, c);
    let i = if after.len() < field.len() && j >= find(field, c) { j + 1 } else { j };
    assert(marks_kept(field[i], after[j]));
}

// Spec: KEY-1.13
// Why: only a grant touches the record of grants, and it adds to it.
proof fn lemma_grants_stay(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, grant: (nat, Grant))
    requires
        s.grants.contains(grant),
    ensures
        affect(s, item, effect, target).grants.contains(grant),
{
    let after = affect(s, item, effect, target).grants;
    let k = choose|k: int| 0 <= k < s.grants.len() && s.grants[k] == grant;
    assert(after[k] == grant);
}

// Spec: KEY-1.13
// Why: the grant is recorded by number, whether or not the source is still there.
proof fn lemma_source_granted(s: State, item: StackItem<nat>, g: Grant)
    requires
        item.ability is Some,
    ensures
        source_has(affect(s, item, Effect::Grant(g), Target::Creature(item.source)), item, g),
{
    let after = affect(s, item, Effect::Grant(g), Target::Creature(item.source)).grants;
    assert(after[s.grants.len() as int] == (item.source, g));
}

// Spec: KEY-1.13
// Why: a grant is recorded on the creature, and cleanup mends every permanent.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn key_1_13()
    ensures KEY_1_13(),
{
    assert forall|s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, side: Side, j: int|
        #![trigger affect(s, item, effect, target).player(side).battlefield[j]]
        still_there(s, target) && 0 <= j < affect(s, item, effect, target).player(side).battlefield.len() implies {
            let q = affect(s, item, effect, target).player(side).battlefield[j];
            exists|i: int|
                0 <= i < s.player(side).battlefield.len() && marks_kept(
                    #[trigger] s.player(side).battlefield[i],
                    q,
                )
        } by {
        lemma_marks_kept(s, item, effect, target, side, j);
    }
    assert forall|s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, grant: (nat, Grant)|
        s.grants.contains(grant) implies #[trigger] affect(s, item, effect, target).grants.contains(grant) by {
        lemma_grants_stay(s, item, effect, target, grant);
    }
    assert forall|s: State, item: StackItem<nat>, g: Grant|
        item.ability is Some implies #[trigger] source_has(
            affect(s, item, Effect::Grant(g), Target::Creature(item.source)), item, g) by {
        lemma_source_granted(s, item, g);
    }
    assert forall|s: State, item: StackItem<nat>, g: Grant, c: nat|
        #![trigger affect(s, item, Effect::Grant(g), Target::Creature(c))]
        {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            on_field(s.player(side).battlefield, c)
        } implies {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let i = find(s.player(side).battlefield, c);
            let t = affect(s, item, Effect::Grant(g), Target::Creature(c));
            t.player(side).battlefield[i].granted == granted(s.player(side).battlefield[i].granted, g)
        } by {
        lemma_find(s.a.battlefield, c);
        lemma_find(s.b.battlefield, c);
    }
}

// Spec: KEY-1.14
// Why: the only effect finds its target legal, and removes it from the one side it is on.
proof fn lemma_destroy_resolves(s: State, nb: bool, na: bool, lim: Option<nat>, c: nat)
    requires
        destroy_resolving(s, nb, na, lim, c),
    ensures
        !present(resolve(s), c),
{
    let item = s.stack.last();
    let effect = Effect::Destroy(nb, na, lim);
    let effects = seq![effect];
    let popped = popped(s);
    let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
    assert(targetable(popped, item.controller, effect, Target::Creature(c)));
    assert(has_legal_target(popped, item));
    assert(effects.drop_last() =~= Seq::<Effect>::empty());
    reveal_with_fuel(run_effects, 2);
    assert(run_effects(popped, item, effects) == act(popped, item, effect));
    lemma_gone(popped, side, c);
    lemma_parts(s);
    lemma_on_one_side(s, c, side);
}

// Spec: KEY-1.14
// Why: each effect of a list acts on the result of those before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_key_1_14_list()
    ensures KEY_1_14_list(),
{
}

// Spec: KEY-1.14
// Why: one effect that may not take the target stops the whole list.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_key_1_14_whole()
    ensures KEY_1_14_whole(),
{
    assert forall|s: State, target: Target<nat>, j: int|
        #![trigger targetable(popped(s), s.stack.last().controller,
            effects_of_item(s.cards, s.stack.last())[j], target)]
        {
            let item = s.stack.last();
            let effects = effects_of_item(s.cards, item);
            &&& s.stack.len() > 0 && !creature_spell(s.cards, item) && item.target == Some(target)
            &&& 0 <= j < effects.len() && targeted(effects[j])
            &&& !targetable(popped(s), item.controller, effects[j], target)
        } implies resolve(s) == spent(popped(s), s.stack.last()) by {
        let effects = effects_of_item(s.cards, s.stack.last());
        assert(!mana_only(effects)) by {
            assert(targeted(effects[j]));
        }
        assert(!has_legal_target(popped(s), s.stack.last()));
    }
}

// Spec: KEY-1.14
// Why: a cast is legal only where every targeted effect may take the target.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_key_1_14_offered()
    ensures KEY_1_14_offered(),
{
}

// Spec: KEY-1.14
// Why: the restrictions are part of the target check, and a destroyed permanent
// was the only one of its number.
pub proof fn key_1_14()
    ensures KEY_1_14(),
{
    hide(KEY_1_14_list);
    hide(KEY_1_14_whole);
    hide(KEY_1_14_offered);
    assert forall|s: State, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #[trigger] destroy_resolving(s, nb, na, lim, c) implies !present(resolve(s), c) by {
        lemma_destroy_resolves(s, nb, na, lim, c);
    }
    assert forall|s: State, who: Side, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #[trigger] targetable(s, who, Effect::Destroy(nb, na, lim), Target::Creature(c)) implies exists|side: Side|
            {
                let field = #[trigger] s.player(side).battlefield;
                let p = field[find(field, c)];
                &&& on_field(field, c) && is_creature(s.cards, p)
                &&& !(nb && s.cards[p.card as int].colors.b)
                &&& !(na && s.cards[p.card as int].artifact)
                &&& lim is Some ==> toughness(s.cards, p) <= lim->0
            } by {
        let e = Effect::Destroy(nb, na, lim);
        if on_field(s.a.battlefield, c) && can_target(s.cards, e, s.a.battlefield[find(s.a.battlefield, c)]) {
            assert(s.player(Side::A).battlefield == s.a.battlefield);
        } else {
            assert(s.player(Side::B).battlefield == s.b.battlefield);
        }
    }
    assert forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #![trigger affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c))]
        numbered(s) && on_field(s.a.battlefield, c) && {
            let p = s.a.battlefield[find(s.a.battlefield, c)];
            !(s.cards[p.card as int].keywords.indestructible || p.granted.indestructible)
        } implies {
            let t = affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c));
            &&& t.a == destroyed(s.a, c) && !on_field(t.a.battlefield, c)
        } by {
        lemma_gone(s, Side::A, c);
    }
    assert forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #![trigger affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c))]
        numbered(s) && !on_field(s.a.battlefield, c) && on_field(s.b.battlefield, c) && {
            let p = s.b.battlefield[find(s.b.battlefield, c)];
            !(s.cards[p.card as int].keywords.indestructible || p.granted.indestructible)
        } implies {
            let t = affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c));
            &&& t.b == destroyed(s.b, c) && !on_field(t.b.battlefield, c)
        } by {
        lemma_gone(s, Side::B, c);
    }
    lemma_key_1_14_list();
    lemma_key_1_14_whole();
    lemma_key_1_14_offered();
}

// Spec: KEY-1.14
// Why: numbers are not shared, so removing the permanent found leaves none.
proof fn lemma_gone(s: State, side: Side, c: nat)
    requires
        numbered(s),
        on_field(s.player(side).battlefield, c),
    ensures
        !on_field(destroyed(s.player(side), c).battlefield, c),
{
    let field = s.player(side).battlefield;
    let i = find(field, c);
    lemma_find(field, c);
    let rest = field.remove(i);
    lemma_find(rest, c);
    if on_field(rest, c) {
        let k = find(rest, c);
        let j = if k < i { k } else { k + 1 };
        assert(rest[k] == field[j]);
        lemma_found(s, side, i);
        lemma_found(s, side, j);
    }
}

// Spec: KEY-1.15
// Why: the price changes only the generic part.
pub proof fn key_1_15()
    ensures KEY_1_15(),
{
}

// Spec: KEY-1.10
// Why: the move applies the legend rule to the player who chose.
proof fn lemma_chosen_kept(s: State, n: nat)
    requires
        legal(s, Move::Keep(n)),
    ensures
        ({
            let field = s.player(s.actor()).battlefield;
            let card = field[find(field, n)].card;
            effect_of_move(s, Move::Keep(n)) matches Step::Next(t) && {
                let me = t.player(s.actor());
                &&& me.battlefield == field.filter(stays_with(card, n))
                &&& me.graveyard == s.player(s.actor()).graveyard + field.filter(goes_with(card, n))
                    .map_values(|x: Permanent<nat>| x.card)
            }
        }),
{
}

// Spec: KEY-1.10
// Why: state-based actions give priority to a player with two legends of a name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn key_1_10()
    ensures KEY_1_10(),
{
    assert forall|s: State, n: nat|
        #[trigger] legal(s, Move::Keep(n)) implies {
            let field = s.player(s.actor()).battlefield;
            let card = field[find(field, n)].card;
            effect_of_move(s, Move::Keep(n)) matches Step::Next(t) && {
                let me = t.player(s.actor());
                &&& me.battlefield == field.filter(stays_with(card, n))
                &&& me.graveyard == s.player(s.actor()).graveyard + field.filter(goes_with(card, n))
                    .map_values(|x: Permanent<nat>| x.card)
            }
        } by {
        lemma_chosen_kept(s, n);
    }
    assert forall|s: State, m: Move|
        (#[trigger] apply(s, m) matches Step::Next(t) && t.priority is Some && (conflicted(
            t.cards,
            t.a.battlefield,
        ) || conflicted(t.cards, t.b.battlefield))) implies choosing(apply(s, m)->Next_0) by {
        assert(effect_of_move(s, m) is Next);
    }
    assert forall|s: State, i: int|
        s.priority is Some && numbered(s) && #[trigger] shares(
            s.cards,
            s.player(s.actor()).battlefield,
            i,
        ) implies legal(s, Move::Keep(s.player(s.actor()).battlefield[i].number)) by {
        lemma_found(s, s.actor(), i);
    }
}

// Spec: SPELL-2.1
// Why: a target that fits names something there.
pub proof fn spell_2_1()
    ensures SPELL_2_1(),
{
}

// Spec: SPELL-3.1
// Why: resolving takes the top, and a cast or an activation puts one there.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_stacked(s: State, m: Move)
    requires
        legal(s, m),
    ensures
        apply(s, m) matches Step::Next(t) ==> {
            &&& resolves(s, m) ==> t.stack == s.stack.drop_last() && !t.passed
            &&& !resolves(s, m) ==> t.stack == s.stack || (t.stack.len() == s.stack.len() + 1
                && t.stack.drop_last() == s.stack)
            &&& playable(s) && t.passed ==> m is Pass && !s.passed && t.priority == Some(
                s.actor().spec_other(),
            )
        },
{
    match m {
        Move::Cast(card, spend, target) => {
            let item = StackItem { controller: s.actor(), card, ability: None, source: 0, target };
            assert(s.stack.push(item).drop_last() =~= s.stack);
        },
        Move::Activate(number, ability, spend, target) => {
            let me = s.player(s.actor());
            let card = me.battlefield[find(me.battlefield, number)].card;
            let item = StackItem { controller: s.actor(), card, ability: Some(ability), source: number, target };
            assert(s.stack.push(item).drop_last() =~= s.stack);
        },
        Move::Keep(number) => {
            if effect_of_move(s, m) is Next {
                let t = effect_of_move(s, m)->Next_0;
                assert(t.stack == s.stack && !t.passed);
            }
        },
        Move::Pass => {
            // Only the other player can have a legend to choose.
            if playable(s) && !s.passed {
                lemma_nothing_dies(s.cards, s.a);
                lemma_nothing_dies(s.cards, s.b);
            }
            if s.passed && s.stack.len() > 0 {
                lemma_resolve_keeps(s);
            } else if s.passed {
                if (s.phase is DeclareBlockers || s.phase is EarlyDamage) {
                    let u = enter_damage(s);
                    assert(damage_step(u).stack == u.stack && !damage_step(u).passed);
                }
            }
        },
        _ => {},
    }
}

// Spec: SPELL-3.1
// Why: each move is followed in `lemma_stacked`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn spell_3_1()
    ensures SPELL_3_1(),
{
    assert forall|s: State, m: Move| legal(s, m) && resolves(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.stack == s.stack.drop_last()) by {
        lemma_stacked(s, m);
    }
    assert forall|s: State, m: Move| legal(s, m) && !resolves(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> t.stack == s.stack || (t.stack.len() == s.stack.len() + 1
        && t.stack.drop_last() == s.stack)) by {
        lemma_stacked(s, m);
    }
}

// Spec: SPELL-3.2
// Why: the stack shrinks only by resolving, and only a pass is remembered.
pub proof fn spell_3_2()
    ensures SPELL_3_2(),
{
    assert forall|s: State, m: Move| legal(s, m) implies (#[trigger] apply(s, m) matches Step::Next(
        t,
    ) ==> (t.stack.len() < s.stack.len() ==> m is Pass && s.passed)) by {
        lemma_stacked(s, m);
    }
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> (t.passed ==> m is Pass && !s.passed && t.priority == Some(
        s.actor().spec_other(),
    ))) by {
        lemma_stacked(s, m);
    }
}

// Spec: SPELL-4.1
// Why: with nothing to affect only the spell's own card moves.
pub proof fn spell_4_1()
    ensures SPELL_4_1(),
{
    assert forall|s: State, m: Move|
        playable(s) && chooser(s) is None && legal(s, m) && resolves(s, m) && !creature_spell(s.cards, s.stack.last())
            && !has_legal_target(s, s.stack.last()) && !mana_only(effects_of_item(s.cards, s.stack.last())) implies {
        let item = s.stack.last();
        let owner = s.player(item.controller);
        let popped = State {
            stack: s.stack.drop_last(),
            priority: Some(s.active),
            passed: false,
            ..s
        };
        #[trigger] apply(s, m) == Step::Next(
            if item.ability is None {
                popped.with(
                    item.controller,
                    Player { graveyard: owner.graveyard.push(item.card), ..owner },
                )
            } else {
                popped
            },
        )
    } by {
        let item = s.stack.last();
        let popped = popped(s);
        assert(has_legal_target(popped, item) == has_legal_target(s, item));
        let t = effect_of_move(s, m)->Next_0;
        assert(t == spent(popped, item));
        assert(standing(s));
        lemma_settled_alive(s, m, t);
    }
}

// ---- What each move uses up. ----

// Spec: TURN-5.1
// Why: giving a permanent another state leaves every number where it was.
proof fn lemma_same_number(field: Seq<Permanent<nat>>, i: int, p: Permanent<nat>, number: nat)
    requires
        0 <= i < field.len(),
        p.number == field[i].number,
        !on_field(field, number),
    ensures
        !on_field(field.update(i, p), number),
{
    lemma_find(field, number);
    lemma_find(field.update(i, p), number);
    if on_field(field.update(i, p), number) {
        let j = find(field.update(i, p), number);
        assert(field[j].number == number);
    }
}

// Spec: TURN-5.1
// Why: a block changes the blocker, which is on the blocking side.
proof fn lemma_blocked(s: State, blocker: nat, attacker: nat)
    requires
        playable(s),
        legal(s, Move::Block(blocker, attacker)),
    ensures
        effect_of_move(s, Move::Block(blocker, attacker)) matches Step::Next(t) && made_a_block(s, t),
{
    let side = s.actor();
    let field = s.player(side).battlefield;
    let i = find(field, blocker);
    lemma_find(field, blocker);
    lemma_parts(s);
    lemma_on_one_side(s, attacker, s.active);
    let q = Permanent { combat: Combat::Blocking { attacker, assigned: 0 }, ..field[i] };
    lemma_same_number(field, i, q, attacker);
    let t = effect_of_move(s, Move::Block(blocker, attacker))->Next_0;
    assert(t.player(side).battlefield == field.update(i, q));
    assert(!(field[i].combat is Blocking) && t.player(side).battlefield[i].combat is Blocking);
}

// Spec: TURN-5.1
// Why: a point changes just the designated blocker before damage is dealt.
proof fn lemma_divided(s: State, blocker: nat)
    requires
        playable(s),
        legal(s, Move::Assign(blocker)),
    ensures
        effect_of_move(s, Move::Assign(blocker)) matches Step::Next(t) && gave_a_point(s, Move::Assign(blocker), t),
{
    let other = s.actor().spec_other();
    let field = s.player(other).battlefield;
    let count = |p: Permanent<nat>| assigned(p);
    let i = find(field, blocker);
    lemma_find(field, blocker);
    lemma_parts(s);
    lemma_on_one_side(s, blocker, other);
    let u = on_creature(s, blocker, assign_one());
    assert(u.player(other).battlefield == field.update(i, assign_one()(field[i])));
    assert(u.player(other).battlefield.map_values(count) =~= field.map_values(count).update(
        i,
        assigned(field[i]) + 1,
    ));
    lemma_total_update(field.map_values(count), i, assigned(field[i]) + 1);
}

// Spec: TURN-5.1
// Why: a sequence with one element failing the test loses at least that one.
proof fn lemma_filter_shorter<T>(s: Seq<T>, keep: spec_fn(T) -> bool, j: int)
    requires
        0 <= j < s.len(),
        !keep(s[j]),
    ensures
        s.filter(keep).len() < s.len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    let rest = s.drop_last();
    rest.lemma_filter_len(keep);
    if j < s.len() - 1 {
        lemma_filter_shorter(rest, keep, j);
    }
}

// Spec: TURN-5.1
// Why: the legend that shares the kept one's name has another number, so it goes.
proof fn lemma_keep_removes(s: State, n: nat)
    requires
        numbered(s),
        legal(s, Move::Keep(n)),
    ensures
        effect_of_move(s, Move::Keep(n)) matches Step::Next(t)
            && t.player(s.actor()).battlefield.len() < s.player(s.actor()).battlefield.len(),
{
    let field = s.player(s.actor()).battlefield;
    let i = find(field, n);
    lemma_find(field, n);
    let j = choose|j: int| 0 <= j < field.len() && j != i && (#[trigger] field[j]).card == field[i].card;
    lemma_found(s, s.actor(), j);
    lemma_filter_shorter(field, stays_with(field[i].card, n), j);
}

// Spec: TURN-5.1
// Why: a play, cast or discard takes a card from the hand; an ability taps or
// sacrifices; an attack taps; a block and a point of damage are each new.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn turn_5_1()
    ensures TURN_5_1(),
{
    assert forall|s: State, n: nat|
        #![trigger legal(s, Move::Keep(n))]
        numbered(s) && legal(s, Move::Keep(n)) implies (effect_of_move(s, Move::Keep(n)) matches Step::Next(t)
            && t.player(s.actor()).battlefield.len() < s.player(s.actor()).battlefield.len()) by {
        lemma_keep_removes(s, n);
    }
    assert forall|doc: Toml, s: State, m: Move|
        #![trigger catalog(doc), legal(s, m)]
        catalog(doc) == Some(s.cards) && playable(s) && legal(s, m) && !(m is Pass) && !(
        m is Done) && !(m is Keep) implies (effect_of_move(s, m) matches Step::Next(t) && (played_a_card(s, t)
        || used_a_permanent(s, t) || gave_a_point(s, m, t) || made_a_block(s, t) || made_an_attack(s, t))) by {
        let side = s.actor();
        let me = s.player(side);
        match m {
            Move::PlayLand(card) => {
                lemma_without(me.hand, card);
            },
            Move::Cast(card, spend, target) => {
                lemma_without(me.hand, card);
            },
            Move::Discard(card) => {
                lemma_without(me.hand, card);
            },
            Move::Activate(number, ability, spend, target) => {
                let i = find(me.battlefield, number);
                lemma_find(me.battlefield, number);
                let card = me.battlefield[i].card;
                let used = s.cards[card as int].abilities[ability as int];
                assert(taps_in(used.cost) > 0 || sacrifices_in(used.cost) > 0);
                let t = effect_of_move(s, m)->Next_0;
                let after = t.player(side).battlefield;
                if sacrifices_in(used.cost) > 0 {
                    assert(after =~= me.battlefield.remove(i));
                } else {
                    assert(!me.battlefield[i].tapped && after[i].tapped);
                }
            },
            Move::Attack(number) => {
                let i = find(me.battlefield, number);
                lemma_find(me.battlefield, number);
                let t = effect_of_move(s, m)->Next_0;
                assert(me.battlefield[i].combat is Idle && t.player(side).battlefield[i].combat is Attacking);
            },
            Move::Block(blocker, attacker) => {
                lemma_blocked(s, blocker, attacker);
            },
            Move::Assign(blocker) => {
                lemma_divided(s, blocker);
            },
            _ => {},
        }
    }
}

// ---- What leaves and what arrives. ----

/// Every permanent of `x` has the number of one of `y`.
pub open spec fn within(x: Seq<Permanent<nat>>, y: Seq<Permanent<nat>>) -> bool {
    forall|n: nat| #[trigger] numbers(x).contains(n) ==> numbers(y).contains(n)
}

// Spec: COMBAT-2.1
// Why: a number is on a battlefield when one of its permanents has it.
proof fn lemma_on_field(field: Seq<Permanent<nat>>, number: nat)
    ensures
        on_field(field, number) == numbers(field).contains(number),
{
    lemma_find(field, number);
    if numbers(field).contains(number) {
        let j = choose|j: int| 0 <= j < numbers(field).len() && numbers(field)[j] == number;
        assert(field[j].number == number);
    }
    if on_field(field, number) {
        assert(numbers(field)[find(field, number)] == number);
    }
}

// Spec: COMBAT-2.1
// Why: taking permanents away adds no number.
proof fn lemma_within_removed(field: Seq<Permanent<nat>>, i: int)
    requires
        0 <= i < field.len(),
    ensures
        within(field.remove(i), field),
{
    assert forall|n: nat| #[trigger] numbers(field.remove(i)).contains(n) implies numbers(
        field,
    ).contains(n) by {
        let j = choose|j: int|
            0 <= j < field.remove(i).len() && numbers(field.remove(i))[j] == n;
        assert(numbers(field)[if j < i {
            j
        } else {
            j + 1
        }] == n);
    }
}

// Spec: COMBAT-2.1
// Why: an effect changes a permanent or takes it away.
proof fn lemma_act_within(s: State, item: StackItem<nat>, effect: Effect)
    requires
        formed(s),
    ensures
        within(act(s, item, effect).a.battlefield, s.a.battlefield),
        within(act(s, item, effect).b.battlefield, s.b.battlefield),
{
    let u = act(s, item, effect);
    if !(effect is AddMana) && item.target is Some && still_there(s, item.target->0) {
        let target = item.target->0;
        match (effect, target) {
            (Effect::Destroy(..), Target::Creature(c)) => {
                lemma_find(s.a.battlefield, c);
                lemma_find(s.b.battlefield, c);
                if on_field(s.a.battlefield, c) {
                    lemma_within_removed(s.a.battlefield, find(s.a.battlefield, c));
                } else {
                    lemma_within_removed(s.b.battlefield, find(s.b.battlefield, c));
                }
            },
            _ => {
                lemma_find(s.a.battlefield, c_of(target));
                lemma_find(s.b.battlefield, c_of(target));
                assert(numbers(u.a.battlefield) =~= numbers(s.a.battlefield));
                assert(numbers(u.b.battlefield) =~= numbers(s.b.battlefield));
            },
        }
    } else {
        assert(u.a.battlefield == s.a.battlefield && u.b.battlefield == s.b.battlefield);
    }
}

// Spec: COMBAT-2.1
// Why: nor does a list bring one.
proof fn lemma_run_within(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    requires
        formed(s),
    ensures
        within(run_effects(s, item, effects).a.battlefield, s.a.battlefield),
        within(run_effects(s, item, effects).b.battlefield, s.b.battlefield),
    decreases effects.len(),
{
    if effects.len() > 0 {
        lemma_run_within(s, item, effects.drop_last());
        lemma_run_formed(s, item, effects.drop_last());
        lemma_act_within(run_effects(s, item, effects.drop_last()), item, effects.last());
    }
}

// Spec: COMBAT-2.1
// Why: a move brings a permanent only by playing a land or resolving a
// creature, and then none leaves.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_no_new(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        !(m is PlayLand),
        !(resolves(s, m) && creature_spell(s.cards, s.stack.last())),
    ensures
        effect_of_move(s, m) matches Step::Next(t) ==> within(t.a.battlefield, s.a.battlefield)
            && within(t.b.battlefield, s.b.battlefield),
{
    if let Step::Next(t) = effect_of_move(s, m) {
        let side = s.actor();
        let me = s.player(side);
        match m {
            Move::Activate(number, ability, spend, target) => {
                let i = find(me.battlefield, number);
                lemma_find(me.battlefield, number);
                let used = s.cards[me.battlefield[i].card as int].abilities[ability as int];
                if sacrifices_in(used.cost) > 0 {
                    lemma_within_removed(me.battlefield, i);
                    assert(t.player(side).battlefield =~= me.battlefield.remove(i));
                } else {
                    assert(numbers(t.player(side).battlefield) =~= numbers(me.battlefield));
                }
                assert(t.player(side.spec_other()) == s.player(side.spec_other()));
            },
            Move::Pass if resolves(s, m) => {
                let item = s.stack.last();
                let popped = popped(s);
                let effects = effects_of_item(s.cards, item);
                if mana_only(effects) || has_legal_target(popped, item) {
                    let u = run_effects(popped, item, effects);
                    assert(t.a.battlefield == u.a.battlefield && t.b.battlefield
                        == u.b.battlefield);
                    assert(s.stack[s.stack.len() - 1].card < s.cards.len());
                    assert forall|k: int| 0 <= k < popped.stack.len() implies (
                    #[trigger] popped.stack[k]).card < s.cards.len() by {
                        assert(popped.stack[k] == s.stack[k]);
                    }
                    lemma_rearranged(s, popped);
                    lemma_run_within(popped, item, effects);
                }
            },
            Move::Keep(number) => {
                lemma_find(me.battlefield, number);
                let card = me.battlefield[find(me.battlefield, number)].card;
                let stays = stays_with(card, number);
                lemma_parted(me.battlefield, stays, goes_with(card, number));
                let kept = me.battlefield.filter(stays);
                assert(t.player(side).battlefield == kept);
                assert(within(kept, me.battlefield)) by {
                    assert forall|n: nat| #[trigger] numbers(kept).contains(n) implies numbers(
                        me.battlefield,
                    ).contains(n) by {
                        let j = choose|j: int| 0 <= j < kept.len() && numbers(kept)[j] == n;
                        assert(me.battlefield.contains(kept[j]));
                        let k = choose|k: int|
                            0 <= k < me.battlefield.len() && me.battlefield[k] == kept[j];
                        assert(numbers(me.battlefield)[k] == n);
                    }
                }
                assert(t.player(side.spec_other()) == s.player(side.spec_other()));
            },
            _ => {
                assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield)) by {
                    lemma_kept(s, m);
                }
                assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield)) by {
                    lemma_kept(s, m);
                }
            },
        }
    }
}

pub open spec fn c_of(target: Target<nat>) -> nat {
    match target {
        Target::Creature(c) => c,
        Target::Player(_) => 0,
    }
}

// Spec: COMBAT-2.1
// Why: the other moves change what permanents are doing, not which there are.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_kept(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        !(m is PlayLand),
        !(m is Activate),
        !(m is Keep),
        !resolves(s, m),
    ensures
        effect_of_move(s, m) matches Step::Next(t) ==> numbers(t.a.battlefield) == numbers(
            s.a.battlefield,
        ) && numbers(t.b.battlefield) == numbers(s.b.battlefield),
{
    if let Step::Next(t) = effect_of_move(s, m) {
        let side = s.actor();
        let me = s.player(side);
        match m {
            Move::Attack(number) => {
                lemma_find(me.battlefield, number);
            },
            Move::Block(blocker, attacker) => {
                lemma_find(me.battlefield, blocker);
                let i = find(me.battlefield, blocker);
                let q = Permanent {
                    combat: Combat::Blocking { attacker, assigned: 0 },
                    ..me.battlefield[i]
                };
                let u = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
                lemma_find(u.a.battlefield, attacker);
                lemma_find(u.b.battlefield, attacker);
                lemma_parts(s);
                lemma_on_one_side(s, attacker, s.active);
                lemma_same_number(me.battlefield, i, q, attacker);
            },
            Move::Assign(blocker) => {
                let other = side.spec_other();
                lemma_find(s.player(other).battlefield, blocker);
                lemma_parts(s);
                lemma_on_one_side(s, blocker, other);
            },
            _ => {},
        }
        assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
        assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
    }
}

// Spec: COMBAT-2.1
// Why: state-based actions only take away.
proof fn lemma_buried_within(cards: Seq<Face>, p: Player, field: Seq<Permanent<nat>>)
    requires
        within(p.battlefield, field),
    ensures
        within(bury(cards, p).battlefield, field),
{
    lemma_bury(cards, p);
    let kept = bury(cards, p).battlefield;
    assert forall|n: nat| #[trigger] numbers(kept).contains(n) implies numbers(field).contains(
        n,
    ) by {
        let j = choose|j: int| 0 <= j < numbers(kept).len() && numbers(kept)[j] == n;
        assert(p.battlefield.contains(kept[j]));
        let k = choose|k: int| 0 <= k < p.battlefield.len() && p.battlefield[k] == kept[j];
        assert(numbers(p.battlefield)[k] == n);
        assert(numbers(p.battlefield).contains(n));
    }
}

// Spec: COMBAT-2.1
// Why: state-based actions keep every creature not due to die.
proof fn lemma_buried_keeps(cards: Seq<Face>, p: Player, field: Seq<Permanent<nat>>)
    requires
        field.is_prefix_of(p.battlefield),
        all_alive(cards, field),
    ensures
        within(field, bury(cards, p).battlefield),
{
    let kept = bury(cards, p).battlefield;
    assert forall|n: nat| #[trigger] numbers(field).contains(n) implies numbers(kept).contains(
        n,
    ) by {
        let j = choose|j: int| 0 <= j < numbers(field).len() && numbers(field)[j] == n;
        assert(p.battlefield[j] == field[j]);
        assert(!dies(cards, field[j]));
        p.battlefield.lemma_filter_contains(|x: Permanent<nat>| !dies(cards, x), j);
        let k = choose|k: int| 0 <= k < kept.len() && kept[k] == field[j];
        assert(numbers(kept)[k] == n);
    }
}

// Spec: COMBAT-2.1
// Why: either no permanent is new or none has left.
pub proof fn combat_2_1()
    ensures COMBAT_2_1(),
{
    assert forall|s: State, m: Move| playable(s) && legal(s, m) implies (#[trigger] apply(
        s,
        m,
    ) matches Step::Next(t) ==> {
        (exists|gone: nat| #[trigger] present(s, gone) && !present(t, gone)) ==> forall|n: nat|
            #[trigger] present(t, n) ==> present(s, n)
    }) by {
        if let Step::Next(t) = apply(s, m) {
            let u = effect_of_move(s, m)->Next_0;
            if m is PlayLand || (resolves(s, m) && creature_spell(s.cards, s.stack.last())) {
                assert(standing(s));
                assert(s.a.battlefield.is_prefix_of(u.a.battlefield));
                assert(s.b.battlefield.is_prefix_of(u.b.battlefield));
                lemma_buried_keeps(u.cards, u.a, s.a.battlefield);
                lemma_buried_keeps(u.cards, u.b, s.b.battlefield);
                assert forall|gone: nat| #[trigger] present(s, gone) implies present(t, gone) by {
                    lemma_on_field(s.a.battlefield, gone);
                    lemma_on_field(s.b.battlefield, gone);
                    lemma_on_field(t.a.battlefield, gone);
                    lemma_on_field(t.b.battlefield, gone);
                }
            } else {
                lemma_no_new(s, m);
                if u.priority is Some {
                    lemma_buried_within(u.cards, u.a, s.a.battlefield);
                    lemma_buried_within(u.cards, u.b, s.b.battlefield);
                }
                assert forall|n: nat| #[trigger] present(t, n) implies present(s, n) by {
                    lemma_on_field(s.a.battlefield, n);
                    lemma_on_field(s.b.battlefield, n);
                    lemma_on_field(t.a.battlefield, n);
                    lemma_on_field(t.b.battlefield, n);
                }
            }
        }
    }
}

// Spec: TURN-3.1
// Why: a play, cast or discard takes a card from the hand, and nothing but a
// draw on a pass adds one.
pub proof fn turn_3_1()
    ensures TURN_3_1(),
{
    assert forall|s: State, m: Move, side: Side|
        #![trigger apply(s, m), s.player(side)]
        legal(s, m) && !(m is Pass) implies (apply(s, m) matches Step::Next(t) ==> t.player(
        side,
    ).hand.to_multiset().subset_of(s.player(side).hand.to_multiset())) by {
        broadcast use vstd::multiset::group_multiset_axioms;

        match m {
            Move::PlayLand(card) => lemma_without(s.player(s.actor()).hand, card),
            Move::Cast(card, spend, target) => lemma_without(s.player(s.actor()).hand, card),
            Move::Discard(card) => lemma_without(s.player(s.actor()).hand, card),
            _ => {},
        }
    }
}

// ---- What an ability's use does. ----

// Spec: MANA-4.1
// Why: the rules count the parts of a cost, and the statement asks whether one
// is there.
proof fn lemma_part_there(cost: Seq<Part>)
    ensures
        cost.contains(Part::Tap) == (taps_in(cost) > 0),
        cost.contains(Part::Sacrifice) == (sacrifices_in(cost) > 0),
    decreases cost.len(),
{
    if cost.len() > 0 {
        let front = cost.drop_last();
        lemma_part_there(front);
        assert(cost =~= front.push(cost.last()));
        assert forall|part: Part| #[trigger] cost.contains(part) == (front.contains(part)
            || cost.last() == part) by {
            if front.contains(part) {
                let i = choose|i: int| 0 <= i < front.len() && front[i] == part;
                assert(cost[i] == part);
            }
            if cost.contains(part) && cost.last() != part {
                let i = choose|i: int| 0 <= i < cost.len() && cost[i] == part;
                assert(front[i] == part);
            }
            if cost.last() == part {
                assert(cost[cost.len() - 1] == part);
            }
        }
    }
}

// Spec: MANA-4.1
// Why: an activation pays, then adds mana or goes on the stack, and kills no
// creature.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_used(s: State, number: nat, ability: nat, spend: Five<nat>, target: Option<Target<nat>>)
    requires
        playable(s),
        chooser(s) is None,
        legal(s, Move::Activate(number, ability, spend, target)),
    ensures
        ({
            let side = s.actor();
            let me = s.player(side);
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            let used = s.cards[card as int].abilities[ability as int];
            &&& on_field(me.battlefield, number)
            &&& pays_mana(me.pool, spend, mana_in(used.cost))
            &&& used.cost.contains(Part::Tap) ==> !me.battlefield[i].tapped
            &&& apply(s, Move::Activate(number, ability, spend, target)) == Step::Next(
                State {
                    passed: false,
                    stack: if mana_only(used.effects) {
                        s.stack
                    } else {
                        s.stack.push(
                            StackItem { controller: side, card, ability: Some(ability), source: number, target },
                        )
                    },
                    ..s
                }.with(side, after_using(me, used, i, spend)),
            )
        }),
{
    let m = Move::Activate(number, ability, spend, target);
    let side = s.actor();
    let me = s.player(side);
    let field = me.battlefield;
    let i = find(field, number);
    lemma_find(field, number);
    let card = field[i].card;
    let used = s.cards[card as int].abilities[ability as int];
    lemma_part_there(used.cost);
    assert(taps_in(used.cost) > 0 || sacrifices_in(used.cost) > 0);
    let mana = |k: int|
        if mana_only(used.effects) {
            added(used.effects).at(k) as int
        } else {
            0
        };
    assert(spend.at(0) <= me.pool.at(0) && spend.at(1) <= me.pool.at(1));
    assert(spend.at(2) <= me.pool.at(2) && spend.at(3) <= me.pool.at(3));
    assert(spend.at(4) <= me.pool.at(4));
    let t = effect_of_move(s, m)->Next_0;
    let after = after_using(me, used, i, spend);
    assert(t.player(side).pool =~= after.pool);
    assert(t.player(side) == after);
    assert(standing(s));
    assert forall|x: int| 0 <= x < after.battlefield.len() implies !dies(
        s.cards,
        #[trigger] after.battlefield[x],
    ) by {
        if used.cost.contains(Part::Sacrifice) {
            assert(after.battlefield[x] == field[if x < i {
                x
            } else {
                x + 1
            }]);
        } else {
            assert(!dies(s.cards, field[x]));
        }
    }
    assert(t.player(side.spec_other()) == s.player(side.spec_other()));
    if used.cost.contains(Part::Sacrifice) {
        assert(after.battlefield =~= field.remove(i));
        lemma_unshared_left(s.cards, field, i);
    } else {
        assert(after.battlefield.map_values(|p: Permanent<nat>| p.card) =~= field.map_values(
            |p: Permanent<nat>| p.card,
        ));
        lemma_same_names(s.cards, after.battlefield, field);
    }
    lemma_settled_alive(s, m, t);
}

// Spec: MANA-4.1
// Why: a list adds to its controller's pool what its effects add, and to no
// other.
proof fn lemma_run_pool(s: State, item: StackItem<nat>, effects: Seq<Effect>, side: Side, k: int)
    requires
        0 <= k < 5,
    ensures
        run_effects(s, item, effects).player(side).pool.at(k) == s.player(side).pool.at(k) + if side
            == item.controller {
            added(effects).at(k)
        } else {
            0
        },
        run_effects(s, item, effects).phase == s.phase,
        !(exists|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is AddMana) ==> added(
            effects,
        ).at(k) == 0,
    decreases effects.len(),
{
    if effects.len() > 0 {
        let before = effects.drop_last();
        lemma_run_pool(s, item, before, side, k);
        assert forall|j: int| 0 <= j < before.len() implies #[trigger] before[j] == effects[j] by {}
        assert(effects.last() == effects[effects.len() - 1]);
        let x = run_effects(s, item, before);
        let t = act(x, item, effects.last());
        assert(t.phase == x.phase);
    }
}

// Spec: MANA-4.1
// Why: outside activations and mana spell resolution, pools can only shrink or stay unchanged.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_pool_does_not_grow()
    ensures
        forall|s: State, m: Move, side: Side, k: int|
            #![trigger apply(s, m), s.player(side).pool.at(k)]
            playable(s) && legal(s, m) && !(m is Activate) && !resolves_mana(s, m) && 0 <= k < 5 ==> (apply(s, m)
                matches Step::Next(t) ==> t.player(side).pool.at(k) <= s.player(side).pool.at(k)),
{
    assert forall|s: State, m: Move, side: Side, k: int|
        #![trigger apply(s, m), s.player(side).pool.at(k)]
        playable(s) && legal(s, m) && !(m is Activate) && !resolves_mana(s, m) && 0 <= k < 5 implies (apply(s, m)
        matches Step::Next(t) ==> t.player(side).pool.at(k) <= s.player(side).pool.at(k)) by {
        if let Move::Cast(card, spend, target) = m {
            assert(spend.at(k) <= s.player(s.actor()).pool.at(k));
        }
        if resolves(s, m) && !creature_spell(s.cards, s.stack.last()) {
            let popped = popped(s);
            lemma_run_pool(popped, s.stack.last(), effects_of_item(s.cards, s.stack.last()), side, k);
        }
        if m is Pass && s.passed && s.stack.len() == 0 && (s.phase is DeclareBlockers || s.phase is EarlyDamage) {
            let u = enter_damage(s);
            assert(damage_step(u).player(side).pool == u.player(side).pool);
        }
    }
}

// Spec: MANA-4.1
// Why: a resolving mana spell adds to its controller's pool, unless the step
// moves on and empties it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_pool_after_resolving(s: State, side: Side, k: int)
    requires
        playable(s),
        legal(s, Move::Pass),
        resolves_mana(s, Move::Pass),
        0 <= k < 5,
    ensures
        apply(s, Move::Pass) matches Step::Next(t) ==> t.player(side).pool.at(k) == if t.phase
            != s.phase {
            0
        } else if side == s.stack.last().controller && (mana_only(
            effects_of_item(s.cards, s.stack.last()),
        ) || has_legal_target(s, s.stack.last())) {
            s.player(side).pool.at(k) + added(effects_of_item(s.cards, s.stack.last())).at(k)
        } else {
            s.player(side).pool.at(k)
        },
{
    let item = s.stack.last();
    let popped = popped(s);
    let effects = effects_of_item(s.cards, item);
    assert(has_legal_target(popped, item) == has_legal_target(s, item));
    lemma_resolve_keeps(s);
    lemma_run_pool(popped, item, effects, side, k);
}

// Spec: MANA-4.1
// Why: mana abilities pay out immediately, while mana spells pay out on resolution.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn mana_4_1()
    ensures MANA_4_1(),
{
    assert forall|s: State, number: nat, ability: nat, spend: Five<nat>, target: Option<Target<nat>>|
        playable(s) && chooser(s) is None && #[trigger] legal(
            s,
            Move::Activate(number, ability, spend, target),
        ) implies {
        let side = s.actor();
        let me = s.player(side);
        let i = find(me.battlefield, number);
        let card = me.battlefield[i].card;
        let used = s.cards[card as int].abilities[ability as int];
        &&& on_field(me.battlefield, number)
        &&& pays_mana(me.pool, spend, mana_in(used.cost))
        &&& used.cost.contains(Part::Tap) ==> !me.battlefield[i].tapped
        &&& apply(s, Move::Activate(number, ability, spend, target)) matches Step::Next(t)
        &&& t == State {
            passed: false,
            stack: if mana_only(used.effects) {
                s.stack
            } else {
                s.stack.push(StackItem { controller: side, card, ability: Some(ability), source: number, target })
            },
            ..s
        }.with(side, after_using(me, used, i, spend))
    } by {
        lemma_used(s, number, ability, spend, target);
    }
    lemma_pool_does_not_grow();
    assert forall|s: State, side: Side, k: int|
        #![trigger apply(s, Move::Pass), s.player(side).pool.at(k)]
        playable(s) && legal(s, Move::Pass) && resolves_mana(s, Move::Pass) && 0 <= k < 5 implies
        (apply(s, Move::Pass) matches Step::Next(t) ==> t.player(side).pool.at(k) == if t.phase
        != s.phase {
        0
    } else if side == s.stack.last().controller && (mana_only(
        effects_of_item(s.cards, s.stack.last()),
    ) || has_legal_target(s, s.stack.last())) {
        s.player(side).pool.at(k) + added(effects_of_item(s.cards, s.stack.last())).at(k)
    } else {
        s.player(side).pool.at(k)
    }) by {
        lemma_pool_after_resolving(s, side, k);
    }
}

// Spec: KEY-1.16
// Why: what the walk chooses it had already chosen or found in the queue.
proof fn lemma_walk_from(held: ManaCost, v: Sight, queue: Seq<nat>, chosen: Seq<nat>, i: int)
    requires
        0 <= i < walk(held, v, queue, chosen).len(),
    ensures
        chosen.contains(walk(held, v, queue, chosen)[i]) || queue.contains(
            walk(held, v, queue, chosen)[i],
        ),
    decreases queue.len(),
{
    if queue.len() == 0 {
        assert(chosen.contains(chosen[i]));
    } else {
        let tail = queue.drop_first();
        let longer = chosen.push(queue[0]);
        let next = if counts(held, v, together(v.game.cards, longer), None) { longer } else { chosen };
        let x = walk(held, v, queue, chosen)[i];
        lemma_walk_from(held, v, tail, next, i);
        if tail.contains(x) {
            let j = choose|j: int| 0 <= j < tail.len() && tail[j] == x;
            assert(queue[j + 1] == x);
        } else {
            let j = choose|j: int| 0 <= j < next.len() && next[j] == x;
            if j < chosen.len() {
                assert(chosen[j] == x);
            } else {
                assert(queue[0] == x);
            }
        }
    }
}

// Spec: KEY-1.16
// Why: the first creature of the plan is one that can stay on the battlefield.
proof fn lemma_planned(held: ManaCost, v: Sight)
    requires
        plan(held, v).len() > 0,
    ensures
        ({
            let c = plan(held, v)[0];
            c < v.game.cards.len() && v.game.cards[c as int].kind is Creature ==> !duplicate_legend(
                v.game.cards,
                mine(v).battlefield,
                c,
            )
        }),
{
    let c = plan(held, v)[0];
    lemma_walk_from(held, v, candidates(v), Seq::empty(), 0);
    let j = choose|j: int| 0 <= j < candidates(v).len() && candidates(v)[j] == c;
    let cards = v.game.cards;
    let order = Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards));
    lemma_listing_from(creature_runs(v, order), j);
}

/// A cast that leaves no name shared: all but a legendary creature already had.
pub open spec fn sound(v: Sight, m: Move) -> bool {
    m matches Move::Cast(c, _, _) ==> (c < v.game.cards.len() && v.game.cards[c as int].kind is Creature
        && v.game.cards[c as int].supertypes.legendary ==> !duplicate_legend(
        v.game.cards,
        mine(v).battlefield,
        c,
    ))
}

pub open spec fn sound_step(v: Sight, m: Option<Move>) -> bool {
    m matches Some(x) ==> sound(v, x)
}

// Spec: KEY-1.16
// Why: making mana towards a sound use casts nothing else.
proof fn lemma_toward_sound(
    held: ManaCost,
    v: Sight,
    cost: ManaCost,
    later: ManaCost,
    used: Seq<nat>,
    source: Option<int>,
    deed: Use,
)
    requires
        deed matches Use::Cast(card, target) ==> sound(v, Move::Cast(card, no_mana(), target)),
    ensures
        sound(v, toward(held, v, cost, later, used, source, deed)),
{
}

// Spec: KEY-1.16
// Why: an instant is no creature, so casting the one chosen is sound.
proof fn lemma_instant_sound(held: ManaCost, v: Sight, wish: Wish, target: Option<Target<nat>>)
    ensures
        instant(held, v, wish) matches Some(c) ==> sound(v, casting(held, v, c, target)),
{
    hide(toward);
    hide(wanted_instant);
    lemma_first(v.game.cards.len(), |c: int| wanted_instant(held, v, wish, c));
    if let Some(c) = instant(held, v, wish) {
        reveal(wanted_instant);
        lemma_toward_sound(
            held,
            v,
            cast_price(v.game, c, target),
            ManaCost::zero(),
            seq![c as nat],
            None,
            Use::Cast(c as nat, target),
        );
    }
}

// Spec: KEY-1.16
// Why: an ability casts nothing.
proof fn lemma_using_sound(held: ManaCost, v: Sight, i: int, ability: int, target: Target<nat>)
    ensures
        sound(v, using(held, v, i, ability, target)),
{
    hide(toward);
    let p = mine(v).battlefield[i];
    let parts = v.game.cards[p.card as int].abilities[ability].cost;
    lemma_toward_sound(
        held,
        v,
        mana_in(parts),
        ManaCost::zero(),
        Seq::empty(),
        own_source(held, parts, i),
        Use::Activate(p.number, ability as nat, Some(target)),
    );
}

// Spec: KEY-1.16
// Why: the finishing step casts only instants.
proof fn lemma_finish_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, finish(held, v)),
{
    hide(casting);
    hide(using);
    hide(instant);
    hide(source);
    hide(usable);
    let face = Target::<nat>::Player(v.me.spec_other());
    lemma_instant_sound(held, v, Wish::Kills, Some(face));
    assert forall|i: int, a: int| #[trigger] sound(v, using(held, v, i, a, face)) by {
        lemma_using_sound(held, v, i, a, face);
    }
}

// Spec: KEY-1.16
// Why: removal casts only instants.
proof fn lemma_remove_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, remove(held, v)),
{
    hide(casting);
    hide(using);
    hide(instant);
    hide(least);
    hide(usable);
    hide(victim);
    hide(prey);
    if let Some(c) = instant(held, v, Wish::Removes) {
        lemma_instant_sound(
            held,
            v,
            Wish::Removes,
            Some(creature_at(theirs(v).battlefield, prey(held, v, c)->0)),
        );
    }
    assert forall|i: int, a: int, t: Target<nat>| #[trigger] sound(v, using(held, v, i, a, t)) by {
        lemma_using_sound(held, v, i, a, t);
    }
}

// Spec: KEY-1.16
// Why: answering, clearing and pumping cast only instants.
proof fn lemma_attack_steps_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, answer(held, v)),
        sound_step(v, clear(held, v)),
        sound_step(v, ready_pump(held, v)),
        sound_step(v, pump(held, v)),
{
    hide(remove);
    hide(casting);
    hide(instant);
    hide(lands_needed);
    hide(sources);
    hide(prepares);
    hide(pumped);
    lemma_remove_sound(held, v);
    lemma_instant_sound(held, v, Wish::Pumps, pumped(v));
}

// Spec: KEY-1.16
// Why: a mana spell is an instant.
proof fn lemma_ritual_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, ritual(held, v)),
{
    hide(toward);
    hide(brings);
    hide(ritual_target);
    hide(unlocked);
    hide(candidates);
    lemma_first(v.game.cards.len(), |c: int| brings(held, v, c));
    if let Some(c) = first(v.game.cards.len(), |c: int| brings(held, v, c)) {
        reveal(brings);
        let mana = added(v.game.cards[c].effects);
        let target = ritual_target(held, v, c)->0;
        let price = cast_price(v.game, c, target);
        let creature = candidates(v)[unlocked(held, v, price, mana)->0];
        lemma_toward_sound(
            held,
            v,
            price,
            rest(v.game.cards[creature as int].cost, mana),
            seq![c as nat],
            None,
            Use::Cast(c as nat, target),
        );
    }
}

// Spec: KEY-1.16
// Why: creatures are cast from the plan.
proof fn lemma_creatures_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, creatures(held, v)),
{
    hide(toward);
    hide(plan);
    let chosen = plan(held, v);
    if chosen.len() > 0 {
        lemma_planned(held, v);
        lemma_toward_sound(
            held,
            v,
            v.game.cards[chosen[0] as int].cost,
            together(v.game.cards, chosen.drop_first()),
            chosen,
            None,
            Use::Cast(chosen[0], None),
        );
    }
}

// Spec: KEY-1.16
// Why: burning casts instants, and playing a land casts nothing.
proof fn lemma_burn_sound(held: ManaCost, v: Sight)
    ensures
        sound_step(v, burn(held, v)),
        sound_step(v, land(v)),
{
    hide(casting);
    hide(instant);
    hide(price_target);
    hide(land_wanted);
    hide(best_land);
    if let Some(c) = instant(held, v, Wish::Damages) {
        let target = match price_target(held, v, Wish::Damages, c) {
            Some(target) => target,
            None => Target::Player(v.me.spec_other()),
        };
        lemma_instant_sound(held, v, Wish::Damages, Some(target));
    }
}

// Spec: KEY-1.16
// Why: every step with priority is sound, so the first that applies is.
proof fn lemma_priority_sound(held: ManaCost, v: Sight)
    ensures
        sound(v, with_priority(held, v)),
{
    hide(finish);
    hide(answer);
    hide(clear);
    hide(ready_pump);
    hide(pump);
    hide(ritual);
    hide(creatures);
    hide(burn);
    hide(land);
    lemma_finish_sound(held, v);
    lemma_attack_steps_sound(held, v);
    lemma_ritual_sound(held, v);
    lemma_creatures_sound(held, v);
    lemma_burn_sound(held, v);
}

// Spec: KEY-1.16
// Why: a legendary creature already controlled is never the card cast.
pub proof fn key_1_16()
    ensures KEY_1_16(),
{
    hide(with_priority);
    hide(kept_legend);
    assert forall|held: ManaCost, v: Sight| v.game.priority is Some implies sound(
        v,
        #[trigger] choice(held, v),
    ) by {
        lemma_priority_sound(held, v);
        assert(sound(v, kept_legend(v))) by {
            reveal(kept_legend);
        }
    }
}

// ---- Events. ----

// Spec: LOG-1.1
// Why: replaying a move is making it.
pub proof fn log_1_1()
    ensures LOG_1_1(),
{
    assert forall|s: State, m: Move| playable(s) && calm(s) && #[trigger] legal(s, m) implies rebuild(
        s,
        events(s, m),
    ) == Some(apply(s, m)) by {
        lemma_replays(s, m);
    }
    assert forall|s: State, side: Side, number: nat, card: nat, ability: nat, target: Option<
        Target<nat>,
    >| !on_field(s.player(side).battlefield, number) implies #[trigger] rebuild(
        s,
        seq![Event::Activation(side, number, card, ability, target)],
    ) is None by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, side: Side, card: nat| side != s.active implies #[trigger] rebuild(
        s,
        seq![Event::Drawn(side, card)],
    ) is None by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, side: Side, card: nat, number: nat| #[trigger] rebuild(
        s,
        seq![Event::Entering(side, card, number)],
    ) is None by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State| s.stack.len() == 0 implies #[trigger] rebuild(
        s,
        seq![Event::Resolving],
    ) is None by {
        lemma_one(s, Event::Resolving);
    }
    assert forall|s: State, side: Side, what: Awaited| #[trigger] rebuild(
        s,
        seq![Event::Await(side, what)],
    ) is Some implies match what {
        Awaited::Keep(_) => chooser(s) == Some(side),
        Awaited::Blocks => side == s.active.spec_other(),
        _ => side == s.active,
    } by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, turn: nat, side: Side| #[trigger] rebuild(
        s,
        seq![Event::TurnBegun(turn, side)],
    ) is Some implies side == s.active.spec_other() by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, side: Side| #[trigger] rebuild(
        s,
        seq![Event::PoolEmptied(side)],
    ) is Some implies s.player(side).pool != no_mana() by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, side: Side, passed: bool| #[trigger] rebuild(
        s,
        seq![Event::GivenPriority(side, passed)],
    ) is Some implies side == if passed {
        s.actor().spec_other()
    } else {
        holder(s, blank())
    } by {
        reveal_with_fuel(check, 2);
    }
    assert forall|s: State, side: Side, amount: nat| #[trigger] rebuild(
        s,
        Seq::empty().push(Event::Resolving).push(Event::LifeGained(side, amount)),
    ) is Some implies s.stack.len() > 0 && side == s.stack.last().controller by {
        let said = Seq::empty().push(Event::Resolving).push(Event::LifeGained(side, amount));
        assert(said.drop_first() =~= seq![Event::LifeGained(side, amount)]);
        reveal_with_fuel(check, 3);
        reveal_with_fuel(replay, 2);
    }
    assert forall|s: State, side: Side, amount: nat| #[trigger] rebuild(
        s,
        seq![Event::LifeGained(side, amount)],
    ) is Some implies lifelinking(s, side) by {
        reveal_with_fuel(check, 2);
    }
}

// Spec: LOG-1.2
// Why: a legend's chooser has priority after every move.
pub proof fn lemma_calm(s: State, m: Move)
    ensures
        apply(s, m) matches Step::Next(t) ==> calm(t),
{
    if let Step::Next(t) = effect_of_move(s, m) {
        if t.priority is Some && t.a.life != 0 && t.b.life != 0 {
            let u = State { a: bury(t.cards, t.a), b: bury(t.cards, t.b), ..t };
            if let Some(side) = chooser(u) {
                assert(chooser(State { priority: Some(side), ..u }) == chooser(u));
            }
        }
    }
}

// Spec: LOG-1.2
// Why: a game's log replays as far as the game has come, move by move.
pub proof fn lemma_logged(start: State, moves: Seq<Move>)
    requires
        playable(start),
        calm(start),
    ensures
        replay(start, logged(start, moves).1) == Some(logged(start, moves).0),
        logged(start, moves).0 matches Step::Next(s) ==> playable(s) && calm(s),
        check(start, blank(), logged(start, moves).1),
        logged(start, moves).0 is Next ==> recall(start, blank(), logged(start, moves).1)
            == blank(),
    decreases moves.len(),
{
    hide(legal);
    hide(events);
    hide(apply);
    hide(playable);
    hide(calm);
    hide(replay);
    hide(check);
    hide(recall);
    if moves.len() == 0 {
        reveal(replay);
        reveal(check);
        reveal(recall);
    } else {
        lemma_logged(start, moves.drop_last());
        let (reached, said) = logged(start, moves.drop_last());
        let m = moves.last();
        if let Step::Next(s) = reached {
            if legal(s, m) {
                lemma_replays(s, m);
                lemma_keeps_playable(s, m);
                lemma_then(start, said, events(s, m), s);
                lemma_check_then(start, blank(), said, events(s, m), s);
                lemma_calm(s, m);
            }
        }
    }
}

// Spec: LOG-1.2
// Why: a game's start is one such start.
pub proof fn log_1_2()
    ensures LOG_1_2(),
{
    assert forall|start: State, moves: Seq<Move>| playable(start) && calm(start) implies rebuild(
        start,
        (#[trigger] logged(start, moves)).1,
    ) == Some(logged(start, moves).0) by {
        lemma_logged(start, moves);
    }
    assert forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        dealable(cards, a) && dealable(cards, b) && cards_sound(cards) implies {
        let start = #[trigger] opening(cards, a, b, seed, g);
        playable(start) && calm(start)
    } by {
        lemma_opening(cards, a, b, seed, g);
        let start = opening(cards, a, b, seed, g);
        assert(!conflicted(cards, start.a.battlefield));
        assert(!conflicted(cards, start.b.battlefield));
    }
}

// Spec: LOG-1.3
// Why: priority and keeping are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_priority()
    ensures order_of_priority(),
{
    assert forall|cards: Seq<Face>, p: Player, side: Side| #[trigger] deaths(cards, p, side)
        == p.battlefield.filter(|x: Permanent<nat>| dies(cards, x)).map_values(
        |x: Permanent<nat>|
            Event::Died(
                side,
                x.number,
                x.card,
                if toughness(cards, x) == 0 {
                    Death::Toughness
                } else {
                    Death::Damage
                },
            ),
    ) by {
        assert(deaths(cards, p, side) =~= p.battlefield.filter(
            |x: Permanent<nat>| dies(cards, x),
        ).map_values(
            |x: Permanent<nat>|
                Event::Died(
                    side,
                    x.number,
                    x.card,
                    if toughness(cards, x) == 0 {
                        Death::Toughness
                    } else {
                        Death::Damage
                    },
                ),
        ));
    }
}

// Spec: LOG-1.3
// Why: a land and casting are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_plays()
    ensures order_of_plays(),
{
}

// Spec: LOG-1.3
// Why: activating are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_activating()
    ensures order_of_activating(),
{
}

// Spec: LOG-1.3
// Why: attacks and blocks are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_declaring()
    ensures order_of_declaring(),
{
    hide(effect_of_move);
    hide(strike_events);
    hide(advance_events);
    hide(resolve_events);
    hide(grant_events);
    hide(finish_turn_events);
    hide(activate_events);
}

// Spec: LOG-1.3
// Why: discarding and done are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_discarding()
    ensures order_of_discarding(),
{
}

// Spec: LOG-1.3
// Why: the passes are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_passes()
    ensures order_of_passes(),
{
}

// Spec: LOG-1.3
// Why: resolving and effects are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_resolving()
    ensures order_of_resolving(),
{
}

// Spec: LOG-1.3
// Why: the steps are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_steps()
    ensures order_of_steps(),
{
    assert forall|s: State| #[trigger] enter(s, Phase::Cleanup).player(s.active).hand == s.player(
        s.active,
    ).hand by {}
}

// Spec: LOG-1.3
// Why: combat's events are written as that order.
#[verifier::spinoff_prover]
pub proof fn lemma_order_of_combat()
    ensures order_of_combat(),
{
}

// Spec: LOG-1.3
// Why: what the rules report is written as that order.
pub proof fn log_1_3()
    ensures LOG_1_3(),
{
    lemma_order_of_priority();
    lemma_order_of_plays();
    lemma_order_of_activating();
    lemma_order_of_declaring();
    lemma_order_of_discarding();
    lemma_order_of_passes();
    lemma_order_of_resolving();
    lemma_order_of_steps();
    lemma_order_of_combat();
}

// Spec: LOG-1.4
// Why: each move's rules are said where they apply.
#[verifier::spinoff_prover]
proof fn lemma_logged_justified()
    ensures
        forall|s: State, m: Move, k: int|
            playable(s) && calm(s) && legal(s, m) && 0 <= k < events(s, m).len() ==> (#[trigger] replay(
                s,
                events(s, m).take(k),
            ) matches Some(Step::Next(mid)) && justified(mid, events(s, m)[k])),
{
    assert forall|s: State, m: Move, k: int|
        playable(s) && calm(s) && legal(s, m) && 0 <= k < events(s, m).len() implies (
    #[trigger] replay(s, events(s, m).take(k)) matches Some(Step::Next(mid)) && justified(
        mid,
        events(s, m)[k],
    )) by {
        lemma_replays(s, m);
        lemma_fair_prefix(s, events(s, m), k);
    }
}

// Spec: LOG-1.4
// Why: what resolves deals its own damage.
#[verifier::spinoff_prover]
proof fn lemma_resolving_sources()
    ensures
        forall|s: State, i: int|
            s.stack.len() > 0 && 0 <= i < resolve_events(s).len() ==> (#[trigger] resolve_events(s)[i]
                matches Event::Damaged(source, _, _, _) ==> source == if s.stack.last().ability is None {
                Source::Spell(s.stack.last().card)
            } else {
                Source::Permanent(s.stack.last().source)
            }),
{
    assert forall|s: State, i: int|
        s.stack.len() > 0 && 0 <= i < resolve_events(s).len() implies (#[trigger] resolve_events(
        s,
    )[i] matches Event::Damaged(source, _, _, _) ==> source == if s.stack.last().ability is None {
        Source::Spell(s.stack.last().card)
    } else {
        Source::Permanent(s.stack.last().source)
    }) by {
        lemma_resolving_source(s, i);
    }
}

// Spec: LOG-1.4
// Why: each hit of combat is listed under what deals it.
#[verifier::spinoff_prover]
proof fn lemma_combat_sources()
    ensures
        forall|s: State, i: int|
            0 <= i < combat_events(s).len() && (#[trigger] combat_events(s)[i]) is Damaged ==> exists|
                p: Permanent<nat>,
            |
                {
                    &&& s.a.battlefield.contains(p) || s.b.battlefield.contains(p)
                    &&& !(p.combat is Idle)
                    &&& #[trigger] dealt_by(s.cards, p, combat_events(s)[i])
                },
{
    assert forall|s: State, i: int|
        0 <= i < combat_events(s).len() && (#[trigger] combat_events(s)[i]) is Damaged implies exists|
        p: Permanent<nat>,
    |
        {
            &&& s.a.battlefield.contains(p) || s.b.battlefield.contains(p)
            &&& !(p.combat is Idle)
            &&& #[trigger] dealt_by(s.cards, p, combat_events(s)[i])
        } by {
        let p = lemma_combat_source(s, i);
        assert(dealt_by(s.cards, p, combat_events(s)[i]));
    }
}

// Spec: LOG-1.4
// Why: the three above are its first clauses; legality gives the others.
pub proof fn log_1_4()
    ensures LOG_1_4(),
{
    lemma_logged_justified();
    lemma_resolving_sources();
    lemma_combat_sources();
}

} // verus!
