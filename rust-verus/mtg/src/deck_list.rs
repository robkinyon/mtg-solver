//! Decks as the program holds them, held to [`crate::deck`].

use crate::cards::MOST_CARDS;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::cards_of;
use crate::load::{same, Card};
#[cfg(verus_only)]
use crate::load::faces_of;
#[cfg(verus_only)]
use crate::rules::total;
#[cfg(verus_only)]
use crate::sums::*;
use vstd::prelude::*;

verus! {

pub fn list<C: Copy>(runs: &[(C, usize)]) -> (cards: Vec<C>)
    ensures
        cards@ == listing(runs@.map_values(|run: (C, usize)| (run.0, run.1 as nat))),
{
    let ghost all = runs@.map_values(|run: (C, usize)| (run.0, run.1 as nat));
    let mut cards = Vec::new();
    let mut i = 0;
    while i < runs.len()
        invariant
            i <= runs@.len(),
            all == runs@.map_values(|run: (C, usize)| (run.0, run.1 as nat)),
            cards@ == listing(all.take(i as int)),
        decreases runs@.len() - i,
    {
        let (card, count) = runs[i];
        let mut copy = 0;
        while copy < count
            invariant
                i < runs@.len(),
                copy <= count,
                all == runs@.map_values(|run: (C, usize)| (run.0, run.1 as nat)),
                cards@ == listing(all.take(i as int)) + Seq::new(copy as nat, |j: int| card),
            decreases count - copy,
        {
            cards.push(card);
            copy += 1;
            assert(cards@ =~= listing(all.take(i as int)) + Seq::new(copy as nat, |j: int| card));
        }
        i += 1;
        assert(all.take(i as int).drop_last() == all.take(i - 1));
    }
    assert(all.take(i as int) == all);
    cards
}

/// Each entry's name and count, as [`crate::deck`] speaks of them.
pub open spec fn entries_of(entries: Seq<(Vec<char>, usize)>) -> Seq<(Seq<char>, nat)> {
    entries.map_values(|entry: (Vec<char>, usize)| (entry.0@, entry.1 as nat))
}

/// How many copies a deck holds of each card of the file.
pub struct Deck {
    counts: Vec<usize>,
}

impl View for Deck {
    type V = Seq<nat>;

    closed spec fn view(&self) -> Seq<nat> {
        self.counts@.map_values(|count: usize| count as nat)
    }
}

impl Deck {
    #[verifier::type_invariant]
    spec fn fits(&self) -> bool {
        total(self@) <= MOST_CARDS
    }

    /// The deck that `entries`, each a name and a count, make of the cards of a
    /// file.
    pub fn new(cards: &[Card], entries: &[(Vec<char>, usize)]) -> (deck: Option<Deck>)
        requires
            faces_of(cards@).map_values(|c: Face| c.name).no_duplicates(),
        ensures
            deck is Some <==> valid(faces_of(cards@), entries_of(entries@)),
            deck matches Some(deck) ==> deck@ == deck_of(faces_of(cards@), entries_of(entries@)),
    {
        let ghost faces = faces_of(cards@);
        let ghost all = entries_of(entries@);
        let ghost names = faces.map_values(|c: Face| c.name);
        let mut counts: Vec<usize> = Vec::new();
        while counts.len() < cards.len()
            invariant
                counts@.len() <= cards@.len(),
                forall|c: int| 0 <= c < counts@.len() ==> #[trigger] counts@[c] == 0,
            decreases cards@.len() - counts@.len(),
        {
            counts.push(0);
        }
        let mut seen: Vec<bool> = Vec::new();
        while seen.len() < cards.len()
            invariant
                seen@.len() <= cards@.len(),
                forall|c: int| 0 <= c < seen@.len() ==> !#[trigger] seen@[c],
            decreases cards@.len() - seen@.len(),
        {
            seen.push(false);
        }
        let mut sum = 0;
        let mut i = 0;
        proof {
            lemma_total_zero(counts@.map_values(|count: usize| count as nat));
        }
        while i < entries.len()
            invariant
                i <= entries@.len(),
                faces == faces_of(cards@),
                all == entries_of(entries@),
                names == faces.map_values(|c: Face| c.name),
                names.no_duplicates(),
                counts@.len() == cards@.len(),
                seen@.len() == cards@.len(),
                sum == size(all.take(i as int)),
                sum <= MOST_CARDS,
                valid(faces, all.take(i as int)),
                forall|c: int|
                    0 <= c < cards@.len() ==> #[trigger] counts@[c] == copies(
                        all.take(i as int),
                        faces[c].name,
                    ),
                forall|c: int|
                    0 <= c < cards@.len() ==> (#[trigger] seen@[c] <==> exists|j: int|
                        0 <= j < i && (#[trigger] all[j]).0 == faces[c].name),
                total(counts@.map_values(|count: usize| count as nat)) == sum,
            decreases entries@.len() - i,
        {
            let name = entries[i].0.as_slice();
            let count = entries[i].1;
            proof {
                lemma_next_entry(all, i as int);
                assert(all[i as int] == (name@, count as nat));
            }
            let mut c = 0;
            while c < cards.len() && !same(cards[c].name.as_slice(), name)
                invariant
                    c <= cards@.len(),
                    faces == faces_of(cards@),
                    forall|d: int| 0 <= d < c ==> (#[trigger] faces[d]).name != name@,
                decreases cards@.len() - c,
            {
                assert(faces[c as int].name == cards@[c as int].name@);
                c += 1;
            }
            if c == cards.len() {
                assert(!valid(faces, all)) by {
                    if valid(faces, all) {
                        let d = choose|d: int|
                            0 <= d < faces.len() && (#[trigger] faces[d]).name == (
                            #[trigger] all[i as int]).0;
                        assert(faces[d].name != name@);
                    }
                }
                return None;
            }
            assert(faces[c as int].name == name@);
            if seen[c] {
                proof {
                    let j = choose|j: int| 0 <= j < i && (#[trigger] all[j]).0 == faces[c as int].name;
                    assert(all[j].0 == all[i as int].0);
                }
                return None;
            }
            if count > MOST_CARDS - sum {
                proof {
                    lemma_size_prefix(all, i + 1);
                }
                return None;
            }
            proof {
                let now = counts@.map_values(|count: usize| count as nat);
                lemma_absent(all.take(i as int), name@);
                assert(counts@[c as int] == 0);
                lemma_total_update(now, c as int, count as nat);
                assert(counts@.update(c as int, count).map_values(|count: usize| count as nat)
                    =~= now.update(c as int, count as nat));
            }
            let ghost had = counts@;
            let ghost saw = seen@;
            counts.set(c, count);
            seen.set(c, true);
            sum += count;
            proof {
                let before = all.take(i as int);
                let after = all.take(i + 1);
                assert(after =~= before.push(all[i as int]));
                assert forall|d: int| 0 <= d < cards@.len() implies #[trigger] counts@[d] == copies(
                    after,
                    faces[d].name,
                ) by {
                    assert(had[d] == copies(before, faces[d].name));
                    if d != c {
                        assert(names[d] != names[c as int]);
                    }
                }
                assert forall|d: int| 0 <= d < cards@.len() implies (#[trigger] seen@[d] <==> exists|
                    j: int,
                |
                    0 <= j < i + 1 && (#[trigger] all[j]).0 == faces[d].name) by {
                    if d == c {
                        assert(all[i as int].0 == faces[d].name);
                    } else {
                        assert(names[d] != names[c as int]);
                        assert(seen@[d] == saw[d]);
                    }
                }
                assert forall|x: int, y: int| 0 <= x < y < after.len() implies (
                #[trigger] after[x]).0 != (#[trigger] after[y]).0 by {
                    if y == i {
                        assert(all[x] == after[x]);
                        assert(saw[c as int] <==> exists|j: int|
                            0 <= j < i && (#[trigger] all[j]).0 == faces[c as int].name);
                    } else {
                        assert(before[x] == after[x] && before[y] == after[y]);
                    }
                }
                assert forall|x: int| 0 <= x < after.len() implies exists|d: int|
                    0 <= d < faces.len() && (#[trigger] faces[d]).name == (
                    #[trigger] after[x]).0 by {
                    if x == i {
                        assert(faces[c as int].name == after[x].0);
                    } else {
                        assert(before[x] == after[x]);
                    }
                }
            }
            i += 1;
        }
        assert(all.take(i as int) =~= all);
        let deck = Deck { counts };
        assert(deck@ =~= deck_of(faces, all));
        Some(deck)
    }

    /// How many copies there are of each card.
    pub fn counts(&self) -> (counts: &[usize])
        ensures
            counts@.map_values(|count: usize| count as nat) == self@,
            forall|c: int| 0 <= c < counts@.len() ==> #[trigger] counts@[c] <= MOST_CARDS,
    {
        proof {
            use_type_invariant(self);
            assert forall|c: int| 0 <= c < self.counts@.len() implies #[trigger] self.counts@[c]
                <= MOST_CARDS by {
                lemma_total_has(self@, c);
            }
        }
        self.counts.as_slice()
    }

    /// The deck's cards in card order.
    pub fn cards(&self) -> (cards: Vec<usize>)
        ensures
            cards_of(cards@) == card_order(self@),
            cards@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < cards@.len() ==> #[trigger] cards@[i] < self@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        let ghost wanted = Seq::new(self@.len(), |c: int| (c as nat, self@[c]));
        let mut runs: Vec<(usize, usize)> = Vec::new();
        let mut c = 0;
        while c < self.counts.len()
            invariant
                c <= self.counts@.len() == self@.len(),
                runs@.len() == c,
                forall|d: int| 0 <= d < c ==> #[trigger] runs@[d] == (d as usize, self.counts@[d]),
            decreases self.counts@.len() - c,
        {
            runs.push((c, self.counts[c]));
            c += 1;
        }
        let cards = list(runs.as_slice());
        proof {
            let spoken = runs@.map_values(|run: (usize, usize)| (run.0, run.1 as nat));
            let f = |card: usize| card as nat;
            lemma_listing_map(spoken, f);
            assert(spoken.map_values(|run: (usize, nat)| (f(run.0), run.1)) =~= wanted);
            lemma_listing_len(wanted);
            assert(wanted.map_values(|run: (nat, nat)| run.1) =~= self@);
            assert(cards_of(cards@) =~= listing(wanted));
            assert forall|i: int| 0 <= i < cards@.len() implies #[trigger] cards@[i]
                < self@.len() by {
                lemma_listing_from(wanted, i);
                assert(cards_of(cards@)[i] == cards@[i] as nat);
            }
        }
        cards
    }
}

// Spec: DECK-1, a deck holds what its entries say.
// Why: the program lists cards by their places, the rules by their numbers.
proof fn lemma_listing_map<A, B>(runs: Seq<(A, nat)>, f: spec_fn(A) -> B)
    ensures
        listing(runs).map_values(f) == listing(runs.map_values(|run: (A, nat)| (f(run.0), run.1))),
    decreases runs.len(),
{
    let mapped = runs.map_values(|run: (A, nat)| (f(run.0), run.1));
    if runs.len() > 0 {
        lemma_listing_map(runs.drop_last(), f);
        assert(mapped.drop_last() =~= runs.drop_last().map_values(
            |run: (A, nat)| (f(run.0), run.1),
        ));
    }
    assert(listing(runs).map_values(f) =~= listing(mapped));
}

// Spec: SAFE-1, no count goes wrong.
// Why: a list is as long as its counts add to.
pub proof fn lemma_listing_len<C>(runs: Seq<(C, nat)>)
    ensures
        listing(runs).len() == total(runs.map_values(|run: (C, nat)| run.1)),
    decreases runs.len(),
{
    if runs.len() > 0 {
        lemma_listing_len(runs.drop_last());
        assert(runs.map_values(|run: (C, nat)| run.1).drop_last() =~= runs.drop_last().map_values(
            |run: (C, nat)| run.1,
        ));
    }
}

// Spec: SAFE-1, no index is out of range.
// Why: every card listed is the card of some run.
pub proof fn lemma_listing_from<C>(runs: Seq<(C, nat)>, i: int)
    requires
        0 <= i < listing(runs).len(),
    ensures
        exists|r: int| 0 <= r < runs.len() && (#[trigger] runs[r]).0 == listing(runs)[i] && runs[r].1
            > 0,
    decreases runs.len(),
{
    let front = listing(runs.drop_last());
    if i < front.len() {
        lemma_listing_from(runs.drop_last(), i);
        let r = choose|r: int|
            0 <= r < runs.len() - 1 && (#[trigger] runs.drop_last()[r]).0 == front[i]
                && runs.drop_last()[r].1 > 0;
        assert(runs[r] == runs.drop_last()[r]);
    } else {
        assert(runs[runs.len() - 1].0 == listing(runs)[i]);
    }
}

// Spec: DECK-1, a deck holds what its entries say.
// Why: the code reads the entries one at a time.
pub proof fn lemma_next_entry(entries: Seq<(Seq<char>, nat)>, i: int)
    requires
        0 <= i < entries.len(),
    ensures
        size(entries.take(i + 1)) == size(entries.take(i)) + entries[i].1,
        forall|name: Seq<char>| #[trigger]
            copies(entries.take(i + 1), name) == copies(entries.take(i), name) + if entries[i].0
                == name {
                entries[i].1
            } else {
                0
            },
{
    assert(entries.take(i + 1).drop_last() == entries.take(i));
}

// Spec: SAFE-1, no count goes wrong.
// Why: a name not yet listed has no copies.
proof fn lemma_absent(entries: Seq<(Seq<char>, nat)>, name: Seq<char>)
    requires
        forall|j: int| 0 <= j < entries.len() ==> (#[trigger] entries[j]).0 != name,
    ensures
        copies(entries, name) == 0,
    decreases entries.len(),
{
    if entries.len() > 0 {
        assert(entries[entries.len() - 1].0 != name);
        assert forall|j: int| 0 <= j < entries.len() - 1 implies (
        #[trigger] entries.drop_last()[j]).0 != name by {
            assert(entries[j].0 != name);
        }
        lemma_absent(entries.drop_last(), name);
    }
}

// Spec: DECK-1, a deck holds what its entries say.
// Why: entries refused partway are too many as a whole.
proof fn lemma_size_prefix(entries: Seq<(Seq<char>, nat)>, k: int)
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

} // verus!
