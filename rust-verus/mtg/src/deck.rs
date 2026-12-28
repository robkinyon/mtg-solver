//! Decks, and lists in card order.

#[cfg(verus_only)]
use crate::cards::*;
use vstd::prelude::*;

verus! {

/// Each card of `runs` as many times as its count, in the order given.
pub open spec fn listing<C>(runs: Seq<(C, nat)>) -> Seq<C>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        let (card, count) = runs.last();
        listing(runs.drop_last()) + Seq::new(count, |i: int| card)
    }
}

/// The copies of the card called `name` that `entries`, each a name and a count,
/// ask for.
pub open spec fn copies(entries: Seq<(Seq<char>, nat)>, name: Seq<char>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        copies(entries.drop_last(), name) + if entries.last().0 == name {
            entries.last().1
        } else {
            0
        }
    }
}

/// The cards that `entries` ask for in all.
pub open spec fn size(entries: Seq<(Seq<char>, nat)>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        size(entries.drop_last()) + entries.last().1
    }
}

/// Entries that make a deck: cards of the file, each at most once, and not too
/// many in all.
pub open spec fn valid(cards: Seq<Face>, entries: Seq<(Seq<char>, nat)>) -> bool {
    &&& forall|i: int|
        0 <= i < entries.len() ==> exists|c: int|
            0 <= c < cards.len() && (#[trigger] cards[c]).name == (#[trigger] entries[i]).0
    &&& forall|i: int, j: int|
        0 <= i < j < entries.len() ==> (#[trigger] entries[i]).0 != (#[trigger] entries[j]).0
    &&& size(entries) <= MOST_CARDS
}

/// A deck as how many copies it holds of each card of the file, in card order.
pub open spec fn deck_of(cards: Seq<Face>, entries: Seq<(Seq<char>, nat)>) -> Seq<nat> {
    Seq::new(cards.len(), |c: int| copies(entries, cards[c].name))
}

/// The cards of a deck, in card order: what is shuffled.
pub open spec fn card_order(deck: Seq<nat>) -> Seq<nat> {
    listing(Seq::new(deck.len(), |c: int| (c as nat, deck[c])))
}

} // verus!
