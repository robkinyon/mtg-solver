//! Decks, and lists in card order.

#[cfg(verus_only)]
use crate::rules::MOST_POWER;
use vstd::prelude::*;

verus! {

/// The most cards a deck may hold.
pub const MOST_CARDS: usize = 10_000;

/// Each card of `runs` as many times as its count, in the order given.
pub open spec fn listing<C>(runs: Seq<(C, usize)>) -> Seq<C>
    decreases runs.len(),
{
    if runs.len() == 0 {
        Seq::empty()
    } else {
        let (card, count) = runs.last();
        listing(runs.drop_last()) + Seq::new(count as nat, |i: int| card)
    }
}

/// The copies of `power` that `entries`, each a power and a count, ask for.
pub open spec fn copies(entries: Seq<(u8, usize)>, power: nat) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        copies(entries.drop_last(), power) + if entries.last().0 == power {
            entries.last().1 as nat
        } else {
            0
        }
    }
}

/// The cards that `entries` ask for in all.
pub open spec fn size(entries: Seq<(u8, usize)>) -> nat
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        size(entries.drop_last()) + entries.last().1 as nat
    }
}

/// Entries that make a deck: each power at most once, and not too many cards.
pub open spec fn valid(entries: Seq<(u8, usize)>) -> bool {
    &&& forall|i: int| 0 <= i < entries.len() ==> (#[trigger] entries[i]).0 <= MOST_POWER
    &&& forall|i: int, j: int|
        0 <= i < j < entries.len() ==> (#[trigger] entries[i]).0 != (#[trigger] entries[j]).0
    &&& size(entries) <= MOST_CARDS
}

/// A deck as how many copies it holds of each power, 0 to 20.
pub open spec fn deck_of(entries: Seq<(u8, usize)>) -> Seq<nat> {
    Seq::new(MOST_POWER as nat + 1, |power: int| copies(entries, power as nat))
}

/// The cards of `deck` with a power up to `most`, highest first.
pub open spec fn descending(deck: Seq<nat>, most: nat) -> Seq<nat>
    decreases most,
{
    let these = Seq::new(deck[most as int], |i: int| most);
    if most == 0 {
        these
    } else {
        these + descending(deck, (most - 1) as nat)
    }
}

/// Card order: creatures from the highest power to the lowest, then blanks.
pub open spec fn card_order(deck: Seq<nat>) -> Seq<nat> {
    descending(deck, MOST_POWER as nat)
}

pub fn list<C: Copy>(runs: &[(C, usize)]) -> (cards: Vec<C>)
    ensures
        cards@ == listing(runs@),
{
    let mut cards = Vec::new();
    let mut i = 0;
    while i < runs.len()
        invariant
            i <= runs@.len(),
            cards@ == listing(runs@.take(i as int)),
        decreases runs@.len() - i,
    {
        let (card, count) = runs[i];
        let mut copy = 0;
        while copy < count
            invariant
                i < runs@.len(),
                copy <= count,
                cards@ == listing(runs@.take(i as int)) + Seq::new(copy as nat, |j: int| card),
            decreases count - copy,
        {
            cards.push(card);
            copy += 1;
            assert(cards@ =~= listing(runs@.take(i as int)) + Seq::new(copy as nat, |j: int| card));
        }
        i += 1;
        assert(runs@.take(i as int).drop_last() == runs@.take(i - 1));
    }
    assert(runs@.take(i as int) == runs@);
    cards
}

} // verus!
