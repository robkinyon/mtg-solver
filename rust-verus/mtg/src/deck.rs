//! Decks, listed in card order.

use vstd::prelude::*;

verus! {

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
