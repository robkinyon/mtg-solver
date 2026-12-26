//! What is claimed, apart from why it holds (`proofs.rs`). Each statement is
//! named for its guarantee or clause.

#![allow(non_snake_case)]

#[cfg(verus_only)]
use seeded_shuffle::spec::*;
use vstd::prelude::*;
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

} // verus!
