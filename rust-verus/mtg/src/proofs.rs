//! Proofs of `statements.rs`, one `proof fn` for each statement.

#[cfg(verus_only)]
use crate::statements::*;
#[cfg(verus_only)]
use seeded_shuffle::proofs::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
#[cfg(verus_only)]
use vstd::arithmetic::div_mod::*;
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

} // verus!
