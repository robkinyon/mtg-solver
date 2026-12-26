//! What the generator and the shuffle compute. All words wrap.

#[cfg(verus_only)]
use crate::proofs;
use vstd::prelude::*;

verus! {

pub const GAMMA: u64 = 0x9e3779b97f4a7c15;

pub const MIX_A: u64 = 0xbf58476d1ce4e5b9;

pub const MIX_B: u64 = 0x94d049bb133111eb;

pub open spec fn words() -> int {
    0x1_0000_0000_0000_0000
}

pub open spec fn wrap_add(a: u64, b: u64) -> u64 {
    ((a + b) % words()) as u64
}

pub open spec fn wrap_mul(a: u64, b: u64) -> u64 {
    ((a * b) % words()) as u64
}

pub open spec fn mix(z: u64) -> u64 {
    let a = wrap_mul(z ^ (z >> 30), MIX_A);
    let b = wrap_mul(a ^ (a >> 27), MIX_B);
    b ^ (b >> 31)
}

/// The state a stream starts in.
pub open spec fn start(seed: u64, stream: u64) -> u64 {
    mix(mix(wrap_add(seed, GAMMA)) ^ stream)
}

/// `below(bound)` refuses words under this, `2^64 mod bound`.
pub open spec fn rejected(bound: u64) -> u64 {
    (words() % (bound as int)) as u64
}

/// A uniform number under `bound` from a generator in `state`, and the state it
/// is left in: the first word not refused, `mod bound`.
pub open spec fn below(state: u64, bound: u64) -> (u64, u64)
    recommends
        bound > 0,
    decreases proofs::wait(state),
    when bound > 0
    via below_ends
{
    let next = wrap_add(state, GAMMA);
    if mix(next) >= rejected(bound) {
        (mix(next) % bound, next)
    } else {
        below(next, bound)
    }
}

// Spec: SAFE-2, every recursion ends.
// Why: `below` is defined by refusing words until one is accepted.
#[verifier::decreases_by]
proof fn below_ends(state: u64, bound: u64) {
    proofs::lemma_wait(state, bound);
}

/// The first `count` draws of a shuffle of `n` things, the `i`th under `n - i`,
/// and the state the generator is left in.
pub open spec fn draws(state: u64, n: nat, count: nat) -> (Seq<nat>, u64)
    decreases count,
{
    if count == 0 {
        (Seq::empty(), state)
    } else {
        let (drawn, state) = draws(state, n, (count - 1) as nat);
        let (j, state) = below(state, (n - (count - 1)) as u64);
        (drawn.push(j as nat), state)
    }
}

pub open spec fn swap<A>(s: Seq<A>, i: int, j: int) -> Seq<A> {
    s.update(i, s[j]).update(j, s[i])
}

/// The swaps of a shuffle: for each `i` in turn, swap the things at `i` and
/// `i + draws[i]`.
pub open spec fn swapped<A>(s: Seq<A>, draws: Seq<nat>) -> Seq<A>
    decreases draws.len(),
{
    if draws.len() == 0 {
        s
    } else {
        let i = draws.len() - 1;
        swap(swapped(s, draws.drop_last()), i, i + draws.last())
    }
}

/// Each draw reaches no further than the end of `n` things.
pub open spec fn draws_fit(draws: Seq<nat>, n: nat) -> bool {
    draws.len() <= n && forall|i: int| 0 <= i < draws.len() ==> #[trigger] draws[i] < n - i
}

/// The positions 0 to n - 1, in order.
pub open spec fn positions(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// The list `cards` shuffled with stream `stream` of `seed`.
pub open spec fn shuffled<A>(cards: Seq<A>, seed: u64, stream: u64) -> Seq<A> {
    swapped(cards, draws(start(seed, stream), cards.len(), cards.len()).0)
}

} // verus!
