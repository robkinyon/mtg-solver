//! The code, held to [`crate::spec`] by what each function `ensures`.

#[cfg(verus_only)]
use crate::proofs;
use crate::spec::*;
use vstd::prelude::*;

verus! {

/// A stream of uniform words.
pub struct Generator {
    state: u64,
}

impl View for Generator {
    type V = u64;

    closed spec fn view(&self) -> u64 {
        self.state
    }
}

fn mix_word(z: u64) -> (mixed: u64)
    ensures
        mixed == mix(z),
{
    let a = (z ^ (z >> 30)).wrapping_mul(MIX_A);
    let b = (a ^ (a >> 27)).wrapping_mul(MIX_B);
    b ^ (b >> 31)
}

impl Generator {
    pub fn new(seed: u64, stream: u64) -> (generator: Generator)
        ensures
            generator@ == start(seed, stream),
    {
        Generator { state: mix_word(mix_word(seed.wrapping_add(GAMMA)) ^ stream) }
    }

    fn next_word(&mut self) -> (word: u64)
        ensures
            final(self)@ == wrap_add(old(self)@, GAMMA),
            word == mix(final(self)@),
    {
        self.state = self.state.wrapping_add(GAMMA);
        mix_word(self.state)
    }

    /// A uniform number under `bound`.
    pub fn below(&mut self, bound: u64) -> (number: u64)
        requires
            bound > 0,
        ensures
            (number, final(self)@) == below(old(self)@, bound),
            number < bound,
    {
        // 2^64 mod bound, without 128-bit division.
        let rejected_under = (u64::MAX - (bound - 1)) % bound;
        proof {
            proofs::lemma_rejected(bound);
        }
        loop
            invariant
                bound > 0,
                rejected_under == rejected(bound),
                below(self@, bound) == below(old(self)@, bound),
            decreases proofs::wait(self@),
        {
            proof {
                proofs::lemma_wait(self@, bound);
            }
            let word = self.next_word();
            if word >= rejected_under {
                return word % bound;
            }
        }
    }
}

/// Swaps the things at `i` and `i + draws[i]`, for each `i` in turn.
pub fn swap_by<A>(cards: &mut [A], draws: &[usize])
    requires
        draws_fit(draws@.map_values(|d: usize| d as nat), old(cards)@.len()),
    ensures
        final(cards)@ == swapped(old(cards)@, draws@.map_values(|d: usize| d as nat)),
{
    let ghost all = draws@.map_values(|d: usize| d as nat);
    let ghost n = cards@.len();
    let mut i = 0;
    while i < draws.len()
        invariant
            i <= draws@.len(),
            n == old(cards)@.len(),
            cards@.len() == n,
            all == draws@.map_values(|d: usize| d as nat),
            draws_fit(all, n),
            cards@ == swapped(old(cards)@, all.take(i as int)),
        decreases draws@.len() - i,
    {
        // The length is a word, so the sum fits one.
        assert(cards.len() == cards@.len() && all[i as int] < n - i);
        cards.swap(i, i + draws[i]);
        i += 1;
        assert(all.take(i as int).drop_last() == all.take(i - 1));
    }
    assert(all.take(i as int) == all);
}

/// Shuffles `cards` with stream `stream` of `seed`. The result is a function of
/// those three alone (SHUFFLE-2).
pub fn shuffle<A>(cards: &mut [A], seed: u64, stream: u64)
    ensures
        final(cards)@ == shuffled(old(cards)@, seed, stream),
{
    let mut generator = Generator::new(seed, stream);
    let n = cards.len();
    let mut drawn: Vec<usize> = Vec::new();
    let mut i = 0;
    while i < n
        invariant
            i <= n,
            n == old(cards)@.len(),
            cards@ == old(cards)@,
            drawn@.len() == i,
            draws_fit(drawn@.map_values(|d: usize| d as nat), n as nat),
            (drawn@.map_values(|d: usize| d as nat), generator@) == draws(
                start(seed, stream),
                n as nat,
                i as nat,
            ),
        decreases n - i,
    {
        let ghost before = drawn@;
        let j = generator.below((n - i) as u64) as usize;
        drawn.push(j);
        i += 1;
        assert(drawn@.map_values(|d: usize| d as nat) =~= before.map_values(|d: usize| d as nat).push(
            j as nat,
        ));
    }
    swap_by(cards, drawn.as_slice());
}

} // verus!
