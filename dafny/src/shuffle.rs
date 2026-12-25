// Orders a deck's cards for sampled games.
pub mod Shuffle {
    use crate::Decks::Deck;
    use dafny_runtime::{DafnyInt, Sequence};
    use std::sync::Arc;

    const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

    // SplitMix64's output function, a bijection on 64-bit words.
    fn mix(mut z: u64) -> u64 {
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A SplitMix64 generator. Every stream of a seed starts from a different state.
    struct Generator(u64);

    impl Generator {
        fn new(seed: u64, stream: u64) -> Self {
            Generator(mix(mix(seed.wrapping_add(GAMMA)) ^ stream))
        }

        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(GAMMA);
            mix(self.0)
        }

        /// A uniform number below a positive bound. Rejecting the lowest
        /// 2^64 mod bound words leaves every remainder equally often.
        fn below(&mut self, bound: u64) -> u64 {
            let rejected = bound.wrapping_neg() % bound;
            loop {
                let word = self.next();
                if word >= rejected {
                    return word % bound;
                }
            }
        }
    }

    /// Shuffle the physical cards, listed in card index order. The positions
    /// swapped depend only on the seed, the stream and the number of cards.
    fn order(counts: &[usize], seed: u64, stream: u64) -> Vec<usize> {
        let mut cards: Vec<usize> = counts
            .iter()
            .enumerate()
            .flat_map(|(card, &copies)| std::iter::repeat_n(card, copies))
            .collect();
        let mut random = Generator::new(seed, stream);
        for i in 0..cards.len() {
            let j = i + random.below((cards.len() - i) as u64) as usize;
            cards.swap(i, j);
        }
        cards
    }

    pub struct _default;

    impl _default {
        /// The Dafny contract: a shuffle of the deck's cards, fixed by the seed and stream.
        pub fn Order(deck: &Arc<Deck>, seed: &DafnyInt, stream: &DafnyInt) -> Sequence<DafnyInt> {
            let counts: Vec<usize> = deck.counts().iter().map(Into::into).collect();
            let word = |value: &DafnyInt| usize::from(value.clone()) as u64;
            Sequence::from_array_owned(
                order(&counts, word(seed), word(stream))
                    .into_iter()
                    .map(DafnyInt::from)
                    .collect(),
            )
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::HashMap;

        // The same seed and stream must give the same order in the Go target.
        #[test]
        fn order_is_fixed_by_its_arguments() {
            assert_eq!(order(&[3, 2, 2], 42, 7), [0, 0, 2, 2, 1, 0, 1]);
        }

        #[test]
        fn order_takes_and_returns_dafny_integers() {
            let number = |value: usize| DafnyInt::from(value);
            let deck = Arc::new(Deck::Deck {
                counts: Sequence::from_array_owned(vec![number(0), number(3)]),
            });
            let ones = Sequence::from_array_owned(vec![number(1); 3]);
            assert_eq!(_default::Order(&deck, &number(1), &number(0)), ones);
        }

        #[test]
        fn below_rejects_the_uneven_remainder() {
            // 2^64 mod this bound is large, so about half of all words are rejected.
            let bound = (1 << 63) + 1;
            let mut random = Generator::new(1, 2);
            assert!((0..100).all(|_| random.below(bound) < bound));
        }

        // Every order of a small deck appears about equally often.
        #[test]
        fn orders_are_uniform() {
            let samples = 60_000;
            let mut seen = HashMap::new();
            for stream in 0..samples {
                *seen.entry(order(&[1, 1, 1], 5, stream)).or_insert(0_u64) += 1;
            }
            assert_eq!(seen.len(), 6);
            // Five standard deviations around one sixth.
            assert!(
                seen.values()
                    .all(|&count| count.abs_diff(samples / 6) < 460),
                "{seen:?}"
            );
        }
    }
}
