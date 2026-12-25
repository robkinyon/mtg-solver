// Package Shuffle orders a deck's cards for sampled games.
package Shuffle

import "dafny"

const gamma = 0x9e3779b97f4a7c15

// SplitMix64's output function, a bijection on 64-bit words.
func mix(z uint64) uint64 {
	z = (z ^ z>>30) * 0xbf58476d1ce4e5b9
	z = (z ^ z>>27) * 0x94d049bb133111eb
	return z ^ z>>31
}

// A SplitMix64 generator. Every stream of a seed starts from a different state.
type generator struct{ state uint64 }

func newGenerator(seed, stream uint64) generator {
	return generator{mix(mix(seed+gamma) ^ stream)}
}

func (g *generator) next() uint64 {
	g.state += gamma
	return mix(g.state)
}

// A uniform number below a positive bound. Rejecting the lowest 2^64 mod bound
// words leaves every remainder equally often.
func (g *generator) below(bound uint64) uint64 {
	rejected := -bound % bound
	for {
		if word := g.next(); word >= rejected {
			return word % bound
		}
	}
}

// Shuffle the cards in place. The positions swapped depend only on the seed,
// the stream and the number of cards.
func shuffle(cards []any, seed, stream uint64) {
	random := newGenerator(seed, stream)
	for i := range cards {
		j := i + int(random.below(uint64(len(cards)-i)))
		cards[i], cards[j] = cards[j], cards[i]
	}
}

// Shuffled is the Dafny contract: the same cards in an order fixed by the seed
// and stream.
func Shuffled(cards dafny.Sequence, seed, stream dafny.Int) dafny.Sequence {
	result := make([]any, cards.Cardinality())
	for i := range result {
		result[i] = cards.Select(uint32(i))
	}
	shuffle(result, seed.Uint64(), stream.Uint64())
	return dafny.SeqOf(result...)
}
