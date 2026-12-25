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

// Shuffle the physical cards, listed in card index order. The positions swapped
// depend only on the seed, the stream and the number of cards.
func order(counts []uint64, seed, stream uint64) []uint32 {
	var cards []uint32
	for card, copies := range counts {
		for ; copies > 0; copies-- {
			cards = append(cards, uint32(card))
		}
	}
	random := newGenerator(seed, stream)
	for i := range cards {
		j := i + int(random.below(uint64(len(cards)-i)))
		cards[i], cards[j] = cards[j], cards[i]
	}
	return cards
}

// Order is the Dafny contract: a shuffle of the deck's cards, fixed by the
// seed and stream. Go translation erases the Deck wrapper to its counts.
func Order(deck dafny.Sequence, seed, stream dafny.Int) dafny.Sequence {
	counts := make([]uint64, deck.Cardinality())
	for i := range counts {
		counts[i] = deck.Select(uint32(i)).(dafny.Int).Uint64()
	}
	cards := order(counts, seed.Uint64(), stream.Uint64())
	result := make([]any, len(cards))
	for i, card := range cards {
		result[i] = dafny.IntOfUint32(card)
	}
	return dafny.SeqOf(result...)
}
