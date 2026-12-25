package Shuffle

import (
	"dafny"
	"fmt"
	"reflect"
	"testing"
)

// Shuffle the cards of a deck listed in card index order.
func order(counts []int, seed, stream uint64) []any {
	var cards []any
	for card, copies := range counts {
		for ; copies > 0; copies-- {
			cards = append(cards, card)
		}
	}
	shuffle(cards, seed, stream)
	return cards
}

// The same seed and stream must give the same order in the Rust target.
func TestOrderIsFixedByItsArguments(t *testing.T) {
	want := []any{0, 0, 2, 2, 1, 0, 1}
	if got := order([]int{3, 2, 2}, 42, 7); !reflect.DeepEqual(got, want) {
		t.Errorf("order = %v, want %v", got, want)
	}
}

func TestShuffledTakesAndReturnsDafnyIntegers(t *testing.T) {
	one := dafny.IntOfUint32(1)
	cards := dafny.SeqOf(one, one, one)
	if got := Shuffled(cards, dafny.One, dafny.Zero); !dafny.AreEqual(got, cards) {
		t.Errorf("order = %v", got)
	}
}

func TestBelowRejectsTheUnevenRemainder(t *testing.T) {
	// 2^64 mod this bound is large, so about half of all words are rejected.
	bound := uint64(1)<<63 + 1
	random := newGenerator(1, 2)
	for i := 0; i < 100; i++ {
		if got := random.below(bound); got >= bound {
			t.Fatalf("below(%d) = %d", bound, got)
		}
	}
}

// Every order of a small deck appears about equally often.
func TestOrdersAreUniform(t *testing.T) {
	const samples = 60000
	seen := map[string]int{}
	for stream := uint64(0); stream < samples; stream++ {
		seen[fmt.Sprint(order([]int{1, 1, 1}, 5, stream))]++
	}
	if len(seen) != 6 {
		t.Fatalf("%d orders: %v", len(seen), seen)
	}
	for cards, count := range seen {
		// Five standard deviations around one sixth.
		if count < samples/6-460 || count > samples/6+460 {
			t.Errorf("%s appeared %d times", cards, count)
		}
	}
}
