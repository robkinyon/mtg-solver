package Shuffle

import (
	"dafny"
	"fmt"
	"reflect"
	"testing"
)

// The same seed and stream must give the same order in the Rust target.
func TestOrderIsFixedByItsArguments(t *testing.T) {
	want := []uint32{0, 0, 2, 2, 1, 0, 1}
	if got := order([]uint64{3, 2, 2}, 42, 7); !reflect.DeepEqual(got, want) {
		t.Errorf("order = %v, want %v", got, want)
	}
}

func TestOrderTakesAndReturnsDafnyIntegers(t *testing.T) {
	deck := dafny.SeqOf(dafny.IntOfInt(0), dafny.IntOfInt(3))
	got := Order(deck, dafny.One, dafny.Zero)
	one := dafny.IntOfUint32(1)
	if !dafny.AreEqual(got, dafny.SeqOf(one, one, one)) {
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
		seen[fmt.Sprint(order([]uint64{1, 1, 1}, 5, stream))]++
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
