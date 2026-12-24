package NativeMap

import (
	"dafny"
	"testing"
)

type packedKey string

func (key packedKey) Pack(encoding []byte) []byte { return append(encoding, key...) }

func (packedKey) Unpack(decoder *Decoder) any {
	var name []byte
	for !decoder.Done() {
		name = append(name, decoder.Byte())
	}
	return packedKey(name)
}

func TestNaturalsKeepEveryBit(t *testing.T) {
	for _, text := range []string{"0", "254", "255", "256", "18446744073709551615",
		"18446744073709551616", "340282366920938463463374607431768211457"} {
		value := dafny.IntOfString(text)
		decoder := NewDecoder(string(AppendNaturals(nil, value, dafny.One)))
		first, second := decoder.Natural(), decoder.Natural()
		if first.Cmp(value) != 0 || second.Cmp(dafny.One) != 0 || !decoder.Done() {
			t.Errorf("natural %s decoded as %v, %v", text, first, second)
		}
	}
}

func TestWeightMapMergesEqualKeysAndConsumesOnce(t *testing.T) {
	m := New_WeightMap_()
	first, second := packedKey("first"), packedKey("second")
	large := dafny.IntOfString("184467440737095516160")
	m.AddWeight(first, large)
	m.AddWeight(second, dafny.Two)
	m.AddWeight(first, dafny.One)
	if m.Empty() || m.Size().Int() != 2 {
		t.Fatal("expected two distinct pending keys")
	}
	key, weight := m.TakeWeight()
	if key != second || weight.Cmp(dafny.Two) != 0 {
		t.Fatalf("unexpected second entry %v, %v", key, weight)
	}
	m.AddWeight(first, dafny.Two)
	third := packedKey("third")
	m.AddWeight(third, dafny.One)
	key, weight = m.TakeWeight()
	if key != third || weight.Cmp(dafny.One) != 0 {
		t.Fatal("insertion after a partial drain must rebuild the index")
	}
	key, weight = m.TakeWeight()
	if key != first || weight.Cmp(large.Plus(dafny.IntOfInt(3))) != 0 || !m.Empty() {
		t.Fatalf("unexpected merged first entry %v, %v", key, weight)
	}
	m.AddWeight(second, dafny.One)
	key, weight = m.TakeWeight()
	if key != second || weight.Cmp(dafny.One) != 0 || !m.Empty() {
		t.Fatal("consumed keys must be insertable again")
	}
}

func TestTakeLightestKeepsMergingAndBreaksTiesByInsertion(t *testing.T) {
	m := New_WeightMap_()
	for _, key := range []string{"a", "b", "c", "d"} {
		m.AddWeight(packedKey(key), dafny.Two)
	}
	m.AddWeight(packedKey("a"), dafny.One)
	take := func(want string, weight int) {
		t.Helper()
		key, got := m.TakeLightest()
		if key != packedKey(want) || got.Int() != weight {
			t.Fatalf("took %v weighing %v, want %s weighing %d", key, got, want, weight)
		}
	}
	take("d", 2)
	// The index survives shedding: kept keys merge and shed keys start again.
	m.AddWeight(packedKey("b"), dafny.IntOfInt(5))
	m.AddWeight(packedKey("d"), dafny.One)
	take("d", 1)
	take("c", 2)
	take("a", 3)
	take("b", 7)
	if !m.Empty() {
		t.Fatal("expected an empty map")
	}
	// TakeWeight drops the index, which the sort must then leave absent.
	for _, key := range []string{"a", "b", "c"} {
		m.AddWeight(packedKey(key), dafny.One)
	}
	m.TakeWeight()
	take("b", 1)
	take("a", 1)
}
