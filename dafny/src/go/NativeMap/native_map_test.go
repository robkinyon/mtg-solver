package NativeMap

import (
	"dafny"
	"testing"
)

func checkEntry(t *testing.T, m *MutableMap, key, fallback any, wantFound bool, wantValue any) {
	t.Helper()
	found, value := m.Get(key, fallback)
	if found != wantFound || !dafny.AreEqual(value, wantValue) {
		t.Errorf("Get(%v, %v) = (%v, %v), want (%v, %v)", key, fallback, found, value, wantFound, wantValue)
	}
}

func TestDistinguishesMissingEntriesFromStoredFallbackValues(t *testing.T) {
	m := New_MutableMap_()
	checkEntry(t, m, "state", 0, false, 0)
	m.Put("state", 0)
	checkEntry(t, m, "state", 0, true, 0)
}

func TestReplacesOnlyEqualKeysAndKeepsInstancesIsolated(t *testing.T) {
	first := New_MutableMap_()
	second := New_MutableMap_()
	left := dafny.SeqOf(dafny.One, dafny.Two)
	right := dafny.SeqOf(dafny.Two, dafny.One)
	equalKey := dafny.Companion_Sequence_.Concatenate(dafny.SeqOf(dafny.One), dafny.SeqOf(dafny.Two))
	first.Put(left, 10)
	first.Put(right, 20)
	first.Put(equalKey, 30)
	checkEntry(t, first, left, 0, true, 30)
	checkEntry(t, first, right, 0, true, 20)
	checkEntry(t, second, left, 0, false, 0)
}

type collidingKey string

func (collidingKey) DafnyMapHash() uint64 { return 1 }

func TestSeparatesUnequalKeysWithTheSameHash(t *testing.T) {
	m := New_MutableMap_()
	first := collidingKey("first")
	second := collidingKey("second")
	m.Put(first, 10)
	m.Put(second, 20)
	m.Put(first, 30)
	checkEntry(t, m, first, 0, true, 30)
	checkEntry(t, m, second, 0, true, 20)
	checkEntry(t, m, collidingKey("missing"), 0, false, 0)
}

func TestWeightMapMergesCollisionsAndConsumesOnce(t *testing.T) {
	m := New_WeightMap_()
	first, second := collidingKey("first"), collidingKey("second")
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
	third := collidingKey("third")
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
