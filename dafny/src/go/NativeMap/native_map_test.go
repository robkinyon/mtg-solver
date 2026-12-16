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
