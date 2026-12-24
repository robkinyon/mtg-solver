package MatchPlay

import (
	"Mana"
	"NativeMap"
	"dafny"
	"testing"
)

func testKey(handCount int64) MatchKey {
	counts := func(first int64) dafny.Sequence { return dafny.SeqOf(dafny.IntOfInt64(first), dafny.IntOfInt64(300)) }
	source := Mana.Companion_TapSource_.Create_TapSource_(dafny.One, dafny.SeqOf(), dafny.Two)
	return Companion_MatchKey_.Create_MatchKey_(
		Companion_ActivePosition_.Create_ActivePosition_(counts(handCount), counts(0), counts(7), dafny.IntOfInt64(20), dafny.One),
		Companion_Player_.Create_Player_(counts(1), counts(2), counts(3), dafny.IntOfInt64(19), dafny.Two, counts(0), dafny.SeqOf(source)))
}

func TestSharedKeysStayEqualToTheirOriginalsAndReuseEqualPositions(t *testing.T) {
	pool := NativeMap.NewPool()
	first := testKey(1).DafnyShare(&pool).(MatchKey)
	again := testKey(1).DafnyShare(&pool).(MatchKey)
	other := testKey(2).DafnyShare(&pool).(MatchKey)
	if !first.Equals(testKey(1)) || !other.Equals(testKey(2)) || first.Equals(other) {
		t.Fatal("sharing changed a key")
	}
	if first.Dtor_defender().Data_Player_.(Player_Player).Hand != again.Dtor_defender().Data_Player_.(Player_Player).Hand {
		t.Error("equal defenders were not shared")
	}
}
