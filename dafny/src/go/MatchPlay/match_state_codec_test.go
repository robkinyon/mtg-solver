package MatchPlay

import (
	"Mana"
	"NativeMap"
	"dafny"
	"testing"
)

func TestPackedMatchKeysRoundTripAndStayDistinct(t *testing.T) {
	// Give every field its own value so that a swapped or dropped field shows.
	counts := func(first int64) dafny.Sequence {
		return dafny.SeqOf(dafny.IntOfInt64(first), dafny.IntOfString("18446744073709551616"))
	}
	source := Mana.Companion_TapSource_.Create_TapSource_(dafny.One,
		dafny.SeqOf(Mana.Companion_Color_.Create_Green_()), dafny.IntOfInt(300))
	key := func(handCount int64, sources dafny.Sequence, active Side, skipDraw bool, owed int) MatchKey {
		return Companion_MatchKey_.Create_MatchKey_(
			Companion_ActivePosition_.Create_ActivePosition_(counts(handCount), counts(2), counts(3), dafny.IntOfInt(4), dafny.IntOfInt(5)),
			Companion_Player_.Create_Player_(counts(6), counts(7), counts(8), dafny.IntOfInt(9), dafny.IntOfInt(10), counts(11), sources),
			active, skipDraw, dafny.IntOfInt(owed), dafny.IntOfInt(owed*2))
	}
	a, b := Companion_Side_.Create_A_(), Companion_Side_.Create_B_()
	keys := []MatchKey{key(1, dafny.SeqOf(), a, false, 0), key(1, dafny.SeqOf(source), a, false, 0),
		key(255, dafny.SeqOf(source), a, false, 0), key(1, dafny.SeqOf(), b, false, 0), key(1, dafny.SeqOf(), a, true, 0),
		key(1, dafny.SeqOf(), a, false, 1)}
	seen := map[string]bool{}
	for _, original := range keys {
		encoding := string(original.Pack(nil))
		decoder := NativeMap.NewDecoder(encoding)
		decoded := original.Unpack(decoder).(MatchKey)
		if !decoder.Done() || !decoded.Equals(original) {
			t.Errorf("round trip changed %v into %v", original, decoded)
		}
		if seen[encoding] {
			t.Errorf("unequal keys share an encoding: %v", original)
		}
		seen[encoding] = true
	}
}
