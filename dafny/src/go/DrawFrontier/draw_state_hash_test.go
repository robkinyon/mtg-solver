package DrawFrontier

import (
	"Mana"
	"NativeMap"
	"TurnEngine"
	"dafny"
	"testing"
)

func TestEqualDrawStatesShareAHash(t *testing.T) {
	makeKey := func(counts dafny.Sequence, mana dafny.Int) DrawState {
		state := TurnEngine.Companion_GameState_.Create_GameState_(
			counts, counts, Mana.Companion_Default___.ManaOf(Mana.Companion_Color_.Create_Red_(), mana), dafny.IntOf(20), dafny.Two, dafny.One,
			TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(),
		)
		return Companion_DrawState_.Create_DrawState_(state, counts)
	}
	firstCounts := dafny.SeqOf(dafny.One, dafny.Two)
	secondCounts := dafny.Companion_Sequence_.Concatenate(dafny.SeqOf(dafny.IntOf(1)), dafny.SeqOf(dafny.IntOf(2)))
	const largeMana = "18446744073709551616"
	first := makeKey(firstCounts, dafny.IntOfString(largeMana))
	second := makeKey(secondCounts, dafny.IntOfString(largeMana))
	if !first.Equals(second) || first.DafnyMapHash() != second.DafnyMapHash() {
		t.Fatal("equal DrawState values must share a hash")
	}
	m := NativeMap.New_MutableMap_()
	m.Put(first, dafny.One)
	found, value := m.Get(second, dafny.Zero)
	if !found || !dafny.AreEqual(value, dafny.One) {
		t.Errorf("lookup of equal DrawState = (%v, %v), want (true, 1)", found, value)
	}
}
