package GoldfishGame

import (
	"Mana"
	"NativeMap"
	"TurnEngine"
	"dafny"
	"testing"
)

func seq(values ...any) dafny.Sequence { return dafny.SeqOf(values...) }

func naturals(values ...string) []any {
	result := make([]any, len(values))
	for i, value := range values {
		result[i] = dafny.IntOfString(value)
	}
	return result
}

func TestPackedGoldfishStatesRoundTripAndStayDistinct(t *testing.T) {
	// Both sides of the one-byte and machine-word limits, and more cards than one length byte holds.
	large := naturals("0", "1", "254", "255", "256", "65536", "18446744073709551615",
		"18446744073709551616", "340282366920938463463374607431768211456")
	many := make([]any, 300)
	for i := range many {
		many[i] = dafny.IntOfInt(i)
	}
	red := Mana.Companion_Color_.Create_Red_()
	colorless := Mana.Companion_Color_.Create_Colorless_()
	source := Mana.Companion_TapSource_.Create_TapSource_(dafny.IntOfInt(255), seq(red, colorless), dafny.Two)
	state := func(hand, permanents, remaining dafny.Sequence, life dafny.Int, phase TurnEngine.PlayPhase, sources dafny.Sequence) State {
		mana := Mana.Companion_ManaPool_.Create_ManaPool_(life, dafny.One, dafny.Two, dafny.Zero, life, dafny.One)
		return Companion_State_.Create_State_(TurnEngine.Companion_GameState_.Create_GameState_(
			hand, permanents, mana, life, dafny.Two, dafny.One, phase, sources, dafny.Zero, life, dafny.Zero, dafny.SeqOf(), dafny.Zero), remaining)
	}
	land := TurnEngine.Companion_PlayPhase_.Create_LandPhase_()
	spell := TurnEngine.Companion_PlayPhase_.Create_SpellPhase_()
	keys := []State{
		state(seq(), seq(), seq(), dafny.Zero, land, seq()),
		state(seq(), seq(), seq(), dafny.Zero, spell, seq()),
		state(seq(dafny.Zero), seq(), seq(), dafny.Zero, land, seq()),
		state(seq(), seq(dafny.Zero), seq(), dafny.Zero, land, seq()),
		state(seq(large...), seq(many...), seq(dafny.One), dafny.IntOfString("18446744073709551616"), spell, seq(source)),
		state(seq(large...), seq(many...), seq(dafny.One), dafny.IntOfString("18446744073709551617"), spell, seq(source)),
		state(seq(many...), seq(large...), seq(), dafny.One, land, seq(source, source)),
	}
	seen := map[string]bool{}
	for _, key := range keys {
		encoding := string(key.Pack(nil))
		decoder := NativeMap.NewDecoder(encoding)
		decoded := key.Unpack(decoder).(State)
		if !decoder.Done() || !decoded.Equals(key) {
			t.Errorf("round trip changed %v into %v", key, decoded)
		}
		if seen[encoding] {
			t.Errorf("unequal states share an encoding: %v", key)
		}
		seen[encoding] = true
	}
}
