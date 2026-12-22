package DrawFrontier

import (
	"Mana"
	"NativeMap"
)

// DafnyMapHash assigns equal structural keys to the same native-map bucket.
// The map compares keys with Dafny equality within each bucket.
func (key DrawState) DafnyMapHash() uint64 {
	state := key.Dtor_state()
	hash := NativeMap.HashSeed
	hash = NativeMap.HashNaturals(hash, state.Dtor_hand())
	hash = NativeMap.HashNaturals(hash, state.Dtor_permanents())
	hash = NativeMap.HashNaturals(hash, key.Dtor_remaining())
	mana := state.Dtor_mana()
	hash = NativeMap.HashNaturalValues(hash, mana.Dtor_white(), mana.Dtor_blue(), mana.Dtor_black(), mana.Dtor_red(), mana.Dtor_green(), mana.Dtor_colorless())
	for i := uint32(0); i < state.Dtor_sources().Cardinality(); i++ {
		source := state.Dtor_sources().Select(i).(Mana.TapSource)
		hash = NativeMap.HashNaturalValues(hash, source.Dtor_index(), source.Dtor_copies())
	}
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(state.Dtor_life()))
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(state.Dtor_turn()))
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(state.Dtor_landPlaysThisTurn()))
	if state.Dtor_phase().Is_SpellPhase() {
		return NativeMap.HashWord(hash, 1)
	}
	return NativeMap.HashWord(hash, 0)
}
