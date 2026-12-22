package MatchPlay

import (
	"Mana"
	"NativeMap"
	"dafny"
)

// DafnyMapHash assigns equal match states to the same native-map bucket.
func (key MatchState) DafnyMapHash() uint64 {
	hash := hashPlayer(NativeMap.HashSeed, key.Dtor_a())
	hash = hashPlayer(hash, key.Dtor_b())
	if key.Dtor_active().Is_B() {
		hash = NativeMap.HashWord(hash, 1)
	} else {
		hash = NativeMap.HashWord(hash, 0)
	}
	if key.Dtor_skipDraw() {
		return NativeMap.HashWord(hash, 1)
	}
	return NativeMap.HashWord(hash, 0)
}

func hashPlayer(hash uint64, player Player) uint64 {
	hash = NativeMap.HashNaturals(hash, player.Dtor_hand())
	hash = NativeMap.HashNaturals(hash, player.Dtor_permanents())
	hash = NativeMap.HashNaturals(hash, player.Dtor_library())
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(player.Dtor_life()))
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(player.Dtor_turn()))
	hash = NativeMap.HashNaturals(hash, player.Dtor_tapped())
	return hashSourceCounts(hash, player.Dtor_readySources())
}

func hashSourceCounts(hash uint64, sources dafny.Sequence) uint64 {
	for i := uint32(0); i < sources.Cardinality(); i++ {
		source := sources.Select(i).(Mana.TapSource)
		hash = NativeMap.HashNaturalValues(hash, source.Dtor_index(), source.Dtor_copies())
	}
	return hash
}

// DafnyMapHash hashes the compact layer key without the refreshed active fields.
func (key MatchKey) DafnyMapHash() uint64 {
	position := key.Dtor_position()
	hash := NativeMap.HashNaturals(NativeMap.HashSeed, position.Dtor_hand())
	hash = NativeMap.HashNaturals(hash, position.Dtor_permanents())
	hash = NativeMap.HashNaturals(hash, position.Dtor_library())
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(position.Dtor_life()))
	hash = NativeMap.HashWord(hash, NativeMap.HashNatural(position.Dtor_turn()))
	return hashPlayer(hash, key.Dtor_defender())
}
