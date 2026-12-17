package MatchPlay

import "NativeMap"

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
	return NativeMap.HashWord(hash, NativeMap.HashNatural(player.Dtor_readyMana()))
}
