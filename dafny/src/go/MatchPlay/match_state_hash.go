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

// DafnyMapHash hashes the representation chosen for this match layer.
func (key LayerKey) DafnyMapHash() uint64 {
	if key.Is_FullKey() {
		return key.Dtor_full().DafnyMapHash()
	}
	ordinary := key.Dtor_ordinary()
	hash := hashOrdinaryPosition(NativeMap.HashSeed, ordinary.Dtor_position())
	hash = hashOrdinaryPosition(hash, ordinary.Dtor_defender())
	return NativeMap.HashWord(hash, ordinary.Dtor_tappedDefender())
}

func hashOrdinaryPosition(hash uint64, position OrdinaryPosition) uint64 {
	hash = NativeMap.HashWord(hash, position.Dtor_libraryLands())
	hash = NativeMap.HashWord(hash, position.Dtor_handLands())
	hash = NativeMap.HashWord(hash, position.Dtor_handCreatures())
	hash = NativeMap.HashWord(hash, position.Dtor_lands())
	hash = NativeMap.HashWord(hash, position.Dtor_creatures())
	return NativeMap.HashWord(hash, position.Dtor_life())
}
