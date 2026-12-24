package MatchPlay

import (
	"Mana"
	"NativeMap"
	"dafny"
	"encoding/binary"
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

// DafnyShare rebuilds a layer key from pooled positions, which many keys have in common.
func (key MatchKey) DafnyShare(pool *NativeMap.Pool) any {
	return Companion_MatchKey_.Create_MatchKey_(
		sharePosition(pool, key.Dtor_position()), sharePlayer(pool, key.Dtor_defender()))
}

func sharePosition(pool *NativeMap.Pool, position ActivePosition) ActivePosition {
	hand := shareCounts(pool, position.Dtor_hand())
	permanents := shareCounts(pool, position.Dtor_permanents())
	library := shareCounts(pool, position.Dtor_library())
	encoding := appendCounts([]byte{'a'}, hand, permanents, library)
	encoding = appendNaturals(encoding, position.Dtor_life(), position.Dtor_turn())
	return pool.Share(encoding, Companion_ActivePosition_.Create_ActivePosition_(hand, permanents,
		library, position.Dtor_life(), position.Dtor_turn())).(ActivePosition)
}

func sharePlayer(pool *NativeMap.Pool, player Player) Player {
	hand := shareCounts(pool, player.Dtor_hand())
	permanents := shareCounts(pool, player.Dtor_permanents())
	library := shareCounts(pool, player.Dtor_library())
	tapped := shareCounts(pool, player.Dtor_tapped())
	sources := player.Dtor_readySources()
	encoding := appendCounts([]byte{'d'}, hand, permanents, library, tapped)
	encoding = appendNaturals(encoding, player.Dtor_life(), player.Dtor_turn())
	for i := uint32(0); i < sources.Cardinality(); i++ {
		source := sources.Select(i).(Mana.TapSource)
		encoding = appendNaturals(encoding, source.Dtor_index(), source.Dtor_copies())
	}
	return pool.Share(encoding, Companion_Player_.Create_Player_(hand, permanents,
		library, player.Dtor_life(), player.Dtor_turn(),
		tapped, sources)).(Player)
}

func shareCounts(pool *NativeMap.Pool, counts dafny.Sequence) dafny.Sequence {
	return pool.Share(appendCounts([]byte{'c'}, counts), counts).(dafny.Sequence)
}

func appendCounts(encoding []byte, sequences ...dafny.Sequence) []byte {
	for _, counts := range sequences {
		encoding = binary.AppendUvarint(encoding, uint64(counts.Cardinality()))
		for i := uint32(0); i < counts.Cardinality(); i++ {
			encoding = appendNaturals(encoding, counts.Select(i).(dafny.Int))
		}
	}
	return encoding
}

func appendNaturals(encoding []byte, values ...dafny.Int) []byte {
	for _, value := range values {
		encoding = binary.AppendUvarint(encoding, NativeMap.HashNatural(value))
	}
	return encoding
}
