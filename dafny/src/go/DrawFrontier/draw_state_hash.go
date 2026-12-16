package DrawFrontier

import "dafny"

var maxHashInt = dafny.IntOfUint64(^uint64(0))

// DafnyMapHash assigns equal structural keys to the same native-map bucket.
// The map compares keys with Dafny equality within each bucket.
func (key DrawState) DafnyMapHash() uint64 {
	state := key.Dtor_state()
	hash := uint64(14695981039346656037)
	hash = hashCounts(hash, state.Dtor_hand())
	hash = hashCounts(hash, state.Dtor_permanents())
	hash = hashCounts(hash, key.Dtor_remaining())
	hash = mixHash(hash, hashInt(state.Dtor_mana()))
	hash = mixHash(hash, hashInt(state.Dtor_life()))
	hash = mixHash(hash, hashInt(state.Dtor_turn()))
	hash = mixHash(hash, hashInt(state.Dtor_landPlaysThisTurn()))
	if state.Dtor_phase().Is_SpellPhase() {
		return mixHash(hash, 1)
	}
	return mixHash(hash, 0)
}

func hashCounts(hash uint64, counts dafny.Sequence) uint64 {
	count := counts.Cardinality()
	hash = mixHash(hash, uint64(count))
	for i := uint32(0); i < count; i++ {
		hash = mixHash(hash, hashInt(counts.Select(i).(dafny.Int)))
	}
	return hash
}

// Dafny naturals can exceed 64 bits. Map those values to a shared hash component.
func hashInt(value dafny.Int) uint64 {
	if value.Cmp(maxHashInt) > 0 {
		return 0
	}
	return value.Uint64()
}

func mixHash(hash, value uint64) uint64 {
	return (hash ^ value) * 1099511628211
}
