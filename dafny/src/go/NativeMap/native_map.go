package NativeMap

import "dafny"

// hashableKey supplies a bucket number that must agree for equal Dafny keys.
// Keys without this optional method share a bucket and use the same exact lookup.
type hashableKey interface {
	DafnyMapHash() uint64
}

// MutableMap stores each bucket using Dafny's structural equality.
type MutableMap struct {
	buckets map[uint64]dafny.Map
}

// New_MutableMap_ is the constructor called by Dafny's Go backend.
func New_MutableMap_() *MutableMap {
	return &MutableMap{buckets: make(map[uint64]dafny.Map)}
}

func bucketFor(key any) uint64 {
	if hashable, ok := key.(hashableKey); ok {
		return hashable.DafnyMapHash()
	}
	return 0
}

// Get returns the exact key's value, reporting a miss separately from the fallback.
func (m *MutableMap) Get(key, fallback any) (bool, any) {
	value, found := m.buckets[bucketFor(key)].Find(key)
	if found {
		return true, value
	}
	return false, fallback
}

// Put inserts or replaces the entry for key. A bucket is private to the adapter,
// so its entries can be updated in place.
func (m *MutableMap) Put(key, value any) {
	bucket := bucketFor(key)
	m.buckets[bucket] = m.buckets[bucket].UpdateUnsafe(key, value)
}

// HashSeed starts a key hash before any components are added.
const HashSeed uint64 = 14695981039346656037

var maxHashInt = dafny.IntOfUint64(^uint64(0))

// HashNaturals adds a sequence of Dafny natural numbers to a key hash.
func HashNaturals(hash uint64, counts dafny.Sequence) uint64 {
	count := counts.Cardinality()
	hash = HashWord(hash, uint64(count))
	for i := uint32(0); i < count; i++ {
		hash = HashWord(hash, HashNatural(counts.Select(i).(dafny.Int)))
	}
	return hash
}

// HashNaturalValues adds a fixed list of natural-number key components.
func HashNaturalValues(hash uint64, values ...dafny.Int) uint64 {
	for _, value := range values {
		hash = HashWord(hash, HashNatural(value))
	}
	return hash
}

// Dafny naturals can exceed 64 bits. Map those values to a shared hash component.
func HashNatural(value dafny.Int) uint64 {
	if value.Cmp(maxHashInt) > 0 {
		return 0
	}
	return value.Uint64()
}

// HashWord adds one integer component to the hash.
func HashWord(hash, value uint64) uint64 {
	return (hash ^ value) * 1099511628211
}

// Pool keeps one copy of each repeated part of the keys in a weight map.
type Pool struct {
	values map[string]any
}

// NewPool returns an empty pool.
func NewPool() Pool {
	return Pool{make(map[string]any)}
}

// shareableKey rebuilds a key from the pool's copies. The result must equal the key.
type shareableKey interface {
	DafnyShare(*Pool) any
}

// Share returns the pooled value for encoding if it is Dafny-equal to value. An
// encoding that does not identify the value only loses sharing.
func (p *Pool) Share(encoding []byte, value any) any {
	found, ok := p.values[string(encoding)]
	if !ok {
		p.values[string(encoding)] = value
		return value
	}
	if dafny.AreEqual(found, value) {
		return found
	}
	return value
}

// A weight map keeps each value beside its exact key in a dense slice.
// Bucket heads and collision links are indices. The index is discarded
// when draining begins and rebuilt only if insertion resumes.
type weightEntry struct {
	key      any
	weight   dafny.Int
	hash     uint64
	previous int
}

type WeightMap struct {
	positions map[uint64]int
	entries   []weightEntry
	pool      Pool
}

func New_WeightMap_() *WeightMap {
	return &WeightMap{positions: make(map[uint64]int), pool: NewPool()}
}

func (m *WeightMap) Empty() bool {
	return len(m.entries) == 0
}

func (m *WeightMap) Size() dafny.Int {
	return dafny.IntOfInt(len(m.entries))
}

func (m *WeightMap) AddWeight(key any, amount dafny.Int) {
	if m.positions == nil {
		m.positions = make(map[uint64]int, len(m.entries))
		for index := range m.entries {
			entry := &m.entries[index]
			head, found := m.positions[entry.hash]
			if !found {
				head = -1
			}
			entry.previous = head
			m.positions[entry.hash] = index
		}
	}
	hash := bucketFor(key)
	head, found := m.positions[hash]
	if !found {
		head = -1
	}
	for index := head; index >= 0; index = m.entries[index].previous {
		entry := &m.entries[index]
		if dafny.AreEqual(entry.key, key) {
			entry.weight = entry.weight.Plus(amount)
			return
		}
	}
	if shareable, ok := key.(shareableKey); ok {
		key = shareable.DafnyShare(&m.pool)
	}
	m.positions[hash] = len(m.entries)
	m.entries = append(m.entries, weightEntry{key, amount, hash, head})
}

func (m *WeightMap) TakeWeight() (any, dafny.Int) {
	last := len(m.entries) - 1
	entry := m.entries[last]
	// Draining a layer never needs its lookup index.
	m.positions = nil
	// Release references to the consumed state before the layer is dropped.
	m.entries[last] = weightEntry{}
	m.entries = m.entries[:last]
	return entry.key, entry.weight
}
