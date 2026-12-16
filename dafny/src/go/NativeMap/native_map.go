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
