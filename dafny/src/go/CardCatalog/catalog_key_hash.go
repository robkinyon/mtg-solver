package CardCatalog

import "NativeMap"

// Hash the Unicode card identifier or name used by verified catalog validation.
func (key CatalogKey) DafnyMapHash() uint64 {
	hash := NativeMap.HashSeed
	for _, character := range key.Dtor_value().VerbatimString(false) {
		hash = NativeMap.HashWord(hash, uint64(character))
	}
	return hash
}
