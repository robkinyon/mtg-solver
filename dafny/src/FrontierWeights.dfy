// Trusted storage interface. Dafny owns the keys and computes every value.
// The Rust adapter must implement these exact finite-map semantics.
module {:extern "NativeFrontierWeights"} NativeFrontierWeights {
  class {:extern} WeightStore<K(==), V> {
    ghost var entries: map<K, V>

    // Allocate an empty native table and model its entries as the empty map.
    constructor {:extern} {:axiom}()
      ensures entries == map[]

    // Return a stored value for the exact key, or the supplied fallback with an explicit miss flag.
    method {:extern} {:axiom} Get(key: K, fallback: V)
        returns (found: bool, value: V)
      ensures found <==> key in entries
      ensures found ==> value == entries[key]
      ensures !found ==> value == fallback

    // Insert or replace one entry while preserving all other key-value mappings.
    method {:extern} {:axiom} Put(key: K, value: V)
      modifies this
      ensures entries == old(entries)[key := value]
  }
}
