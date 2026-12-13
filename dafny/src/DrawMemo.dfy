// Trusted storage interface. Dafny owns the keys and computes every value.
// The Rust adapter must implement these exact finite-map semantics.
module {:extern "NativeDrawMemo"} NativeDrawMemo {
  class {:extern} Cache<K(==), V> {
    ghost var entries: map<K, V>

    constructor {:extern} {:axiom}()
      ensures entries == map[]

    method {:extern} {:axiom} Get(key: K, fallback: V)
        returns (found: bool, value: V)
      ensures found <==> key in entries
      ensures found ==> value == entries[key]
      ensures !found ==> value == fallback

    method {:extern} {:axiom} Put(key: K, value: V)
      modifies this
      ensures entries == old(entries)[key := value]
  }
}
