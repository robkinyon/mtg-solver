include "WeightedMapProofs.dfy"

// Trusted storage interface. Dafny owns the keys and computes every value.
// The target-language adapters must implement these exact finite-map semantics.
module {:extern "NativeMap"} NativeMap {
  import WeightedMapProofs
  class {:extern} MutableMap<K(==), V> {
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
  // Store positive exact weights, merge equal keys, and remove one entry at a time.
  // The total is derived from the entries, with no separate ghost state.
  class {:extern} WeightMap<K(==, !new)> {
    ghost var entries: map<K, nat>

    ghost function Total(): nat
      reads this
      ensures entries == map[] ==> Total() == 0
    {
      WeightedMapProofs.Empty((_: K) => 1);
      WeightedMapProofs.Value(entries, (_: K) => 1)
    }

    constructor {:extern} {:axiom}()
      ensures entries == map[]

    function {:extern} {:axiom} Empty(): (empty: bool)
      reads this
      ensures empty <==> entries == map[]

    function {:extern} {:axiom} Size(): (size: nat)
      reads this
      ensures size == |entries|

    method {:extern} {:axiom} AddWeight(key: K, amount: nat)
      requires amount > 0
      modifies this
      ensures entries == old(entries)[key := (if key in old(entries) then old(entries)[key] else 0) + amount]

    method {:extern} {:axiom} TakeWeight() returns (key: K, weight: nat)
      requires |entries| > 0
      modifies this
      ensures key in old(entries) && weight == old(entries)[key]
      ensures entries == old(entries) - {key}
  }
}
