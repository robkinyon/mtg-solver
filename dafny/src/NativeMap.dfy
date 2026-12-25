// Trusted storage interface. Dafny owns the keys and computes every value.
// The target-language adapters must implement these exact finite-map semantics.
module {:extern "NativeMap"} NativeMap {
  // Store positive exact weights, merge equal keys, and remove one entry at a time.
  class {:extern} WeightMap<K(==, !new)> {
    ghost var entries: map<K, nat>

    constructor {:extern} {:axiom}()
      ensures entries == map[]

    function {:extern} {:axiom} Empty(): (empty: bool)
      reads this
      ensures empty <==> entries == map[]

    function {:extern} {:axiom} Size(): (size: nat)
      reads this
      ensures size == |entries|

    // The most entries the map should keep now: the budget, or fewer when the
    // process nears its memory limit. Only the usefulness of a result depends
    // on the answer, so the contract promises just a usable one.
    method {:extern} {:axiom} Allowance(budget: nat) returns (allowed: nat)
      requires budget > 0
      ensures allowed > 0

    method {:extern} {:axiom} AddWeight(key: K, amount: nat)
      requires amount > 0
      modifies this
      ensures entries == old(entries)[key := (if key in old(entries) then old(entries)[key] else 0) + amount]

    method {:extern} {:axiom} TakeWeight() returns (key: K, weight: nat)
      requires |entries| > 0
      modifies this
      ensures key in old(entries) && weight == old(entries)[key]
      ensures entries == old(entries) - {key}

    // TakeWeight, choosing an entry of least weight. The choice affects only how
    // useful a result is, so no contract states it. Ties must be broken by
    // insertion history alone, so that equal runs choose alike.
    method {:extern} {:axiom} TakeLightest() returns (key: K, weight: nat)
      requires |entries| > 0
      modifies this
      ensures key in old(entries) && weight == old(entries)[key]
      ensures entries == old(entries) - {key}
  }
}
