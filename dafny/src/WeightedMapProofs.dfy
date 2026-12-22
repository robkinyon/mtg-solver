// Finite-map linearity used to prove that merging equal states preserves each
// outcome's continuation weight. All definitions and proofs are erased.
module WeightedMapProofs {
  ghost function Pick<K(!new)>(entries: map<K,nat>): (key: K)
    requires |entries| > 0
    ensures key in entries
  { var key :| key in entries; key }

  opaque ghost function Value<K(!new)>(entries: map<K,nat>, measure: K -> nat): nat
    decreases entries.Keys
  {
    if |entries| == 0 then 0 else
      var key := Pick(entries);
      entries[key] * measure(key) + Value(entries - {key},measure)
  }

  lemma Empty<K(!new)>(measure: K -> nat)
    ensures Value(map[],measure) == 0
  { reveal Value(); }

  // Any entry can be peeled off the sum, independent of the chosen iteration order.
  lemma {:isolate_assertions} Remove<K(!new)>(entries: map<K,nat>, key: K, measure: K -> nat)
    requires key in entries
    ensures Value(entries,measure) == entries[key]*measure(key) + Value(entries-{key},measure)
    decreases entries.Keys
  {
    // Establish the defining decomposition for the actual choice of Value.
    reveal Value();
    var chosen := Pick(entries);
    assert Value(entries,measure) == entries[chosen]*measure(chosen) + Value(entries-{chosen},measure);
    if chosen != key {
      assert (entries-{chosen}).Keys == entries.Keys-{chosen};
      assert (entries-{key}).Keys == entries.Keys-{key};
      assert (entries-{chosen}).Keys < entries.Keys;
      assert (entries-{key}).Keys < entries.Keys;
      Remove(entries-{chosen},key,measure);
      Remove(entries-{key},chosen,measure);
      assert (entries-{chosen})-{key} == (entries-{key})-{chosen};
      assert key in entries-{chosen} && chosen in entries-{key};
      assert (entries-{chosen})[key] == entries[key] && (entries-{key})[chosen] == entries[chosen];
      calc {
        Value(entries,measure);
        == entries[chosen]*measure(chosen) + Value(entries-{chosen},measure);
        == entries[chosen]*measure(chosen)+entries[key]*measure(key)+Value((entries-{chosen})-{key},measure);
        == entries[key]*measure(key)+Value(entries-{key},measure);
      }
    }
  }

  lemma {:isolate_assertions} Add<K(!new)>(entries: map<K,nat>, key: K, amount: nat, measure: K -> nat)
    ensures Value(entries[key := (if key in entries then entries[key] else 0) + amount],measure) ==
      Value(entries,measure) + amount*measure(key)
  {
    var updated := entries[key := (if key in entries then entries[key] else 0)+amount];
    Remove(updated,key,measure);
    if key in entries {
      Remove(entries,key,measure);
      assert updated-{key} == entries-{key};
    } else {
      assert updated-{key} == entries;
    }
  }
}
