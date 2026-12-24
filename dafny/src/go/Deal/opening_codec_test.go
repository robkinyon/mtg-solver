package Deal

import (
	"NativeMap"
	"dafny"
	"testing"
)

func TestOpeningRoundTrip(t *testing.T) {
	counts := func(values ...int64) dafny.Sequence {
		elements := make([]any, len(values))
		for i, value := range values {
			elements[i] = dafny.IntOfInt64(value)
		}
		return dafny.SeqOf(elements...)
	}
	seen := map[string]bool{}
	for _, key := range []Opening{
		Companion_Opening_.Create_Opening_(counts(), counts()),
		Companion_Opening_.Create_Opening_(counts(1, 0), counts(0, 255)),
		Companion_Opening_.Create_Opening_(counts(0, 1), counts(255, 0)),
		Companion_Opening_.Create_Opening_(counts(0), counts(1, 255, 0)),
	} {
		encoding := key.Pack(nil)
		decoder := NativeMap.NewDecoder(string(encoding))
		if got := key.Unpack(decoder); !dafny.AreEqual(got, key) || !decoder.Done() {
			t.Errorf("round trip of %v gave %v", key, got)
		}
		if seen[string(encoding)] {
			t.Errorf("unequal openings share an encoding: %v", key)
		}
		seen[string(encoding)] = true
	}
}
