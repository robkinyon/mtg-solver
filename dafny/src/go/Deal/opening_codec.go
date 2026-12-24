package Deal

import (
	"NativeMap"
)

// Pack encodes the drawn hand and the library it left.
func (key Opening) Pack(encoding []byte) []byte {
	return NativeMap.AppendCounts(encoding, key.Dtor_hand(), key.Dtor_library())
}

// Unpack reads an opening written by Pack.
func (Opening) Unpack(decoder *NativeMap.Decoder) any {
	// Go evaluates these calls from left to right, in the order Pack wrote them.
	return Companion_Opening_.Create_Opening_(decoder.Counts(), decoder.Counts())
}
