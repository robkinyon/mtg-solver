package MatchPlay

import (
	"NativeMap"
)

// Pack encodes every field of a compact layer key.
func (key MatchKey) Pack(encoding []byte) []byte {
	position, defender := key.Dtor_position(), key.Dtor_defender()
	encoding = NativeMap.AppendCounts(encoding, position.Dtor_hand(), position.Dtor_permanents(), position.Dtor_library())
	encoding = NativeMap.AppendNaturals(encoding, position.Dtor_life(), position.Dtor_turn())
	encoding = NativeMap.AppendCounts(encoding, defender.Dtor_hand(), defender.Dtor_permanents(),
		defender.Dtor_library(), defender.Dtor_tapped())
	encoding = NativeMap.AppendNaturals(encoding, defender.Dtor_life(), defender.Dtor_turn())
	encoding = NativeMap.AppendSources(encoding, defender.Dtor_readySources())
	side, skip := byte(0), byte(0)
	if key.Dtor_active().Is_B() {
		side = 1
	}
	if key.Dtor_skipDraw() {
		skip = 1
	}
	return NativeMap.AppendNaturals(append(encoding, side, skip), key.Dtor_owed(), key.Dtor_milling())
}

// Unpack reads a key written by Pack. Go evaluates the calls in each argument
// list from left to right, which is the order Pack wrote them.
func (MatchKey) Unpack(decoder *NativeMap.Decoder) any {
	position := Companion_ActivePosition_.Create_ActivePosition_(decoder.Counts(), decoder.Counts(), decoder.Counts(),
		decoder.Natural(), decoder.Natural())
	hand, permanents, library, tapped := decoder.Counts(), decoder.Counts(), decoder.Counts(), decoder.Counts()
	defender := Companion_Player_.Create_Player_(hand, permanents, library,
		decoder.Natural(), decoder.Natural(), tapped, NativeMap.DecodeSources(decoder))
	active := Companion_Side_.Create_A_()
	if decoder.Byte() == 1 {
		active = Companion_Side_.Create_B_()
	}
	skip := decoder.Byte() == 1
	return Companion_MatchKey_.Create_MatchKey_(position, defender, active, skip, decoder.Natural(), decoder.Natural())
}
