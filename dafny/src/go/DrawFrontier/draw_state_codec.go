package DrawFrontier

import (
	"Mana"
	"NativeMap"
	"TurnEngine"
)

// Pack encodes every field of a frontier state.
func (key DrawState) Pack(encoding []byte) []byte {
	state := key.Dtor_state()
	mana := state.Dtor_mana()
	encoding = NativeMap.AppendCounts(encoding, state.Dtor_hand(), state.Dtor_permanents(), key.Dtor_remaining())
	encoding = NativeMap.AppendNaturals(encoding, mana.Dtor_white(), mana.Dtor_blue(), mana.Dtor_black(),
		mana.Dtor_red(), mana.Dtor_green(), mana.Dtor_colorless(),
		state.Dtor_life(), state.Dtor_turn(), state.Dtor_landPlaysThisTurn())
	phase := byte(0)
	if state.Dtor_phase().Is_SpellPhase() {
		phase = 1
	}
	return NativeMap.AppendSources(append(encoding, phase), state.Dtor_sources())
}

// Unpack reads a state written by Pack.
func (DrawState) Unpack(decoder *NativeMap.Decoder) any {
	hand, permanents, remaining := decoder.Counts(), decoder.Counts(), decoder.Counts()
	// Go evaluates these calls from left to right, in the order Pack wrote them.
	mana := Mana.Companion_ManaPool_.Create_ManaPool_(decoder.Natural(), decoder.Natural(), decoder.Natural(),
		decoder.Natural(), decoder.Natural(), decoder.Natural())
	life, turn, landPlays := decoder.Natural(), decoder.Natural(), decoder.Natural()
	phase := TurnEngine.Companion_PlayPhase_.Create_LandPhase_()
	if decoder.Byte() == 1 {
		phase = TurnEngine.Companion_PlayPhase_.Create_SpellPhase_()
	}
	state := TurnEngine.Companion_GameState_.Create_GameState_(
		hand, permanents, mana, life, turn, landPlays, phase, NativeMap.DecodeSources(decoder))
	return Companion_DrawState_.Create_DrawState_(state, remaining)
}
