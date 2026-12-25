package GoldfishGame

import (
	"Mana"
	"NativeMap"
	"TurnEngine"
	"dafny"
)

// Pack encodes every field of a frontier state but the budget, which no turn leaves behind.
func (key State) Pack(encoding []byte) []byte {
	state := key.Dtor_game()
	mana := state.Dtor_mana()
	encoding = NativeMap.AppendCounts(encoding, state.Dtor_hand(), state.Dtor_permanents(), key.Dtor_remaining())
	encoding = NativeMap.AppendNaturals(encoding, mana.Dtor_white(), mana.Dtor_blue(), mana.Dtor_black(),
		mana.Dtor_red(), mana.Dtor_green(), mana.Dtor_colorless(),
		state.Dtor_life(), state.Dtor_turn(), state.Dtor_landPlaysThisTurn(), state.Dtor_owed(), state.Dtor_milling())
	phase := byte(0)
	if state.Dtor_phase().Is_SpellPhase() {
		phase = 1
	}
	return NativeMap.AppendSources(append(encoding, phase), state.Dtor_sources())
}

// Unpack reads a state written by Pack.
func (State) Unpack(decoder *NativeMap.Decoder) any {
	hand, permanents, remaining := decoder.Counts(), decoder.Counts(), decoder.Counts()
	// Go evaluates these calls from left to right, in the order Pack wrote them.
	mana := Mana.Companion_ManaPool_.Create_ManaPool_(decoder.Natural(), decoder.Natural(), decoder.Natural(),
		decoder.Natural(), decoder.Natural(), decoder.Natural())
	life, turn, landPlays := decoder.Natural(), decoder.Natural(), decoder.Natural()
	owed, milling := decoder.Natural(), decoder.Natural()
	phase := TurnEngine.Companion_PlayPhase_.Create_LandPhase_()
	if decoder.Byte() == 1 {
		phase = TurnEngine.Companion_PlayPhase_.Create_SpellPhase_()
	}
	game := TurnEngine.Companion_GameState_.Create_GameState_(
		hand, permanents, mana, life, turn, landPlays, phase, NativeMap.DecodeSources(decoder), dafny.Zero, owed, milling, dafny.SeqOf(), dafny.Zero)
	return Companion_State_.Create_State_(game, remaining)
}
