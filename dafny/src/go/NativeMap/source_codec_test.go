package NativeMap

import (
	"Mana"
	"dafny"
	"testing"
)

func TestEveryColorRoundTripsWithItsOwnByte(t *testing.T) {
	colors := []Mana.Color{
		Mana.Companion_Color_.Create_White_(), Mana.Companion_Color_.Create_Blue_(),
		Mana.Companion_Color_.Create_Black_(), Mana.Companion_Color_.Create_Red_(),
		Mana.Companion_Color_.Create_Green_(), Mana.Companion_Color_.Create_Colorless_(),
	}
	seen := map[string]bool{}
	for _, color := range colors {
		sources := dafny.SeqOf(Mana.Companion_TapSource_.Create_TapSource_(dafny.IntOfInt(300), dafny.SeqOf(color), dafny.Two))
		encoding := string(AppendSources(nil, sources))
		decoder := NewDecoder(encoding)
		if got := DecodeSources(decoder); !dafny.AreEqual(got, sources) || !decoder.Done() {
			t.Errorf("round trip of %v gave %v", sources, got)
		}
		if seen[encoding] {
			t.Errorf("two colors share an encoding: %v", color)
		}
		seen[encoding] = true
	}
}

// A key that does not describe a value must stop the program, not decode to another one.
func TestCorruptKeysStopTheProgram(t *testing.T) {
	read := func(encoding string, value func(*Decoder)) func() {
		return func() { value(NewDecoder(encoding)) }
	}
	natural := func(decoder *Decoder) { decoder.Natural() }
	sources := func(decoder *Decoder) { DecodeSources(decoder) }
	for name, test := range map[string]struct {
		message string
		run     func()
	}{
		"negative natural": {"negative natural in a packed key", func() { AppendNaturals(nil, dafny.IntOfInt(-1)) }},
		"unset color": {"unknown color in a packed key", func() {
			AppendSources(nil, dafny.SeqOf(Mana.Companion_TapSource_.Create_TapSource_(
				dafny.Zero, dafny.SeqOf(Mana.Color{}), dafny.One)))
		}},
		"unknown color byte": {"unknown color in a packed key", read("\x01\x00\x01\x01\x06", sources)},
		"missing byte":       {"truncated packed key", read("", natural)},
		"missing length":     {"truncated packed key", read("\xff", natural)},
		"missing magnitude":  {"truncated packed key", read("\xff\x02\x01", natural)},
		"unread trailing key": {"packed key has unread bytes", func() {
			m := New_WeightMap_()
			m.AddWeight(shortKey{}, dafny.One)
			m.TakeWeight()
		}},
	} {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if got := recover(); got != test.message {
					t.Errorf("panic = %v, want %q", got, test.message)
				}
			}()
			test.run()
		})
	}
}

// shortKey packs a byte that it never reads back.
type shortKey struct{}

func (shortKey) Pack(encoding []byte) []byte { return append(encoding, 0) }
func (shortKey) Unpack(*Decoder) any         { return shortKey{} }
