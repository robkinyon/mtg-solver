package NativeMap

import (
	"Mana"
	"dafny"
)

// AppendSources adds mana sources to a packed state key.
func AppendSources(encoding []byte, sources dafny.Sequence) []byte {
	encoding = AppendLength(encoding, sources)
	for i := uint32(0); i < sources.Cardinality(); i++ {
		source := sources.Select(i).(Mana.TapSource)
		colors := source.Dtor_colors()
		encoding = AppendNaturals(encoding, source.Dtor_index(), source.Dtor_copies())
		encoding = AppendLength(encoding, colors)
		for j := uint32(0); j < colors.Cardinality(); j++ {
			encoding = append(encoding, colorByte(colors.Select(j).(Mana.Color)))
		}
	}
	return encoding
}

// DecodeSources reads the sources added by AppendSources.
func DecodeSources(decoder *Decoder) dafny.Sequence {
	return decoder.Sequence(func() any {
		index := decoder.Natural()
		copies := decoder.Natural()
		colors := decoder.Sequence(func() any { return byteColor(decoder.Byte()) })
		return Mana.Companion_TapSource_.Create_TapSource_(index, colors, copies)
	})
}

func colorByte(color Mana.Color) byte {
	switch {
	case color.Is_White():
		return 0
	case color.Is_Blue():
		return 1
	case color.Is_Black():
		return 2
	case color.Is_Red():
		return 3
	case color.Is_Green():
		return 4
	case color.Is_Colorless():
		return 5
	}
	panic("unknown color in a packed key")
}

func byteColor(value byte) Mana.Color {
	switch value {
	case 0:
		return Mana.Companion_Color_.Create_White_()
	case 1:
		return Mana.Companion_Color_.Create_Blue_()
	case 2:
		return Mana.Companion_Color_.Create_Black_()
	case 3:
		return Mana.Companion_Color_.Create_Red_()
	case 4:
		return Mana.Companion_Color_.Create_Green_()
	case 5:
		return Mana.Companion_Color_.Create_Colorless_()
	}
	panic("unknown color in a packed key")
}
