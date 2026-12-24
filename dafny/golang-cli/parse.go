package main

// Readers for the card catalog and strategy files. They own the file syntax; the
// Dafny solver checks card names and imposes the catalog order. The Rust reader
// in rust-cli/src/card_catalog.rs accepts the same files with the same diagnostics, and
// both are tested against tests/parsing.

import (
	"errors"
	"fmt"
	"math/big"
	"strings"

	"CardCatalog"
	"Mana"
	"TurnEngine"
	"dafny"
)

const catalogHeader = "name\ttype\tcost\ttap_mana\tdamage\tsacrifice_mana\tsacrifice_damage\tpower\ttoughness\tbattle_cry\trequires_companion\treflect_damage\tpump\tdestroy_nonblack\tcolors"

// Parse the unquoted tab-separated catalog into canonical order. Errors read "line: reason".
func parseCatalog(text string) (dafny.Sequence, error) {
	lines := strings.Split(text, "\n")
	if strings.TrimSuffix(lines[0], "\r") != catalogHeader {
		return nil, errors.New("1: invalid card catalog header")
	}
	var records []interface{}
	var numbers []int
	var syntax error
	for i := 1; i < len(lines); i++ {
		line := strings.TrimSuffix(lines[i], "\r")
		if line == "" {
			continue
		}
		record, err := parseDefinition(strings.Split(line, "\t"))
		if err != nil {
			syntax = fmt.Errorf("%d: %w", i+1, err)
			break
		}
		records, numbers = append(records, record), append(numbers, i+1)
	}
	// A bad name on an earlier line is reported before a later syntax error.
	loaded := CardCatalog.Companion_Default___.LoadCatalog(dafny.SeqOf(records...))
	if loaded.Is_RejectedCatalog() {
		return nil, fmt.Errorf("%d: %s", numbers[loaded.Dtor_index().Int()], loaded.Dtor_reason().VerbatimString(false))
	}
	if syntax != nil {
		return nil, syntax
	}
	return loaded.Dtor_definitions(), nil
}

func parseDefinition(fields []string) (CardCatalog.CardDefinition, error) {
	fail := func(reason string) (CardCatalog.CardDefinition, error) {
		return CardCatalog.CardDefinition{}, errors.New(reason)
	}
	if len(fields) != 15 {
		return fail("expected 15 tab-separated fields")
	}
	types := TurnEngine.Companion_CardType_
	var kind TurnEngine.CardType
	switch fields[1] {
	case "Land":
		kind = types.Create_Land_()
	case "Instant":
		kind = types.Create_Instant_()
	case "Artifact":
		kind = types.Create_Artifact_()
	case "Creature", "Artifact Creature":
		kind = types.Create_Creature_()
	default:
		return fail("unsupported card type")
	}
	cost, ok := parseCost(fields[2])
	if !ok {
		return fail("invalid mana cost")
	}
	tap, ok := parseColors(fields[3])
	if !ok {
		return fail("invalid tap mana ability")
	}
	// sacrifice_mana is either an amount of any one color or a fixed pool of symbols.
	flexible, isAmount := parseNumber(fields[5])
	fixed, isFixed := Mana.Companion_Default___.EmptyMana(), false
	if !isAmount {
		flexible = dafny.Zero
		if fixed, ok = parseSymbols(fields[5]); !ok || fields[5] == "" {
			return fail("invalid sacrifice mana production")
		}
		isFixed = true
	}
	colors, ok := parseColors(fields[14])
	if !ok {
		return fail("invalid card colors")
	}
	var values [15]dafny.Int
	values[5] = flexible
	for _, i := range []int{4, 6, 7, 8, 9, 10, 11, 12, 13} {
		if values[i], ok = parseNumber(fields[i]); !ok {
			return fail("expected a nonnegative integer for card effect or statistic")
		}
	}
	damage := values[6]
	if (flexible.Sign() > 0 || isFixed) && damage.Sign() > 0 {
		return fail("only one sacrifice ability is supported")
	}
	for _, i := range []int{10, 11, 13} {
		if values[i].Cmp(dafny.One) > 0 {
			return fail("boolean fields must be 0 or 1")
		}
	}
	abilities := TurnEngine.Companion_Activation_
	ability := abilities.Create_NoActivation_()
	switch {
	case flexible.Sign() > 0:
		ability = abilities.Create_SacrificeForMana_(flexible)
	case isFixed:
		ability = abilities.Create_SacrificeForFixedMana_(fixed)
	case damage.Sign() > 0:
		ability = abilities.Create_SacrificeForDamage_(damage)
	}
	return CardCatalog.Companion_CardDefinition_.Create_CardDefinition_(
		dafny.UnicodeSeqOfUtf8Bytes(fields[0]), kind, cost, tap, values[4], ability,
		values[7], values[8], values[9], values[10].Sign() > 0, values[11].Sign() > 0,
		values[12], values[13].Sign() > 0, colors, fields[1] == "Artifact Creature"), nil
}

// A nonnegative base-ten integer of any size.
func parseNumber(text string) (dafny.Int, bool) {
	if text == "" || strings.Trim(text, "0123456789") != "" {
		return dafny.Zero, false
	}
	value, _ := new(big.Int).SetString(text, 10)
	// IntOfString would read a leading zero as octal.
	return dafny.IntOfString(value.String()), true
}

func parseColor(symbol rune) (Mana.Color, bool) {
	colors := Mana.Companion_Color_
	switch symbol {
	case 'W':
		return colors.Create_White_(), true
	case 'U':
		return colors.Create_Blue_(), true
	case 'B':
		return colors.Create_Black_(), true
	case 'R':
		return colors.Create_Red_(), true
	case 'G':
		return colors.Create_Green_(), true
	case 'C':
		return colors.Create_Colorless_(), true
	}
	return Mana.Color{}, false
}

// Distinct color symbols in the written order, with "0" for none.
func parseColors(text string) (dafny.Sequence, bool) {
	if text == "0" {
		return dafny.SeqOf(), true
	}
	var colors []interface{}
	seen := make(map[rune]bool)
	for _, symbol := range text {
		color, ok := parseColor(symbol)
		if !ok || seen[symbol] {
			return nil, false
		}
		seen[symbol] = true
		colors = append(colors, color)
	}
	return dafny.SeqOf(colors...), text != ""
}

// A pool holding one mana per symbol.
func parseSymbols(text string) (Mana.ManaPool, bool) {
	mana := Mana.Companion_Default___
	pool := mana.EmptyMana()
	for _, symbol := range text {
		color, ok := parseColor(symbol)
		if !ok {
			return pool, false
		}
		pool = mana.AddMana(pool, mana.ManaOf(color, dafny.One))
	}
	return pool, true
}

// Optional leading generic mana followed by colored or colorless symbols.
func parseCost(text string) (Mana.ManaCost, bool) {
	symbols := strings.TrimLeft(text, "0123456789")
	generic := dafny.Zero
	if len(symbols) < len(text) {
		generic, _ = parseNumber(text[:len(text)-len(symbols)])
	}
	colored, ok := parseSymbols(symbols)
	return Mana.Companion_ManaCost_.Create_ManaCost_(generic, colored), ok && text != ""
}

const strategySpace = " \t\r"

// Parse the flat TOML subset used by strategies: one integer and several boolean
// keys, with comments and whitespace. Unset keys keep their defaults. Errors read
// "line: reason".
func parseStrategy(text string) (TurnEngine.Strategy, error) {
	defaults := TurnEngine.Companion_Default___.DefaultStrategy()
	lookahead := defaults.Dtor_lookahead()
	flags := map[string]bool{
		"prefer_creatures":        defaults.Dtor_preferCreatures(),
		"prefer_affordable_lands": defaults.Dtor_preferAffordableLands(),
		"reserve_mana_creatures":  defaults.Dtor_reserveManaCreatures(),
		"conserve_sacrifice_mana": defaults.Dtor_conserveSacrificeMana(),
		"attack":                  defaults.Dtor_attack(),
		"block":                   defaults.Dtor_block(),
		"pump_combat":             defaults.Dtor_pumpCombat(),
		"prefer_strongest_target": defaults.Dtor_preferStrongestTarget(),
		"redirect_damage":         defaults.Dtor_redirectDamage(),
		"defensive_replies":       defaults.Dtor_defensiveReplies(),
	}
	seen := make(map[string]bool)
	for i, line := range strings.Split(text, "\n") {
		fail := func(reason string) (TurnEngine.Strategy, error) {
			return TurnEngine.Strategy{}, fmt.Errorf("%d: %s", i+1, reason)
		}
		line, _, _ = strings.Cut(line, "#")
		line = strings.Trim(line, strategySpace)
		if line == "" {
			continue
		}
		fields := strings.Split(line, "=")
		if len(fields) != 2 {
			return fail("expected key = value")
		}
		key, value := strings.Trim(fields[0], strategySpace), strings.Trim(fields[1], strategySpace)
		if seen[key] {
			return fail("duplicate strategy key")
		}
		seen[key] = true
		if key == "lookahead" {
			horizon, ok := parseNumber(value)
			if !ok {
				return fail("lookahead must be a natural number")
			}
			lookahead = horizon
			continue
		}
		if value != "true" && value != "false" {
			return fail("expected boolean")
		}
		if _, known := flags[key]; !known {
			return fail("unknown strategy key")
		}
		flags[key] = value == "true"
	}
	return TurnEngine.Companion_Strategy_.Create_Strategy_(lookahead,
		flags["prefer_creatures"], flags["prefer_affordable_lands"], flags["reserve_mana_creatures"],
		flags["conserve_sacrifice_mana"], flags["attack"], flags["block"], flags["pump_combat"],
		flags["prefer_strongest_target"], flags["redirect_damage"], flags["defensive_replies"]), nil
}
