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

const catalogHeader = "name\ttype\tcost\ttap_mana\tdamage\tsacrifice_mana\tsacrifice_damage\tpower\ttoughness\tbattle_cry\trequires_companion\treflect_damage\tpump\tdestroy_nonblack\tcolors\tabilities"

// Parse the unquoted tab-separated catalog. Every row is checked, but only the cards with
// a wanted normalized name, or all of them when wanted is nil, are put into canonical
// order. Errors read "line: reason".
func parseCatalog(text string, wanted map[string]bool) (dafny.Sequence, error) {
	lines := strings.Split(text, "\n")
	if strings.TrimSuffix(lines[0], "\r") != catalogHeader {
		return nil, errors.New("1: invalid card catalog header")
	}
	var selected []interface{}
	names, printed := map[string]bool{}, map[string]bool{}
	ambiguous := ""
	for i := 1; i < len(lines); i++ {
		line := strings.TrimSuffix(lines[i], "\r")
		if line == "" {
			continue
		}
		record, err := parseDefinition(strings.Split(line, "\t"))
		if err != nil {
			return nil, fmt.Errorf("%d: %w", i+1, err)
		}
		name := record.Dtor_name().VerbatimString(false)
		if name == "" {
			return nil, fmt.Errorf("%d: missing printed card name", i+1)
		}
		if names[name] {
			return nil, fmt.Errorf("%d: duplicate card name", i+1)
		}
		names[name] = true
		normalized := normalizedCardName(name)
		if ambiguous == "" && (normalized == "" || printed[normalized]) {
			ambiguous = name
		}
		printed[normalized] = true
		if wanted == nil || wanted[normalized] {
			selected = append(selected, record)
		}
	}
	if ambiguous != "" {
		return nil, fmt.Errorf(" ambiguous printed card name %q", ambiguous)
	}
	return CardCatalog.Companion_Default___.LoadCatalog(dafny.SeqOf(selected...)), nil
}

func parseDefinition(fields []string) (CardCatalog.CardDefinition, error) {
	fail := func(reason string) (CardCatalog.CardDefinition, error) {
		return CardCatalog.CardDefinition{}, errors.New(reason)
	}
	if len(fields) != 16 {
		return fail("expected 16 tab-separated fields")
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
	traits, ok := parseAbilities(fields[15])
	if !ok {
		return fail("invalid card abilities")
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
		values[12], values[13].Sign() > 0, colors, fields[1] == "Artifact Creature", traits), nil
}

// Space-separated abilities without repeats, with "0" for none: "enters_tapped"
// and "gain_life=N" for a positive N.
func parseAbilities(text string) (TurnEngine.Traits, bool) {
	entersTapped, gainLife := false, dafny.Zero
	unlessLands := dafny.Zero
	legendary := false
	flying := false
	reach := false
	discard := false
	destroyCreature := false
	maxToughness := dafny.Zero
	allyGainLife := dafny.Zero
	payLife := dafny.Zero
	deathtouch := false
	vigilance := false
	firstStrike := false
	doubleStrike := false
	trample := false
	lifelink := false
	defender := false
	indestructible := false
	hexproof := false
	drawCost := dafny.Zero
	basic := false
	fetchBasic := false
	drain := dafny.Zero
	mill := dafny.Zero
	returnCreature := dafny.Zero
	returnPermanent := dafny.Zero
	returnInstant := dafny.Zero
	returnAny := dafny.Zero
	recur, cycling, reanimate := noCost(), noCost(), noCost()
	bounce := false
	pumpPower := dafny.Zero
	pumpToughness := dafny.Zero
	grantFirstStrike := false
	grantTrample := false
	grantIndestructible := false
	grantHexproof := false
	grantDeathtouch := false
	grantLifelink := false
	grantVigilance := false
	tappedDiscount := dafny.Zero
	seen := make(map[string]bool)
	if text != "0" {
		for _, ability := range strings.Split(text, " ") {
			name, amount, hasAmount := strings.Cut(ability, "=")
			value, isNumber := parseNumber(amount)
			switch {
			case seen[name]:
				return TurnEngine.Traits{}, false
			case name == "enters_tapped" && !hasAmount:
				entersTapped = true
			case name == "gain_life" && isNumber && value.Sign() > 0:
				gainLife = value
			case name == "unless_lands" && isNumber && value.Sign() > 0:
				unlessLands = value
			case name == "legendary" && !hasAmount:
				legendary = true
			case name == "flying" && !hasAmount:
				flying = true
			case name == "reach" && !hasAmount:
				reach = true
			case name == "opponent_discards" && !hasAmount:
				discard = true
			case name == "destroy_creature" && !hasAmount:
				destroyCreature = true
			case name == "kill_toughness" && isNumber && value.Sign() > 0:
				maxToughness = value
			case name == "creature_gain_life" && isNumber && value.Sign() > 0:
				allyGainLife = value
			case name == "pay_life" && isNumber && value.Sign() > 0:
				payLife = value
			case name == "deathtouch" && !hasAmount:
				deathtouch = true
			case name == "vigilance" && !hasAmount:
				vigilance = true
			case name == "first_strike" && !hasAmount:
				firstStrike = true
			case name == "double_strike" && !hasAmount:
				doubleStrike = true
			case name == "trample" && !hasAmount:
				trample = true
			case name == "lifelink" && !hasAmount:
				lifelink = true
			case name == "defender" && !hasAmount:
				defender = true
			case name == "indestructible" && !hasAmount:
				indestructible = true
			case name == "hexproof" && !hasAmount:
				hexproof = true
			case name == "draw_cost" && isNumber && value.Sign() > 0:
				drawCost = value
			case name == "basic" && !hasAmount:
				basic = true
			case name == "fetch_basic" && !hasAmount:
				fetchBasic = true
			case name == "drain" && isNumber && value.Sign() > 0:
				drain = value
			case name == "mill" && isNumber && value.Sign() > 0:
				mill = value
			case name == "return_creature" && isNumber && value.Sign() > 0:
				returnCreature = value
			case name == "return_permanent" && isNumber && value.Sign() > 0:
				returnPermanent = value
			case name == "return_instant" && isNumber && value.Sign() > 0:
				returnInstant = value
			case name == "return_any" && isNumber && value.Sign() > 0:
				returnAny = value
			case (name == "recur" || name == "cycling" || name == "reanimate") && hasAmount:
				cost, ok := parseCost(amount)
				if !ok || cost.Equals(noCost()) {
					return TurnEngine.Traits{}, false
				}
				switch name {
				case "recur":
					recur = cost
				case "cycling":
					cycling = cost
				default:
					reanimate = cost
				}
			case name == "bounce" && !hasAmount:
				bounce = true
			case name == "pump_power" && isNumber && value.Sign() > 0:
				pumpPower = value
			case name == "pump_toughness" && isNumber && value.Sign() > 0:
				pumpToughness = value
			case name == "grant_first_strike" && !hasAmount:
				grantFirstStrike = true
			case name == "grant_trample" && !hasAmount:
				grantTrample = true
			case name == "grant_indestructible" && !hasAmount:
				grantIndestructible = true
			case name == "grant_hexproof" && !hasAmount:
				grantHexproof = true
			case name == "grant_deathtouch" && !hasAmount:
				grantDeathtouch = true
			case name == "grant_lifelink" && !hasAmount:
				grantLifelink = true
			case name == "grant_vigilance" && !hasAmount:
				grantVigilance = true
			case name == "tapped_discount" && isNumber && value.Sign() > 0:
				tappedDiscount = value
			default:
				return TurnEngine.Traits{}, false
			}
			seen[name] = true
		}
	}
	return TurnEngine.Companion_Traits_.Create_Traits_(entersTapped, gainLife, unlessLands, legendary, flying, reach, discard, destroyCreature, maxToughness, allyGainLife, payLife, deathtouch, vigilance, firstStrike, doubleStrike, trample, lifelink, defender, indestructible, hexproof, drawCost, basic, fetchBasic, drain, mill, returnCreature, returnPermanent, returnInstant, returnAny, recur, cycling, bounce, pumpPower, pumpToughness, TurnEngine.Companion_Keywords_.Create_Keywords_(grantFirstStrike, grantTrample, grantIndestructible, grantHexproof, grantDeathtouch, grantLifelink, grantVigilance), tappedDiscount, reanimate), true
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

// The cost of a card that cannot be returned from the graveyard.
func noCost() Mana.ManaCost {
	return Mana.Companion_ManaCost_.Create_ManaCost_(dafny.Zero, Mana.Companion_Default___.EmptyMana())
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

// Every strategy key, in the order the documentation lists them.
const strategyKeys = "lookahead, attack, block, go_face_at_life, kill_min_power, redirect_damage, prefer_strongest_target, pump_combat, defensive_replies, pay_life, cycle_lands_above, prefer_creatures, prefer_affordable_lands, reserve_mana_creatures, conserve_sacrifice_mana"

// The written form of a combat style. The booleans that attack and block once took
// still read as "always" and "never".
func parseStyle(text string) (TurnEngine.CombatStyle, bool) {
	styles := TurnEngine.Companion_CombatStyle_
	switch text {
	case `"always"`, "true":
		return styles.Create_AlwaysFight_(), true
	case `"trade"`:
		return styles.Create_TradeOrBetter_(), true
	case `"safe"`:
		return styles.Create_SurviveOnly_(), true
	case `"never"`, "false":
		return styles.Create_NeverFight_(), true
	}
	return TurnEngine.CombatStyle{}, false
}

// The written form of when life is paid.
func parsePayStyle(text string) (TurnEngine.PayStyle, bool) {
	styles := TurnEngine.Companion_PayStyle_
	switch text {
	case `"safe"`:
		return styles.Create_PaySafely_(), true
	case `"always"`:
		return styles.Create_PayAlways_(), true
	case `"never"`:
		return styles.Create_PayNever_(), true
	}
	return TurnEngine.PayStyle{}, false
}

// Parse the flat TOML subset used by strategies: natural numbers, booleans and the
// quoted styles, with comments and whitespace. Unset keys keep their
// defaults. Errors read "line: reason".
func parseStrategy(text string) (TurnEngine.Strategy, error) {
	defaults := TurnEngine.Companion_Default___.DefaultStrategy()
	numbers := map[string]dafny.Int{
		"lookahead":         defaults.Dtor_lookahead(),
		"go_face_at_life":   defaults.Dtor_goFaceAtLife(),
		"kill_min_power":    defaults.Dtor_killMinPower(),
		"cycle_lands_above": defaults.Dtor_cycleLandsAbove(),
	}
	styles := map[string]TurnEngine.CombatStyle{
		"attack": defaults.Dtor_attack(),
		"block":  defaults.Dtor_block(),
	}
	flags := map[string]bool{
		"prefer_creatures":        defaults.Dtor_preferCreatures(),
		"prefer_affordable_lands": defaults.Dtor_preferAffordableLands(),
		"reserve_mana_creatures":  defaults.Dtor_reserveManaCreatures(),
		"conserve_sacrifice_mana": defaults.Dtor_conserveSacrificeMana(),
		"pump_combat":             defaults.Dtor_pumpCombat(),
		"prefer_strongest_target": defaults.Dtor_preferStrongestTarget(),
		"redirect_damage":         defaults.Dtor_redirectDamage(),
		"defensive_replies":       defaults.Dtor_defensiveReplies(),
	}
	payLife := defaults.Dtor_payLife()
	seen := make(map[string]int)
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
		if first, ok := seen[key]; ok {
			return fail(fmt.Sprintf("duplicate strategy key %s, first set on line %d", key, first))
		}
		seen[key] = i + 1
		var ok bool
		if _, known := numbers[key]; known {
			if numbers[key], ok = parseNumber(value); !ok {
				return fail(key + " must be a natural number, got " + value)
			}
		} else if _, known := styles[key]; known {
			if styles[key], ok = parseStyle(value); !ok {
				return fail(key + ` must be "always", "trade", "safe" or "never", got ` + value)
			}
		} else if _, known := flags[key]; known {
			if value != "true" && value != "false" {
				return fail(key + " must be true or false, got " + value)
			}
			flags[key] = value == "true"
		} else if key == "pay_life" {
			if payLife, ok = parsePayStyle(value); !ok {
				return fail(key + ` must be "safe", "always" or "never", got ` + value)
			}
		} else {
			return fail("unknown strategy key " + key + "; the keys are " + strategyKeys)
		}
	}
	return TurnEngine.Companion_Strategy_.Create_Strategy_(numbers["lookahead"],
		flags["prefer_creatures"], flags["prefer_affordable_lands"], flags["reserve_mana_creatures"],
		flags["conserve_sacrifice_mana"], styles["attack"], styles["block"], flags["pump_combat"],
		flags["prefer_strongest_target"], flags["redirect_damage"], flags["defensive_replies"],
		numbers["go_face_at_life"], numbers["kill_min_power"], payLife,
		numbers["cycle_lands_above"], dafny.SeqOf()), nil
}

// Say in plain language what a player with this strategy does, one setting a line.
func describeStrategy(s TurnEngine.Strategy) string {
	choose := func(flag bool, yes, no string) string {
		if flag {
			return yes
		}
		return no
	}
	style := func(style TurnEngine.CombatStyle, always, trade, safe, never string) string {
		switch {
		case style.Is_AlwaysFight():
			return always
		case style.Is_TradeOrBetter():
			return trade
		case style.Is_SurviveOnly():
			return safe
		}
		return never
	}
	lookahead := "Plays each turn by fixed card priorities, without looking ahead."
	if s.Dtor_lookahead().Sign() > 0 {
		lookahead = fmt.Sprintf("Looks %s turn(s) ahead for the play that wins soonest.", s.Dtor_lookahead())
	}
	goFace := "Never abandons its attack and targeting choices to race."
	if s.Dtor_goFaceAtLife().Sign() > 0 {
		goFace = fmt.Sprintf("Once the opponent is at %s life or less, goes for the face: burn hits the player and no attacker is held back.", s.Dtor_goFaceAtLife())
	}
	kill := "Spends a kill on a creature of any size."
	if s.Dtor_killMinPower().Sign() > 0 {
		kill = fmt.Sprintf("Spends burn, removal and abilities only on creatures with power %s or more.", s.Dtor_killMinPower())
	}
	pay := "Never pays life, so a land that asks for it enters tapped."
	switch {
	case s.Dtor_payLife().Is_PaySafely():
		pay = "Pays life for an advantage used this turn only if that brings no death closer against the opposing creatures, or it still expects to win first."
	case s.Dtor_payLife().Is_PayAlways():
		pay = "Pays life for an advantage used this turn whenever it survives the payment."
	}
	return strings.Join([]string{
		lookahead,
		style(s.Dtor_attack(),
			"Attacks with every creature that can.",
			"Attacks, but holds back any creature an untapped defender could block, kill and survive.",
			"Attacks only with creatures that no untapped defender could kill.",
			"Never attacks."),
		style(s.Dtor_block(),
			"Blocks every attacker it can, chump blocks included.",
			"Blocks when its blocker survives or trades, and with everything when it would otherwise die.",
			"Blocks when its blocker survives, and with everything when it would otherwise die.",
			"Never blocks."),
		goFace,
		kill,
		choose(s.Dtor_redirectDamage(), "On its own turn, turns burn on a creature it can kill, otherwise on the opponent.", "On its own turn, sends all burn to the opponent's face."),
		choose(s.Dtor_preferStrongestTarget(), "Aims kills at the strongest creature it can.", "Aims kills at the first creature it can, strongest or not."),
		choose(s.Dtor_pumpCombat(), "Casts pump spells on a creature in combat.", "Never casts pump spells."),
		choose(s.Dtor_defensiveReplies(), "Responds on the opponent's turn with burn, removal or abilities.", "Never responds on the opponent's turn."),
		pay,
		fmt.Sprintf("Sacrifices a land for a card with mana to spare once it has more than %s lands.", s.Dtor_cycleLandsAbove()),
		choose(s.Dtor_preferCreatures(), "Casts creatures before burn spells.", "Weighs creatures and burn spells together by how soon each wins."),
		choose(s.Dtor_preferAffordableLands(), "Plays the land that enables the most spells in hand.", "Plays the first land available, whatever the hand needs."),
		choose(s.Dtor_reserveManaCreatures(), "Keeps mana creatures home while it has colored spells to cast.", "Attacks with mana creatures even when their mana is wanted."),
		choose(s.Dtor_conserveSacrificeMana(), "Saves sacrifice-for-mana cards until the mana is useful.", "Sacrifices cards for mana as soon as it can."),
	}, "\n") + "\n"
}
