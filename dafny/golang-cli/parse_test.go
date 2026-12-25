package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"CardCatalog"
	"Mana"
	"TurnEngine"
	"dafny"
)

// The files in tests/parsing are shared with the Rust reader's tests.
func parsingFile(t *testing.T, name string) string {
	t.Helper()
	contents, err := os.ReadFile("../tests/parsing/" + name)
	if err != nil {
		t.Fatal(err)
	}
	return string(contents)
}

// Each case is an expected diagnostic line followed by the file that must produce it.
func errorCases(t *testing.T, name string) map[string]string {
	t.Helper()
	cases := make(map[string]string)
	for _, block := range strings.Split("\n"+parsingFile(t, name), "\n> ")[1:] {
		expected, contents, _ := strings.Cut(block, "\n")
		cases[contents] = expected
	}
	return cases
}

func poolSymbols(pool Mana.ManaPool) string {
	text := ""
	for i, amount := range []dafny.Int{pool.Dtor_white(), pool.Dtor_blue(), pool.Dtor_black(), pool.Dtor_red(), pool.Dtor_green(), pool.Dtor_colorless()} {
		text += strings.Repeat("WUBRGC"[i:i+1], amount.Int())
	}
	return text
}

func colorSymbols(colors dafny.Sequence) string {
	text := ""
	for i := uint32(0); i < colors.Cardinality(); i++ {
		pool := Mana.Companion_Default___.ManaOf(colors.Select(i).(Mana.Color), dafny.One)
		text += poolSymbols(pool)
	}
	if text == "" {
		return "0"
	}
	return text
}

// Write parsed records back in the catalog's columns, one line each.
func renderCatalog(definitions dafny.Sequence) string {
	var text strings.Builder
	for i := uint32(0); i < definitions.Cardinality(); i++ {
		card := definitions.Select(i).(CardCatalog.CardDefinition)
		kind := card.Dtor_kind()
		kindName := "Creature"
		switch {
		case kind.Is_Land():
			kindName = "Land"
		case kind.Is_Instant():
			kindName = "Instant"
		case kind.Is_Artifact():
			kindName = "Artifact"
		case card.Dtor_artifactCreature():
			kindName = "Artifact Creature"
		}
		cost := poolSymbols(card.Dtor_cost().Dtor_colored())
		if generic := card.Dtor_cost().Dtor_generic(); generic.Sign() > 0 || cost == "" {
			cost = generic.String() + cost
		}
		mana, damage := "0", "0"
		switch ability := card.Dtor_ability(); {
		case ability.Is_SacrificeForMana():
			mana = ability.Dtor_amount().String()
		case ability.Is_SacrificeForFixedMana():
			mana = poolSymbols(ability.Dtor_fixed())
		case ability.Is_SacrificeForDamage():
			damage = ability.Dtor_amount().String()
		}
		flag := map[bool]string{false: "0", true: "1"}
		text.WriteString(strings.Join([]string{
			card.Dtor_name().VerbatimString(false), kindName, cost, colorSymbols(card.Dtor_tap()),
			card.Dtor_castDamage().String(), mana, damage, card.Dtor_attack().String(), card.Dtor_defense().String(),
			card.Dtor_cry().String(), flag[card.Dtor_companion()], flag[card.Dtor_reflect()],
			card.Dtor_pump().String(), flag[card.Dtor_destroy()], colorSymbols(card.Dtor_colors()),
			abilityNames(card.Dtor_traits()),
		}, "\t") + "\n")
	}
	return text.String()
}

func abilityNames(traits TurnEngine.Traits) string {
	var names []string
	if traits.Dtor_entersTapped() {
		names = append(names, "enters_tapped")
	}
	if traits.Dtor_gainLife().Sign() > 0 {
		names = append(names, "gain_life="+traits.Dtor_gainLife().String())
	}
	if traits.Dtor_unlessLands().Sign() > 0 {
		names = append(names, "unless_lands="+traits.Dtor_unlessLands().String())
	}
	if traits.Dtor_legendary() {
		names = append(names, "legendary")
	}
	if traits.Dtor_flying() {
		names = append(names, "flying")
	}
	if traits.Dtor_reach() {
		names = append(names, "reach")
	}
	if traits.Dtor_discard() {
		names = append(names, "opponent_discards")
	}
	if traits.Dtor_destroyCreature() {
		names = append(names, "destroy_creature")
	}
	if traits.Dtor_maxToughness().Sign() > 0 {
		names = append(names, "kill_toughness="+traits.Dtor_maxToughness().String())
	}
	if traits.Dtor_allyGainLife().Sign() > 0 {
		names = append(names, "creature_gain_life="+traits.Dtor_allyGainLife().String())
	}
	if traits.Dtor_payLife().Sign() > 0 {
		names = append(names, "pay_life="+traits.Dtor_payLife().String())
	}
	if traits.Dtor_deathtouch() {
		names = append(names, "deathtouch")
	}
	if traits.Dtor_vigilance() {
		names = append(names, "vigilance")
	}
	if traits.Dtor_firstStrike() {
		names = append(names, "first_strike")
	}
	if traits.Dtor_doubleStrike() {
		names = append(names, "double_strike")
	}
	if traits.Dtor_trample() {
		names = append(names, "trample")
	}
	if traits.Dtor_lifelink() {
		names = append(names, "lifelink")
	}
	if traits.Dtor_defender() {
		names = append(names, "defender")
	}
	if traits.Dtor_indestructible() {
		names = append(names, "indestructible")
	}
	if traits.Dtor_hexproof() {
		names = append(names, "hexproof")
	}
	if traits.Dtor_drawCost().Sign() > 0 {
		names = append(names, "draw_cost="+traits.Dtor_drawCost().String())
	}
	if traits.Dtor_basic() {
		names = append(names, "basic")
	}
	if traits.Dtor_fetchBasic() {
		names = append(names, "fetch_basic")
	}
	if traits.Dtor_drain().Sign() > 0 {
		names = append(names, "drain="+traits.Dtor_drain().String())
	}
	if traits.Dtor_mill().Sign() > 0 {
		names = append(names, "mill="+traits.Dtor_mill().String())
	}
	if traits.Dtor_returnCreature().Sign() > 0 {
		names = append(names, "return_creature="+traits.Dtor_returnCreature().String())
	}
	if traits.Dtor_returnPermanent().Sign() > 0 {
		names = append(names, "return_permanent="+traits.Dtor_returnPermanent().String())
	}
	if traits.Dtor_returnInstant().Sign() > 0 {
		names = append(names, "return_instant="+traits.Dtor_returnInstant().String())
	}
	if traits.Dtor_returnAny().Sign() > 0 {
		names = append(names, "return_any="+traits.Dtor_returnAny().String())
	}
	if cycling := traits.Dtor_cycling(); cycling.Dtor_generic().Sign() > 0 || poolSymbols(cycling.Dtor_colored()) != "" {
		names = append(names, "cycling="+cycling.Dtor_generic().String()+poolSymbols(cycling.Dtor_colored()))
	}
	if recur := traits.Dtor_recur(); recur.Dtor_generic().Sign() > 0 || poolSymbols(recur.Dtor_colored()) != "" {
		names = append(names, "recur="+recur.Dtor_generic().String()+poolSymbols(recur.Dtor_colored()))
	}
	if cost := traits.Dtor_reanimate(); cost.Dtor_generic().Sign() > 0 || poolSymbols(cost.Dtor_colored()) != "" {
		names = append(names, "reanimate="+cost.Dtor_generic().String()+poolSymbols(cost.Dtor_colored()))
	}
	if traits.Dtor_bounce() {
		names = append(names, "bounce")
	}
	if traits.Dtor_pumpPower().Sign() > 0 {
		names = append(names, "pump_power="+traits.Dtor_pumpPower().String())
	}
	if traits.Dtor_pumpToughness().Sign() > 0 {
		names = append(names, "pump_toughness="+traits.Dtor_pumpToughness().String())
	}
	if traits.Dtor_grants().Dtor_firstStrike() {
		names = append(names, "grant_first_strike")
	}
	if traits.Dtor_grants().Dtor_trample() {
		names = append(names, "grant_trample")
	}
	if traits.Dtor_grants().Dtor_indestructible() {
		names = append(names, "grant_indestructible")
	}
	if traits.Dtor_grants().Dtor_hexproof() {
		names = append(names, "grant_hexproof")
	}
	if traits.Dtor_grants().Dtor_deathtouch() {
		names = append(names, "grant_deathtouch")
	}
	if traits.Dtor_grants().Dtor_lifelink() {
		names = append(names, "grant_lifelink")
	}
	if traits.Dtor_grants().Dtor_vigilance() {
		names = append(names, "grant_vigilance")
	}
	if traits.Dtor_tappedDiscount().Sign() > 0 {
		names = append(names, "tapped_discount="+traits.Dtor_tappedDiscount().String())
	}
	if len(names) == 0 {
		return "0"
	}
	return strings.Join(names, " ")
}

// Row order in the file never affects the parsed catalog.
func TestParseCatalog(t *testing.T) {
	contents := parsingFile(t, "catalog.tsv")
	header, rows, _ := strings.Cut(contents, "\n")
	reversed := strings.Split(rows, "\n")
	slices.Reverse(reversed)
	for _, input := range []string{contents, header + "\n" + strings.Join(reversed, "\n")} {
		definitions, err := parseCatalog(input, nil)
		if err != nil {
			t.Fatal(err)
		}
		if got, want := renderCatalog(definitions), parsingFile(t, "catalog.out"); got != want {
			t.Errorf("parsed catalog:\n%s\nwant:\n%s", got, want)
		}
	}
}

func TestParseCatalogErrors(t *testing.T) {
	for contents, want := range errorCases(t, "catalog-errors.txt") {
		_, err := parseCatalog(strings.ReplaceAll(contents, "HEADER", catalogHeader), nil)
		if err == nil || err.Error() != want {
			t.Errorf("catalog %q: error %v, want %q", contents, err, want)
		}
	}
}

// The plain-language reading shows every parsed value.
func TestParseStrategy(t *testing.T) {
	for _, test := range []struct{ contents, want string }{
		{parsingFile(t, "strategy.toml"), parsingFile(t, "strategy.out")},
		{"lookahead = 0\nattack = false\nblock = \"safe\"", "without looking ahead.\nNever attacks.\nBlocks when its blocker survives,"},
		{`attack = "trade"` + "\nblock = true", "block, kill and survive.\nBlocks every attacker"},
		{`pay_life = "never"`, "Never pays life"},
		{`pay_life = "safe"`, "Pays life for an advantage used this turn only if"},
	} {
		s, err := parseStrategy(test.contents)
		if err != nil {
			t.Fatal(err)
		}
		if got := describeStrategy(s); !strings.Contains(got, test.want) {
			t.Errorf("described strategy:\n%s\nwant:\n%s", got, test.want)
		}
	}
}

func TestParseStrategyErrors(t *testing.T) {
	for contents, want := range errorCases(t, "strategy-errors.txt") {
		_, err := parseStrategy(contents)
		if err == nil || err.Error() != want {
			t.Errorf("strategy %q: error %v, want %q", contents, err, want)
		}
	}
}

// Write a data file and return its path.
func dataFile(t *testing.T, contents string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "data")
	if err := os.WriteFile(path, []byte(contents), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func wantError(t *testing.T, err error, fragment string) {
	t.Helper()
	if err == nil || !strings.Contains(err.Error(), fragment) {
		t.Errorf("error %v, want %q", err, fragment)
	}
}

func TestLoadDefinitionsFailures(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing")
	row := "\tLand\t0\tR\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\n"
	for _, test := range []struct{ path, diagnostic string }{
		{missing, "read card catalog"},
		{dataFile(t, "name"), ":1: invalid card catalog header"},
		{dataFile(t, catalogHeader+"\nA"+row+"a"+row), `ambiguous printed card name "a"`},
		{dataFile(t, catalogHeader+"\n "+row), `ambiguous printed card name " "`},
	} {
		t.Setenv("MTG_CARD_CATALOG", test.path)
		_, err := loadDefinitions()
		wantError(t, err, test.diagnostic)
	}
}

func TestLoadStrategy(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing")
	for _, path := range []string{"", dataFile(t, "lookahead = 3")} {
		t.Setenv("MTG_STRATEGY", path)
		if _, err := loadStrategy(""); err != nil {
			t.Errorf("MTG_STRATEGY=%q: %v", path, err)
		}
	}
	_, err := loadStrategy(missing)
	wantError(t, err, "no such file")
	path := dataFile(t, "attack")
	_, err = loadStrategy(path)
	wantError(t, err, path+":1: expected key = value")
}

func TestMissingDataFiles(t *testing.T) {
	_, err := findDataFile("no-such-data-file")
	wantError(t, err, "data file no-such-data-file not found")

	// Without a working directory there is nowhere to search from.
	removed := filepath.Join(t.TempDir(), "removed")
	if err := os.Mkdir(removed, 0700); err != nil {
		t.Fatal(err)
	}
	t.Chdir(removed)
	if err := os.Remove(removed); err != nil {
		t.Fatal(err)
	}
	t.Setenv("MTG_CARD_CATALOG", "")
	t.Setenv("MTG_STRATEGY", "")
	_, err = loadDefinitions()
	wantError(t, err, "no such file")
	_, err = loadStrategy("")
	wantError(t, err, "no such file")
}
