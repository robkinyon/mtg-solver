package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"CardCatalog"
	"Combinatorics"
	"DealAnalysis"
	"GoldfishGame"
	"Lookahead"
	"Mana"
	"MatchPlay"
	"ParallelMap"
	"Progress"
	"TurnEngine"
	"dafny"
)

func redMana(amount dafny.Int) Mana.ManaPool {
	return Mana.Companion_Default___.ManaOf(Mana.Companion_Color_.Create_Red_(), amount)
}

// Ordering the whole catalog is slow, so tests share one load of each catalog.
var loadedCatalogs sync.Map

func wholeCatalog() (dafny.Sequence, error) {
	path, err := catalogPath()
	if err != nil {
		return nil, err
	}
	if definitions, ok := loadedCatalogs.Load(path); ok {
		return definitions.(dafny.Sequence), nil
	}
	definitions, err := loadDefinitions()
	if err == nil {
		loadedCatalogs.Store(path, definitions)
	}
	return definitions, err
}

// Positions in the compiled catalog follow the loaded definitions.
func cardPosition(t *testing.T, name string) int {
	t.Helper()
	definitions, err := wholeCatalog()
	if err != nil {
		t.Fatal(err)
	}
	for i := uint32(0); i < definitions.Cardinality(); i++ {
		if definitions.Select(i).(CardCatalog.CardDefinition).Dtor_name().VerbatimString(false) == name {
			return int(i)
		}
	}
	t.Fatalf("missing card %s", name)
	return 0
}

func engineCard(cards dafny.Sequence, index int) TurnEngine.EngineCard {
	return cards.Select(uint32(index)).(TurnEngine.EngineCard)
}

func defaultStrategy() TurnEngine.Strategy {
	return TurnEngine.Companion_Default___.DefaultStrategy()
}

func TestColoredManaAndLandSelection(t *testing.T) {
	cards := testCatalog(t)
	mana := Mana.Companion_Default___
	green := Mana.Companion_Color_.Create_Green_()
	black := Mana.Companion_Color_.Create_Black_()
	pool := mana.AddMana(mana.ManaOf(green, dafny.One), mana.ManaOf(black, dafny.One))
	doubleGreen := Mana.Companion_ManaCost_.Create_ManaCost_(dafny.Zero, mana.ManaOf(green, dafny.Two))
	greenAndGeneric := Mana.Companion_ManaCost_.Create_ManaCost_(dafny.One, mana.ManaOf(green, dafny.One))
	if mana.CanPay(pool, doubleGreen) || !mana.CanPay(pool, greenAndGeneric) || !mana.PayMana(pool, greenAndGeneric).Equals(mana.EmptyMana()) {
		t.Fatal("colored requirements and generic mana payment are incorrect")
	}
	swamp := cardPosition(t, "Swamp")
	forest := cardPosition(t, "Forest")
	tusker := cardPosition(t, "Kalonian Tusker")
	// Neither land enables the double-green creature this turn. The forest advances its cost.
	counts := make([]uint, cards.Cardinality())
	counts[swamp], counts[forest], counts[tusker] = 1, 1, 1
	state := TurnEngine.Companion_GameState_.Create_GameState_(deckCounts(counts), testCounts(t, cards), mana.EmptyMana(),
		dafny.IntOfInt(20), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_LandPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	move := TurnEngine.Companion_Default___.PolicyMove(state, cards, defaultStrategy())
	next, action := move.Dtor_next(), move.Dtor_action()
	if !action.Is_Cast() || action.Dtor_index().Int() != forest || mana.SourceCount(next.Dtor_sources()).Int() != 1 {
		t.Fatalf("expected Forest to be selected ahead of Swamp, got %v %v", action, next)
	}
	action = TurnEngine.Companion_Default___.PolicyMove(next, cards, defaultStrategy()).Dtor_action()
	if !action.Is_Pass() {
		t.Fatalf("a second land play was allowed: %v", action)
	}
	// Blood Pet supplies fixed black mana regardless of the requested color.
	pet := cardPosition(t, "Blood Pet")
	permanents := make([]uint, cards.Cardinality())
	permanents[pet] = 1
	state = TurnEngine.Companion_GameState_.Create_GameState_(testCounts(t, cards), deckCounts(permanents), mana.EmptyMana(),
		dafny.IntOfInt(20), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	activated := TurnEngine.Companion_Default___.Activate(cards, dafny.IntOfInt(pet), state, green)
	if !activated.Dtor_mana().Equals(mana.ManaOf(black, dafny.One)) || activated.Dtor_permanents().Select(uint32(pet)).(dafny.Int).Sign() != 0 {
		t.Fatalf("Blood Pet must sacrifice itself for black mana: %v", activated)
	}
}

// One dual land can pay either color, but cannot produce both until it untaps.
func TestDualLandTapAndSummoningSickness(t *testing.T) {
	cards := testCatalog(t)
	mana := Mana.Companion_Default___
	turn := TurnEngine.Companion_Default___
	green := Mana.Companion_Color_.Create_Green_()
	red := Mana.Companion_Color_.Create_Red_()
	for name, colors := range map[string]string{
		"Badlands": "BR", "Bayou": "BG", "Plateau": "RW", "Savannah": "GW",
		"Scrubland": "WB", "Taiga": "RG", "Tropical Island": "GU",
		"Tundra": "WU", "Underground Sea": "UB", "Volcanic Island": "UR",
	} {
		index := cardPosition(t, name)
		card := engineCard(cards, index)
		choices := card.Dtor_tap()
		if choices.Cardinality() != 2 {
			t.Fatalf("%s should offer two colors", name)
		}
		for _, symbol := range colors {
			var color Mana.Color
			switch symbol {
			case 'W':
				color = Mana.Companion_Color_.Create_White_()
			case 'U':
				color = Mana.Companion_Color_.Create_Blue_()
			case 'B':
				color = Mana.Companion_Color_.Create_Black_()
			case 'R':
				color = red
			case 'G':
				color = green
			}
			sources := dafny.SeqOf(Mana.Companion_TapSource_.Create_TapSource_(dafny.IntOfInt(index), choices, dafny.One))
			payment := mana.FundCost(mana.EmptyMana(), sources, Mana.Companion_ManaCost_.Create_ManaCost_(dafny.Zero, mana.ManaOf(color, dafny.One)), mana.EmptyCost())
			if !payment.Dtor_ok() || mana.SourceCount(payment.Dtor_sources()).Sign() != 0 {
				t.Fatalf("%s should tap once for %c", name, symbol)
			}
		}
	}
	taiga := cardPosition(t, "Taiga")
	elf := cardPosition(t, "Llanowar Elves")
	pup := cardPosition(t, "Jackal Pup")
	bear := cardPosition(t, "Grizzly Bears")
	counts := func(entries map[int]uint) dafny.Sequence {
		values := make([]uint, cards.Cardinality())
		for index, count := range entries {
			values[index] = count
		}
		return deckCounts(values)
	}
	state := TurnEngine.Companion_GameState_.Create_GameState_(
		counts(map[int]uint{elf: 1, pup: 1, bear: 1}), counts(map[int]uint{taiga: 1}), mana.EmptyMana(),
		dafny.IntOfInt(20), dafny.Zero, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	refreshed := turn.StartTurn(state, cards, defaultStrategy())
	redCost := Mana.Companion_ManaCost_.Create_ManaCost_(dafny.Zero, mana.ManaOf(red, dafny.One))
	greenCost := Mana.Companion_ManaCost_.Create_ManaCost_(dafny.Zero, mana.ManaOf(green, dafny.One))
	if !turn.CanFund(refreshed, redCost) || !turn.CanFund(refreshed, greenCost) || mana.SourceCount(refreshed.Dtor_sources()).Int() != 1 {
		t.Fatal("Taiga must offer one mana of either color")
	}
	refreshed = turn.FinishLandPhase(state, refreshed, cards, defaultStrategy())
	played := turn.PlayCard(cards, dafny.IntOfInt(elf), refreshed, mana.EmptyCost())
	if mana.SourceCount(played.Dtor_sources()).Sign() != 0 || turn.CanFund(played, redCost) {
		t.Fatal("Taiga is tapped and the newly cast Elf has summoning sickness")
	}
	ready := turn.StartTurn(played, cards, defaultStrategy())
	if !turn.CanFund(ready, engineCard(cards, bear).Dtor_cost()) {
		t.Fatal("the Elf and Taiga must both be untapped on the following turn")
	}
}

// A payment tries other sources before giving up, and keeps a held cost payable.
func TestPaymentLooksAhead(t *testing.T) {
	mana := Mana.Companion_Default___
	white := Mana.Companion_Color_.Create_White_()
	blue := Mana.Companion_Color_.Create_Blue_()
	black := Mana.Companion_Color_.Create_Black_()
	source := func(index int, colors ...interface{}) Mana.TapSource {
		return Mana.Companion_TapSource_.Create_TapSource_(dafny.IntOfInt(index), dafny.SeqOf(colors...), dafny.One)
	}
	cost := func(generic int, colored Mana.ManaPool) Mana.ManaCost {
		return Mana.Companion_ManaCost_.Create_ManaCost_(dafny.IntOfInt(generic), colored)
	}
	// White from the first dual land would leave no blue.
	duals := dafny.SeqOf(source(0, white, blue), source(1, white, black))
	whiteAndBlue := cost(0, mana.AddMana(mana.ManaOf(white, dafny.One), mana.ManaOf(blue, dafny.One)))
	if !mana.FundCost(mana.EmptyMana(), duals, whiteAndBlue, mana.EmptyCost()).Dtor_ok() {
		t.Fatal("two dual lands must pay white and blue")
	}
	// Generic mana from the first land would strand the held black spell.
	basics := dafny.SeqOf(source(0, black), source(1, white))
	payment := mana.FundCost(mana.EmptyMana(), basics, cost(1, mana.EmptyMana()), cost(0, mana.ManaOf(black, dafny.One)))
	if !payment.Dtor_ok() || !payment.Dtor_sources().Equals(dafny.SeqOf(source(0, black))) {
		t.Fatalf("the black source must stay untapped: %v", payment)
	}
}

// A land is wanted for the player's own cards, not for the opponent's.
func TestLandWantedByOwnDeckOnly(t *testing.T) {
	cards := testCatalog(t)
	mana := Mana.Companion_Default___
	forest := cardPosition(t, "Forest")
	tusker := cardPosition(t, "Kalonian Tusker")
	hand := make([]uint, cards.Cardinality())
	hand[forest] = 1
	state := TurnEngine.Companion_GameState_.Create_GameState_(deckCounts(hand), testCounts(t, cards), mana.EmptyMana(),
		dafny.IntOfInt(20), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_LandPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	for owns, plays := range map[bool]bool{true: true, false: false} {
		var own []interface{}
		for i := 0; i < int(cards.Cardinality()); i++ {
			own = append(own, i == forest || owns && i == tusker)
		}
		seats := MatchPlay.Companion_Seats_.Create_Seats_(defaultStrategy(), defaultStrategy(), dafny.SeqOf(), dafny.SeqOf(),
			dafny.SeqOf(own...), dafny.SeqOf())
		strategy := MatchPlay.Companion_Default___.Playing(seats, MatchPlay.Companion_Side_.Create_A_())
		action := TurnEngine.Companion_Default___.PolicyMove(state, cards, strategy).Dtor_action()
		if action.Is_Cast() != plays {
			t.Errorf("with the Tusker in the player's deck %v, got %v", owns, action)
		}
	}
}

func TestLandWithoutManaDoesNotTakeTheDrop(t *testing.T) {
	row := func(fields ...string) string { return strings.Join(fields, "\t") }
	definitions, err := parseCatalog(strings.Join([]string{catalogHeader,
		row("Barrens", "Land", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0"),
		row("Forest", "Land", "0", "G", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "0", "basic"),
		row("Bears", "Creature", "1G", "0", "0", "0", "0", "2", "2", "0", "0", "0", "0", "0", "G", "0"),
	}, "\n"), nil)
	if err != nil {
		t.Fatal(err)
	}
	cards := CardCatalog.Companion_Default___.BuildCatalog(definitions)
	mana := Mana.Companion_Default___
	// The catalog is in card order: the creature, then the land of fewer colors.
	const barrens, forest = 1, 2
	for _, held := range [][]uint{{0, 1, 1}, {0, 1, 0}} {
		state := TurnEngine.Companion_GameState_.Create_GameState_(deckCounts(held), testCounts(t, cards), mana.EmptyMana(),
			dafny.IntOfInt(20), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_LandPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
		action := TurnEngine.Companion_Default___.PolicyMove(state, cards, defaultStrategy()).Dtor_action()
		if held[forest] == 0 {
			if action.Is_Cast() {
				t.Errorf("holding only land %d, got %v", barrens, action)
			}
		} else if !action.Is_Cast() || action.Dtor_index().Int() != forest {
			t.Errorf("holding both lands, got %v", action)
		}
	}
}

func testCatalog(t *testing.T) dafny.Sequence {
	t.Helper()
	definitions, err := wholeCatalog()
	if err != nil {
		t.Fatal(err)
	}
	return CardCatalog.Companion_Default___.BuildCatalog(definitions)
}

func TestParallelMapPreservesExactTransitions(t *testing.T) {
	cards := testCatalog(t)
	remaining := testCounts(t, cards, 2, 1, 1, 0, 2, 1, 1, 1)
	hand := testCounts(t, cards, 1, 1, 0, 1, 2, 1, 1, 1)
	permanents := testCounts(t, cards, 2, 0, 0, 0, 1)
	rules := GoldfishGame.Companion_Rules_.Create_Rules_(cards, defaultStrategy(), dafny.Two, dafny.IntOfInt(20),
		Combinatorics.Companion_Default___.Factorials(dafny.IntOfInt(9)), dafny.SeqOf())
	expand := func(state any) any {
		return GoldfishGame.Companion_Default___.Expand(rules, state.(GoldfishGame.State))
	}
	var inputs, expected []interface{}
	for _, life := range []int{20, 9, 0, 4} {
		game := TurnEngine.Companion_GameState_.Create_GameState_(hand, permanents, redMana(dafny.Zero),
			dafny.IntOfInt(life), dafny.One, dafny.Zero, TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
		state := GoldfishGame.Companion_State_.Create_State_(game, remaining)
		inputs = append(inputs, state)
		expected = append(expected, expand(state))
	}
	got := ParallelMap.Map(expand, dafny.SeqOf(inputs...))
	if !dafny.AreEqual(got, dafny.SeqOf(expected...)) {
		t.Errorf("parallel results differ from sequential expansion: %v", got)
	}
}

func TestParseCount(t *testing.T) {
	maximum := ^uint(0)
	for _, test := range []struct {
		value string
		count uint
	}{
		{"0", 0},
		{"+2", 2},
		{strconv.FormatUint(uint64(maximum), 10), maximum},
	} {
		got, err := parseCount(test.value, "--lookahead")
		if err != nil || got != test.count {
			t.Errorf("parseCount(%q) = (%d, %v), want (%d, nil)", test.value, got, err, test.count)
		}
	}
	for _, value := range []string{"-1", " 2", "++2", "1_000", strconv.FormatUint(uint64(maximum), 10) + "0"} {
		if _, err := parseCount(value, "--lookahead"); err == nil {
			t.Errorf("parseCount(%q) accepted an invalid count", value)
		}
	}
}

func TestFormatPercentage(t *testing.T) {
	for _, test := range []struct {
		numerator, denominator int
		want                   string
	}{
		{0, 1, "0.00%"}, {1, 1, "100.00%"}, {1, 3, "33.33%"}, {2, 3, "66.67%"},
		{1, 32, "3.13%"}, {1, 20_001, "0.005%"}, {1, 200_000_000, "0.000001%"},
		{1, 200_000_001, "0.000000%"},
	} {
		got := formatPercentage(dafny.IntOfInt(test.numerator), dafny.IntOfInt(test.denominator))
		if got != test.want {
			t.Errorf("formatPercentage(%d, %d) = %q, want %q", test.numerator, test.denominator, got, test.want)
		}
	}
}

func TestFormatPercentageBeyondNativeRange(t *testing.T) {
	maximum := dafny.IntOfUint(^uint(0))
	factor := maximum.Times(maximum)
	denominator := factor.Times(dafny.IntOfInt(3))
	if got := formatPercentage(factor, denominator); got != "33.33%" {
		t.Errorf("formatPercentage(%s, %s) = %q, want 33.33%%", factor, denominator, got)
	}
}

func writeDeck(t *testing.T, contents string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "deck.txt")
	if err := os.WriteFile(path, []byte(contents), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestHelpFlags(t *testing.T) {
	for _, flag := range []string{"--help", "-h"} {
		t.Run(flag, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			if code := runCLI([]string{flag}, &stdout, &stderr); code != 0 || stdout.Len() != 0 {
				t.Fatalf("got exit %d, stdout %q, stderr %q", code, &stdout, &stderr)
			}
			for _, option := range []string{"--deck FILE", "--lookahead", "--progress"} {
				if !strings.Contains(stderr.String(), option) {
					t.Errorf("help is missing %q in %q", option, &stderr)
				}
			}
		})
	}
}

func TestMatchReportsBothSeatingsAndAverage(t *testing.T) {
	var stdout, stderr bytes.Buffer
	// A card listed with no copies stays out of the game.
	args := []string{"match", "--deck-a", writeDeck(t, "8 Mountain\n0 Forest\n"), "--deck-b", writeDeck(t, "8 Mountain\n")}
	if code := runCLI(args, &stdout, &stderr); code != 0 || stderr.Len() > 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	const want = `Complete deal pairs per seating: 64
A on the play: A 100.00%, B 0.00%
B on the play: A 0.00%, B 100.00%
Average: A 50.00%, B 50.00%
`
	if got := stdout.String(); got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

func TestMatchProgressGoesToStderr(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"match", "--progress", "--deck-a", writeDeck(t, "8 Mountain\n"), "--deck-b", writeDeck(t, "8 Mountain\n")},
		&stdout, &stderr); code != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	for _, needle := range []string{"A on the play, turn 1, 0/1 states", "layer ETA unknown", "1/1 states, 100.00% of weighted deals", "layer ETA ~0s"} {
		if !strings.Contains(stderr.String(), needle) {
			t.Errorf("stderr lacks %q: %q", needle, &stderr)
		}
	}
	if strings.Contains(stdout.String(), "ETA") || !strings.Contains(stdout.String(), "Average: A 50.00%, B 50.00%") {
		t.Errorf("unexpected stdout: %q", &stdout)
	}
}

func TestGoldfishProgressGoesToStderr(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--progress", "--deck", writeDeck(t, "8 Mountain\n")}, &stdout, &stderr); code != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	for _, needle := range []string{"Goldfish progress: turn 1, 0/1 states", "layer ETA unknown", "1/1 states, 100.00% of weighted deals", "layer ETA ~0s"} {
		if !strings.Contains(stderr.String(), needle) {
			t.Errorf("stderr lacks %q: %q", needle, &stderr)
		}
	}
	if strings.Contains(stdout.String(), "ETA") || !strings.Contains(stdout.String(), "Exhausted: 100.00%") {
		t.Errorf("unexpected stdout: %q", &stdout)
	}
}

func TestGoldfishProgressCountsEveryDeal(t *testing.T) {
	cards := testCatalog(t)
	progress := &countedProgress{}
	result, _ := DealAnalysis.Companion_Default___.AnalyzeAllPossibleDealsWithProgress(
		testCounts(t, cards, 2, 2), dafny.One, dafny.IntOfInt(3), cards, defaultStrategy(), dafny.Zero, dafny.Zero, progress,
	)
	if progress.total.Int() != 24 || progress.done.Cmp(result.Dtor_processed()) != 0 {
		t.Errorf("progress = %s/%s, want %s/24", progress.done, progress.total, result.Dtor_processed())
	}
}

func TestMatchLayerEta(t *testing.T) {
	var stderr bytes.Buffer
	now := time.Now()
	update := progressUpdate{
		seating: Progress.Companion_Seating_.Create_AOnPlay_(), turn: dafny.One, completed: dafny.One, states: dafny.IntOfInt(4),
		deals: dafny.Two, totalDeals: dafny.IntOfInt(20), layerStarted: now.Add(-10 * time.Second),
	}
	printProgress(&stderr, &update, now.Add(-10*time.Second), now, "Match")
	if !strings.Contains(stderr.String(), "layer ETA ~30s") {
		t.Errorf("after one of four states: got %q, want layer ETA ~30s", &stderr)
	}
}

func TestInvalidArguments(t *testing.T) {
	maximum := strconv.FormatUint(uint64(^uint(0)), 10)
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{[]string{"--deck", "deck.txt", "--mountain", "1"}, "Unknown option"},
		{[]string{"match", "--deck-a", "deck.txt"}, "--deck-b is required."},
		{[]string{"--progress", "--progress"}, "was specified more than once"},
		{[]string{"match", "--mountain", "1"}, "Unknown option '--mountain'."},
		{[]string{"match", "--a-mountain", "1"}, "Unknown option"},
		{[]string{"--lookahead"}, "requires a count"},
		{[]string{"--lookahead", "-1"}, "must be a non-negative integer"},
		{[]string{"--lookahead", "0", "--lookahead", "2"}, "was specified more than once"},
		{[]string{"--unknown"}, "Unknown option '--unknown'."},
		{[]string{}, "--deck is required."},
		{[]string{"a.txt", "b.txt"}, "Unexpected argument 'a.txt'"},
		{[]string{"--deck", writeDeck(t, maximum+" Mountain\n1 Mox Ruby\n")}, "The deck size is too large."},
		{[]string{"--deck", writeDeck(t, "4294967294 Mountain\n")}, "The deck size is too large."},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || stdout.Len() != 0 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("args %q: got exit %d, stdout %q, stderr %q, want exit 2 and stderr containing %q", test.args, code, &stdout, &stderr, test.diagnostic)
		}
	}
}

func TestDeckFileErrors(t *testing.T) {
	path := filepath.Join(t.TempDir(), "deck.txt")
	for _, test := range []struct{ contents, diagnostic string }{
		{"Deck\n4 Forest\n", ":2: unsupported card"},
		{"-1 Mountain\n", ":1: card count"},
		{"4\n", ":1: expected a card count and name"},
		{strconv.FormatUint(uint64(^uint(0)), 10) + " Mountain\n1 Mountain\n", ":2: The deck size is too large"},
	} {
		if err := os.WriteFile(path, []byte(test.contents), 0600); err != nil {
			t.Fatal(err)
		}
		_, err := readDeckList(path).counts([]string{"mountain"})
		if err == nil || !strings.Contains(strings.ToLower(err.Error()), strings.ToLower(test.diagnostic)) {
			t.Errorf("contents %q: error %v, want %q", test.contents, err, test.diagnostic)
		}
	}
}

func TestReportsWinsAndDefaults(t *testing.T) {
	const want = `Deck: 10 cards across 2 card types (Lightning Bolt: 7, Black Lotus: 3)
Opening draw: 7; opponent life: 20
Complete deals processed: 7.20e+2
Turn 4: 100.00%
Exhausted: 0.00%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--deck", writeDeck(t, "3 Black Lotus\n7 Lightning Bolt\n")}, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	if got := stdout.String(); got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

func TestReportsEmptyDeck(t *testing.T) {
	const want = `Deck: 0 cards across 0 card types ()
Opening draw: 0; opponent life: 20
Complete deals processed: 1.00e+0
Exhausted: 100.00%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--deck", writeDeck(t, "")}, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	if got := stdout.String(); got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

func TestReportsNonzeroTurnThatRoundsToZero(t *testing.T) {
	probabilities := DealAnalysis.Companion_OutcomeProbabilities_.Create_OutcomeProbabilities_(
		dafny.SeqOf(dafny.Zero, dafny.One), dafny.IntOfInt(20_000), dafny.IntOfInt(20_001),
	)
	var stdout bytes.Buffer
	printBucket(&stdout, probabilities, dafny.One, "Turn 1", false)
	if got, want := stdout.String(), "Turn 1: 0.005%\n"; got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

// Three Moxes can fund an early attack. Across the 720 deals, the first possible lethal is turn four.
func TestJackalPupCombat(t *testing.T) {
	const want = `Deck: 10 cards across 2 card types (Jackal Pup: 7, Mox Ruby: 3)
Opening draw: 7; opponent life: 20
Complete deals processed: 7.20e+2
Turn 4: 87.50%
Exhausted: 12.50%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--deck", writeDeck(t, "3 Mox Ruby\n7 Jackal Pup\n")}, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	if got := stdout.String(); got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

// A seven-card opening with both Lotuses and five Pups can win on the third turn.
func TestLookaheadHorizon(t *testing.T) {
	for _, tc := range []struct {
		option []string
		win    string
	}{
		{nil, "Turn 3: 58.33%"},
		{[]string{"--lookahead", "2"}, "Turn 3: 58.33%"},
		{[]string{"--lookahead", "1"}, "Turn 3: 58.33%"},
		{[]string{"--lookahead", "0"}, ""},
	} {
		var stdout, stderr bytes.Buffer
		args := append([]string{"--deck", writeDeck(t, "2 Black Lotus\n7 Jackal Pup\n")}, tc.option...)
		if code := runCLI(args, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
			t.Fatalf("args %v: got exit %d, stderr %q", args, code, &stderr)
		}
		if tc.win == "" && strings.Contains(stdout.String(), "Turn 3:") {
			t.Errorf("args %v: unexpected turn three row in %s", args, &stdout)
		} else if tc.win != "" && !strings.Contains(stdout.String(), tc.win+"\n") {
			t.Errorf("args %v: want %q in %s", args, tc.win, &stdout)
		}
	}
}

// An immediate win outranks the usual preference for casting a creature.
func TestImmediateWinBeatsCreature(t *testing.T) {
	cards := testCatalog(t)
	state := TurnEngine.Companion_GameState_.Create_GameState_(
		testCounts(t, cards, 0, 1, 0, 0, 1),
		testCounts(t, cards, 1),
		redMana(dafny.Zero), dafny.IntOfInt(3), dafny.Zero, dafny.Zero,
		TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(), dafny.SeqOf(), dafny.Zero, dafny.Zero, dafny.Zero, dafny.SeqOf(), dafny.Zero)
	planned := Lookahead.Companion_Default___.RunPlannedTurn(state, cards, defaultStrategy(), dafny.One)
	if planned.Dtor_life().Sign() != 0 {
		t.Errorf("lookahead should win immediately, got life %s", planned.Dtor_life())
	}

	defaultTurn := TurnEngine.Companion_Default___.RunTurn(state, cards, defaultStrategy())
	if defaultTurn.Dtor_life().Sign() != 0 {
		t.Errorf("default policy should win immediately, got life %s", defaultTurn.Dtor_life())
	}
}
