package main

import (
	"math/big"
	"reflect"
	"testing"

	"dafny"
)

func number(t *testing.T, value any) *big.Int {
	t.Helper()
	result, ok := new(big.Int).SetString(value.(string), 10)
	if !ok {
		t.Fatalf("not an integer: %v", value)
	}
	return result
}

func winsCover(t *testing.T, result map[string]any, total *big.Int) {
	t.Helper()
	for _, seating := range []string{"a_on_play", "b_on_play"} {
		wins := result[seating].(map[string]any)
		if sum := new(big.Int).Add(number(t, wins["a_wins"]), number(t, wins["b_wins"])); sum.Cmp(total) != 0 {
			t.Errorf("%s wins %v sum to %v, want %v", seating, wins, sum, total)
		}
	}
}

// Selecting every opening pair by any method is the exact solver. Selecting fewer
// counts fewer deals and still gives each of them one winner.
func TestExperimentTruncation(t *testing.T) {
	a := writeDeck(t, "4 Mountain\n4 Jackal Pup\n")
	b := writeDeck(t, "5 Mountain\n4 Jackal Pup\n")
	options := []string{"--lookahead", "0", "--deck-a", a, "--deck-b", b}
	exact := decodeJSON(t, output(t, append([]string{"match", "--json"}, options...)...))
	run := func(method, value string) map[string]any {
		return decodeJSON(t, output(t, append([]string{"experiment-match", "--method", method, "--value", value, "--seed", "1"}, options...)...))
	}
	for _, method := range []string{"joint", "independent", "pairs"} {
		full := run(method, "100")
		for _, key := range []string{"a_on_play", "b_on_play", "deals_per_seating"} {
			if !reflect.DeepEqual(full[key], exact[key]) {
				t.Errorf("%s at 100%%: %s = %v, want %v", method, key, full[key], exact[key])
			}
		}
		if full["pairs_selected"] != full["pairs_total"] {
			t.Errorf("%s at 100%%: %v of %v pairs", method, full["pairs_selected"], full["pairs_total"])
		}

		half := run(method, "50")
		deals, all := number(t, half["deals_per_seating"]), number(t, half["full_deals_per_seating"])
		if half["pairs_selected"].(float64) >= half["pairs_total"].(float64) || deals.Cmp(all) >= 0 {
			t.Errorf("%s at 50%% did not truncate: %v", method, half)
		}
		// Truncating each deck to half its mass keeps at least a quarter of the joint mass.
		share := int64(2)
		if method == "independent" {
			share = 4
		}
		if method != "pairs" && new(big.Int).Mul(deals, big.NewInt(share)).Cmp(all) < 0 {
			t.Errorf("%s at 50%% kept only %v of %v deals", method, deals, all)
		}
		if method == "pairs" && half["pairs_selected"].(float64) != float64((int(half["pairs_total"].(float64))+1)/2) {
			t.Errorf("pairs at 50%% selected %v of %v", half["pairs_selected"], half["pairs_total"])
		}
		winsCover(t, half, deals)
	}
}

// Sampled games repeat for a seed, and every one has a winner, including games
// lost by drawing from an empty library.
func TestExperimentSampling(t *testing.T) {
	for _, decks := range [][2]string{
		{"4 Mountain\n4 Jackal Pup\n", "5 Mountain\n4 Jackal Pup\n"},
		{"8 Mountain\n", "8 Mountain\n"},
		{"", "8 Mountain\n"},
	} {
		args := []string{"experiment-match", "--method", "sample", "--value", "40", "--seed", "7", "--lookahead", "0",
			"--deck-a", writeDeck(t, decks[0]), "--deck-b", writeDeck(t, decks[1])}
		first := decodeJSON(t, output(t, args...))
		if !reflect.DeepEqual(first, decodeJSON(t, output(t, args...))) {
			t.Errorf("%q: the same seed gave different counts", decks)
		}
		winsCover(t, first, big.NewInt(40))
	}
}

// Sampled games take the cards that sacrificed lands draw or search for from
// the same library.
func TestExperimentSamplingSacrificedLands(t *testing.T) {
	t.Setenv("MTG_CARD_CATALOG", "../tests/fixtures/catalogs/abilities.tsv")
	for _, contents := range []string{"11 Test Canopy\n1 Test Colossus\n", "10 Test Wilds\n1 Mountain\n1 Test Colossus\n",
		"10 Mountain\n1 Test Grinder\n1 Test Colossus\n", "10 Mountain\n1 Test Jolt\n1 Test Scholar\n"} {
		deck := writeDeck(t, contents)
		counts := decodeJSON(t, output(t, "experiment-match", "--method", "sample", "--value", "40", "--seed", "7",
			"--strategy", "../tests/fixtures/strategies/cycle-above-1.toml", "--deck-a", deck, "--deck-b", deck))
		winsCover(t, counts, big.NewInt(40))
	}
}

func TestParseExperiment(t *testing.T) {
	named := func(method, value, seed string) []string {
		return []string{"experiment-match", "--method", method, "--value", value, "--seed", seed}
	}
	for _, arguments := range [][]string{named("joint", "100", "-3"), named("sample", "1000", "0")} {
		method, _, _, rest, err := parseExperiment(arguments)
		if err != nil || method != arguments[2] || !reflect.DeepEqual(rest, []string{"match"}) {
			t.Errorf("parseExperiment(%q) = %q, %q, %v", arguments, method, rest, err)
		}
	}
	// A repeated or incomplete option is left for the match command to reject.
	repeated := append(named("joint", "1", "1"), "--seed", "2", "--method")
	if _, _, seed, rest, err := parseExperiment(repeated); err != nil || seed != 1 ||
		!reflect.DeepEqual(rest, []string{"match", "--seed", "2", "--method"}) {
		t.Errorf("parseExperiment(%q) = %d, %q, %v", repeated, seed, rest, err)
	}
	for _, arguments := range [][]string{
		{"experiment-match", "--method", "joint", "--value", "1"},
		named("joint", "x", "1"),
		named("joint", "1", "x"),
		named("joint", "0", "1"),
		named("pairs", "101", "1"),
		named("other", "50", "1"),
	} {
		if _, _, _, _, err := parseExperiment(arguments); err == nil {
			t.Errorf("parseExperiment(%q) accepted invalid arguments", arguments)
		}
	}
}

// Truncation must not depend on dealing order: heaviest first, then by hand.
func TestOpeningsSortByWeightThenHand(t *testing.T) {
	openers := sortedOpenings(deckCounts([]uint{4, 4, 4}))
	ties := 0
	for i := 1; i < len(openers); i++ {
		previous, next := openers[i-1], openers[i]
		if c := previous.weight.Cmp(next.weight); c < 0 {
			t.Fatalf("opening %d is heavier than the one before it", i)
		} else if c > 0 {
			continue
		}
		ties++
		x, y := previous.value.Dtor_hand(), next.value.Dtor_hand()
		k := uint32(0)
		for x.Select(k).(dafny.Int).Cmp(y.Select(k).(dafny.Int)) == 0 {
			k++
		}
		if x.Select(k).(dafny.Int).Cmp(y.Select(k).(dafny.Int)) > 0 {
			t.Errorf("equally heavy hands are out of order: %v before %v", x, y)
		}
	}
	if ties == 0 {
		t.Fatal("this deck should deal equally heavy hands")
	}
}
