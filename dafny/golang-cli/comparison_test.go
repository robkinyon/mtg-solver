package main

import (
	"bytes"
	"math"
	"strconv"
	"strings"
	"testing"
)

// Exact winning percentages for A in each seating.
func exactWins(t *testing.T, arguments ...string) map[string]float64 {
	t.Helper()
	exact := decodeJSON(t, output(t, append([]string{"match", "--json"}, arguments...)...))
	wins := map[string]float64{}
	for _, seating := range []string{"a_on_play", "b_on_play"} {
		wins[seating] = 100 * decimal(t, exact[seating].(map[string]any)["a_wins"]) / decimal(t, exact["deals_per_seating"])
	}
	wins["average"] = (wins["a_on_play"] + wins["b_on_play"]) / 2
	return wins
}

// The differences of a comparison hold the exact ones, and the paired games it
// counts for each arrangement match what that arrangement does by itself.
func TestComparisonAgreesWithTheExactSolver(t *testing.T) {
	a := writeDeck(t, "2 Black Lotus\n7 Jackal Pup\n")
	other := writeDeck(t, "2 Black Lotus\n6 Jackal Pup\n1 Lightning Bolt\n")
	smaller := writeDeck(t, "2 Black Lotus\n6 Jackal Pup\n")
	b := writeDeck(t, "2 Black Lotus\n7 Lightning Bolt\n")
	passive := writeDeck(t, "block = \"never\"")
	decks := []string{"--lookahead", "0", "--deck-b", b}
	original := exactWins(t, append(decks, "--deck-a", a)...)
	for _, test := range []struct {
		name    string
		change  []string
		variant []string
	}{
		{"card", []string{"--compare-deck", other}, []string{"--deck-a", other}},
		{"size", []string{"--compare-deck", smaller}, []string{"--deck-a", smaller}},
		{"strategy", []string{"--compare-strategy", passive}, []string{"--deck-a", a, "--strategy-a", passive}},
	} {
		t.Run(test.name, func(t *testing.T) {
			variant := exactWins(t, append(decks, test.variant...)...)
			arguments := append([]string{"montecarlo", "--errorbar", "10", "--confidence", "99", "--seed", "6", "--deck-a", a}, decks...)
			arguments = append(arguments, test.change...)
			raw, log := sampled(t, append(arguments, "--json")...)
			report := decodeJSON(t, raw)
			pairs := decimal(t, report["pairs_per_seating"])
			for _, seating := range []string{"a_on_play", "b_on_play", "average"} {
				row := report[seating].(map[string]any)
				holds(t, row["difference_interval"], variant[seating]-original[seating])
				limits := row["difference_interval"].([]any)
				if width := limits[1].(float64) - limits[0].(float64); width > 20.02 {
					t.Errorf("%s is %v points wide", seating, width)
				}
				won, lost := decimal(t, row["only_variant_wins"]), decimal(t, row["only_original_wins"])
				if won-lost != decimal(t, row["variant_wins"])-decimal(t, row["original_wins"]) {
					t.Errorf("%s counts disagree: %v", seating, row)
				}
				// Far outside this tolerance only if a paired game were not the deck's own.
				count := pairs
				if seating == "average" {
					count *= 2
				}
				if rate := 100 * decimal(t, row["original_wins"]) / count; math.Abs(rate-original[seating]) > 12 {
					t.Errorf("%s original won %v%%, exactly %v%%", seating, rate, original[seating])
				}
			}
			if !strings.Contains(log, "Pilot: ") || strings.Count(log, "Estimated time: ") != 2 {
				t.Errorf("log %q", log)
			}
			text, _ := sampled(t, arguments...)
			if !strings.Contains(text, "\nAverage: original ") || !strings.Contains(text, " times as many.\n") {
				t.Errorf("report %q", text)
			}
			if got := reversedCatalog(t, arguments); got != text {
				t.Errorf("reversed catalog gave %q, want %q", got, text)
			}
		})
	}
}

// Comparing a deck with itself finds no difference and never plays a second game.
func TestUnchangedPairsPlayOneGame(t *testing.T) {
	a := writeDeck(t, "3 Black Lotus\n9 Jackal Pup\n")
	b := writeDeck(t, "3 Black Lotus\n9 Lightning Bolt\n")
	raw, _ := sampled(t, "montecarlo", "--errorbar", "5", "--confidence", "95", "--seed", "1", "--json",
		"--lookahead", "0", "--deck-a", a, "--deck-b", b, "--compare-deck", a)
	report := decodeJSON(t, raw)
	pairs := 2 * (decimal(t, report["pilot_pairs_per_seating"]) + decimal(t, report["pairs_per_seating"]))
	average := report["average"].(map[string]any)
	if decimal(t, report["games_played"]) != pairs || average["only_variant_wins"] != "0" || average["only_original_wins"] != "0" {
		t.Errorf("%v", report)
	}
	holds(t, average["difference_interval"], 0)
}

// A pilot that saw too few differences leaves a wide interval, and says so.
func TestWideIntervalsAreReported(t *testing.T) {
	var out bytes.Buffer
	result := comparisonResult{pilot: 100, pairs: 100, played: 300, independent: 1200,
		seatings: [2]tally{{gained: 40, lost: 40, originalWins: 50, variantWins: 50}, {}}}
	if err := printComparison(&out, sampling{halfWidth: 1, confidence: 95}, result, false); err != nil {
		t.Fatal(err)
	}
	for _, line := range []string{"an interval is wider than ±1 points.", "Games played: 300. ", " 4.0 times as many."} {
		if !strings.Contains(out.String(), line) {
			t.Errorf("missing %q in %q", line, &out)
		}
	}
}

func TestComparisonOptionsNeedASampledMatch(t *testing.T) {
	deck := writeDeck(t, "8 Mountain\n")
	sampling := []string{"montecarlo", "--errorbar", "5", "--confidence", "95"}
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{[]string{"match", "--compare-deck", deck}, "Unknown option '--compare-deck'"},
		{append(sampling, "--deck", deck, "--compare-strategy", deck), "Unknown option '--compare-strategy'"},
		{append(sampling, "--deck", deck, "--deck-a", deck), "Unknown option '--deck-a'"},
		{append(sampling, "--deck-a", deck, "--deck-b", deck, "--compare-deck", deck+strconv.Itoa(1)), "read deck file"},
		{append(sampling, "--deck-a", deck, "--deck-b", deck, "--compare-strategy", deck+"x"), "deck.txtx"},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("%q: exit %d, stderr %q", test.args, code, &stderr)
		}
	}
}
