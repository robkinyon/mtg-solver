package main

import (
	"slices"
	"strings"
	"testing"
)

// Run the same sampled command against a catalog with its rows reversed.
func reversedCatalog(t *testing.T, arguments []string) string {
	t.Helper()
	rows := strings.Split(strings.TrimSpace(readCatalog(t)), "\n")
	slices.Reverse(rows[1:])
	t.Setenv("MTG_CARD_CATALOG", writeDeck(t, strings.Join(rows, "\n")+"\n"))
	report, _ := sampled(t, arguments...)
	return report
}

func holds(t *testing.T, limits any, value float64) {
	t.Helper()
	pair := limits.([]any)
	if value < pair[0].(float64) || value > pair[1].(float64) {
		t.Errorf("%v outside %v", value, pair)
	}
}

// Every turn's interval holds the exact probability.
func TestSampledGoldfishAgreesWithTheExactSolver(t *testing.T) {
	deck := writeDeck(t, "4 Mountain\n8 Jackal Pup\n")
	options := []string{"--lookahead", "0", "--deck", deck}
	exact := decodeJSON(t, output(t, append([]string{"--json"}, options...)...))
	arguments := append([]string{"montecarlo", "--errorbar", "3", "--confidence", "99", "--seed", "5", "--progress"}, options...)
	report, log := sampled(t, arguments...)
	if !strings.HasPrefix(report, "Sampled games: ") || !strings.Contains(report, "\nExhausted: ") ||
		!strings.Contains(report, "\nTurns not listed: at most ") ||
		!strings.Contains(log, "Monte Carlo: ") || !strings.Contains(log, "games, 0s left\n") {
		t.Fatalf("report %q, log %q", report, log)
	}
	raw, _ := sampled(t, append(arguments, "--json")...)
	estimate := decodeJSON(t, raw)
	deals := decimal(t, exact["deals"])
	turns, intervals := estimate["turns"].([]any), estimate["turn_intervals"].([]any)
	games, counted := decimal(t, estimate["games"]), decimal(t, estimate["exhausted"])
	for turn, wins := range turns {
		holds(t, intervals[turn], 100*decimal(t, exact["turns"].([]any)[turn])/deals)
		counted += decimal(t, wins)
	}
	holds(t, estimate["exhausted_interval"], 100*decimal(t, exact["exhausted"])/deals)
	if counted != games {
		t.Errorf("%v of %v games counted", counted, games)
	}
	if got := reversedCatalog(t, arguments); got != report {
		t.Errorf("reversed catalog gave %q, want %q", got, report)
	}
}
