package main

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"DealAnalysis"
	"MatchAnalysis"
	"dafny"
)

// Run the CLI on a small deck, or a match between two, with enough distinct
// states to exceed a tiny budget and few enough to check against the reference.
func runBudgeted(t *testing.T, seats int, options ...string) (string, error) {
	t.Helper()
	deck := filepath.Join(t.TempDir(), "deck.txt")
	cards := []string{"4 Mountain\n3 Jackal Pup\n3 Mogg Fanatic\n", "5 Mountain\n4 Jackal Pup\n"}[seats-1]
	if err := os.WriteFile(deck, []byte(cards), 0o600); err != nil {
		t.Fatal(err)
	}
	arguments := []string{}
	if seats == 2 {
		arguments = append(arguments, "match")
	}
	arguments = append(arguments, "--lookahead", "0")
	arguments = append(arguments, options...)
	if seats == 2 {
		arguments = append(arguments, "--deck-a", deck, "--deck-b", deck)
	} else {
		arguments = append(arguments, "--deck", deck)
	}
	var stdout, stderr bytes.Buffer
	err := run(arguments, &stdout, &stderr)
	return stdout.String(), err
}

func TestBudgetedReportsAreRangesAroundTheReference(t *testing.T) {
	for _, test := range []struct {
		seats  int
		budget string
		text   []string
	}{
		{1, "2", []string{"State budget: 2 per layer", "Turn 4: ", " to ", "Exhausted: ", "Unknown: "}},
		{2, "4", []string{"State budget: 4 per layer", "A on the play: A ", "Average: A ", " to ", ", unknown "}},
	} {
		text, err := runBudgeted(t, test.seats, "--max-states", test.budget, "--check-reference")
		if err != nil {
			t.Fatal(err)
		}
		for _, part := range test.text {
			if !strings.Contains(text, part) {
				t.Errorf("report lacks %q: %q", part, text)
			}
		}
		report, err := runBudgeted(t, test.seats, "--max-states", test.budget, "--json")
		if err != nil || !strings.Contains(report, `"unknown":`) {
			t.Errorf("JSON report %q, error %v", report, err)
		}
		t.Setenv("MTG_MAX_STATES", test.budget)
		fromEnvironment, err := runBudgeted(t, test.seats)
		if err != nil || fromEnvironment != text {
			t.Errorf("environment budget gave %q, error %v", fromEnvironment, err)
		}
		// The option overrides the environment, and zero means unlimited.
		exact, err := runBudgeted(t, test.seats, "--max-states", "0", "--json", "--check-reference")
		if err != nil || strings.Contains(exact, "unknown") {
			t.Errorf("unlimited report %q, error %v", exact, err)
		}
		t.Setenv("MTG_MAX_STATES", "")
	}
}

func TestInvalidBudgets(t *testing.T) {
	for _, options := range [][]string{
		{"--max-states", "many"}, {"--max-states", "1", "--max-states", "2"}, {"--max-states", ""},
	} {
		if _, err := runBudgeted(t, 1, options...); err == nil || !strings.Contains(err.Error(), "--max-states") {
			t.Errorf("options %q: error %v", options, err)
		}
	}
	var stdout, stderr bytes.Buffer
	if err := run([]string{"--max-states"}, &stdout, &stderr); err == nil {
		t.Error("expected a missing count to fail")
	}
	t.Setenv("MTG_MAX_STATES", "-1")
	if _, err := runBudgeted(t, 1); err == nil || !strings.Contains(err.Error(), "MTG_MAX_STATES") {
		t.Errorf("invalid environment budget: error %v", err)
	}
}

func TestBoundsRoundOutward(t *testing.T) {
	third := func(up bool) string { return formatBound(dafny.One, dafny.IntOfInt(3), up) }
	if third(false) != "33.33%" || third(true) != "33.34%" {
		t.Errorf("got %s to %s", third(false), third(true))
	}
}

func TestReferenceDisagreementFails(t *testing.T) {
	wins := func(a, b int) MatchAnalysis.MatchWins {
		return MatchAnalysis.Companion_MatchWins_.Create_MatchWins_(dafny.IntOfInt(a), dafny.IntOfInt(b))
	}
	matchup := func(a int) MatchAnalysis.Matchup {
		return MatchAnalysis.Companion_Matchup_.Create_Matchup_(wins(a, 1), wins(1, 1))
	}
	if checkMatch(matchup(1), dafny.One, dafny.Zero, matchup(2)) != nil {
		t.Error("a count within the range must pass")
	}
	if checkMatch(matchup(1), dafny.One, dafny.Zero, matchup(3)) == nil {
		t.Error("a count above the range must fail")
	}
	counts := func(exhausted int) DealAnalysis.OutcomeCounts {
		return DealAnalysis.Companion_OutcomeCounts_.Create_OutcomeCounts_(
			dafny.SeqOf(dafny.One), dafny.IntOfInt(exhausted), dafny.IntOfInt(exhausted+1))
	}
	if checkGoldfish(counts(2), dafny.Zero, counts(2)) != nil || checkGoldfish(counts(2), dafny.Zero, counts(1)) == nil {
		t.Error("exact goldfish counts must be equal")
	}
	failed := errors.New("disagreement")
	var stdout bytes.Buffer
	if reportMatch(&stdout, failed, matchup(1), dafny.Zero, dafny.Zero, dafny.Zero, false) != failed ||
		reportGoldfish(&stdout, failed, "", counts(1), dafny.Zero, dafny.Zero, false, 1) != failed || stdout.Len() != 0 {
		t.Error("a failed comparison must suppress the report")
	}
}

func TestExperimentSampleReportsBothSeatings(t *testing.T) {
	deck := filepath.Join(t.TempDir(), "deck.txt")
	if err := os.WriteFile(deck, []byte("5 Mountain\n4 Jackal Pup\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	var stdout, stderr bytes.Buffer
	if err := run([]string{"experiment-match", "--method", "sample", "--value", "3", "--seed", "1", "--lookahead", "0", "--deck-a", deck, "--deck-b", deck}, &stdout, &stderr); err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(stdout.String(), `"b_on_play"`) || strings.Contains(stdout.String(), "unknown") {
		t.Errorf("sample report %q", &stdout)
	}
}

func TestExperimentSelectingEveryPairIsExact(t *testing.T) {
	deck := filepath.Join(t.TempDir(), "deck.txt")
	if err := os.WriteFile(deck, []byte("5 Mountain\n4 Jackal Pup\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	var experiment, exact, stderr bytes.Buffer
	if err := run([]string{"experiment-match", "--method", "pairs", "--value", "100", "--seed", "1", "--lookahead", "0", "--deck-a", deck, "--deck-b", deck}, &experiment, &stderr); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"match", "--json", "--lookahead", "0", "--deck-a", deck, "--deck-b", deck}, &exact, &stderr); err != nil {
		t.Fatal(err)
	}
	seatings := exact.String()[strings.Index(exact.String(), `"b_on_play"`):]
	if !strings.Contains(experiment.String(), strings.TrimSuffix(strings.TrimSpace(seatings), "}")[:40]) {
		t.Errorf("experiment %q, exact %q", &experiment, &exact)
	}
}

func TestInvalidMemoryLimit(t *testing.T) {
	t.Setenv("MTG_MAX_RAM", "lots")
	if _, err := runBudgeted(t, 1); err == nil || !strings.Contains(err.Error(), "MTG_MAX_RAM") {
		t.Errorf("invalid memory limit: error %v", err)
	}
}
