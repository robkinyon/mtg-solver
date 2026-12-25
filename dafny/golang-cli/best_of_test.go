package main

import (
	"bytes"
	"math"
	"strings"
	"testing"
)

// The chance of winning a best of three, from the exact rates of its games: the
// first game's, and A's in a later one on the play and on the draw.
func bestOfThree(opening, play, draw float64) float64 {
	return opening*(play+draw-play*draw) + (1-opening)*play*draw
}

// The match's interval holds the exact odds of both pairings put together.
func TestMatchOfGamesAgreesWithTheExactSolver(t *testing.T) {
	a := writeDeck(t, "2 Black Lotus\n7 Jackal Pup\nSideboard\n1 Lightning Bolt\n14 Mountain\n")
	sideboarded := writeDeck(t, "2 Black Lotus\n6 Jackal Pup\n1 Lightning Bolt\n")
	b := writeDeck(t, "2 Black Lotus\n7 Lightning Bolt\n")
	passive := writeDeck(t, "block = \"never\"")
	decks := []string{"--lookahead", "0", "--deck-b", b}
	rates := func(extra ...string) (float64, float64, float64) {
		wins := exactWins(t, append(append([]string{}, decks...), extra...)...)
		return wins["average"] / 100, wins["a_on_play"] / 100, wins["b_on_play"] / 100
	}
	opening, _, _ := rates("--deck-a", a)
	_, play, draw := rates("--deck-a", sideboarded, "--strategy-b", passive)
	want := 100 * bestOfThree(opening, play, draw)

	arguments := append([]string{"montecarlo", "--best-of", "3", "--errorbar", "10", "--confidence", "99",
		"--seed", "2", "--deck-a", a, "--sideboarded-deck-a", sideboarded, "--sideboarded-strategy-b", passive}, decks...)
	raw, log := sampled(t, append(arguments, "--json")...)
	report := decodeJSON(t, raw)
	match := report["match"].(map[string]any)
	holds(t, match["a_interval"], want)
	holds(t, match["b_interval"], 100-want)
	limits := match["a_interval"].([]any)
	if width := limits[1].(float64) - limits[0].(float64); width > 20 {
		t.Errorf("match interval is %v points wide", width)
	}
	if !strings.Contains(log, "games per seating with the main decks and as many sideboarded") {
		t.Errorf("log %q", log)
	}
	text, _ := sampled(t, arguments...)
	for _, line := range []string{"Game 1, A on the play: A ", "\nSideboarded, B on the play: A ", "\nBest of 3: A "} {
		if !strings.Contains(text, line) {
			t.Errorf("missing %q in %q", line, text)
		}
	}
	if got := reversedCatalog(t, arguments); got != text {
		t.Errorf("reversed catalog gave %q, want %q", got, text)
	}
}

// Longer matches need more games for the same error bar.
func TestLongerMatchesMagnifyErrors(t *testing.T) {
	for games, want := range map[int]float64{3: 1.5, 5: 1.875, 7: 2.1875, 9: 2.4609375} {
		if got := sensitivity(games); math.Abs(got-want) > 1e-12 {
			t.Errorf("best of %d: %v, want %v", games, got, want)
		}
	}
}

func TestSideboardingIsChecked(t *testing.T) {
	deck := writeDeck(t, "2 Mountain\n1 Jackal Pup\nSideboard\n2 Unprinted (TMP) 1\n13 Mountain\n")
	broken := writeDeck(t, "3 Mountain\nSideboard\nMountain\n")
	extra := writeDeck(t, "1 Mountain\n2 Jackal Pup\n")
	fewer := writeDeck(t, "2 Mountain\n")
	larger := writeDeck(t, "3 Mountain\n1 Jackal Pup\n")
	short := writeDeck(t, "3 Mountain\nSideboard\n14 Mountain\n")
	unsupported := writeDeck(t, "1 mountain\n1 Jackal PUP\n1 Unprinted\n")
	run := []string{"montecarlo", "--errorbar", "30", "--confidence", "95", "--seed", "1", "--lookahead", "0",
		"--deck-a", deck, "--deck-b", deck}
	best := append(append([]string{}, run...), "--best-of", "3")
	with := func(base []string, more ...string) []string { return append(append([]string{}, base...), more...) }
	// Without sideboarded decks, later games use the main ones, and a sideboard's
	// unsupported cards do not matter.
	sampled(t, best...)
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{with(run, "--sideboarded-deck-a", deck), "--sideboarded-deck-a requires --best-of."},
		{with(run, "--sideboarded-strategy-b", deck), "--sideboarded-strategy-b requires --best-of."},
		{with(run, "--best-of", "1"), "--best-of must be 3, 5, 7 or 9, got '1'."},
		{with(best, "--compare-deck", deck), "--best-of does not combine with --compare-deck"},
		{with(best, "--sideboarded-deck-a", extra), `holds 2 copies of "Jackal Pup"`},
		{with(best, "--sideboarded-deck-b", fewer), "must swap cards one for one"},
		{with(best, "--sideboarded-deck-b", larger), "must swap cards one for one"},
		{with(best, "--sideboarded-deck-b", short), "a sideboard of 14 cards"},
		{[]string{"montecarlo", "--errorbar", "5", "--confidence", "95", "--deck", short}, "a sideboard of 14 cards"},
		{with(best, "--sideboarded-deck-b", unsupported), `unsupported card "Unprinted"`},
		{with(best, "--sideboarded-deck-b", deck+"x"), "read deck file"},
		{with(best, "--sideboarded-strategy-a", deck+"x"), "deck.txtx"},
		{[]string{"montecarlo", "--best-of", "3", "--errorbar", "5", "--confidence", "95", "--deck-a", broken,
			"--deck-b", broken, "--sideboarded-deck-a", deck}, ":3: expected a card count and name"},
		{[]string{"montecarlo", "--errorbar", "5", "--confidence", "95", "--deck", deck, "--best-of", "3"},
			"Unknown option '--best-of'"},
		{[]string{"match", "--best-of", "3"}, "Unknown option '--best-of'"},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("%q: exit %d, stderr %q", test.args, code, &stderr)
		}
	}
}
