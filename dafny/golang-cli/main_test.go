package main

import (
	"bytes"
	"strconv"
	"strings"
	"testing"
	"time"

	"CardCatalog"
	"DealAnalysis"
	"Lookahead"
	"TurnEngine"
	"dafny"
)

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
		got, err := parseCount(test.value, "--mountain")
		if err != nil || got != test.count {
			t.Errorf("parseCount(%q) = (%d, %v), want (%d, nil)", test.value, got, err, test.count)
		}
	}
	for _, value := range []string{"-1", " 2", "++2", "1_000", strconv.FormatUint(uint64(maximum), 10) + "0"} {
		if _, err := parseCount(value, "--mountain"); err == nil {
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

func TestHelpFlags(t *testing.T) {
	for _, flag := range []string{"--help", "-h"} {
		t.Run(flag, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			if code := runCLI([]string{flag}, &stdout, &stderr); code != 0 || stdout.Len() != 0 {
				t.Fatalf("got exit %d, stdout %q, stderr %q", code, &stdout, &stderr)
			}
			for _, option := range []string{"--mountain", "--lightning-bolt", "--mox-ruby", "--black-lotus", "--jackal-pup", "--lookahead", "Omitted card counts default to 0."} {
				if !strings.Contains(stderr.String(), option) {
					t.Errorf("help is missing %q in %q", option, &stderr)
				}
			}
		})
	}
}

func TestMatchReportsBothSeatingsAndAverage(t *testing.T) {
	var stdout, stderr bytes.Buffer
	args := []string{"match", "--a-mountain", "8", "--b-mountain", "8"}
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
	if code := runCLI([]string{"match", "--progress", "--a-mountain", "8", "--b-mountain", "8"},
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

func TestMatchLayerEta(t *testing.T) {
	var stderr bytes.Buffer
	now := time.Now()
	update := matchProgressUpdate{
		aStarts: true, turn: dafny.One, completed: dafny.One, states: dafny.IntOfInt(4),
		deals: dafny.Two, totalDeals: dafny.IntOfInt(20), layerStarted: now.Add(-10 * time.Second),
	}
	printMatchProgress(&stderr, &update, now.Add(-10*time.Second), now)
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
		{[]string{"match", "--mountain", "1"}, "Unknown option '--mountain'."},
		{[]string{"match", "--a-mountain", "1", "--a-mountain", "2"}, "was specified more than once"},
		{[]string{"--lookahead"}, "requires a count"},
		{[]string{"--lookahead", "-1"}, "must be a non-negative integer"},
		{[]string{"--lookahead", "0", "--lookahead", "2"}, "was specified more than once"},
		{[]string{"--unknown"}, "Unknown option '--unknown'."},
		{[]string{"--mountain", "1", "--mountain", "2"}, "was specified more than once"},
		{[]string{"--mountain"}, "requires a count"},
		{[]string{"--mountain", "-1"}, "must be a non-negative integer"},
		{[]string{"--mountain", maximum, "--mox-ruby", "1"}, "The deck size is too large."},
		{[]string{"--mountain", "4294967294"}, "The deck size is too large."},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || stdout.Len() != 0 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("args %q: got exit %d, stdout %q, stderr %q, want exit 2 and stderr containing %q", test.args, code, &stdout, &stderr, test.diagnostic)
		}
	}
}

func TestReportsWinsAndDefaults(t *testing.T) {
	const want = `Deck: 10 cards across 5 registered card types (--mountain: 0, --lightning-bolt: 7, --mox-ruby: 0, --black-lotus: 3, --jackal-pup: 0)
Opening draw: 7; opponent life: 20
Complete deals processed: 720
Turn 4: 100.00%
Exhausted: 0.00%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--black-lotus", "3", "--lightning-bolt", "7"}, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
		t.Fatalf("got exit %d, stderr %q", code, &stderr)
	}
	if got := stdout.String(); got != want {
		t.Errorf("stdout = %q, want %q", got, want)
	}
}

func TestReportsEmptyDeck(t *testing.T) {
	const want = `Deck: 0 cards across 5 registered card types (--mountain: 0, --lightning-bolt: 0, --mox-ruby: 0, --black-lotus: 0, --jackal-pup: 0)
Opening draw: 0; opponent life: 20
Complete deals processed: 1
Exhausted: 100.00%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI(nil, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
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
	const want = `Deck: 10 cards across 5 registered card types (--mountain: 0, --lightning-bolt: 0, --mox-ruby: 3, --black-lotus: 0, --jackal-pup: 7)
Opening draw: 7; opponent life: 20
Complete deals processed: 720
Turn 4: 87.50%
Exhausted: 12.50%
`
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--mox-ruby", "3", "--jackal-pup", "7"}, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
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
		{[]string{"--lookahead", "1"}, ""},
		{[]string{"--lookahead", "0"}, ""},
	} {
		var stdout, stderr bytes.Buffer
		args := append([]string{"--black-lotus", "2", "--jackal-pup", "7"}, tc.option...)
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

// A ready Mountain can pay for either spell. Casting the Pup first lets it attack before Bolt.
func TestLookaheadReordersSpells(t *testing.T) {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	state := TurnEngine.Companion_GameState_.Create_GameState_(
		dafny.SeqOf(dafny.Zero, dafny.One, dafny.Zero, dafny.Zero, dafny.One),
		dafny.SeqOf(dafny.One, dafny.Zero, dafny.Zero, dafny.Zero, dafny.Zero),
		dafny.Zero, dafny.IntOfInt(4), dafny.Zero, dafny.Zero,
		TurnEngine.Companion_PlayPhase_.Create_SpellPhase_(),
	)
	planned := Lookahead.Companion_Default___.RunPlannedTurn(state, cards, dafny.One)
	next := TurnEngine.Companion_Default___.RunTurn(planned, cards)
	if next.Dtor_life().Sign() != 0 {
		t.Errorf("lookahead should win on turn two, got life %s", next.Dtor_life())
	}

	defaultTurn := TurnEngine.Companion_Default___.RunTurn(state, cards)
	defaultNext := TurnEngine.Companion_Default___.RunTurn(defaultTurn, cards)
	if defaultNext.Dtor_life().Sign() == 0 {
		t.Error("default spell order should miss the turn-two kill")
	}
}
