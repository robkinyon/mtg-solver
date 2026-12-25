package main

import (
	"bytes"
	"math"
	"os"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"
)

// P(X <= k) by summing every term directly.
func directAtMost(k, n int, p float64) float64 {
	sum, ways := 0.0, 1.0
	for i := 0; i <= k; i++ {
		sum += ways * math.Pow(p, float64(i)) * math.Pow(1-p, float64(n-i))
		ways *= float64(n-i) / float64(i+1)
	}
	return sum
}

func TestBinomialSumMatchesDirectSummation(t *testing.T) {
	for _, n := range []int{1, 7, 16, 60} {
		for k := 0; k < n; k++ {
			for _, p := range []float64{float64(k)/float64(n) + 0.001, (float64(k)/float64(n) + 1) / 2, 1} {
				got, want := binomialAtMost(k, n, p), directAtMost(k, n, p)
				if math.Abs(got-want) > 1e-10*want {
					t.Errorf("P(X <= %d; %d, %v) = %v, want %v", k, n, p, got, want)
				}
			}
		}
	}
}

func TestClopperPearsonKnownValues(t *testing.T) {
	// With no successes the upper limit is 1 - tail^(1/n).
	got := clopperPearson(0, 10, 0.025)
	if got.low != 0 || math.Abs(got.high-(1-math.Pow(0.025, 0.1))) > 1e-12 {
		t.Errorf("0 of 10: %v", got)
	}
	// The published 95% interval for 5 of 10.
	got = clopperPearson(5, 10, 0.025)
	if math.Abs(got.low-0.187086) > 1e-6 || math.Abs(got.high-0.812914) > 1e-6 {
		t.Errorf("5 of 10: %v", got)
	}
}

// The game count rests on the interval being widest at half successes, and on
// its size being the first that is narrow enough.
func TestGameCountBoundsEveryInterval(t *testing.T) {
	for _, n := range []int{1, 2, 9, 100, 1001} {
		width := func(k int) float64 { limits := clopperPearson(k, n, 0.0125); return limits.high - limits.low }
		for k := 0; k <= n; k++ {
			if width(k) > width(n/2)+1e-12 {
				t.Errorf("%d of %d is wider than half successes", k, n)
			}
		}
	}
	tail := sampling{halfWidth: 1, confidence: 95}.tail()
	n := gamesNeeded(1, tail)
	half := func(n int) float64 { limits := clopperPearson(n/2, n, tail); return (limits.high - limits.low) / 2 }
	if half(n) > 0.01 || half(n-1) <= 0.01 || n < 11000 || n > 13000 {
		t.Errorf("%d games give half-width %v", n, half(n))
	}
}

func TestSamplingOptions(t *testing.T) {
	parsed, err := parseSampling("0.5", "99", "18446744073709551615")
	if err != nil || parsed != (sampling{0.5, 99, math.MaxUint64}) {
		t.Errorf("%v %v", parsed, err)
	}
	if parsed, err = parseSampling("2", "", ""); err != nil || parsed.confidence != 95 || parsed.seed == 0 {
		t.Errorf("defaults %v %v", parsed, err)
	}
	for _, bad := range [][3]string{
		{"0", "", ""}, {"51", "", ""}, {"NaN", "", ""}, {"x", "", ""},
		{"1", "49", ""}, {"1", "100", ""}, {"1", "", "-1"},
	} {
		if _, err := parseSampling(bad[0], bad[1], bad[2]); err == nil {
			t.Errorf("accepted %v", bad)
		}
	}
}

func TestDurations(t *testing.T) {
	for seconds, want := range map[float64]string{0.2: "1s", 59: "59s", 60: "1m00s", 3599: "59m59s", 3660: "1h01m"} {
		if got := formatDuration(seconds); got != want {
			t.Errorf("%v seconds = %s, want %s", seconds, got, want)
		}
	}
}

// The plan is printed before the games, and every game is played exactly once
// whatever the speed makes of the batches.
func TestSampleMatchPlaysEveryGameOnce(t *testing.T) {
	now := time.Unix(0, 0)
	var log bytes.Buffer
	next := 0
	games, wins := sampleMatch(&log, sampling{halfWidth: 3, confidence: 95, seed: 9}, true, 2,
		func() time.Time { return now },
		func(from, to int, wins *[2]int) {
			if from != next {
				t.Fatalf("batch starts at %d, want %d", from, next)
			}
			next = to
			// A game takes a twentieth of a second.
			now = now.Add(time.Duration(to-from) * 50 * time.Millisecond)
			wins[0] += to - from
		})
	if next != 2*games || wins != [2]int{2 * games, 0} {
		t.Errorf("played %d of %d games, wins %v", next, 2*games, wins)
	}
	for _, line := range []string{
		"Monte Carlo: 1426 games per seating, 2852 in total, for intervals within ±3 points at 95% joint confidence. Seed 9.\n",
		"Estimated time: 2m23s\n",
		"Sampling progress: 112/2852 games, 2m17s left\n",
		"Sampling progress: 2852/2852 games, 0s left\n",
	} {
		if !strings.Contains(log.String(), line) {
			t.Errorf("missing %q in %q", line, &log)
		}
	}
}

// Run a sampled match that must succeed, returning the report and the plan.
func sampled(t *testing.T, arguments ...string) (string, string) {
	t.Helper()
	var stdout, stderr bytes.Buffer
	if code := runCLI(arguments, &stdout, &stderr); code != 0 {
		t.Fatalf("args %q: exit %d, stderr %q", arguments, code, &stderr)
	}
	return stdout.String(), stderr.String()
}

// A seed reproduces the report whatever the CPU count and catalog row order.
func TestSampledReportDependsOnlyOnTheSeed(t *testing.T) {
	a := writeDeck(t, "3 Black Lotus\n9 Jackal Pup\n")
	b := writeDeck(t, "3 Black Lotus\n9 Lightning Bolt\n")
	arguments := []string{"match", "--monte-carlo", "10", "--seed", "4", "--progress", "--lookahead", "0", a, b}
	want, log := sampled(t, arguments...)
	if !strings.Contains(log, "Estimated time: ") || !strings.Contains(log, "games, 0s left\n") ||
		!strings.HasPrefix(want, "Sampled games per seating: ") {
		t.Fatalf("report %q, log %q", want, log)
	}
	exact := decodeJSON(t, output(t, "match", "--json", "--lookahead", "0", a, b))
	estimate, _ := sampled(t, append([]string{"match", "--json"}, arguments[1:]...)...)
	for _, seating := range []string{"a_on_play", "b_on_play"} {
		counts := exact[seating].(map[string]any)
		limits := decodeJSON(t, estimate)[seating].(map[string]any)["a_interval"].([]any)
		rate := 100 * decimal(t, counts["a_wins"]) / decimal(t, exact["deals_per_seating"])
		if rate < limits[0].(float64) || rate > limits[1].(float64) {
			t.Errorf("%s: exact %v outside %v", seating, rate, limits)
		}
	}

	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(1))
	rows := strings.Split(strings.TrimSpace(readCatalog(t)), "\n")
	slices.Reverse(rows[1:])
	catalog := writeDeck(t, strings.Join(rows, "\n")+"\n")
	t.Setenv("MTG_CARD_CATALOG", catalog)
	if got, _ := sampled(t, arguments...); got != want {
		t.Errorf("one CPU and reversed catalog gave %q, want %q", got, want)
	}
	runtime.GOMAXPROCS(3)
	if got, _ := sampled(t, arguments...); got != want {
		t.Errorf("three CPUs gave %q, want %q", got, want)
	}
}

func TestSamplingIsRejectedWhereItDoesNotApply(t *testing.T) {
	deck := writeDeck(t, "8 Mountain\n")
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{[]string{"--monte-carlo", "1", deck}, "--monte-carlo requires match"},
		{[]string{"match", "--monte-carlo", "1", "--check-reference", deck, deck}, "--monte-carlo requires match"},
		{[]string{"match", "--monte-carlo", "1", "--max-states", "5", deck, deck}, "--monte-carlo requires match"},
		{[]string{"match", "--monte-carlo", "0", deck, deck}, "--monte-carlo must be a number"},
		{[]string{"match", "--monte-carlo", "1", "--monte-carlo", "2"}, "--monte-carlo requires one value"},
		{[]string{"match", "--seed"}, "--seed requires one value"},
		{[]string{"match", "--seed", "1", deck, deck}, "require --monte-carlo"},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("%q: exit %d, stderr %q", test.args, code, &stderr)
		}
	}
}

func decimal(t *testing.T, value any) float64 {
	t.Helper()
	result, err := strconv.ParseFloat(value.(string), 64)
	if err != nil {
		t.Fatal(err)
	}
	return result
}

func readCatalog(t *testing.T) string {
	t.Helper()
	path, err := catalogPath()
	if err != nil {
		t.Fatal(err)
	}
	contents, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(contents)
}
