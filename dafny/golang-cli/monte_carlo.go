package main

// Monte Carlo estimates of match win rates, over games sampled by the verified
// MatchSample module. The number of games is fixed before any is played.

import (
	"encoding/json"
	"fmt"
	"io"
	"math"
	"runtime"
	"strconv"
	"time"

	"MatchSample"
	"TurnEngine"
	"dafny"
)

type sampling struct {
	halfWidth, confidence float64 // percentage points and percent
	seed                  uint64
}

// Read the three sampling options' text. An empty text takes the default.
func parseSampling(halfWidth, confidence, seed string) (result sampling, err error) {
	// The limits keep the number of games within the solver's 2^32.
	if result.halfWidth, err = parseWithin("--monte-carlo", halfWidth, 0.01, 50); err != nil {
		return result, err
	}
	result.confidence = 95
	if confidence != "" {
		if result.confidence, err = parseWithin("--confidence", confidence, 50, 99.9999); err != nil {
			return result, err
		}
	}
	result.seed = uint64(time.Now().UnixNano())
	if seed != "" {
		if result.seed, err = strconv.ParseUint(seed, 10, 64); err != nil {
			return result, fmt.Errorf("--seed must be an integer from 0 to 2^64-1, got '%s'.", seed)
		}
	}
	return result, nil
}

func parseWithin(option, text string, low, high float64) (float64, error) {
	value, err := strconv.ParseFloat(text, 64)
	// NaN fails both comparisons.
	if err != nil || !(value >= low && value <= high) {
		return 0, fmt.Errorf("%s must be a number from %v to %v, got '%s'.", option, low, high, text)
	}
	return value, nil
}

// The chance each side of one seating's interval may miss. Two seatings with
// two sides each share the total, so all intervals hold together. The small
// reduction covers floating-point error in the binomial sums.
func (s sampling) tail() float64 { return (1 - s.confidence/100) / 4 * (1 - 1e-4) }

func logFactorial(n int) float64 {
	if n < 16 {
		sum := 0.0
		for i := 2; i <= n; i++ {
			sum += math.Log(float64(i))
		}
		return sum
	}
	// Stirling's series, accurate to better than 1e-11 from here on.
	x := float64(n)
	return (x+0.5)*math.Log(x) - x + 0.5*math.Log(2*math.Pi) + 1/(12*x) - 1/(360*x*x*x) + 1/(1260*x*x*x*x*x)
}

// P(X <= k) for X binomial(n, p), where k < n and k/n <= p <= 1. The terms
// shrink downward from k, so the sum stops once they no longer matter.
func binomialAtMost(k, n int, p float64) float64 {
	if p >= 1 {
		return 0
	}
	term := math.Exp(logFactorial(n) - logFactorial(k) - logFactorial(n-k) +
		float64(k)*math.Log(p) + float64(n-k)*math.Log1p(-p))
	sum := term
	for i := k; i > 0 && term > sum*1e-17; i-- {
		term *= float64(i) / float64(n-i+1) * (1 - p) / p
		sum += term
	}
	return sum
}

// The Clopper-Pearson upper limit for k successes in n trials.
func upperLimit(k, n int, tail float64) float64 {
	if k == n {
		return 1
	}
	low, high := float64(k)/float64(n), 1.0
	for i := 0; i < 50; i++ {
		middle := (low + high) / 2
		if binomialAtMost(k, n, middle) > tail {
			low = middle
		} else {
			high = middle
		}
	}
	return high
}

type interval struct{ low, high float64 }

// The exact binomial (Clopper-Pearson) interval. The lower limit mirrors the
// upper limit of the failures.
func clopperPearson(k, n int, tail float64) interval {
	return interval{1 - upperLimit(n-k, n, tail), upperLimit(k, n, tail)}
}

// The fewest games, up to the parity of the middle count, whose widest
// interval, at half successes, has at most the wanted half-width.
func gamesNeeded(halfWidth, tail float64) int {
	wide := func(n int) bool {
		limits := clopperPearson(n/2, n, tail)
		return (limits.high-limits.low)/2 > halfWidth/100
	}
	low, high := 0, 1
	for wide(high) {
		low, high = high, 2*high
	}
	for low+1 < high {
		if middle := low + (high-low)/2; wide(middle) {
			low = middle
		} else {
			high = middle
		}
	}
	return high
}

func formatDuration(seconds float64) string {
	whole := int64(math.Ceil(seconds))
	switch {
	case whole < 60:
		return fmt.Sprintf("%ds", whole)
	case whole < 3600:
		return fmt.Sprintf("%dm%02ds", whole/60, whole%60)
	default:
		return fmt.Sprintf("%dh%02dm", whole/3600, whole/60%60)
	}
}

// Play games `from` up to `to`, adding A's wins to its seating: even games have
// A on the play.
type player func(from, to int, wins *[2]int)

// Fix the number of games, say how long they will take, and play them all.
func sampleMatch(stderr io.Writer, s sampling, show bool, workers int, clock func() time.Time, play player) (games int, wins [2]int) {
	games = gamesNeeded(s.halfWidth, s.tail())
	total := 2 * games
	fmt.Fprintf(stderr, "Monte Carlo: %d games per seating, %d in total, for intervals within ±%v points at %v%% joint confidence. Seed %d.\n",
		games, total, s.halfWidth, s.confidence, s.seed)
	// A first batch, large enough to occupy every worker, times the rest.
	first := min(total, max(32, 8*workers))
	start := clock()
	play(0, first, &wins)
	fmt.Fprintf(stderr, "Estimated time: %s\n", formatDuration(clock().Sub(start).Seconds()*float64(total)/float64(first)))
	reported := start
	for done := first; ; {
		now := clock()
		rate := float64(done) / max(now.Sub(start).Seconds(), 1e-6)
		if show && (done == total || now.Sub(reported) >= 5*time.Second) {
			fmt.Fprintf(stderr, "Sampling progress: %d/%d games, %s left\n", done, total,
				formatDuration(float64(total-done)/rate))
			reported = now
		}
		if done == total {
			return games, wins
		}
		// About two seconds of games, within bounds on the memory a batch holds.
		batch := min(total-done, max(first, int(min(2*rate, 16384))))
		play(done, done+batch, &wins)
		done += batch
	}
}

// Play sampled games with the generated solver on every available CPU.
func matchPlayer(a, b, cards dafny.Sequence, strategy TurnEngine.Strategy, lookahead dafny.Int, seed uint64) player {
	return func(from, to int, wins *[2]int) {
		winners := MatchSample.Companion_Default___.PlayGames(a, b, dafny.IntOfInt(7), dafny.IntOfInt(20),
			cards, strategy, lookahead, dafny.IntOfUint64(seed), dafny.IntOfInt(from), dafny.IntOfInt(to-from))
		for i := from; i < to; i++ {
			if winners.Select(uint32(i-from)).(dafny.Int).Sign() == 0 {
				wins[i%2]++
			}
		}
	}
}

// Round a fraction outward to a whole number of the given units.
func outward(limits interval, units float64) interval {
	return interval{math.Floor(limits.low * units), math.Ceil(limits.high * units)}
}

// Report each seating and their average: the observed rates and their intervals.
// The average's limits are the means of the seatings' limits, so it holds
// whenever they do.
func printSample(stdout io.Writer, s sampling, games int, wins [2]int, jsonOutput bool) error {
	first, second := clopperPearson(wins[0], games, s.tail()), clopperPearson(wins[1], games, s.tail())
	average := interval{(first.low + second.low) / 2, (first.high + second.high) / 2}
	complement := func(limits interval) interval { return interval{1 - limits.high, 1 - limits.low} }
	if jsonOutput {
		percent := func(limits interval) [2]float64 {
			rounded := outward(limits, 1e6)
			return [2]float64{rounded.low / 1e4, rounded.high / 1e4}
		}
		seating := func(aWins, total int, limits interval) map[string]any {
			return map[string]any{"a_wins": strconv.Itoa(aWins), "b_wins": strconv.Itoa(total - aWins),
				"a_interval": percent(limits), "b_interval": percent(complement(limits))}
		}
		return json.NewEncoder(stdout).Encode(map[string]any{
			"games_per_seating": strconv.Itoa(games), "seed": strconv.FormatUint(s.seed, 10),
			"confidence": s.confidence, "half_width": s.halfWidth,
			"a_on_play": seating(wins[0], games, first), "b_on_play": seating(wins[1], games, second),
			"average": seating(wins[0]+wins[1], 2*games, average),
		})
	}
	text := func(count, total int, limits interval) string {
		rounded := outward(limits, 1e4)
		low, high := int(rounded.low), int(rounded.high)
		return fmt.Sprintf("%s [%d.%02d%%, %d.%02d%%]", formatPercentage(dafny.IntOfInt(count), dafny.IntOfInt(total)),
			low/100, low%100, high/100, high%100)
	}
	fmt.Fprintf(stdout, "Sampled games per seating: %d; seed %d\n", games, s.seed)
	line := func(label string, aWins, total int, limits interval) {
		fmt.Fprintf(stdout, "%s: A %s, B %s\n", label,
			text(aWins, total, limits), text(total-aWins, total, complement(limits)))
	}
	line("A on the play", wins[0], games, first)
	line("B on the play", wins[1], games, second)
	line("Average", wins[0]+wins[1], 2*games, average)
	fmt.Fprintf(stdout, "With at least %v%% confidence, every interval holds its true value.\n", s.confidence)
	return nil
}

// Estimate the match and report it.
func runSample(stdout, stderr io.Writer, s sampling, show, jsonOutput bool,
	a, b, cards dafny.Sequence, strategy TurnEngine.Strategy, lookahead dafny.Int) error {
	games, wins := sampleMatch(stderr, s, show, runtime.GOMAXPROCS(0), time.Now,
		matchPlayer(a, b, cards, strategy, lookahead, s.seed))
	return printSample(stdout, s, games, wins, jsonOutput)
}
