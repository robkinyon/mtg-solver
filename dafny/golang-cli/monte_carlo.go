package main

// Monte Carlo estimates of win rates, over games sampled by the verified
// MatchSample module. The number of games behind an interval is fixed before
// any of them is played.

import (
	"encoding/json"
	"fmt"
	"io"
	"math"
	"runtime"
	"strconv"
	"time"

	"MatchPlay"
	"MatchSample"
	"dafny"
)

type sampling struct {
	halfWidth, confidence float64 // percentage points and percent
	seed                  uint64
}

// Read the three sampling options' text. An empty seed takes the clock's.
func parseSampling(halfWidth, confidence, seed string) (result sampling, err error) {
	// The limits keep the number of games within the solver's 2^32.
	if result.halfWidth, err = parseWithin("--errorbar", halfWidth, 0.01, 50); err != nil {
		return result, err
	}
	if result.confidence, err = parseWithin("--confidence", confidence, 50, 99.9999); err != nil {
		return result, err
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

// The chance one side of one interval may miss, when `sides` of them share the
// total so that all hold together. The small reduction covers floating-point
// error in the binomial sums.
func (s sampling) tail(sides int) float64 {
	return (1 - s.confidence/100) / float64(sides) * (1 - 1e-4)
}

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
// interval has at most the wanted half-width. `share` bounds the fraction of
// games that can count: the interval is widest at half of them, and never
// wider than at half successes.
func gamesNeeded(halfWidth, tail, share float64) int {
	wide := func(n int) bool {
		limits := clopperPearson(min(n/2, int(math.Ceil(share*float64(n)/2))), n, tail)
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

// How sampled games are run and reported while they run.
type runner struct {
	stderr  io.Writer
	show    bool
	workers int
	clock   func() time.Time
}

func newRunner(stderr io.Writer, show bool) runner {
	return runner{stderr, show, runtime.GOMAXPROCS(0), time.Now}
}

// Play games `from` to `from+total` in batches, saying how long they will take.
func (r runner) playAll(from, total int, play func(from, to int)) {
	// A first batch, large enough to occupy every worker, times the rest.
	first := min(total, max(32, 8*r.workers))
	start := r.clock()
	play(from, from+first)
	fmt.Fprintf(r.stderr, "Estimated time: %s\n", formatDuration(r.clock().Sub(start).Seconds()*float64(total)/float64(first)))
	reported := start
	for done := first; ; {
		now := r.clock()
		rate := float64(done) / max(now.Sub(start).Seconds(), 1e-6)
		if r.show && (done == total || now.Sub(reported) >= 5*time.Second) {
			fmt.Fprintf(r.stderr, "Sampling progress: %d/%d games, %s left\n", done, total,
				formatDuration(float64(total-done)/rate))
			reported = now
		}
		if done == total {
			return
		}
		// About two seconds of games, within bounds on the memory a batch holds.
		batch := min(total-done, max(first, int(min(2*rate, 16384))))
		play(from+done, from+done+batch)
		done += batch
	}
}

// A sampled run: stages of games whose counts add up, so any split of a stage's
// games into ranges gives the same report.
type job struct {
	mode, strategies string
	width, stages    int
	// The games of the next stage, given the counts of those before it, and what
	// to say about them.
	stage  func(done [][]int) (from, total int, plan string)
	play   func(from, to int, counts []int)
	report func(stdout io.Writer, done [][]int, jsonOutput bool) error
}

// Play every stage here and report.
func (j job) run(r runner, stdout io.Writer, jsonOutput bool) error {
	var done [][]int
	for len(done) < j.stages {
		from, total, plan := j.stage(done)
		fmt.Fprint(r.stderr, plan)
		counts := make([]int, j.width)
		r.playAll(from, total, func(from, to int) { j.play(from, to, counts) })
		done = append(done, counts)
	}
	return j.report(stdout, done, jsonOutput)
}

// Play sampled games with the generated solver on every available CPU, adding
// A's wins to its seating: even games have A on the play.
func playMatch(seed uint64, a, b, cards dafny.Sequence, seats MatchPlay.Seats) func(from, to int, wins []int) {
	return func(from, to int, wins []int) {
		winners := MatchSample.Companion_Default___.PlayGames(a, b, dafny.IntOfInt(7), dafny.IntOfInt(20),
			cards, seats, dafny.IntOfUint64(seed), dafny.IntOfInt(from), dafny.IntOfInt(to-from))
		for i := from; i < to; i++ {
			if winners.Select(uint32(i-from)).(dafny.Int).Sign() == 0 {
				wins[i%2]++
			}
		}
	}
}

func matchJob(s sampling, a, b, cards dafny.Sequence, seats MatchPlay.Seats) job {
	games := gamesNeeded(s.halfWidth, s.tail(4), 1)
	return job{
		mode: "match", strategies: fmt.Sprint(seats), width: 2, stages: 1,
		stage: func([][]int) (int, int, string) {
			return 0, 2 * games, fmt.Sprintf("Monte Carlo: %d games per seating, %d in total, for intervals within ±%v points at %v%% joint confidence. Seed %d.\n",
				games, 2*games, s.halfWidth, s.confidence, s.seed)
		},
		play: playMatch(s.seed, a, b, cards, seats),
		report: func(stdout io.Writer, done [][]int, jsonOutput bool) error {
			return printSample(stdout, s, games, [2]int(done[0]), jsonOutput)
		},
	}
}

// Round a fraction outward to a whole number of the given units.
func outward(limits interval, units float64) interval {
	return interval{math.Floor(limits.low * units), math.Ceil(limits.high * units)}
}

// An interval in percent, rounded outward.
func percent(limits interval) [2]float64 {
	rounded := outward(limits, 1e6)
	return [2]float64{rounded.low / 1e4, rounded.high / 1e4}
}

// An observed rate with its interval.
func estimate(count, total int, limits interval) string {
	rounded := outward(limits, 1e4)
	low, high := int(rounded.low), int(rounded.high)
	return fmt.Sprintf("%s [%d.%02d%%, %d.%02d%%]", formatPercentage(dafny.IntOfInt(count), dafny.IntOfInt(total)),
		low/100, low%100, high/100, high%100)
}

// One seating's counts and intervals, for JSON.
func seatingReport(aWins, total int, limits interval) map[string]any {
	return map[string]any{"a_wins": strconv.Itoa(aWins), "b_wins": strconv.Itoa(total - aWins),
		"a_interval": percent(limits), "b_interval": percent(complement(limits))}
}

func complement(limits interval) interval { return interval{1 - limits.high, 1 - limits.low} }

// A seating's observed rates and intervals, on one line.
func seatingLine(stdout io.Writer, label string, aWins, total int, limits interval) {
	fmt.Fprintf(stdout, "%s: A %s, B %s\n", label,
		estimate(aWins, total, limits), estimate(total-aWins, total, complement(limits)))
}

// Report each seating and their average: the observed rates and their intervals.
// The average's limits are the means of the seatings' limits, so it holds
// whenever they do.
func printSample(stdout io.Writer, s sampling, games int, wins [2]int, jsonOutput bool) error {
	first, second := clopperPearson(wins[0], games, s.tail(4)), clopperPearson(wins[1], games, s.tail(4))
	average := interval{(first.low + second.low) / 2, (first.high + second.high) / 2}
	if jsonOutput {
		return json.NewEncoder(stdout).Encode(map[string]any{
			"games_per_seating": strconv.Itoa(games), "seed": strconv.FormatUint(s.seed, 10),
			"confidence": s.confidence, "half_width": s.halfWidth,
			"a_on_play": seatingReport(wins[0], games, first), "b_on_play": seatingReport(wins[1], games, second),
			"average": seatingReport(wins[0]+wins[1], 2*games, average),
		})
	}
	fmt.Fprintf(stdout, "Sampled games per seating: %d; seed %d\n", games, s.seed)
	seatingLine(stdout, "A on the play", wins[0], games, first)
	seatingLine(stdout, "B on the play", wins[1], games, second)
	seatingLine(stdout, "Average", wins[0]+wins[1], 2*games, average)
	fmt.Fprintf(stdout, "With at least %v%% confidence, every interval holds its true value.\n", s.confidence)
	return nil
}
