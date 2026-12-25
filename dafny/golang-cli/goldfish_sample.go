package main

// Sampled estimates for one deck alone: the chance of winning on each turn.

import (
	"encoding/json"
	"fmt"
	"io"
	"strconv"

	"MatchSample"
	"TurnEngine"
	"dafny"
)

// Estimate the share of each winning turn up to `finalTurn` and of exhaustion,
// whose outcome is `exhausted`.
func goldfishJob(s sampling, deck, cards dafny.Sequence, policy TurnEngine.Strategy, lookahead dafny.Int,
	finalTurn, exhausted int) job {
	// Every turn and exhaustion has an interval with two sides.
	tail := s.tail(2 * (finalTurn + 1))
	games := gamesNeeded(s.halfWidth, tail, 1)
	return job{
		mode: "goldfish", strategies: fmt.Sprint(policy, lookahead), width: exhausted + 1, stages: 1,
		stage: func([][]int) (int, int, string) {
			return 0, games, fmt.Sprintf("Monte Carlo: %d games, for intervals within ±%v points at %v%% joint confidence. Seed %d.\n",
				games, s.halfWidth, s.confidence, s.seed)
		},
		play: func(from, to int, counts []int) {
			outcomes := MatchSample.Companion_Default___.PlayGoldfish(deck, dafny.IntOfInt(7), dafny.IntOfInt(20),
				cards, policy, lookahead, dafny.IntOfUint64(s.seed), dafny.IntOfInt(from), dafny.IntOfInt(to-from))
			for i := range to - from {
				counts[outcomes.Select(uint32(i)).(dafny.Int).Uint64()]++
			}
		},
		report: func(stdout io.Writer, done [][]int, jsonOutput bool) error {
			return printGoldfishSample(stdout, s, games, finalTurn, exhausted, tail, done[0], jsonOutput)
		},
	}
}

func printGoldfishSample(stdout io.Writer, s sampling, games, finalTurn, exhausted int, tail float64,
	counts []int, jsonOutput bool) error {
	limits := func(count int) interval { return clopperPearson(count, games, tail) }
	if jsonOutput {
		turns, intervals := make([]string, finalTurn+1), make([][2]float64, finalTurn+1)
		for turn := range turns {
			turns[turn] = strconv.Itoa(counts[turn])
			// Turn 0 cannot win, so it has no uncertainty.
			if turn > 0 {
				intervals[turn] = percent(limits(counts[turn]))
			}
		}
		return json.NewEncoder(stdout).Encode(map[string]any{
			"games": strconv.Itoa(games), "seed": strconv.FormatUint(s.seed, 10),
			"confidence": s.confidence, "half_width": s.halfWidth,
			"turns": turns, "turn_intervals": intervals,
			"exhausted": strconv.Itoa(counts[exhausted]), "exhausted_interval": percent(limits(counts[exhausted])),
		})
	}
	fmt.Fprintf(stdout, "Sampled games: %d; seed %d\n", games, s.seed)
	unseen := false
	for turn := 1; turn <= finalTurn; turn++ {
		if counts[turn] == 0 {
			unseen = true
			continue
		}
		fmt.Fprintf(stdout, "Turn %d: %s\n", turn, estimate(counts[turn], games, limits(counts[turn])))
	}
	fmt.Fprintf(stdout, "Exhausted: %s\n", estimate(counts[exhausted], games, limits(counts[exhausted])))
	if unseen {
		fmt.Fprintf(stdout, "Turns not listed: at most %.2f%% each\n", outward(limits(0), 1e4).high/100)
	}
	fmt.Fprintf(stdout, "With at least %v%% confidence, every interval holds its true value.\n", s.confidence)
	return nil
}
