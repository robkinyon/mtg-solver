package main

// Paired comparison: an original and a variant of deck A (other cards or another
// strategy) play the same opponent on the same shuffles. A pair counts only when
// one of the two wins it, so the rarer that is, the fewer pairs are needed.
//
// For each seating the chance that only the variant wins and the chance that
// only the original wins get exact binomial intervals, and their difference is
// the difference of the win rates. A pilot of separate games chooses the number
// of pairs, which affects how narrow the intervals are but not their validity.

import (
	"encoding/json"
	"fmt"
	"io"
	"strconv"

	"MatchPlay"
	"MatchSample"
	"dafny"
)

// What one seating's pairs showed.
type tally struct{ originalWins, variantWins, gained, lost int }

func (t tally) plus(other tally) tally {
	return tally{t.originalWins + other.originalWins, t.variantWins + other.variantWins,
		t.gained + other.gained, t.lost + other.lost}
}

// The difference's interval: the gained share less the lost share.
func (t tally) difference(pairs int, tail float64) interval {
	gained, lost := clopperPearson(t.gained, pairs, tail), clopperPearson(t.lost, pairs, tail)
	return interval{gained.low - lost.high, gained.high - lost.low}
}

// The two arrangements of one comparison.
type comparison struct {
	a, other, b, cards dafny.Sequence
	seats, variant     MatchPlay.Seats
}

// Play pairs into the seatings' tallies and count the games actually played.
func (c comparison) player(seed uint64, seatings *[2]tally, played *int) func(from, to int) {
	return func(from, to int) {
		games := MatchSample.Companion_Default___.PlayPairedGames(c.a, c.other, c.b, dafny.IntOfInt(7),
			dafny.IntOfInt(20), c.cards, c.seats, c.variant, dafny.IntOfUint64(seed),
			dafny.IntOfInt(from), dafny.IntOfInt(to-from))
		for i := from; i < to; i++ {
			game := games.Select(uint32(i - from)).(MatchSample.Paired)
			original := game.Dtor_original().Sign() == 0
			variant := game.Dtor_variant().Sign() == 0
			seating := &seatings[i%2]
			*played++
			if game.Dtor_replayed() {
				*played++
			}
			if original {
				seating.originalWins++
				if !variant {
					seating.lost++
				}
			}
			if variant {
				seating.variantWins++
				if !original {
					seating.gained++
				}
			}
		}
	}
}

type comparisonResult struct {
	pilot, pairs, played, independent int
	seatings                          [2]tally
}

// The share of a failed pilot bound. It only risks wider intervals than asked.
const pilotTail = 0.005

// Run the pilot, fix the number of pairs from it, and play them.
func compare(r runner, s sampling, c comparison) comparisonResult {
	// Eight interval sides: two seatings, two counts, two limits.
	tail := s.tail(8)
	// Each of two separate estimates would need half the half-width. That many
	// pairs also suffice whatever the games turn out to be.
	each := gamesNeeded(s.halfWidth/2, tail, 1)
	result := comparisonResult{pilot: min(each, max(100, each/20)), independent: 4 * each}
	fmt.Fprintf(r.stderr, "Paired comparison for differences within ±%v points at %v%% joint confidence. Seed %d.\n",
		s.halfWidth, s.confidence, s.seed)
	fmt.Fprintf(r.stderr, "Pilot: %d pairs per seating.\n", result.pilot)
	var pilot [2]tally
	r.playAll(0, 2*result.pilot, c.player(s.seed, &pilot, &result.played))
	share := 0.0
	for _, seating := range pilot {
		share = max(share, upperLimit(seating.gained+seating.lost, result.pilot, pilotTail))
	}
	result.pairs = gamesNeeded(s.halfWidth/2, tail, share)
	fmt.Fprintf(r.stderr, "Monte Carlo: %d pairs per seating, %d in total.\n", result.pairs, 2*result.pairs)
	r.playAll(2*result.pilot, 2*result.pairs, c.player(s.seed, &result.seatings, &result.played))
	return result
}

// A difference in percentage points, rounded outward, without a negative zero.
func points(limits interval) [2]float64 {
	rounded := outward(limits, 1e4)
	return [2]float64{rounded.low/100 + 0, rounded.high/100 + 0}
}

func printComparison(stdout io.Writer, s sampling, result comparisonResult, jsonOutput bool) error {
	n, tail := result.pairs, s.tail(8)
	first, second := result.seatings[0].difference(n, tail), result.seatings[1].difference(n, tail)
	rows := []struct {
		key, label string
		counts     tally
		pairs      int
		limits     interval
	}{
		{"a_on_play", "A on the play", result.seatings[0], n, first},
		{"b_on_play", "B on the play", result.seatings[1], n, second},
		// The mean of the limits holds whenever both seatings' intervals do.
		{"average", "Average", result.seatings[0].plus(result.seatings[1]), 2 * n,
			interval{(first.low + second.low) / 2, (first.high + second.high) / 2}},
	}
	if jsonOutput {
		report := map[string]any{
			"pilot_pairs_per_seating": strconv.Itoa(result.pilot), "pairs_per_seating": strconv.Itoa(n),
			"seed": strconv.FormatUint(s.seed, 10), "confidence": s.confidence, "half_width": s.halfWidth,
			"games_played": strconv.Itoa(result.played), "independent_games": strconv.Itoa(result.independent),
		}
		for _, row := range rows {
			report[row.key] = map[string]any{
				"original_wins": strconv.Itoa(row.counts.originalWins), "variant_wins": strconv.Itoa(row.counts.variantWins),
				"only_variant_wins": strconv.Itoa(row.counts.gained), "only_original_wins": strconv.Itoa(row.counts.lost),
				"difference_interval": points(row.limits),
			}
		}
		return json.NewEncoder(stdout).Encode(report)
	}
	fmt.Fprintf(stdout, "Sampled pairs per seating: %d, after %d pilot pairs; seed %d\n", n, result.pilot, s.seed)
	wider := false
	for _, row := range rows {
		rate := func(wins int) string { return formatPercentage(dafny.IntOfInt(wins), dafny.IntOfInt(row.pairs)) }
		limits := points(row.limits)
		wider = wider || (row.limits.high-row.limits.low)/2 > s.halfWidth/100
		fmt.Fprintf(stdout, "%s: original %s, variant %s, difference %+.2f points [%+.2f, %+.2f]; only the variant won %d, only the original %d\n",
			row.label, rate(row.counts.originalWins), rate(row.counts.variantWins),
			100*float64(row.counts.variantWins-row.counts.originalWins)/float64(row.pairs), limits[0], limits[1],
			row.counts.gained, row.counts.lost)
	}
	fmt.Fprintf(stdout, "With at least %v%% confidence, every interval holds the true difference, variant less original.\n", s.confidence)
	if wider {
		fmt.Fprintf(stdout, "The pilot underestimated how often the two differ: an interval is wider than ±%v points.\n", s.halfWidth)
	}
	fmt.Fprintf(stdout, "Games played: %d. Separate estimates with the same guarantee: %d, %.1f times as many.\n",
		result.played, result.independent, float64(result.independent)/float64(result.played))
	return nil
}
