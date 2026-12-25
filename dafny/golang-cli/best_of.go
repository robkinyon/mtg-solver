package main

// A match of several games: the first with the main decks and the rest with the
// sideboarded ones, the loser of each game on the play in the next. Each
// pairing's games are sampled on their own and the verified BestOf module turns
// the odds of a game into the odds of the match. Those only rise with better
// odds in any game, so the odds at the games' lower limits and at their upper
// limits bound the match's.

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"strconv"
	"strings"

	"BestOf"
	"MatchPlay"
	"dafny"
)

// Decks, and the strategies they are played with, sideboarded or not.
type pairing struct {
	a, b  dafny.Sequence
	seats MatchPlay.Seats
}

// The options that only a match of several games takes.
var sideboardOptions = []string{"--sideboarded-deck-a", "--sideboarded-deck-b",
	"--sideboarded-strategy-a", "--sideboarded-strategy-b"}

// The games --best-of asks for, or 0 when it was not given.
func matchLength(bestOf string, paths map[string]string) (int, error) {
	if bestOf == "" {
		for _, option := range sideboardOptions {
			if paths[option] != "" {
				return 0, fmt.Errorf("%s requires --best-of.", option)
			}
		}
		return 0, nil
	}
	if paths["--compare-deck"] != "" || paths["--compare-strategy"] != "" {
		return 0, errors.New("--best-of does not combine with --compare-deck or --compare-strategy.")
	}
	switch bestOf {
	case "3", "5", "7", "9":
		return int(bestOf[0] - '0'), nil
	}
	return 0, fmt.Errorf("--best-of must be 3, 5, 7 or 9, got '%s'.", bestOf)
}

// How fast the match's odds move with the games' odds, all of them even, which
// is where the match's interval is widest: the games of a match, each times the
// chance that its result decides it.
func sensitivity(games int) float64 {
	wins := games / 2
	ways := 1.0
	for i := 1; i <= wins; i++ {
		ways *= float64(wins+i) / float64(i)
	}
	return float64(games) * ways / math.Pow(4, float64(wins))
}

// Odds in units of a millionth, or of a sample: the first game's, and A's in a
// later one on the play and on the draw.
type odds struct{ opening, play, draw int }

// The match's chance for A as a fraction of dafny integers.
func matchOdds(games int, o odds, unit int) (numerator, denominator dafny.Int) {
	rules := BestOf.Companion_Default___
	d := dafny.IntOfInt(unit)
	numerator = rules.MatchOdds(dafny.IntOfInt(games/2+1), dafny.IntOfInt(o.opening), dafny.IntOfInt(o.play),
		dafny.IntOfInt(o.draw), d)
	return numerator, rules.Power(d, dafny.IntOfInt(games))
}

// A fraction in millionths, rounded down or up.
func millionths(numerator, denominator dafny.Int, up bool) int {
	scaled := numerator.Times(dafny.IntOfInt(1e6))
	if up {
		scaled = scaled.Plus(denominator).Minus(dafny.One)
	}
	return int(scaled.DivBy(denominator).Int64())
}

const unit = 2e6 // Half millionths, so that the first game's two seatings average exactly.

// The limits, in millionths, of A's chance to win the match, from the limits of
// the four seatings' games: the first game's two, then the later games' two.
func matchLimits(games int, seatings [4]interval) (low, high int) {
	var lows, highs [4]int
	for i, limits := range seatings {
		rounded := outward(limits, 1e6)
		lows[i], highs[i] = int(rounded.low), int(rounded.high)
	}
	at := func(v [4]int, up bool) int {
		n, d := matchOdds(games, odds{v[0] + v[1], 2 * v[2], 2 * v[3]}, unit)
		return millionths(n, d, up)
	}
	return at(lows, false), at(highs, true)
}

func bestOfJob(s sampling, games int, first, later pairing, cards dafny.Sequence) job {
	tail := s.tail(8)
	// Each seating needs a share of the error bar, the less the longer the match.
	each := gamesNeeded(s.halfWidth/sensitivity(games), tail, 1)
	plays := [2]func(from, to int, wins []int){
		playMatch(s.seed, first.a, first.b, cards, first.seats),
		playMatch(s.seed, later.a, later.b, cards, later.seats),
	}
	return job{
		mode: "best-of-" + strconv.Itoa(games), strategies: fmt.Sprint(first.seats, later.seats), width: 2, stages: 2,
		stage: func(done [][]int) (int, int, string) {
			plan := ""
			if len(done) == 0 {
				plan = fmt.Sprintf("Monte Carlo: %d games per seating with the main decks and as many sideboarded, %d in total, for a best of %d within ±%v points at %v%% joint confidence. Seed %d.\n",
					each, 4*each, games, s.halfWidth, s.confidence, s.seed)
			}
			return 2 * each * len(done), 2 * each, plan
		},
		// The later games have numbers of their own, so their shuffles are too.
		play: func(from, to int, wins []int) { plays[from/(2*each)](from, to, wins) },
		report: func(stdout io.Writer, done [][]int, jsonOutput bool) error {
			return printBestOf(stdout, s, games, each, [4]int{done[0][0], done[0][1], done[1][0], done[1][1]}, jsonOutput)
		},
	}
}

func printBestOf(stdout io.Writer, s sampling, games, each int, wins [4]int, jsonOutput bool) error {
	var seatings [4]interval
	for i, count := range wins {
		seatings[i] = clopperPearson(count, each, s.tail(8))
	}
	low, high := matchLimits(games, seatings)
	// A percentage rounded outward to a whole number of millionths.
	percents := func(low, high int) [2]float64 { return [2]float64{float64(low) / 1e4, float64(high) / 1e4} }
	if jsonOutput {
		pair := func(at int) map[string]any {
			return map[string]any{"a_on_play": seatingReport(wins[at], each, seatings[at]),
				"b_on_play": seatingReport(wins[at+1], each, seatings[at+1])}
		}
		return json.NewEncoder(stdout).Encode(map[string]any{
			"best_of": games, "games_per_seating": strconv.Itoa(each), "seed": strconv.FormatUint(s.seed, 10),
			"confidence": s.confidence, "half_width": s.halfWidth, "game_one": pair(0), "sideboarded": pair(2),
			"match": map[string]any{"a_interval": percents(low, high), "b_interval": percents(1e6-high, 1e6-low)},
		})
	}
	fmt.Fprintf(stdout, "Sampled games per seating: %d; seed %d\n", each, s.seed)
	for i, label := range []string{"Game 1, A on the play", "Game 1, B on the play",
		"Sideboarded, A on the play", "Sideboarded, B on the play"} {
		seatingLine(stdout, label, wins[i], each, seatings[i])
	}
	numerator, denominator := matchOdds(games, odds{wins[0] + wins[1], 2 * wins[2], 2 * wins[3]}, 2*each)
	line := func(value dafny.Int, low, high int) string {
		// Two decimals of a percentage, still rounded outward.
		low, high = low/100, (high+99)/100
		return fmt.Sprintf("%s [%d.%02d%%, %d.%02d%%]", formatPercentage(value, denominator),
			low/100, low%100, high/100, high%100)
	}
	text := []string{
		fmt.Sprintf("Best of %d: A %s, B %s", games, line(numerator, low, high),
			line(denominator.Minus(numerator), 1e6-high, 1e6-low)),
		fmt.Sprintf("With at least %v%% confidence, every interval holds its true value.", s.confidence),
		"The match takes the first game's starter by coin flip and puts each game's loser on the play in the next.",
	}
	_, err := fmt.Fprintln(stdout, strings.Join(text, "\n"))
	return err
}
