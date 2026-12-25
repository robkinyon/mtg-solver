package main

import (
	"encoding/json"
	"fmt"
	"io"
	"os"

	"DealAnalysis"
	"MatchAnalysis"
	"dafny"
)

// A state budget can leave deals unresolved. Each count is then a proven lower
// bound, and adding the unresolved deals gives the upper bound.

// Read the budget from --max-states, else MTG_MAX_STATES. Zero means unlimited,
// which a memory limit, if not zero, caps at more states than could fit.
func stateBudget(option string, memory uint) (dafny.Int, error) {
	name := "--max-states"
	if option == "" {
		name, option = "MTG_MAX_STATES", os.Getenv("MTG_MAX_STATES")
	}
	var count uint
	var err error
	if option != "" {
		count, err = parseCount(option, name)
	}
	if count == 0 && memory > 0 {
		count = max(1, memory/1024)
	}
	return dafny.IntOfUint(count), err
}

// Round a percentage down or up to hundredths, so that a printed range stays proven.
func formatBound(numerator, denominator dafny.Int, up bool) string {
	scaled := numerator.Times(dafny.IntOfInt(10000))
	if up {
		scaled = scaled.Plus(denominator.Minus(dafny.One))
	}
	units := scaled.DivBy(denominator).Uint()
	return fmt.Sprintf("%d.%02d%%", units/100, units%100)
}

func formatRange(count, unknown, total dafny.Int) string {
	return formatBound(count, total, false) + " to " + formatBound(count.Plus(unknown), total, true)
}

func matchTotal(wins MatchAnalysis.MatchWins, unknown dafny.Int) dafny.Int {
	return wins.Dtor_a().Plus(wins.Dtor_b()).Plus(unknown)
}

// Print the match report, unless its comparison with the reference failed.
func reportMatch(stdout io.Writer, verified error, result MatchAnalysis.Matchup,
	aUnknown, bUnknown, budget dafny.Int, jsonOutput bool) error {
	switch {
	case verified != nil:
		return verified
	case jsonOutput:
		return printMatchJSON(stdout, result, aUnknown, bUnknown)
	case aUnknown.Sign() != 0 || bUnknown.Sign() != 0:
		printMatchBounds(stdout, result, aUnknown, bUnknown, budget)
	default:
		printMatch(stdout, result)
	}
	return nil
}

// Report each seating and their average as ranges.
func printMatchBounds(stdout io.Writer, result MatchAnalysis.Matchup, aUnknown, bUnknown, budget dafny.Int) {
	aStarts, bStarts := result.Dtor_aStarts(), result.Dtor_bStarts()
	total := matchTotal(aStarts, aUnknown)
	fmt.Fprintf(stdout, "Complete deal pairs per seating: %s\n", total)
	fmt.Fprintf(stdout, "State budget: %s per layer\n", budget)
	line := func(label string, a, b, unknown, total dafny.Int) {
		fmt.Fprintf(stdout, "%s: A %s, B %s, unknown %s\n", label,
			formatRange(a, unknown, total), formatRange(b, unknown, total), formatBound(unknown, total, true))
	}
	line("A on the play", aStarts.Dtor_a(), aStarts.Dtor_b(), aUnknown, total)
	line("B on the play", bStarts.Dtor_a(), bStarts.Dtor_b(), bUnknown, total)
	line("Average", aStarts.Dtor_a().Plus(bStarts.Dtor_a()), aStarts.Dtor_b().Plus(bStarts.Dtor_b()),
		aUnknown.Plus(bUnknown), total.Plus(total))
}

// Export exact counts, adding the unresolved deals of any seating that has them.
func printMatchJSON(stdout io.Writer, result MatchAnalysis.Matchup, aUnknown, bUnknown dafny.Int) error {
	seating := func(wins MatchAnalysis.MatchWins, unknown dafny.Int) map[string]string {
		counts := map[string]string{"a_wins": wins.Dtor_a().String(), "b_wins": wins.Dtor_b().String()}
		if unknown.Sign() != 0 {
			counts["unknown"] = unknown.String()
		}
		return counts
	}
	return json.NewEncoder(stdout).Encode(map[string]interface{}{
		"deals_per_seating": matchTotal(result.Dtor_aStarts(), aUnknown).String(),
		"a_on_play":         seating(result.Dtor_aStarts(), aUnknown),
		"b_on_play":         seating(result.Dtor_bStarts(), bUnknown),
	})
}

// The reference counts are exact, so each must fall within the solver's range.
// With nothing unknown, that means equality.
func within(count, unknown, exact dafny.Int) bool {
	return count.Cmp(exact) <= 0 && exact.Cmp(count.Plus(unknown)) <= 0
}

func checkMatch(result MatchAnalysis.Matchup, aUnknown, bUnknown dafny.Int, reference MatchAnalysis.Matchup) error {
	seating := func(wins MatchAnalysis.MatchWins, unknown dafny.Int, exact MatchAnalysis.MatchWins) bool {
		return within(wins.Dtor_a(), unknown, exact.Dtor_a()) && within(wins.Dtor_b(), unknown, exact.Dtor_b())
	}
	if seating(result.Dtor_aStarts(), aUnknown, reference.Dtor_aStarts()) &&
		seating(result.Dtor_bStarts(), bUnknown, reference.Dtor_bStarts()) {
		return nil
	}
	return fmt.Errorf("Exact match counts differ: forward %v, reference %v", result, reference)
}

// Report winning turns as ranges. An unresolved deal may belong to any turn or
// to exhaustion, including a turn with no deal counted yet.
func printGoldfishBounds(stdout io.Writer, distribution DealAnalysis.OutcomeCounts, unknown, budget dafny.Int, finalTurn uint) {
	total := distribution.Dtor_processed().Plus(unknown)
	turns := distribution.Dtor_turnCounts()
	fmt.Fprintf(stdout, "State budget: %s per layer\n", budget)
	for turn := uint(1); turn <= finalTurn; turn++ {
		count := turns.Select(uint32(turn)).(dafny.Int)
		if count.Sign() != 0 {
			fmt.Fprintf(stdout, "Turn %d: %s\n", turn, formatRange(count, unknown, total))
		}
	}
	fmt.Fprintf(stdout, "Exhausted: %s\n", formatRange(distribution.Dtor_exhausted(), unknown, total))
	fmt.Fprintf(stdout, "Unknown: %s\n", formatBound(unknown, total, true))
}

func checkGoldfish(distribution DealAnalysis.OutcomeCounts, unknown dafny.Int, reference DealAnalysis.OutcomeCounts) error {
	turns, exact := distribution.Dtor_turnCounts(), reference.Dtor_turnCounts()
	agrees := within(distribution.Dtor_exhausted(), unknown, reference.Dtor_exhausted())
	for i := uint32(0); i < turns.Cardinality(); i++ {
		agrees = agrees && within(turns.Select(i).(dafny.Int), unknown, exact.Select(i).(dafny.Int))
	}
	if agrees {
		return nil
	}
	return fmt.Errorf("Exact goldfish counts differ between forward and reference solvers")
}
