package main

import (
	"fmt"
	"io"
	"os"
	"strconv"
	"strings"

	"CardCatalog"
	"DealAnalysis"
	"Lookahead"
	"MatchAnalysis"
	"TurnEngine"
	"dafny"
)

// Read process arguments and return a nonzero exit status for invalid input.
func main() {
	os.Exit(runCLI(os.Args[1:], os.Stdout, os.Stderr))
}

// Run the command with explicit streams and report argument errors on stderr.
func runCLI(arguments []string, stdout, stderr io.Writer) int {
	if err := run(arguments, stdout, stderr); err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	return 0
}

// Resolve card flags, call the generated Dafny solver, and report each outcome bucket.
func run(arguments []string, stdout, stderr io.Writer) error {
	cards := CardCatalog.Companion_Default___.BuiltInCardCatalog()
	cardCount := cards.Cardinality()
	matchMode := len(arguments) > 0 && arguments[0] == "match"
	prefixes := []string{"--"}
	if matchMode {
		arguments = arguments[1:]
		prefixes = []string{"--a-", "--b-"}
	}
	cardOptions := make([]string, 0, len(prefixes)*int(cardCount))
	cardIndices := make(map[string]int)
	for _, prefix := range prefixes {
		for index := uint32(0); index < cardCount; index++ {
			card := cards.Select(index).(TurnEngine.CardBehavior)
			option := prefix + card.CliOption().VerbatimString(false)
			cardIndices[option] = len(cardOptions)
			cardOptions = append(cardOptions, option)
		}
	}
	if len(arguments) == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
		printUsage(stderr, cardOptions, matchMode)
		return nil
	}

	counts := make([]uint, len(cardOptions))
	specified := make([]bool, len(cardOptions))
	lookahead, lookaheadSpecified := Lookahead.Companion_Default___.DefaultHorizon(), false
	progressRequested, checkReference := false, false
	for index := 0; index < len(arguments); {
		option := arguments[index]
		if matchMode && (option == "--progress" || option == "--check-reference") {
			if (option == "--progress" && progressRequested) || (option == "--check-reference" && checkReference) {
				return fmt.Errorf("Option '%s' was specified more than once.", option)
			}
			if option == "--progress" {
				progressRequested = true
			} else {
				checkReference = true
			}
			index++
			continue
		}
		cardIndex, known := cardIndices[option]
		isLookahead := option == "--lookahead"
		if !known && !isLookahead {
			printUsage(stderr, cardOptions, matchMode)
			return fmt.Errorf("Unknown option '%s'.", option)
		}
		if (isLookahead && lookaheadSpecified) || (known && specified[cardIndex]) {
			return fmt.Errorf("Option '%s' was specified more than once.", option)
		}
		if index+1 == len(arguments) {
			return fmt.Errorf("Option '%s' requires a count.", option)
		}
		count, err := parseCount(arguments[index+1], option)
		if err != nil {
			return err
		}
		if isLookahead {
			lookahead, lookaheadSpecified = dafny.IntOfUint(count), true
		} else {
			counts[cardIndex], specified[cardIndex] = count, true
		}
		index += 2
	}

	var deckSize uint
	for _, count := range counts {
		if count > ^uint(0)-deckSize {
			return fmt.Errorf("The deck size is too large.")
		}
		deckSize += count
	}
	// The solver allocates deckSize + 2 turn buckets, and Go Dafny sequences use uint32 lengths.
	if deckSize > uint(^uint32(0))-2 {
		return fmt.Errorf("The deck size is too large.")
	}

	if matchMode {
		a, b := deckCounts(counts[:cardCount]), deckCounts(counts[cardCount:])
		reporter, stop := startMatchProgress(stderr, progressRequested || terminalOutput(stderr))
		result := MatchAnalysis.Companion_Default___.AnalyzeDeckMatchWithProgress(
			a, b,
			dafny.IntOfInt(7), dafny.IntOfInt(20), cards, lookahead, reporter,
		)
		stop()
		if checkReference {
			reference := MatchAnalysis.Companion_Default___.AnalyzeDeckMatchReference(
				a, b, dafny.IntOfInt(7), dafny.IntOfInt(20), cards, lookahead,
			)
			if !result.Equals(reference) {
				return fmt.Errorf("Exact match counts differ: forward %v, reference %v", result, reference)
			}
		}
		printMatch(stdout, result)
		return nil
	}

	deckSummary := make([]string, cardCount)
	for index, count := range counts {
		deckSummary[index] = fmt.Sprintf("%s: %d", cardOptions[index], count)
	}
	openingDrawCount := uint(7)
	if deckSize < openingDrawCount {
		openingDrawCount = deckSize
	}
	deck := deckCounts(counts)
	openingDraw := dafny.IntOfUint(openingDrawCount)
	distribution := DealAnalysis.Companion_Default___.AnalyzeAllPossibleDeals(deck, openingDraw, dafny.IntOfInt(20), cards, lookahead)
	probabilities := DealAnalysis.Companion_Default___.NormalizeOutcomeCounts(distribution)

	fmt.Fprintf(stdout, "Deck: %d cards across %d registered card types (%s)\n", deckSize, cardCount, strings.Join(deckSummary, ", "))
	fmt.Fprintf(stdout, "Opening draw: %s; opponent life: 20\n", openingDraw)
	fmt.Fprintf(stdout, "Complete deals processed: %s\n", distribution.Dtor_processed())
	finalTurn := deckSize - openingDrawCount + 1
	for turn := uint(1); turn <= finalTurn; turn++ {
		printBucket(stdout, probabilities, dafny.IntOfUint(turn), fmt.Sprintf("Turn %d", turn), false)
	}
	printBucket(stdout, probabilities, dafny.IntOfUint32(probabilities.Dtor_turnNumerators().Cardinality()), "Exhausted", true)
	return nil
}

// Go translation erases the one-field Deck wrapper to its sequence of counts.
func deckCounts(counts []uint) dafny.Sequence {
	values := make([]interface{}, len(counts))
	for index, count := range counts {
		values[index] = dafny.IntOfUint(count)
	}
	return dafny.SeqOf(values...)
}

// Report each seating and the equally weighted average using exact win counts.
func printMatch(stdout io.Writer, result MatchAnalysis.Matchup) {
	aStarts, bStarts := result.Dtor_aStarts(), result.Dtor_bStarts()
	total := aStarts.Dtor_a().Plus(aStarts.Dtor_b())
	fmt.Fprintf(stdout, "Complete deal pairs per seating: %s\n", total)
	fmt.Fprintf(stdout, "A on the play: A %s, B %s\n",
		formatPercentage(aStarts.Dtor_a(), total), formatPercentage(aStarts.Dtor_b(), total))
	fmt.Fprintf(stdout, "B on the play: A %s, B %s\n",
		formatPercentage(bStarts.Dtor_a(), total), formatPercentage(bStarts.Dtor_b(), total))
	both := total.Plus(total)
	fmt.Fprintf(stdout, "Average: A %s, B %s\n",
		formatPercentage(aStarts.Dtor_a().Plus(bStarts.Dtor_a()), both),
		formatPercentage(aStarts.Dtor_b().Plus(bStarts.Dtor_b()), both))
}

// Format the exact bucket probability to two decimal places.
func printBucket(stdout io.Writer, probabilities DealAnalysis.OutcomeProbabilities, bucket dafny.Int, label string, showZero bool) {
	probability := DealAnalysis.Companion_Default___.ProbabilityForBucket(probabilities, bucket)
	numerator := probability.Dtor_numerator()
	if !showZero && numerator.Sign() == 0 {
		return
	}
	fmt.Fprintf(stdout, "%s: %s\n", label, formatPercentage(numerator, probability.Dtor_denominator()))
}

// Round using exact integers and add precision for a nonzero ratio that displays as zero.
func formatPercentage(numerator, denominator dafny.Int) string {
	threshold := denominator.Plus(dafny.One).DivBy(dafny.IntOfInt(2))
	base := uint(100)
	for digits := 2; ; digits++ {
		scaled := numerator.Times(dafny.IntOfUint(100 * base))
		quotient := scaled.DivBy(denominator)
		if scaled.Modulo(denominator).Cmp(threshold) >= 0 {
			quotient = quotient.Plus(dafny.One)
		}
		units := quotient.Uint()
		if units > 0 || numerator.Sign() == 0 || digits == 6 {
			return fmt.Sprintf("%d.%0*d%%", units/base, digits, units%base)
		}
		base *= 10
	}
}

// Parse a nonnegative decimal count that fits in the native unsigned integer type.
func parseCount(value, option string) (uint, error) {
	count, err := strconv.ParseUint(strings.TrimPrefix(value, "+"), 10, strconv.IntSize)
	if err != nil {
		return 0, fmt.Errorf("%s must be a non-negative integer, got '%s'.", option, value)
	}
	return uint(count), nil
}

// List options from the card catalog and explain how to omit a card.
func printUsage(stderr io.Writer, cardOptions []string, matchMode bool) {
	arguments := make([]string, len(cardOptions))
	for index, option := range cardOptions {
		arguments[index] = fmt.Sprintf("[%s COUNT]", option)
	}
	command := "dafny-cli"
	if matchMode {
		command += " match [--progress] [--check-reference]"
	}
	fmt.Fprintf(stderr, "Usage: %s [--lookahead TURNS] %s\n", command, strings.Join(arguments, " "))
	if !matchMode {
		fmt.Fprintln(stderr, "Use dafny-cli match --help for two-deck options.")
	}
	fmt.Fprintln(stderr, "Omitted card counts default to 0.")
	fmt.Fprintf(stderr, "Lookahead defaults to %s future turns. Use 0 for the default card policy without forecasts.\n",
		Lookahead.Companion_Default___.DefaultHorizon())
}
