package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"slices"
	"strconv"
	"strings"

	"CardCatalog"
	"DealAnalysis"
	"Lookahead"
	"Mana"
	"MatchAnalysis"
	"MatchPlay"
	"NativeMap"
	"TurnEngine"
	"dafny"
)

// The depth-first solvers behind --check-reference. Tests replace them to force a mismatch.
var (
	matchReference    = MatchAnalysis.Companion_Default___.AnalyzeDeckMatchReference
	goldfishReference = DealAnalysis.Companion_Default___.AnalyzeAllPossibleDealsReference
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

// Read decklists, call the generated Dafny solver, and report each outcome bucket.
func run(arguments []string, stdout, stderr io.Writer) error {
	if len(arguments) > 0 && arguments[0] == "strategy" {
		return showStrategy(arguments[1:], stdout, stderr)
	}
	if len(arguments) > 0 && arguments[0] == "decklist" {
		const usage = "Usage: dafny-cli decklist --deck FILE"
		if len(arguments) == 2 && (arguments[1] == "--help" || arguments[1] == "-h") {
			fmt.Fprintln(stderr, usage)
			return nil
		}
		path, err := fileArgument(arguments[1:], "--deck", usage)
		if err != nil {
			return err
		}
		if path == "" {
			return fmt.Errorf(usage)
		}
		deck := readDeckList(path)
		definitions, err := loadDefinitions(deck)
		if err != nil {
			return err
		}
		cardNames := definitionNames(definitions)
		counts, err := deck.counts(cardNames)
		if err != nil {
			return err
		}
		for index, count := range counts {
			if count > 0 {
				if _, err := fmt.Fprintf(stdout, "%d %s\n", count, cardNames[index]); err != nil {
					return err
				}
			}
		}
		return nil
	}
	var err error
	experimentMethod := ""
	var experimentValue int
	var experimentSeed int64
	if len(arguments) > 0 && arguments[0] == "experiment-match" {
		experimentMethod, experimentValue, experimentSeed, arguments, err = parseExperiment(arguments)
		if err != nil {
			return err
		}
	}
	command := ""
	if len(arguments) > 0 && (arguments[0] == "match" || arguments[0] == "montecarlo") {
		command, arguments = arguments[0], arguments[1:]
	}
	sampled := command == "montecarlo"
	// Sampling takes one deck or two, as its deck options say.
	matchMode := command == "match" || sampled && !slices.Contains(arguments, "--deck")
	seats, deckOptions := 1, []string{"--deck"}
	if matchMode {
		seats, deckOptions = 2, []string{"--deck-a", "--deck-b"}
	}
	if len(arguments) == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
		printUsage(stderr, command)
		return nil
	}
	memory, err := guardMemory()
	if err != nil {
		return err
	}
	lookahead, lookaheadSpecified := Lookahead.Companion_Default___.DefaultHorizon(), false
	progressRequested, checkReference, jsonOutput := false, false, false
	paths, maxStates := map[string]string{}, ""
	var errorBar, confidence, seed, bestOf string
	var shards shardOptions
	for index := 0; index < len(arguments); {
		option := arguments[index]
		if !strings.HasPrefix(option, "-") {
			return unexpectedArgument(option, strings.Join(deckOptions, " and "))
		}
		if option == "--progress" || option == "--check-reference" && !sampled || option == "--json" {
			if (option == "--progress" && progressRequested) || (option == "--check-reference" && checkReference) || (option == "--json" && jsonOutput) {
				return fmt.Errorf("Option '%s' was specified more than once.", option)
			}
			switch option {
			case "--progress":
				progressRequested = true
			case "--check-reference":
				checkReference = true
			case "--json":
				jsonOutput = true
			}
			index++
			continue
		}
		if option == "--strategy" || slices.Contains(deckOptions, option) ||
			matchMode && (option == "--strategy-a" || option == "--strategy-b") ||
			sampled && matchMode && (option == "--compare-deck" || option == "--compare-strategy" ||
				slices.Contains(sideboardOptions, option)) {
			if paths[option] != "" || index+1 == len(arguments) || arguments[index+1] == "" {
				return fmt.Errorf("%s requires one file", option)
			}
			paths[option] = arguments[index+1]
			index += 2
			continue
		}
		if option == "--max-states" && !sampled {
			if maxStates != "" || index+1 == len(arguments) || arguments[index+1] == "" {
				return fmt.Errorf("--max-states requires one count")
			}
			maxStates = arguments[index+1]
			index += 2
			continue
		}
		if option == "--plan" && sampled {
			shards.plan = true
			index++
			continue
		}
		if option == "--merge" && sampled {
			if index+1 == len(arguments) || arguments[index+1] == "" {
				return fmt.Errorf("--merge requires one file")
			}
			shards.merge = append(shards.merge, arguments[index+1])
			index += 2
			continue
		}
		if target := map[string]*string{"--errorbar": &errorBar, "--confidence": &confidence, "--seed": &seed,
			"--from-game": &shards.from, "--games": &shards.games, "--best-of": &bestOf}[option]; target != nil &&
			sampled && (matchMode || option != "--best-of") {
			if *target != "" || index+1 == len(arguments) || arguments[index+1] == "" {
				return fmt.Errorf("%s requires one value", option)
			}
			*target = arguments[index+1]
			index += 2
			continue
		}
		if option != "--lookahead" {
			printUsage(stderr, command)
			return fmt.Errorf("Unknown option '%s'.", option)
		}
		if lookaheadSpecified {
			return fmt.Errorf("Option '%s' was specified more than once.", option)
		}
		if index+1 == len(arguments) {
			return fmt.Errorf("Option '%s' requires a count.", option)
		}
		count, err := parseCount(arguments[index+1], option)
		if err != nil {
			return err
		}
		lookahead, lookaheadSpecified = dafny.IntOfUint(count), true
		index += 2
	}
	for _, option := range deckOptions {
		if paths[option] == "" {
			return fmt.Errorf("%s is required.", option)
		}
	}
	var sample *sampling
	if sampled {
		if errorBar == "" || confidence == "" {
			return fmt.Errorf("montecarlo requires --errorbar and --confidence.")
		}
		parsed, err := parseSampling(errorBar, confidence, seed)
		if err != nil {
			return err
		}
		if err := shards.check(seed); err != nil {
			return err
		}
		sample = &parsed
	}
	// A match of several games samples the sideboarded pairing in two more seats.
	games, err := matchLength(bestOf, paths)
	if err != nil {
		return err
	}
	if games > 0 {
		for _, seat := range []string{"a", "b"} {
			option := "--sideboarded-deck-" + seat
			if paths[option] == "" {
				option = "--deck-" + seat
			}
			seats, deckOptions = seats+1, append(deckOptions, option)
		}
	}
	// A comparison's variant of deck A takes a third seat of counts.
	compared := paths["--compare-deck"] != "" || paths["--compare-strategy"] != ""
	if compared {
		option := "--compare-deck"
		if paths[option] == "" {
			option = "--deck-a"
		}
		seats, deckOptions = seats+1, append(deckOptions, option)
	}
	decks := make([]deckList, seats)
	for seat, option := range deckOptions {
		decks[seat] = readDeckList(paths[option])
	}
	definitions, err := loadDefinitions(decks...)
	if err != nil {
		return err
	}
	cardNames := definitionNames(definitions)
	cardCount := len(cardNames)
	counts := make([]uint, seats*cardCount)
	for seat, deck := range decks {
		loaded, err := deck.counts(cardNames)
		if err != nil {
			return err
		}
		copy(counts[seat*len(cardNames):], loaded)
	}
	for seat, option := range deckOptions {
		if strings.HasPrefix(option, "--sideboarded") {
			if err := decks[seat-2].checkSideboarded(decks[seat]); err != nil {
				return err
			}
		}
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

	// Only the cards present in at least one deck need coordinates in the game state.
	var activeDefinitions []interface{}
	activeCounts := make([][]uint, seats)
	for i := 0; i < cardCount; i++ {
		used := false
		for seat := 0; seat < seats; seat++ {
			used = used || counts[seat*cardCount+i] > 0
		}
		if !used {
			continue
		}
		activeDefinitions = append(activeDefinitions, definitions.Select(uint32(i)))
		for seat := 0; seat < seats; seat++ {
			activeCounts[seat] = append(activeCounts[seat], counts[seat*cardCount+i])
		}
	}
	// A mill is dealt after the turn it happens in, so nothing may read the graveyard before then.
	for seat := 0; seat < seats; seat++ {
		mills, returns := false, false
		for i := 0; i < cardCount; i++ {
			if counts[seat*cardCount+i] > 0 {
				traits := definitions.Select(uint32(i)).(CardCatalog.CardDefinition).Dtor_traits()
				mills = mills || traits.Dtor_mill().Sign() > 0
				returns = returns || traits.Dtor_returnCreature().Sign() > 0 || traits.Dtor_returnPermanent().Sign() > 0 ||
					traits.Dtor_returnInstant().Sign() > 0 || traits.Dtor_returnAny().Sign() > 0 ||
					traits.Dtor_recur().Dtor_generic().Sign() > 0 || !traits.Dtor_recur().Dtor_colored().Equals(Mana.Companion_Default___.EmptyMana()) ||
					traits.Dtor_reanimate().Dtor_generic().Sign() > 0 || !traits.Dtor_reanimate().Dtor_colored().Equals(Mana.Companion_Default___.EmptyMana())
			}
		}
		if mills && returns {
			return fmt.Errorf("A deck cannot mix milling with returning cards from the graveyard.")
		}
	}
	budget, err := stateBudget(maxStates, memory)
	if err != nil {
		return err
	}
	policy, err := loadStrategy(paths["--strategy"])
	if err != nil {
		return err
	}
	// A seat's own file replaces the shared one for that player.
	var players, variant, sideboarded MatchPlay.Seats
	if matchMode {
		policies := []TurnEngine.Strategy{policy, policy}
		for seat, option := range []string{"--strategy-a", "--strategy-b"} {
			if path := paths[option]; path != "" {
				if policies[seat], err = loadStrategy(path); err != nil {
					return err
				}
			}
		}
		players = MatchPlay.Companion_Seats_.Create_Seats_(policies[0], policies[1], dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf())
		later := slices.Clone(policies)
		for seat, option := range []string{"--sideboarded-strategy-a", "--sideboarded-strategy-b"} {
			if path := paths[option]; path != "" {
				if later[seat], err = loadStrategy(path); err != nil {
					return err
				}
			}
		}
		sideboarded = MatchPlay.Companion_Seats_.Create_Seats_(later[0], later[1], dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf())
		if path := paths["--compare-strategy"]; path != "" {
			if policies[0], err = loadStrategy(path); err != nil {
				return err
			}
		}
		variant = MatchPlay.Companion_Seats_.Create_Seats_(policies[0], policies[1], dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf(), dafny.SeqOf())
		if lookaheadSpecified {
			players = MatchPlay.Companion_Default___.WithLookahead(players, lookahead)
			variant = MatchPlay.Companion_Default___.WithLookahead(variant, lookahead)
			sideboarded = MatchPlay.Companion_Default___.WithLookahead(sideboarded, lookahead)
		}
	}
	if !lookaheadSpecified {
		lookahead = policy.Dtor_lookahead()
	}
	cards := CardCatalog.Companion_Default___.BuildCatalog(dafny.SeqOf(activeDefinitions...))
	if experimentMethod != "" {
		return experimentMatch(stdout, deckCounts(activeCounts[0]), deckCounts(activeCounts[1]), cards, players, experimentMethod, experimentValue, experimentSeed)
	}
	if sample != nil {
		var sampledRun job
		switch {
		case games > 0:
			sampledRun = bestOfJob(*sample, games,
				pairing{deckCounts(activeCounts[0]), deckCounts(activeCounts[1]), players},
				pairing{deckCounts(activeCounts[2]), deckCounts(activeCounts[3]), sideboarded}, cards)
		case compared:
			sampledRun = comparisonJob(*sample, comparison{deckCounts(activeCounts[0]), deckCounts(activeCounts[2]),
				deckCounts(activeCounts[1]), cards, players, variant})
		case matchMode:
			sampledRun = matchJob(*sample, deckCounts(activeCounts[0]), deckCounts(activeCounts[1]), cards, players)
		default:
			sampledRun = goldfishJob(*sample, deckCounts(activeCounts[0]), cards, policy, lookahead,
				int(deckSize-min(7, deckSize))+1, int(deckSize)+2)
		}
		r := newRunner(stderr, progressRequested || terminalOutput(stderr))
		if !shards.requested() {
			return sampledRun.run(r, stdout, jsonOutput)
		}
		identity, err := shardIdentity(sampledRun, *sample, cardNames, counts)
		if err != nil {
			return err
		}
		return shards.run(sampledRun, identity, r, stdout, jsonOutput)
	}
	NativeMap.Expect(7, activeCounts...)
	reporter, stop := startProgress(stderr, progressRequested || terminalOutput(stderr), matchMode)
	if matchMode {
		a, b := deckCounts(activeCounts[0]), deckCounts(activeCounts[1])
		result, aUnknown, bUnknown := MatchAnalysis.Companion_Default___.AnalyzeDeckMatchWithProgress(
			a, b,
			dafny.IntOfInt(7), dafny.IntOfInt(20), cards, players, budget, reporter,
		)
		stop()
		var verified error
		if checkReference {
			reference := matchReference(
				a, b, dafny.IntOfInt(7), dafny.IntOfInt(20), cards, players,
			)
			verified = checkMatch(result, aUnknown, bUnknown, reference)
		}
		return reportMatch(stdout, verified, result, aUnknown, bUnknown, budget, jsonOutput)
	}

	deckSummary := make([]string, 0, len(activeDefinitions))
	for index, count := range counts {
		if count > 0 {
			deckSummary = append(deckSummary, fmt.Sprintf("%s: %d", cardNames[index], count))
		}
	}
	openingDrawCount := uint(7)
	if deckSize < openingDrawCount {
		openingDrawCount = deckSize
	}
	deck := deckCounts(activeCounts[0])
	openingDraw := dafny.IntOfUint(openingDrawCount)
	distribution, unknown := DealAnalysis.Companion_Default___.AnalyzeAllPossibleDealsWithProgress(deck, openingDraw, dafny.IntOfInt(20), cards, policy, lookahead, budget, reporter)
	stop()
	var verified error
	if checkReference {
		reference := goldfishReference(deck, openingDraw, dafny.IntOfInt(20), cards, policy, lookahead)
		verified = checkGoldfish(distribution, unknown, reference)
	}
	header := fmt.Sprintf("Deck: %d cards across %d card types (%s)\nOpening draw: %s; opponent life: 20\n",
		deckSize, len(activeDefinitions), strings.Join(deckSummary, ", "), openingDraw)
	return reportGoldfish(stdout, verified, header, distribution, unknown, budget, jsonOutput, deckSize-openingDrawCount+1)
}

// Print what the strategy in a file, or the default one, tells a player to do.
func showStrategy(arguments []string, stdout, stderr io.Writer) error {
	const usage = "Usage: dafny-cli strategy [--strategy FILE]"
	if len(arguments) == 1 && (arguments[0] == "--help" || arguments[0] == "-h") {
		fmt.Fprintln(stderr, usage)
		return nil
	}
	path, err := fileArgument(arguments, "--strategy", usage)
	if err != nil {
		return err
	}
	policy, err := loadStrategy(path)
	if err != nil {
		return err
	}
	_, err = io.WriteString(stdout, describeStrategy(policy))
	return err
}

// Read a subcommand's only argument, a named file, which may be absent.
func fileArgument(arguments []string, option, usage string) (path string, err error) {
	if len(arguments) >= 2 && arguments[0] == option {
		path, arguments = arguments[1], arguments[2:]
		if path == "" {
			return "", errors.New(usage)
		}
	}
	if len(arguments) == 0 {
		return path, nil
	}
	if !strings.HasPrefix(arguments[0], "-") {
		return "", unexpectedArgument(arguments[0], option)
	}
	return "", errors.New(usage)
}

// Files are always named, so a bare argument is a mistake.
func unexpectedArgument(argument, options string) error {
	return fmt.Errorf("Unexpected argument '%s'. Name deck and strategy files with options: use %s.", argument, options)
}

// Print the goldfish report, unless its comparison with the reference failed.
func reportGoldfish(stdout io.Writer, verified error, header string, distribution DealAnalysis.OutcomeCounts,
	unknown, budget dafny.Int, jsonOutput bool, finalTurn uint) error {
	if verified != nil {
		return verified
	}
	total := distribution.Dtor_processed().Plus(unknown)
	if jsonOutput {
		turns := make([]string, distribution.Dtor_turnCounts().Cardinality())
		for i := range turns {
			turns[i] = distribution.Dtor_turnCounts().Select(uint32(i)).(dafny.Int).String()
		}
		report := map[string]interface{}{"deals": total.String(), "turns": turns, "exhausted": distribution.Dtor_exhausted().String()}
		if unknown.Sign() != 0 {
			report["unknown"] = unknown.String()
		}
		return json.NewEncoder(stdout).Encode(report)
	}
	fmt.Fprint(stdout, header)
	fmt.Fprintf(stdout, "Complete deals processed: %s\n", formatDealCount(total))
	if unknown.Sign() != 0 {
		printGoldfishBounds(stdout, distribution, unknown, budget, finalTurn)
		return nil
	}
	probabilities := DealAnalysis.Companion_Default___.NormalizeOutcomeCounts(distribution)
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

// Display the first three significant decimal digits without losing precision in a float conversion.
func formatDealCount(count dafny.Int) string {
	digits := count.String()
	exponent := len(digits) - 1
	digits += "00"
	return fmt.Sprintf("%s.%se+%d", digits[:1], digits[1:3], exponent)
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

// Stop with a message and a status of its own when the memory limit cannot be met.
var outOfMemory = func(message string) {
	fmt.Fprintln(os.Stderr, message)
	os.Exit(3)
}

// MTG_MAX_RAM, set by resource_limits.py, limits resident memory in bytes.
// Zero, or no value, leaves it unlimited.
func guardMemory() (uint, error) {
	value := os.Getenv("MTG_MAX_RAM")
	if value == "" {
		return 0, nil
	}
	limit, err := parseCount(value, "MTG_MAX_RAM")
	if limit > 0 {
		NativeMap.Guard(uint64(limit), outOfMemory)
	}
	return limit, err
}

// Parse a nonnegative decimal count that fits in the native unsigned integer type.
func parseCount(value, option string) (uint, error) {
	count, err := strconv.ParseUint(strings.TrimPrefix(value, "+"), 10, strconv.IntSize)
	if err != nil {
		return 0, fmt.Errorf("%s must be a non-negative integer, got '%s'.", option, value)
	}
	return uint(count), nil
}

// Describe the required decklists and analysis options.
func printUsage(stderr io.Writer, command string) {
	switch command {
	case "match":
		fmt.Fprintln(stderr, "Usage: dafny-cli match [--progress] [--check-reference] [--json] [--strategy FILE] [--strategy-a FILE] [--strategy-b FILE] [--lookahead TURNS] [--max-states COUNT] --deck-a FILE --deck-b FILE")
		fmt.Fprintln(stderr, "Use dafny-cli montecarlo --help to estimate by sampling instead.")
	case "montecarlo":
		fmt.Fprintln(stderr, "Usage: dafny-cli montecarlo [--progress] [--json] [--seed N] [--strategy FILE] [--lookahead TURNS] --errorbar POINTS --confidence PERCENT --deck FILE")
		fmt.Fprintln(stderr, "       dafny-cli montecarlo [--progress] [--json] [--seed N] [--strategy FILE] [--strategy-a FILE] [--strategy-b FILE] [--compare-deck FILE] [--compare-strategy FILE] [--lookahead TURNS] --errorbar POINTS --confidence PERCENT --deck-a FILE --deck-b FILE")
		fmt.Fprintln(stderr, "       dafny-cli montecarlo --best-of GAMES [--sideboarded-deck-a FILE] [--sideboarded-deck-b FILE] [--sideboarded-strategy-a FILE] [--sideboarded-strategy-b FILE] [OPTIONS] --errorbar POINTS --confidence PERCENT --deck-a FILE --deck-b FILE")
		fmt.Fprintln(stderr, "--compare-deck or --compare-strategy changes deck A, and reports the difference in its win rate.")
		fmt.Fprintln(stderr, "--best-of 3, 5, 7 or 9 also reports the chance of winning a match. Games after the first use --sideboarded-deck-a, --sideboarded-deck-b, --sideboarded-strategy-a and --sideboarded-strategy-b, where given.")
		fmt.Fprintln(stderr, "To split a run across machines, with --seed N: --plan lists the games still to play, --from-game N --games COUNT plays some and prints their counts, and --merge FILE (repeated) combines them.")
	default:
		fmt.Fprintln(stderr, "Usage: dafny-cli [--progress] [--check-reference] [--json] [--strategy FILE] [--lookahead TURNS] [--max-states COUNT] --deck FILE")
		fmt.Fprintln(stderr, "Use dafny-cli match --help for two-deck options.")
		fmt.Fprintln(stderr, "Use dafny-cli montecarlo --help to estimate by sampling.")
		fmt.Fprintln(stderr, "Use dafny-cli decklist --deck FILE to validate and normalize a decklist.")
		fmt.Fprintln(stderr, "Use dafny-cli strategy [--strategy FILE] to read a strategy in plain language.")
	}
	fmt.Fprintf(stderr, "Lookahead defaults to %s future turns. Use 0 for the default card policy without forecasts.\n",
		Lookahead.Companion_Default___.DefaultHorizon())
}

func definitionNames(definitions dafny.Sequence) []string {
	names := make([]string, definitions.Cardinality())
	for index := range names {
		names[index] = definitions.Select(uint32(index)).(CardCatalog.CardDefinition).Dtor_name().VerbatimString(false)
	}
	return names
}
