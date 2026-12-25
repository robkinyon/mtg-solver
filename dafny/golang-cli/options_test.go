package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"
	"time"

	"DealAnalysis"
	"MatchAnalysis"
	"MatchPlay"
	"Progress"
	"TurnEngine"
	"dafny"
)

// Run a command that must succeed quietly and return what it printed.
func output(t *testing.T, arguments ...string) string {
	t.Helper()
	var stdout, stderr bytes.Buffer
	if code := runCLI(arguments, &stdout, &stderr); code != 0 || stderr.Len() != 0 {
		t.Fatalf("args %q: exit %d, stderr %q", arguments, code, &stderr)
	}
	return stdout.String()
}

func decodeJSON(t *testing.T, text string) (result map[string]any) {
	t.Helper()
	if err := json.Unmarshal([]byte(text), &result); err != nil {
		t.Fatalf("%v: %q", err, text)
	}
	return
}

func TestRejectedOptions(t *testing.T) {
	deck := writeDeck(t, "8 Mountain\n")
	missing := filepath.Join(t.TempDir(), "missing")
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{[]string{"decklist"}, "Usage: dafny-cli decklist --deck FILE"},
		{[]string{"decklist", "--deck"}, "Usage: dafny-cli decklist"},
		{[]string{"decklist", "--deck", ""}, "Usage: dafny-cli decklist"},
		{[]string{"decklist", deck}, "use --deck."},
		{[]string{"decklist", "--deck", deck, deck}, "use --deck."},
		{[]string{"decklist", "--deck", deck, "--deck", deck}, "Usage: dafny-cli decklist"},
		{[]string{"decklist", "--deck", missing}, "read deck file"},
		{[]string{"--deck", missing}, "read deck file"},
		{[]string{"--deck", t.TempDir()}, "read deck file"},
		{[]string{"--deck", writeDeck(t, "1 Mountain () 183\n")}, "unsupported card"},
		{[]string{deck}, "use --deck."},
		{[]string{}, "--deck is required."},
		{[]string{"match", deck, deck}, "use --deck-a and --deck-b."},
		{[]string{"match", "--deck-a", deck}, "--deck-b is required."},
		{[]string{"match", "--deck", deck}, "Unknown option '--deck'"},
		{[]string{"--deck-a", deck}, "Unknown option '--deck-a'"},
		{[]string{"--json", "--json"}, "'--json' was specified more than once"},
		{[]string{"--check-reference", "--check-reference"}, "'--check-reference' was specified more than once"},
		{[]string{"--strategy"}, "--strategy requires one file"},
		{[]string{"--strategy", "", "--deck", deck}, "--strategy requires one file"},
		{[]string{"--strategy", deck, "--strategy", deck}, "--strategy requires one file"},
		{[]string{"--strategy", missing, "--deck", deck}, "missing"},
		{[]string{"--strategy-a", deck, "--deck", deck}, "Unknown option '--strategy-a'"},
		{[]string{"match", "--strategy-b"}, "--strategy-b requires one file"},
		{[]string{"match", "--strategy-a", missing, "--deck-a", deck, "--deck-b", deck}, "missing"},
		{[]string{"experiment-match", "--method", "joint", "--value", "101", "--seed", "1", "--deck-a", deck, "--deck-b", deck}, "requires a valid --method"},
		{[]string{"experiment-match", "joint", "1", "1"}, "requires a valid --method"},
	} {
		var stdout, stderr bytes.Buffer
		code := runCLI(test.args, &stdout, &stderr)
		if code != 2 || stdout.Len() != 0 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("args %q: exit %d, stdout %q, stderr %q, want %q", test.args, code, &stdout, &stderr, test.diagnostic)
		}
	}
}

func TestMissingCardCatalog(t *testing.T) {
	t.Setenv("MTG_CARD_CATALOG", filepath.Join(t.TempDir(), "absent.tsv"))
	var stdout, stderr bytes.Buffer
	deck := writeDeck(t, "1 Mountain\n")
	for _, args := range [][]string{{"--deck", deck}, {"decklist", "--deck", deck}} {
		stderr.Reset()
		if code := runCLI(args, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), "absent.tsv") {
			t.Errorf("%q: exit %d, stderr %q", args, code, &stderr)
		}
	}
}

// A mill is dealt after its turn, so no card may read the graveyard before then.
func TestMillCannotMixWithGraveyardReturns(t *testing.T) {
	t.Setenv("MTG_CARD_CATALOG", "../tests/fixtures/catalogs/abilities.tsv")
	var stdout, stderr bytes.Buffer
	deck := writeDeck(t, "1 Test Grinder\n1 Test Revenant\n")
	if code := runCLI([]string{"--deck", deck}, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), "cannot mix milling") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
}

func TestSubcommandHelp(t *testing.T) {
	for _, test := range []struct {
		args []string
		want string
	}{
		{[]string{"match", "--help"}, "--deck-a FILE --deck-b FILE"},
		{[]string{"match", "-h"}, "--deck-a FILE --deck-b FILE"},
		{[]string{"montecarlo", "--help"}, "--errorbar POINTS --confidence PERCENT --deck-a FILE --deck-b FILE"},
		{[]string{"montecarlo", "-h"}, "Usage: dafny-cli montecarlo"},
		{[]string{"decklist", "--help"}, "Usage: dafny-cli decklist --deck FILE"},
		{[]string{"decklist", "-h"}, "Usage: dafny-cli decklist --deck FILE"},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 0 || stdout.Len() != 0 || !strings.Contains(stderr.String(), test.want) {
			t.Errorf("args %q: exit %d, stdout %q, stderr %q", test.args, code, &stdout, &stderr)
		}
	}
}

type closedPipe struct{}

func (closedPipe) Write([]byte) (int, error) { return 0, errors.New("closed pipe") }

func TestDecklistNormalizesNamesAndReportsWriteFailures(t *testing.T) {
	deck := writeDeck(t, "\uFEFFDeck\n\n2  jackal   PUP (TMP) 183\n1 Mountain\n0 Forest\n3 Mountain\nSideboard\n15 Mountain\n")
	got := output(t, "decklist", "--deck", deck)
	lines := strings.Split(strings.TrimSpace(got), "\n")
	if len(lines) != 2 || !strings.Contains(got, "4 Mountain\n") || !strings.Contains(got, "2 Jackal Pup\n") {
		t.Errorf("decklist = %q", got)
	}
	var stderr bytes.Buffer
	if code := runCLI([]string{"decklist", "--deck", deck}, closedPipe{}, &stderr); code != 2 || !strings.Contains(stderr.String(), "closed pipe") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
}

// The exact counts agree with the reports, the reference solvers, and each other.
func TestJSONAndReferenceChecks(t *testing.T) {
	pups := writeDeck(t, "4 Mountain\n4 Jackal Pup\n")
	goldfish := decodeJSON(t, output(t, "--json", "--check-reference", "--deck", pups))
	if !reflect.DeepEqual(goldfish, decodeJSON(t, output(t, "--json", "--deck", pups))) {
		t.Errorf("--check-reference changed the counts: %v", goldfish)
	}
	total := 0
	for _, turns := range goldfish["turns"].([]any) {
		count, _ := strconv.Atoi(turns.(string))
		total += count
	}
	exhausted, _ := strconv.Atoi(goldfish["exhausted"].(string))
	if deals := strconv.Itoa(total + exhausted); deals != goldfish["deals"] {
		t.Errorf("buckets sum to %s, deals %v", deals, goldfish["deals"])
	}
	match := decodeJSON(t, output(t, "match", "--json", "--check-reference", "--lookahead", "0", "--deck-a", pups, "--deck-b", pups))
	for _, seating := range []string{"a_on_play", "b_on_play"} {
		wins := match[seating].(map[string]any)
		a, _ := strconv.Atoi(wins["a_wins"].(string))
		b, _ := strconv.Atoi(wins["b_wins"].(string))
		if strconv.Itoa(a+b) != match["deals_per_seating"] {
			t.Errorf("%s wins %v do not cover %v deals", seating, wins, match["deals_per_seating"])
		}
	}
}

// A reference solver that disagrees must fail the run without printing a report.
func TestReferenceMismatchFails(t *testing.T) {
	defer func() {
		matchReference = MatchAnalysis.Companion_Default___.AnalyzeDeckMatchReference
		goldfishReference = DealAnalysis.Companion_Default___.AnalyzeAllPossibleDealsReference
	}()
	matchReference = func(_, _ dafny.Sequence, _, _ dafny.Int, _ dafny.Sequence, _ MatchPlay.Seats) MatchAnalysis.Matchup {
		none := MatchAnalysis.Companion_MatchWins_.Create_MatchWins_(dafny.Zero, dafny.Zero)
		return MatchAnalysis.Companion_Matchup_.Create_Matchup_(none, none)
	}
	goldfishReference = func(_ dafny.Sequence, _, _ dafny.Int, _ dafny.Sequence, _ TurnEngine.Strategy, _ dafny.Int) DealAnalysis.OutcomeCounts {
		return DealAnalysis.Companion_OutcomeCounts_.Create_OutcomeCounts_(dafny.SeqOf(), dafny.Zero, dafny.Zero)
	}
	deck := writeDeck(t, "8 Mountain\n")
	for _, args := range [][]string{{"--check-reference", "--deck", deck}, {"match", "--check-reference", "--deck-a", deck, "--deck-b", deck}} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(args, &stdout, &stderr); code != 2 || stdout.Len() != 0 || !strings.Contains(stderr.String(), "counts differ") {
			t.Errorf("args %q: exit %d, stdout %q, stderr %q", args, code, &stdout, &stderr)
		}
	}
}

func TestStrategyCommand(t *testing.T) {
	for _, test := range []struct {
		arguments []string
		status    int
		output    string
	}{
		{[]string{"strategy"}, 0, "Attacks with every creature that can."},
		{[]string{"strategy", "--help"}, 0, "Usage: dafny-cli strategy [--strategy FILE]"},
		{[]string{"strategy", "a", "b"}, 2, "Unexpected argument 'a'. Name deck and strategy files with options: use --strategy."},
		{[]string{"strategy", "--other"}, 2, "Usage: dafny-cli strategy [--strategy FILE]"},
		{[]string{"strategy", "--strategy", "absent.toml"}, 2, "absent.toml"},
	} {
		var output strings.Builder
		if status := runCLI(test.arguments, &output, &output); status != test.status || !strings.Contains(output.String(), test.output) {
			t.Errorf("%v: status %d, output %q", test.arguments, status, output.String())
		}
	}
}

func TestStrategyFromEnvironment(t *testing.T) {
	t.Setenv("MTG_STRATEGY", filepath.Join(t.TempDir(), "absent.toml"))
	var stdout, stderr bytes.Buffer
	if code := runCLI([]string{"--deck", writeDeck(t, "8 Mountain\n")}, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), "absent.toml") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
}

func TestProgressOnlyOnRequestOrTerminal(t *testing.T) {
	null, err := os.Open(os.DevNull)
	if err != nil {
		t.Fatal(err)
	}
	defer null.Close()
	file, err := os.Create(filepath.Join(t.TempDir(), "log"))
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	// A character device counts as a terminal; a file, a buffer, or a closed handle does not.
	for name, test := range map[string]struct {
		writer io.Writer
		want   bool
	}{"device": {null, true}, "file": {file, false}, "buffer": {&bytes.Buffer{}, false}, "nil": {(*os.File)(nil), false}} {
		if got := terminalOutput(test.writer); got != test.want {
			t.Errorf("%s: terminalOutput = %v", name, got)
		}
	}
	if reporter, stop := startProgress(&bytes.Buffer{}, false, true); reporter != nil {
		t.Error("disabled progress must not report")
	} else {
		stop()
	}
}

type lines chan string

func (l lines) Write(text []byte) (int, error) {
	select {
	case l <- string(text):
	default:
	}
	return len(text), nil
}

// A silent layer still produces heartbeats, before and after its first report.
func TestProgressHeartbeat(t *testing.T) {
	defer func(interval time.Duration) { heartbeat = interval }(heartbeat)
	heartbeat = time.Millisecond
	written := make(lines)
	reporter, stop := startProgress(written, true, false)
	defer stop()
	if got := <-written; !strings.HasPrefix(got, "Goldfish progress: preparing opening hands") {
		t.Errorf("before any report: %q", got)
	}
	reporter.Start(dafny.IntOfInt(10))
	reporter.Credit(dafny.IntOfInt(5))
	reporter.Report(Progress.Companion_Seating_.Create_SingleDeck_(), dafny.One, dafny.Zero, dafny.IntOfInt(3))
	deadline := time.After(10 * time.Second)
	for {
		select {
		case got := <-written:
			if strings.Contains(got, "turn 1, 0/3 states, 50.00% of weighted deals") {
				return
			}
		case <-deadline:
			t.Fatal("no heartbeat for the layer")
		}
	}
}

func TestProgressNamesTheSeating(t *testing.T) {
	for seating, want := range map[*Progress.Seating]string{
		ptr(Progress.Companion_Seating_.Create_SingleDeck_()): "progress: turn 1",
		ptr(Progress.Companion_Seating_.Create_AOnPlay_()):    "progress: A on the play, turn 1",
		ptr(Progress.Companion_Seating_.Create_BOnPlay_()):    "progress: B on the play, turn 1",
	} {
		var stderr bytes.Buffer
		update := progressUpdate{seating: *seating, turn: dafny.One, completed: dafny.Zero, states: dafny.One,
			deals: dafny.Zero, totalDeals: dafny.One}
		printProgress(&stderr, &update, time.Now(), time.Now(), "Match")
		if !strings.Contains(stderr.String(), want) {
			t.Errorf("got %q, want %q", &stderr, want)
		}
	}
	if got := (&progressReporter{}).String(); got != "analysis progress" {
		t.Errorf("String() = %q", got)
	}
}

func ptr[T any](value T) *T { return &value }

// In a mirror match, moving one player's strategy to the other seat swaps the results.
func TestSeatStrategies(t *testing.T) {
	deck := writeDeck(t, "4 Mountain\n12 Jackal Pup\n")
	passive := dataFile(t, `block = "never"`)
	average := func(option string) []string {
		var stdout, stderr strings.Builder
		if code := runCLI([]string{"match", "--lookahead", "0", option, passive, "--deck-a", deck, "--deck-b", deck}, &stdout, &stderr); code != 0 {
			t.Fatalf("%s: exit %d, stderr %q", option, code, stderr.String())
		}
		lines := strings.Split(strings.TrimSpace(stdout.String()), "\n")
		return strings.Fields(strings.ReplaceAll(lines[len(lines)-1], ",", ""))
	}
	a, b := average("--strategy-a"), average("--strategy-b")
	if a[2] != b[4] || a[4] != b[2] || a[2] == a[4] {
		t.Errorf("seats not mirrored: %q and %q", a, b)
	}
}
