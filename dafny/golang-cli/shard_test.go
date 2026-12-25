package main

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
)

// Write a file into its own directory and return its path.
func shardFile(t *testing.T, text string) string {
	t.Helper()
	path := filepath.Join(t.TempDir(), "shard")
	if err := os.WriteFile(path, []byte(text), 0o600); err != nil {
		t.Fatal(err)
	}
	return path
}

// Splitting every stage of a run into ranges, merged in any order, reports
// exactly what one run does.
func TestMergedShardsReportWhatOneRunDoes(t *testing.T) {
	a := writeDeck(t, "3 Black Lotus\n9 Jackal Pup\n")
	b := writeDeck(t, "3 Black Lotus\n9 Lightning Bolt\n")
	other := writeDeck(t, "3 Black Lotus\n5 Jackal Pup\n4 Mogg Flunkies\n")
	settings := []string{"montecarlo", "--errorbar", "20", "--confidence", "95", "--seed", "11", "--lookahead", "0"}
	for name, decks := range map[string][]string{
		"match":    {"--deck-a", a, "--deck-b", b},
		"goldfish": {"--deck", a},
		"paired":   {"--deck-a", a, "--deck-b", b, "--compare-deck", other},
		"json":     {"--deck-a", a, "--deck-b", b, "--json"},
		"best of":  {"--deck-a", a, "--deck-b", b, "--best-of", "3", "--sideboarded-deck-a", a},
	} {
		t.Run(name, func(t *testing.T) {
			run := append(append([]string{}, settings...), decks...)
			want, _ := sampled(t, run...)
			var files []string
			for {
				merged := append([]string{}, run...)
				for _, file := range files {
					merged = append(merged, "--merge", file)
				}
				plan, _ := sampled(t, append(merged, "--plan")...)
				if plan == "" {
					if got, _ := sampled(t, merged...); got != want {
						t.Fatalf("merged %q, one run %q", got, want)
					}
					return
				}
				var from, games int
				if _, err := fmt.Sscanf(plan, "from %d games %d\n", &from, &games); err != nil {
					t.Fatal(err)
				}
				// The later part first.
				for _, part := range [][2]int{{from + games/3, games - games/3}, {from, games / 3}} {
					text, _ := sampled(t, append(append([]string{}, run...),
						"--from-game", strconv.Itoa(part[0]), "--games", strconv.Itoa(part[1]))...)
					files = append(files, shardFile(t, text))
				}
			}
		})
	}
}

// A run of two stages of ten games, the second starting after the first.
var twoStages = job{width: 1, stages: 2, stage: func(done [][]int) (int, int, string) {
	return 10 * len(done), 10, ""
}}

func TestShardsMustTileTheRun(t *testing.T) {
	part := func(from, to int) shard { return shard{fmt.Sprintf("%d-%d", from, to), from, to, []int{to - from}} }
	for _, test := range []struct {
		shards  []shard
		done    string
		missing string
		err     string
	}{
		{[]shard{part(10, 20), part(4, 10), part(0, 4)}, "[[10] [10]]", "[]", ""},
		{[]shard{part(2, 5)}, "[]", "[{0 2} {5 10}]", ""},
		{[]shard{part(0, 10)}, "[[10]]", "[{10 20}]", ""},
		{[]shard{part(0, 6), part(5, 10)}, "", "", "5-10 overlaps"},
		{[]shard{part(5, 11)}, "", "", "5-11 goes past game 10"},
		{[]shard{part(0, 10), part(10, 20), part(20, 21)}, "", "", "20-21 holds games outside"},
	} {
		done, missing, _, err := twoStages.combine(test.shards)
		if test.err != "" {
			if err == nil || !strings.Contains(err.Error(), test.err) {
				t.Errorf("%v: error %v, want %q", test.shards, err, test.err)
			}
		} else if err != nil || fmt.Sprint(done) != test.done && !(len(done) == 0 && test.done == "[]") ||
			fmt.Sprint(missing) != test.missing {
			t.Errorf("%v: %v %v %v", test.shards, done, missing, err)
		}
	}
}

func TestShardFilesAreChecked(t *testing.T) {
	identity := []string{"p", "match", "c", "d", "s", "1", "5", "95"}
	var written bytes.Buffer
	if err := writeShard(&written, identity, 3, 7, []int{1, 8}); err != nil {
		t.Fatal(err)
	}
	read, err := readShard(shardFile(t, written.String()), identity, 2)
	if err != nil || read.from != 3 || read.to != 7 || fmt.Sprint(read.counts) != "[1 8]" {
		t.Fatalf("%v %v", read, err)
	}
	for i, field := range identityFields {
		changed := append([]string{}, identity...)
		changed[i] = "x"
		_, err := readShard(shardFile(t, written.String()), changed, 2)
		if err == nil || !strings.HasSuffix(err.Error(), "a different "+field.name+".") {
			t.Errorf("%s: %v", field.key, err)
		}
	}
	text := written.String()
	for _, damaged := range []string{
		"", text[:len(text)-1], strings.Replace(text, "seed 1\n", "", 1), strings.Replace(text, "from 3", "from x", 1),
		strings.Replace(text, "games 4", "games 0", 1), strings.Replace(text, "counts 1 8", "counts 1", 1),
		strings.Replace(text, "counts 1 8", "counts 1 9", 1), strings.Replace(text, "counts 1 8", "counts 1 -1", 1),
	} {
		if _, err := readShard(shardFile(t, damaged), identity, 2); err == nil ||
			!strings.HasSuffix(err.Error(), "is not a complete shard file.") {
			t.Errorf("%q: %v", damaged, err)
		}
	}
	if _, err := readShard(filepath.Join(t.TempDir(), "absent"), identity, 2); err == nil {
		t.Error("read an absent file")
	}
}

type closedWriter struct{}

func (closedWriter) Write([]byte) (int, error) { return 0, errors.New("closed") }

func TestShardOptionsAreChecked(t *testing.T) {
	deck := writeDeck(t, "8 Mountain\n")
	unseeded := []string{"montecarlo", "--errorbar", "5", "--confidence", "95", "--deck", deck}
	// A fresh slice each time, so that no case overwrites another.
	seeded := func(extra ...string) []string {
		return append(append(slices.Clone(unseeded), "--seed", "1"), extra...)
	}
	for _, test := range []struct {
		args       []string
		diagnostic string
	}{
		{append(slices.Clone(unseeded), "--plan"), "require --seed"},
		{seeded("--games", "1"), "go together"},
		{seeded("--from-game", "0", "--games", "1", "--plan"), "neither --plan nor --merge"},
		{seeded("--from-game", "0", "--games", "0"), "must give games"},
		{seeded("--from-game", "4294967295", "--games", "2"), "must give games"},
		{seeded("--from-game", "0", "--games", "4000000"), "cross the end"},
		{seeded("--merge"), "--merge requires one file"},
		{seeded("--merge", deck+"x"), "deck.txtx"},
		{seeded("--merge", deck), "not a complete shard file"},
		{[]string{"match", "--plan"}, "Unknown option '--plan'"},
	} {
		var stdout, stderr bytes.Buffer
		if code := runCLI(test.args, &stdout, &stderr); code != 2 || !strings.Contains(stderr.String(), test.diagnostic) {
			t.Errorf("%q: exit %d, stderr %q", test.args, code, &stderr)
		}
	}

	part, _ := sampled(t, seeded("--from-game", "0", "--games", "1")...)
	var stderr bytes.Buffer
	if code := runCLI(seeded("--merge", shardFile(t, part)), io.Discard, &stderr); code != 2 ||
		!strings.Contains(stderr.String(), "are missing from the merged files") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
	stderr.Reset()
	file := shardFile(t, part)
	if code := runCLI(seeded("--merge", file, "--merge", file), io.Discard, &stderr); code != 2 ||
		!strings.Contains(stderr.String(), "overlaps") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
	if code := runCLI(seeded("--plan"), closedWriter{}, io.Discard); code != 2 {
		t.Errorf("plan to a closed stream: exit %d", code)
	}
	if err := writeShard(closedWriter{}, make([]string, len(identityFields)), 0, 1, nil); err == nil {
		t.Error("wrote to a closed stream")
	}

	// Another program, or one that cannot be read, is rejected.
	defer func(original func() (string, error)) { executablePath = original }(executablePath)
	executablePath = func() (string, error) { return deck, nil }
	stderr.Reset()
	if code := runCLI(seeded("--merge", shardFile(t, part)), io.Discard, &stderr); code != 2 ||
		!strings.Contains(stderr.String(), "different program version") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
	executablePath = func() (string, error) { return "", errors.New("no executable") }
	stderr.Reset()
	if code := runCLI(seeded("--plan"), io.Discard, &stderr); code != 2 ||
		!strings.Contains(stderr.String(), "no executable") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
}

// Catalog row order does not tell runs apart, but its contents do.
func TestShardsIdentifyTheCatalogByItsRows(t *testing.T) {
	deck := writeDeck(t, "8 Mountain\n")
	run := []string{"montecarlo", "--errorbar", "5", "--confidence", "95", "--seed", "1", "--deck", deck}
	part, _ := sampled(t, append(run, "--from-game", "0", "--games", "1")...)
	file := shardFile(t, part)
	rows := strings.Split(strings.TrimSpace(readCatalog(t)), "\n")
	reversedCatalog(t, append(run, "--plan", "--merge", file))
	t.Setenv("MTG_CARD_CATALOG", writeDeck(t, strings.Join(rows[:len(rows)-1], "\n")+"\n"))
	var stderr bytes.Buffer
	if code := runCLI(append(run, "--merge", file), io.Discard, &stderr); code != 2 ||
		!strings.Contains(stderr.String(), "different card catalog") {
		t.Errorf("exit %d, stderr %q", code, &stderr)
	}
}
