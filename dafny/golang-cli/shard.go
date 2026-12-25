package main

// Sampled runs split across processes. A game depends only on the seed and its
// number, so counts from separate ranges of games add up to those of one run.

import (
	"errors"
	"fmt"
	"hash/fnv"
	"io"
	"os"
	"slices"
	"strconv"
	"strings"
)

type shardOptions struct {
	from, games string
	plan        bool
	merge       []string
}

func (o shardOptions) requested() bool {
	return o.from != "" || o.games != "" || o.plan || len(o.merge) > 0
}

func (o shardOptions) check(seed string) error {
	switch {
	case !o.requested():
		return nil
	case seed == "":
		return errors.New("--from-game, --games, --plan and --merge require --seed.")
	case (o.from == "") != (o.games == ""):
		return errors.New("--from-game and --games go together.")
	case o.from != "" && (o.plan || len(o.merge) > 0):
		return errors.New("--from-game plays games, so it takes neither --plan nor --merge.")
	}
	return nil
}

// What a shard must agree on with the run that merges it, in file order.
var identityFields = [...]struct{ key, name string }{
	{"program", "program version"}, {"mode", "kind of run"}, {"catalog", "card catalog"}, {"decks", "decks"},
	{"strategies", "strategies or lookahead"}, {"seed", "seed"}, {"errorbar", "--errorbar"},
	{"confidence", "--confidence"},
}

func digest(data []byte) string {
	hash := fnv.New64a()
	hash.Write(data)
	return fmt.Sprintf("%016x", hash.Sum64())
}

// Digest lines in sorted order, so their order in a file does not matter.
func digestLines(lines []string) string {
	slices.Sort(lines)
	return digest([]byte(strings.Join(lines, "\n")))
}

// The binary whose digest identifies the program. Tests replace it.
var executablePath = os.Executable

// The values of identityFields for this run. `counts` holds each deck's count
// of every card in `names`, one deck after another.
func shardIdentity(j job, s sampling, names []string, counts []uint) ([]string, error) {
	executable, executableErr := executablePath()
	program, programErr := os.ReadFile(executable)
	path, pathErr := catalogPath()
	catalog, catalogErr := os.ReadFile(path)
	if err := errors.Join(executableErr, programErr, pathErr, catalogErr); err != nil {
		return nil, err
	}
	var cards []string
	for i, count := range counts {
		if count > 0 {
			cards = append(cards, fmt.Sprintf("%d\t%s\t%d", i/len(names), names[i%len(names)], count))
		}
	}
	number := func(value float64) string { return strconv.FormatFloat(value, 'g', -1, 64) }
	return []string{digest(program), j.mode,
		digestLines(strings.Split(strings.ReplaceAll(string(catalog), "\r", ""), "\n")), digestLines(cards),
		digest([]byte(j.strategies)), strconv.FormatUint(s.seed, 10), number(s.halfWidth), number(s.confidence)}, nil
}

// The counts of the games from `from` up to `to`.
type shard struct {
	path     string
	from, to int
	counts   []int
}

// Game numbers stay within the solver's 2^32.
const gameLimit = 1 << 32

func parseGames(text string) (int, bool) {
	value, err := strconv.ParseUint(text, 10, 64)
	return int(value), err == nil && value <= gameLimit
}

func writeShard(stdout io.Writer, identity []string, from, to int, counts []int) error {
	var out strings.Builder
	for i, field := range identityFields {
		fmt.Fprintf(&out, "%s %s\n", field.key, identity[i])
	}
	fmt.Fprintf(&out, "from %d\ngames %d\ncounts", from, to-from)
	for _, count := range counts {
		fmt.Fprintf(&out, " %d", count)
	}
	_, err := fmt.Fprintln(stdout, out.String())
	return err
}

func readShard(path string, identity []string, width int) (result shard, err error) {
	contents, err := os.ReadFile(path)
	if err != nil {
		return result, err
	}
	values := map[string]string{}
	for _, line := range strings.Split(strings.TrimSuffix(string(contents), "\n"), "\n") {
		key, value, _ := strings.Cut(strings.TrimSuffix(line, "\r"), " ")
		values[key] = value
	}
	for i, field := range identityFields {
		if value, found := values[field.key]; found && value != identity[i] {
			return result, fmt.Errorf("%s was made with a different %s.", path, field.name)
		}
	}
	damaged := fmt.Errorf("%s is not a complete shard file.", path)
	from, fromOK := parseGames(values["from"])
	games, gamesOK := parseGames(values["games"])
	texts := strings.Fields(values["counts"])
	// The counts come last and end their line, so a cut-off file shows.
	if len(values) != len(identityFields)+3 || !fromOK || !gamesOK || games == 0 || len(texts) != width ||
		!strings.HasSuffix(string(contents), "\n") {
		return result, damaged
	}
	result = shard{path, from, from + games, make([]int, width)}
	for i, text := range texts {
		// A pair can add two to a count.
		count, ok := parseGames(text)
		if !ok || count > 2*games {
			return result, damaged
		}
		result.counts[i] = count
	}
	return result, nil
}

// A range of game numbers, from `from` up to `to`.
type gameRange struct{ from, to int }

// Add up the shards stage by stage. `missing` lists the games of the first
// incomplete stage that no shard holds.
func (j job) combine(shards []shard) (done [][]int, missing []gameRange, plans string, err error) {
	slices.SortStableFunc(shards, func(a, b shard) int { return a.from - b.from })
	used := 0
	for len(done) < j.stages && missing == nil {
		from, total, plan := j.stage(done)
		plans += plan
		counts, next := make([]int, j.width), from
		for used < len(shards) && shards[used].from < from+total {
			s := shards[used]
			if s.from < next {
				return nil, nil, "", fmt.Errorf("%s overlaps games already counted.", s.path)
			}
			if s.to > from+total {
				return nil, nil, "", fmt.Errorf("%s goes past game %d, where its part of the run ends.", s.path, from+total)
			}
			if s.from > next {
				missing = append(missing, gameRange{next, s.from})
			}
			for i, count := range s.counts {
				counts[i] += count
			}
			next = s.to
			used++
		}
		if next < from+total {
			missing = append(missing, gameRange{next, from + total})
		}
		if missing == nil {
			done = append(done, counts)
		}
	}
	if missing == nil && used < len(shards) {
		return nil, nil, "", fmt.Errorf("%s holds games outside the run.", shards[used].path)
	}
	return done, missing, plans, nil
}

// Play one range of games, list the games still to play, or merge and report.
func (o shardOptions) run(j job, identity []string, r runner, stdout io.Writer, jsonOutput bool) error {
	if o.from != "" {
		from, fromOK := parseGames(o.from)
		games, gamesOK := parseGames(o.games)
		if !fromOK || !gamesOK || games == 0 || from+games > gameLimit {
			return fmt.Errorf("--from-game and --games must give games numbered below %d.", gameLimit)
		}
		// Only the first stage's end is known before its games are played.
		start, total, _ := j.stage(nil)
		if end := start + total; from+games > end && (j.stages == 1 || from < end) {
			return fmt.Errorf("Games %d to %d cross the end of a part of the run, at game %d.", from, from+games-1, end)
		}
		counts := make([]int, j.width)
		r.playAll(from, games, func(from, to int) { j.play(from, to, counts) })
		return writeShard(stdout, identity, from, from+games, counts)
	}
	shards := make([]shard, len(o.merge))
	for i, path := range o.merge {
		var err error
		if shards[i], err = readShard(path, identity, j.width); err != nil {
			return err
		}
	}
	done, missing, plans, err := j.combine(shards)
	if err != nil {
		return err
	}
	if o.plan {
		for _, gap := range missing {
			if _, err := fmt.Fprintf(stdout, "from %d games %d\n", gap.from, gap.to-gap.from); err != nil {
				return err
			}
		}
		return nil
	}
	if missing != nil {
		return fmt.Errorf("Games %d to %d are missing from the merged files.", missing[0].from, missing[0].to-1)
	}
	fmt.Fprint(r.stderr, plans)
	return j.report(stdout, done, jsonOutput)
}
