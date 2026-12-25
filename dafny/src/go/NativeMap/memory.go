package NativeMap

// The memory limit applies to resident memory, observed while the program runs.
// Neither runtime can turn a failed allocation into a recoverable error, so the
// program checks itself instead: near the limit, weight maps are told to keep
// fewer entries, and the solver counts what they shed as unknown. At the limit,
// which shedding cannot relieve when other data holds the memory, the program
// stops with a message.

import (
	"dafny"
	"fmt"
	"math"
	"os"
	"runtime/debug"
	"slices"
	"strconv"
	"strings"
	"sync/atomic"
	"time"
)

const (
	mebibyte = 1 << 20
	// A map is never told to keep fewer entries than this.
	fewestEntries = 1024
	// Free system memory below which the program sheds entries, and stops.
	spareToShed = 256 * mebibyte
	spareToStop = 64 * mebibyte
	// Measured memory per distinct opening hand dealt, to say what a run needs.
	bytesPerOpening = 4096
	pollEvery       = 10 * time.Millisecond
)

type gauge struct {
	limit uint64
	used  atomic.Uint64
	// Only the solver's own thread touches these.
	entries, largest int
	mark             uint64
}

var current atomic.Pointer[gauge]

// Distinct opening hands the run is about to deal.
var openings atomic.Uint64

func newGauge(limit uint64) *gauge {
	return &gauge{limit: limit, entries: math.MaxInt, mark: limit / 100 * 85}
}

// Guard limits the resident memory of the program. Once a run cannot stay within
// limit bytes, stop is called with a message saying so.
func Guard(limit uint64, stop func(message string)) {
	g := newGauge(limit)
	openings.Store(0)
	current.Store(g)
	// Collect garbage hard enough to stay clear of the point where entries are shed.
	debug.SetMemoryLimit(int64(min(limit/10*7, math.MaxInt64)))
	check := func() bool {
		used := procBytes("/proc/self/status", 0, "VmRSS", "VmSwap")
		spare := procBytes("/proc/meminfo", math.MaxUint64, "MemAvailable")
		if !g.observe(used, spare) {
			return false
		}
		stop(g.message(used, spare))
		return true
	}
	if check() {
		return
	}
	go func() {
		for current.Load() == g && !check() {
			time.Sleep(pollEvery)
		}
	}()
}

// Expect records how many distinct opening hands of the given size the decks
// have, each a list of copies per card.
func Expect(draw uint, decks ...[]uint) {
	var total uint64
	for _, deck := range decks {
		var size uint
		for _, copies := range deck {
			size += copies
		}
		hand := min(draw, size)
		// ways[n] counts the hands of n cards from the types seen so far.
		ways := make([]uint64, hand+1)
		ways[0] = 1
		for _, copies := range deck {
			for n := hand; n > 0; n-- {
				for taken := uint(1); taken <= min(copies, n); taken++ {
					ways[n] += ways[n-taken]
				}
			}
		}
		total += ways[hand]
	}
	openings.Store(total)
}

// procBytes adds up the named fields of a /proc file, which are in kibibytes.
func procBytes(path string, missing uint64, fields ...string) (total uint64) {
	data, err := os.ReadFile(path)
	if err != nil {
		return missing
	}
	for _, line := range strings.Split(string(data), "\n") {
		if name, rest, _ := strings.Cut(line, ":"); slices.Contains(fields, name) {
			count, _ := strconv.ParseUint(strings.TrimSuffix(strings.TrimSpace(rest), " kB"), 10, 64)
			total += count * 1024
		}
	}
	return total
}

// observe records the memory in use and reports whether the program must stop.
func (g *gauge) observe(used, spare uint64) (stop bool) {
	stop = used > g.limit-g.limit/32 || spare < spareToStop
	if spare < spareToShed {
		used = max(used, g.limit/10*9)
	}
	g.used.Store(used)
	return stop
}

// allow returns how many entries a map of the given size may keep.
func (g *gauge) allow(size int) int {
	g.largest = max(g.largest, size)
	switch used := g.used.Load(); {
	case used > g.limit-g.limit/12:
		g.entries = fewestEntries
	case used > g.mark:
		// Memory already taken is reused, so shrinking until use stops growing is enough.
		g.entries = max(fewestEntries, min(g.entries, g.largest)/4*3)
		g.mark = used + g.limit/50
	}
	return g.entries
}

func mebibytes(bytes uint64) string {
	return fmt.Sprintf("%d MiB", (bytes+mebibyte-1)/mebibyte)
}

func (g *gauge) message(used, spare uint64) string {
	text := fmt.Sprintf("Out of memory: this run uses %s of the %s that --max-ram allows and cannot shrink.",
		mebibytes(used), mebibytes(g.limit))
	if spare < spareToStop {
		text = "Out of memory: the system has no memory left for this run."
	}
	// The runtime and the catalog alone need some tens of mebibytes.
	need := max(2*g.limit, 64*mebibyte)
	if dealing := openings.Load() * bytesPerOpening; dealing > g.limit {
		need = dealing / 4 * 5
		text += fmt.Sprintf(" Dealing its %d distinct opening hands alone takes about %s.",
			openings.Load(), mebibytes(dealing))
	}
	return text + fmt.Sprintf(" Raise --max-ram to about %s or more.", mebibytes(need))
}

// Allowance is the budget, or less when the process nears its memory limit.
func (m *WeightMap) Allowance(budget dafny.Int) dafny.Int {
	// Called for every transition, so an unpressed map builds no integer.
	if g := current.Load(); g != nil {
		if entries := g.allow(len(m.entries)); entries != math.MaxInt {
			if allowed := dafny.IntOfInt(entries); allowed.Cmp(budget) < 0 {
				return allowed
			}
		}
	}
	return budget
}
