package NativeMap

import (
	"dafny"
	"math"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestAllowanceShrinksAsMemoryFills(t *testing.T) {
	const limit = 1200 * mebibyte
	g := newGauge(limit)
	free := uint64(math.MaxUint64)
	for _, step := range []struct {
		used       uint64
		size, want int
		stop       bool
	}{
		{limit / 2, 100000, math.MaxInt, false},
		// Past the mark, keep three quarters of the largest map seen.
		{limit / 100 * 86, 80000, 75000, false},
		// No further growth, no further shrinking.
		{limit / 100 * 86, 90000, 75000, false},
		{limit / 100 * 89, 90000, 56250, false},
		{limit - limit/16, 90000, fewestEntries, false},
		{limit, 0, fewestEntries, true},
	} {
		stop := g.observe(step.used, free)
		if got := g.allow(step.size); got != step.want || stop != step.stop {
			t.Errorf("used %d size %d: allowed %d stop %v, want %d %v",
				step.used, step.size, got, stop, step.want, step.stop)
		}
	}
}

// A system short of memory sheds entries and then stops, whatever the limit.
func TestLowFreeMemoryCountsAsPressure(t *testing.T) {
	g := newGauge(1000 * mebibyte)
	if g.observe(mebibyte, spareToShed-1) || g.allow(8000) != 6000 {
		t.Errorf("little free memory did not shed entries")
	}
	if !g.observe(mebibyte, spareToStop-1) {
		t.Errorf("no free memory did not stop")
	}
	if message := g.message(mebibyte, 0); !strings.Contains(message, "no memory left") {
		t.Errorf("unexpected message %q", message)
	}
}

func TestMessageSaysWhatOpeningHandsNeed(t *testing.T) {
	// Seven of eight distinct cards, and every way to fill seven from two types.
	Expect(7, []uint{1, 1, 1, 1, 1, 1, 1, 1}, []uint{10, 10})
	if openings.Load() != 16 {
		t.Fatalf("counted %d opening hands, want 16", openings.Load())
	}
	Expect(7, []uint{2, 1}, nil)
	if openings.Load() != 2 {
		t.Fatalf("counted %d opening hands, want 2", openings.Load())
	}
	small := newGauge(mebibyte).message(2*mebibyte, math.MaxUint64)
	if !strings.Contains(small, "Raise --max-ram to about 64 MiB") || strings.Contains(small, "opening") {
		t.Errorf("unexpected message %q", small)
	}
	openings.Store(1024)
	dealing := newGauge(mebibyte).message(2*mebibyte, math.MaxUint64)
	if !strings.Contains(dealing, "1024 distinct opening hands alone takes about 4 MiB") ||
		!strings.Contains(dealing, "Raise --max-ram to about 5 MiB") {
		t.Errorf("unexpected message %q", dealing)
	}
}

func TestProcFieldsAreAddedInBytes(t *testing.T) {
	if used := procBytes("/proc/self/status", 0, "VmRSS", "VmSwap"); used < mebibyte {
		t.Errorf("resident memory %d is implausibly small", used)
	}
	if missing := procBytes(filepath.Join(t.TempDir(), "absent"), 7, "VmRSS"); missing != 7 {
		t.Errorf("a missing file gave %d", missing)
	}
}

func TestGuardBoundsAMapAndStops(t *testing.T) {
	defer current.Store(nil)
	table := New_WeightMap_()
	budget := dafny.IntOfInt(5)
	if table.Allowance(budget).Cmp(budget) != 0 {
		t.Errorf("an unguarded map must allow its budget")
	}
	stops := make(chan string, 1)
	stop := func(message string) { stops <- message }
	Guard(mebibyte, stop)
	if message := <-stops; !strings.Contains(message, "--max-ram") {
		t.Errorf("unexpected message %q", message)
	}
	if got := table.Allowance(budget); got.Cmp(budget) != 0 {
		t.Errorf("a budget below the fewest entries gave %s", got)
	}
	huge := dafny.IntOfInt(1 << 40)
	if got := table.Allowance(huge); got.Cmp(dafny.IntOfInt(fewestEntries)) != 0 {
		t.Errorf("a full memory allowed %s entries", got)
	}
	// A limit passed only later is caught by the watching goroutine.
	limit := procBytes("/proc/self/status", 0, "VmRSS") + 64*mebibyte
	Guard(limit, stop)
	select {
	case message := <-stops:
		t.Fatalf("stopped early: %q", message)
	case <-time.After(5 * pollEvery):
	}
	filler := make([]byte, 128*mebibyte)
	for i := 0; i < len(filler); i += 4096 {
		filler[i] = 1
	}
	select {
	case <-stops:
	case <-time.After(30 * time.Second):
		t.Fatalf("growth past %d bytes went unnoticed (%d)", limit, filler[0])
	}
}
