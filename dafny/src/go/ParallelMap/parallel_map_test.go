package ParallelMap

import (
	"dafny"
	"runtime"
	"sync/atomic"
	"testing"
)

// Results keep their inputs' positions and every input is applied exactly once,
// with fewer, as many, and more inputs than workers.
func TestMapAppliesEachInputOnceInOrder(t *testing.T) {
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
	for _, count := range []int{0, 1, 4, 1001} {
		inputs := make([]any, count)
		expected := make([]any, count)
		for i := range inputs {
			inputs[i], expected[i] = i, i*i
		}
		var calls atomic.Int64
		got := Map(func(value any) any {
			calls.Add(1)
			return value.(int) * value.(int)
		}, dafny.SeqOf(inputs...))
		if !dafny.AreEqual(got, dafny.SeqOf(expected...)) || calls.Load() != int64(count) {
			t.Errorf("%d inputs: %d calls gave %v", count, calls.Load(), got)
		}
	}
}

func TestBatchSizeKeepsEveryWorkerBusy(t *testing.T) {
	for workers, want := range map[int]int{1: 256, 300: 300} {
		previous := runtime.GOMAXPROCS(workers)
		if got := BatchSize().Int(); got != want {
			t.Errorf("batch size with %d workers = %d, want %d", workers, got, want)
		}
		runtime.GOMAXPROCS(previous)
	}
}
