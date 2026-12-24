package ParallelMap

import (
	"dafny"
	"runtime"
	"sync"
)

// Keep a bounded number of pending results while allowing all available cores to work.
func BatchSize() dafny.Int {
	return dafny.IntOfInt(max(256, runtime.GOMAXPROCS(0)))
}

// Map applies a pure function to each input, keeping each result at its input's position.
func Map(f func(any) any, inputs dafny.Sequence) dafny.Sequence {
	count := int(inputs.Cardinality())
	results := make([]any, count)
	workers := min(runtime.GOMAXPROCS(0), count)
	run := func(worker int) {
		for i := worker; i < count; i += workers {
			results[i] = f(inputs.Select(uint32(i)))
		}
	}
	var group sync.WaitGroup
	for worker := 1; worker < workers; worker++ {
		group.Add(1)
		go func() {
			defer group.Done()
			run(worker)
		}()
	}
	run(0)
	group.Wait()
	return dafny.SeqOf(results...)
}
