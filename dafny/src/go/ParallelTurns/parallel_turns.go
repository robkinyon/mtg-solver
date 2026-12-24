package ParallelTurns

import (
	"Lookahead"
	"TurnEngine"
	"dafny"
	"runtime"
	"sync"
)

// Keep a bounded number of pending results while allowing all available cores to work.
func BatchSize() dafny.Int {
	return dafny.IntOfInt(max(256, runtime.GOMAXPROCS(0)))
}

// Run the verified draw simulation for each input, maintaining its position in the result.
func RunBatch(inputs, cards dafny.Sequence, strategy TurnEngine.Strategy, horizon dafny.Int) dafny.Sequence {
	count := int(inputs.Cardinality())
	results := make([]interface{}, count)
	workers := min(runtime.GOMAXPROCS(0), count)
	run := func(worker int) {
		for i := worker; i < count; i += workers {
			input := inputs.Select(uint32(i)).(dafny.Tuple)
			state := (*input.IndexInt(0)).(TurnEngine.GameState)
			remaining := (*input.IndexInt(1)).(dafny.Sequence)
			results[i] = Lookahead.Companion_Default___.RunDrawTurns(state, remaining, cards, strategy, horizon)
		}
	}
	var group sync.WaitGroup
	for worker := 1; worker < workers; worker++ {
		group.Add(1)
		go func(worker int) {
			defer group.Done()
			run(worker)
		}(worker)
	}
	run(0)
	group.Wait()
	return dafny.SeqOf(results...)
}
