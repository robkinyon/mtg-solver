package main

import (
	"fmt"
	"io"
	"os"
	"time"

	"MatchAnalysis"
	"dafny"
)

type matchProgressUpdate struct {
	aStarts, boundary       bool
	turn, completed, states dafny.Int
	layerStarted            time.Time
	deals, totalDeals       dafny.Int
}

type matchProgress struct {
	updates     chan matchProgressUpdate
	current     matchProgressUpdate
	nextPublish time.Time
}

func (*matchProgress) String() string { return "match progress" }

func (p *matchProgress) Start(totalDeals dafny.Int) {
	p.current.deals, p.current.totalDeals = dafny.Zero, totalDeals
}

func (p *matchProgress) Credit(deals dafny.Int) {
	p.current.deals = p.current.deals.Plus(deals)
}

func (p *matchProgress) Report(aStarts bool, turn, completed, states dafny.Int) {
	if completed.Sign() == 0 {
		p.current.layerStarted = time.Now()
	}
	p.current.aStarts, p.current.turn = aStarts, turn
	p.current.completed, p.current.states = completed, states
	p.publish(completed.Sign() == 0 || completed.Cmp(states) == 0)
}

// Snapshot the exact count at most once a second between layer boundaries.
func (p *matchProgress) publish(boundary bool) {
	now := time.Now()
	if boundary || !now.Before(p.nextPublish) {
		p.nextPublish = now.Add(time.Second)
		update := p.current
		update.boundary = boundary
		p.updates <- update
	}
}

// Enable progress automatically when stderr is a terminal.
func terminalOutput(stderr io.Writer) bool {
	file, ok := stderr.(*os.File)
	if !ok {
		return false
	}
	info, err := file.Stat()
	return err == nil && info.Mode()&os.ModeCharDevice != 0
}

// Report layer boundaries and send a heartbeat during long layers.
func startMatchProgress(stderr io.Writer, enabled bool) (MatchAnalysis.MatchProgress, func()) {
	if !enabled {
		return nil, func() {}
	}
	progress := &matchProgress{updates: make(chan matchProgressUpdate)}
	stopped := make(chan struct{})
	go func() {
		defer close(stopped)
		start := time.Now()
		ticker := time.NewTicker(5 * time.Second)
		defer ticker.Stop()
		var current *matchProgressUpdate
		for {
			select {
			case update, ok := <-progress.updates:
				if !ok {
					return
				}
				current = &update
				if update.boundary {
					printMatchProgress(stderr, current, start, time.Now())
				}
			case <-ticker.C:
				printMatchProgress(stderr, current, start, time.Now())
			}
		}
	}()
	return progress, func() {
		close(progress.updates)
		<-stopped
	}
}

// Estimate layer completion time from the number of states processed.
func printMatchProgress(stderr io.Writer, update *matchProgressUpdate, start, now time.Time) {
	elapsed := now.Sub(start)
	if update == nil {
		fmt.Fprintf(stderr, "Match progress: preparing opening hands, elapsed %.0fs, ETA unknown\n", elapsed.Seconds())
		return
	}
	side := "A"
	if !update.aStarts {
		side = "B"
	}
	eta := "unknown"
	if update.completed.Sign() > 0 {
		remaining := update.states.Minus(update.completed)
		divisor := update.completed.Times(dafny.IntOfInt(1000))
		seconds := remaining.Times(dafny.IntOfInt64(now.Sub(update.layerStarted).Milliseconds())).
			Plus(divisor.DivBy(dafny.IntOfInt(2))).DivBy(divisor)
		eta = fmt.Sprintf("~%ss", seconds)
	}
	fmt.Fprintf(stderr, "Match progress: %s on the play, turn %s, %s/%s states, %s of weighted deals, elapsed %.0fs, layer ETA %s\n",
		side, update.turn, update.completed, update.states, formatPercentage(update.deals, update.totalDeals), elapsed.Seconds(), eta)
}
