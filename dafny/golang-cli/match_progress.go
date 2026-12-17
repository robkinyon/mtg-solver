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
	aStarts, boundary bool
	completed, pairs  dafny.Int
	deals, totalDeals dafny.Int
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
	p.publish(false)
}

func (p *matchProgress) Report(aStarts bool, completed, pairs dafny.Int) {
	p.current.aStarts, p.current.completed, p.current.pairs = aStarts, completed, pairs
	p.publish(completed.Sign() == 0 || completed.Cmp(pairs) == 0)
}

// Snapshot the exact count at most once a second between seat boundaries.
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

// Report seat boundaries immediately and send a heartbeat during a long opening pair.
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
					printMatchProgress(stderr, current, time.Since(start))
				}
			case <-ticker.C:
				printMatchProgress(stderr, current, time.Since(start))
			}
		}
	}()
	return progress, func() {
		close(progress.updates)
		<-stopped
	}
}

// Estimate the remaining time from the exact deal weight accounted for across both seatings.
func printMatchProgress(stderr io.Writer, update *matchProgressUpdate, elapsed time.Duration) {
	if update == nil {
		fmt.Fprintf(stderr, "Match progress: preparing opening hands, elapsed %.0fs, ETA unknown\n", elapsed.Seconds())
		return
	}
	side := "A"
	if !update.aStarts {
		side = "B"
	}
	eta := "unknown"
	if update.deals.Sign() > 0 {
		remaining := update.totalDeals.Minus(update.deals)
		divisor := update.deals.Times(dafny.IntOfInt(1000))
		seconds := remaining.Times(dafny.IntOfInt64(elapsed.Milliseconds())).
			Plus(divisor.DivBy(dafny.IntOfInt(2))).DivBy(divisor)
		if seconds.Cmp(dafny.IntOfInt(365*24*3600)) > 0 {
			eta = "over 365 days at current pace"
		} else {
			eta = fmt.Sprintf("~%ss", seconds)
		}
	}
	fmt.Fprintf(stderr, "Match progress: %s on the play, %s/%s opening pairs, %s of weighted deals, elapsed %.0fs, ETA %s\n",
		side, update.completed, update.pairs, formatPercentage(update.deals, update.totalDeals), elapsed.Seconds(), eta)
}
