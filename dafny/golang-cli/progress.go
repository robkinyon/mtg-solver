package main

import (
	"fmt"
	"io"
	"os"
	"time"

	"Progress"
	"dafny"
)

type progressUpdate struct {
	seating                 Progress.Seating
	boundary                bool
	turn, completed, states dafny.Int
	layerStarted            time.Time
	deals, totalDeals       dafny.Int
}

type progressReporter struct {
	updates     chan progressUpdate
	current     progressUpdate
	nextPublish time.Time
}

func (*progressReporter) String() string { return "analysis progress" }

func (p *progressReporter) Start(totalDeals dafny.Int) {
	p.current.deals, p.current.totalDeals = dafny.Zero, totalDeals
}

func (p *progressReporter) Credit(deals dafny.Int) {
	p.current.deals = p.current.deals.Plus(deals)
}

func (p *progressReporter) Report(seating Progress.Seating, turn, completed, states dafny.Int) {
	if completed.Sign() == 0 {
		p.current.layerStarted = time.Now()
	}
	p.current.seating, p.current.turn = seating, turn
	p.current.completed, p.current.states = completed, states
	p.publish(completed.Sign() == 0 || completed.Cmp(states) == 0)
}

// Snapshot the exact count at most once a second between layer boundaries.
func (p *progressReporter) publish(boundary bool) {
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

// The longest silence between progress lines.
var heartbeat = 5 * time.Second

// Report layer boundaries and send a heartbeat during long layers.
func startProgress(stderr io.Writer, enabled, matchMode bool) (Progress.AnalysisProgress, func()) {
	if !enabled {
		return nil, func() {}
	}
	name := "Goldfish"
	if matchMode {
		name = "Match"
	}
	progress := &progressReporter{updates: make(chan progressUpdate)}
	stopped := make(chan struct{})
	go func() {
		defer close(stopped)
		start := time.Now()
		ticker := time.NewTicker(heartbeat)
		defer ticker.Stop()
		var current *progressUpdate
		for {
			select {
			case update, ok := <-progress.updates:
				if !ok {
					return
				}
				current = &update
				if update.boundary {
					printProgress(stderr, current, start, time.Now(), name)
				}
			case <-ticker.C:
				printProgress(stderr, current, start, time.Now(), name)
			}
		}
	}()
	return progress, func() {
		close(progress.updates)
		<-stopped
	}
}

// Estimate layer completion time from the number of states processed.
func printProgress(stderr io.Writer, update *progressUpdate, start, now time.Time, name string) {
	elapsed := now.Sub(start)
	if update == nil {
		fmt.Fprintf(stderr, "%s progress: preparing opening hands, elapsed %.0fs, ETA unknown\n", name, elapsed.Seconds())
		return
	}
	seating := ""
	if update.seating.Is_AOnPlay() {
		seating = "A on the play, "
	} else if update.seating.Is_BOnPlay() {
		seating = "B on the play, "
	}
	eta := "unknown"
	if update.completed.Sign() > 0 {
		remaining := update.states.Minus(update.completed)
		divisor := update.completed.Times(dafny.IntOfInt(1000))
		seconds := remaining.Times(dafny.IntOfInt64(now.Sub(update.layerStarted).Milliseconds())).
			Plus(divisor.DivBy(dafny.IntOfInt(2))).DivBy(divisor)
		eta = fmt.Sprintf("~%ss", seconds)
	}
	fmt.Fprintf(stderr, "%s progress: %sturn %s, %s/%s states, %s of weighted deals, elapsed %.0fs, layer ETA %s\n",
		name, seating, update.turn, update.completed, update.states, formatPercentage(update.deals, update.totalDeals), elapsed.Seconds(), eta)
}
