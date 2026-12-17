use crate::format_percentage;
use dafny_generated::MatchAnalysis::MatchProgress;
use dafny_runtime::{DafnyInt, DynAny, Object, UpcastDefObject, UpcastObject};
use std::cell::{Cell, RefCell};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

struct Update {
    a_starts: bool,
    boundary: bool,
    completed: String,
    pairs: String,
    deals: String,
    total_deals: String,
}

#[derive(Default)]
struct Counts {
    a_starts: bool,
    completed: DafnyInt,
    pairs: DafnyInt,
    deals: DafnyInt,
    total_deals: DafnyInt,
}

struct Reporter {
    sender: Sender<Update>,
    counts: RefCell<Counts>,
    next_publish: Cell<Instant>,
}

UpcastDefObject!(Reporter, DynAny, dyn MatchProgress);

impl MatchProgress for Reporter {
    fn Start(&self, total_deals: &DafnyInt) {
        let mut counts = self.counts.borrow_mut();
        counts.deals = DafnyInt::default();
        counts.total_deals = total_deals.clone();
    }

    fn Credit(&self, deals: &DafnyInt) {
        let mut counts = self.counts.borrow_mut();
        counts.deals = counts.deals.clone() + deals.clone();
        self.publish(&counts, false);
    }

    fn Report(&self, a_starts: bool, completed: &DafnyInt, pairs: &DafnyInt) {
        let mut counts = self.counts.borrow_mut();
        counts.a_starts = a_starts;
        counts.completed = completed.clone();
        counts.pairs = pairs.clone();
        self.publish(
            &counts,
            *completed == DafnyInt::default() || completed == pairs,
        );
    }
}

impl Reporter {
    /// Snapshot the exact count at most once a second between seat boundaries.
    fn publish(&self, counts: &Counts, boundary: bool) {
        let now = Instant::now();
        if boundary || now >= self.next_publish.get() {
            self.next_publish.set(now + Duration::from_secs(1));
            let _ = self.sender.send(Update {
                a_starts: counts.a_starts,
                boundary,
                completed: format!("{:?}", counts.completed),
                pairs: format!("{:?}", counts.pairs),
                deals: format!("{:?}", counts.deals),
                total_deals: format!("{:?}", counts.total_deals),
            });
        }
    }
}

/// Report seat boundaries immediately and send a heartbeat during a long opening pair.
pub fn start() -> (Object<dyn MatchProgress>, JoinHandle<()>) {
    let (sender, receiver) = mpsc::channel::<Update>();
    let worker = thread::spawn(move || {
        let interval = Duration::from_secs(5);
        let start = Instant::now();
        let mut last_printed = start;
        let mut current = None;
        loop {
            let print = match receiver.recv_timeout(interval.saturating_sub(last_printed.elapsed()))
            {
                Ok(update) => {
                    let boundary = update.boundary;
                    current = Some(update);
                    boundary || last_printed.elapsed() >= interval
                }
                Err(RecvTimeoutError::Timeout) => true,
                Err(RecvTimeoutError::Disconnected) => break,
            };
            if print {
                print_progress(current.as_ref(), start.elapsed());
                last_printed = Instant::now();
            }
        }
    });
    let reporter = Object::new(Reporter {
        sender,
        counts: RefCell::new(Counts::default()),
        next_publish: Cell::new(Instant::now()),
    });
    (reporter.as_ref().upcast(), worker)
}

fn print_progress(update: Option<&Update>, elapsed: Duration) {
    let elapsed_seconds = elapsed.as_secs_f64();
    let Some(update) = update else {
        eprintln!(
            "Match progress: preparing opening hands, elapsed {elapsed_seconds:.0}s, ETA unknown"
        );
        return;
    };
    let deals = DafnyInt::from(update.deals.as_bytes());
    let total = DafnyInt::from(update.total_deals.as_bytes());
    let side = if update.a_starts { "A" } else { "B" };
    let eta = if deals > DafnyInt::default() {
        let divisor = deals.clone() * DafnyInt::from(1000_usize);
        let seconds = ((total.clone() - deals.clone()) * DafnyInt::from(elapsed.as_millis())
            + divisor.clone() / DafnyInt::from(2_usize))
            / divisor;
        if seconds > DafnyInt::from(365 * 24 * 3600_usize) {
            "over 365 days at current pace".to_owned()
        } else {
            format!("~{seconds:?}s")
        }
    } else {
        "unknown".to_owned()
    };
    eprintln!(
        "Match progress: {side} on the play, {}/{} opening pairs, {} of weighted deals, elapsed {elapsed_seconds:.0}s, ETA {eta}",
        update.completed, update.pairs, format_percentage(&deals, &total),
    );
}
