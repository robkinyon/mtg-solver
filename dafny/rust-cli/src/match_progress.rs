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
    turn: String,
    states: String,
    layer_started: Instant,
    deals: String,
    total_deals: String,
}

#[derive(Default)]
struct Counts {
    a_starts: bool,
    completed: DafnyInt,
    turn: DafnyInt,
    states: DafnyInt,
    deals: DafnyInt,
    total_deals: DafnyInt,
}

struct Reporter {
    sender: Sender<Update>,
    counts: RefCell<Counts>,
    next_publish: Cell<Instant>,
    layer_started: Cell<Instant>,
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
    }

    fn Report(&self, a_starts: bool, turn: &DafnyInt, completed: &DafnyInt, states: &DafnyInt) {
        let mut counts = self.counts.borrow_mut();
        if *completed == DafnyInt::default() {
            self.layer_started.set(Instant::now());
        }
        counts.a_starts = a_starts;
        counts.turn = turn.clone();
        counts.completed = completed.clone();
        counts.states = states.clone();
        self.publish(
            &counts,
            *completed == DafnyInt::default() || completed == states,
        );
    }
}

impl Reporter {
    /// Snapshot the exact count at most once a second between layer boundaries.
    fn publish(&self, counts: &Counts, boundary: bool) {
        let now = Instant::now();
        if boundary || now >= self.next_publish.get() {
            self.next_publish.set(now + Duration::from_secs(1));
            let _ = self.sender.send(Update {
                a_starts: counts.a_starts,
                boundary,
                completed: format!("{:?}", counts.completed),
                turn: format!("{:?}", counts.turn),
                states: format!("{:?}", counts.states),
                layer_started: self.layer_started.get(),
                deals: format!("{:?}", counts.deals),
                total_deals: format!("{:?}", counts.total_deals),
            });
        }
    }
}

/// Report layer boundaries and send a heartbeat during long layers.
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
        layer_started: Cell::new(Instant::now()),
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
    let completed = DafnyInt::from(update.completed.as_bytes());
    let states = DafnyInt::from(update.states.as_bytes());
    let eta = if completed > DafnyInt::default() {
        let divisor = completed.clone() * DafnyInt::from(1000_usize);
        let seconds = ((states - completed)
            * DafnyInt::from(update.layer_started.elapsed().as_millis())
            + divisor.clone() / DafnyInt::from(2_usize))
            / divisor;
        format!("~{seconds:?}s")
    } else {
        "unknown".to_owned()
    };
    eprintln!(
        "Match progress: {side} on the play, turn {}, {}/{} states, {} of weighted deals, elapsed {elapsed_seconds:.0}s, layer ETA {eta}",
        update.turn, update.completed, update.states, format_percentage(&deals, &total),
    );
}
