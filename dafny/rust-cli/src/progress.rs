use crate::format_percentage;
use dafny_generated::Progress::{AnalysisProgress, Seating};
use dafny_runtime::Rc;
use dafny_runtime::{DafnyInt, DynAny, Object, UpcastDefObject, UpcastObject};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::sync::Mutex;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

struct Update {
    seating: &'static str,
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
    seating: &'static str,
    completed: DafnyInt,
    turn: DafnyInt,
    states: DafnyInt,
    deals: DafnyInt,
    total_deals: DafnyInt,
}

struct Reporter {
    sender: Sender<Update>,
    counts: Mutex<Counts>,
    next_publish: Mutex<Instant>,
    layer_started: Mutex<Instant>,
}

UpcastDefObject!(Reporter, DynAny, dyn AnalysisProgress);

impl AnalysisProgress for Reporter {
    fn Start(&self, total_deals: &DafnyInt) {
        let mut counts = self.counts.lock().unwrap();
        counts.deals = DafnyInt::default();
        counts.total_deals = total_deals.clone();
    }

    fn Credit(&self, deals: &DafnyInt) {
        let mut counts = self.counts.lock().unwrap();
        counts.deals = counts.deals.clone() + deals.clone();
    }

    fn Report(
        &self,
        seating: &Rc<Seating>,
        turn: &DafnyInt,
        completed: &DafnyInt,
        states: &DafnyInt,
    ) {
        let mut counts = self.counts.lock().unwrap();
        if *completed == DafnyInt::default() {
            *self.layer_started.lock().unwrap() = Instant::now();
        }
        counts.seating = match seating.as_ref() {
            Seating::SingleDeck {} => "",
            Seating::AOnPlay {} => "A on the play, ",
            Seating::BOnPlay {} => "B on the play, ",
        };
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
        if boundary || now >= *self.next_publish.lock().unwrap() {
            *self.next_publish.lock().unwrap() = now + Duration::from_secs(1);
            let _ = self.sender.send(Update {
                seating: counts.seating,
                boundary,
                completed: format!("{:?}", counts.completed),
                turn: format!("{:?}", counts.turn),
                states: format!("{:?}", counts.states),
                layer_started: *self.layer_started.lock().unwrap(),
                deals: format!("{:?}", counts.deals),
                total_deals: format!("{:?}", counts.total_deals),
            });
        }
    }
}

/// Report layer boundaries and send a heartbeat during long layers.
pub fn start(match_mode: bool) -> (Object<dyn AnalysisProgress>, JoinHandle<()>) {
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
                print_progress(current.as_ref(), start.elapsed(), match_mode);
                last_printed = Instant::now();
            }
        }
    });
    let reporter = Object::new(Reporter {
        sender,
        counts: Mutex::new(Counts::default()),
        next_publish: Mutex::new(Instant::now()),
        layer_started: Mutex::new(Instant::now()),
    });
    (reporter.as_ref().upcast(), worker)
}

fn print_progress(update: Option<&Update>, elapsed: Duration, match_mode: bool) {
    let name = if match_mode { "Match" } else { "Goldfish" };
    let elapsed_seconds = elapsed.as_secs_f64();
    let Some(update) = update else {
        eprintln!(
            "{name} progress: preparing opening hands, elapsed {elapsed_seconds:.0}s, ETA unknown"
        );
        return;
    };
    let deals = DafnyInt::from(update.deals.as_bytes());
    let total = DafnyInt::from(update.total_deals.as_bytes());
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
        "{name} progress: {}turn {}, {}/{} states, {} of weighted deals, elapsed {elapsed_seconds:.0}s, layer ETA {eta}",
        update.seating, update.turn, update.completed, update.states, format_percentage(&deals, &total),
    );
}
