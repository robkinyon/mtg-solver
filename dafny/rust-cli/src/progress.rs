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
    start_with(match_mode, Duration::from_secs(5), |line| {
        eprintln!("{line}")
    })
}

/// Write a progress line at each boundary and after each silent interval.
fn start_with(
    match_mode: bool,
    interval: Duration,
    mut write: impl FnMut(String) + Send + 'static,
) -> (Object<dyn AnalysisProgress>, JoinHandle<()>) {
    let (sender, receiver) = mpsc::channel::<Update>();
    let worker = thread::spawn(move || {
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
                write(progress_line(current.as_ref(), start.elapsed(), match_mode));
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

/// Estimate layer completion time from the number of states processed.
fn progress_line(update: Option<&Update>, elapsed: Duration, match_mode: bool) -> String {
    let name = if match_mode { "Match" } else { "Goldfish" };
    let elapsed_seconds = elapsed.as_secs_f64();
    let Some(update) = update else {
        return format!(
            "{name} progress: preparing opening hands, elapsed {elapsed_seconds:.0}s, ETA unknown"
        );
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
    format!(
        "{name} progress: {}turn {}, {}/{} states, {} of weighted deals, elapsed {elapsed_seconds:.0}s, layer ETA {eta}",
        update.seating, update.turn, update.completed, update.states, format_percentage(&deals, &total),
    )
}

#[cfg(test)]
mod tests {
    use super::{progress_line, start_with, Update};
    use dafny_generated::Progress::Seating;
    use dafny_runtime::{DafnyInt, Rc};
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    #[test]
    fn estimates_the_rest_of_a_layer_from_its_states() {
        let update = Update {
            seating: "A on the play, ",
            boundary: false,
            completed: "1".to_owned(),
            turn: "1".to_owned(),
            states: "4".to_owned(),
            layer_started: Instant::now() - Duration::from_secs(10),
            deals: "2".to_owned(),
            total_deals: "20".to_owned(),
        };
        assert_eq!(
            progress_line(Some(&update), Duration::from_secs(10), true),
            "Match progress: A on the play, turn 1, 1/4 states, 10.00% of weighted deals, \
             elapsed 10s, layer ETA ~30s"
        );
    }

    /// A silent layer still produces heartbeats, before and after its first report.
    #[test]
    fn sends_heartbeats_and_names_the_seating() {
        for (seating, prefix) in [
            (Seating::SingleDeck {}, "Goldfish progress: turn 1"),
            (
                Seating::AOnPlay {},
                "Goldfish progress: A on the play, turn 1",
            ),
            (
                Seating::BOnPlay {},
                "Goldfish progress: B on the play, turn 1",
            ),
        ] {
            let (sender, lines) = mpsc::channel();
            let (reporter, worker) = start_with(false, Duration::from_millis(1), move |line| {
                let _ = sender.send(line);
            });
            let next = || lines.recv_timeout(Duration::from_secs(10)).unwrap();
            assert!(next().starts_with("Goldfish progress: preparing opening hands"));
            let number = |value: usize| DafnyInt::from(value);
            reporter.as_ref().Start(&number(10));
            reporter.as_ref().Credit(&number(5));
            reporter
                .as_ref()
                .Report(&Rc::new(seating), &number(1), &number(0), &number(3));
            let report = std::iter::repeat_with(next)
                .find(|line| !line.contains("preparing"))
                .unwrap();
            assert!(report.starts_with(prefix), "{report}");
            assert!(report.contains("0/3 states, 50.00% of weighted deals"));
            // The next line is a heartbeat: nothing further was reported.
            assert!(next().starts_with(prefix));
            drop(reporter);
            worker.join().unwrap();
        }
    }
}
