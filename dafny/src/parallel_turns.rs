pub mod ParallelTurns {
    use crate::Lookahead;
    use crate::TurnEngine::{CardBehavior, GameState};
    use dafny_runtime::{DafnyInt, Object, Rc, Sequence};
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub struct _default;

    fn workers() -> usize {
        std::thread::available_parallelism().map_or(1, |count| count.get())
    }

    impl _default {
        /// Keep a bounded number of pending results while allowing all available cores to work.
        pub fn BatchSize() -> DafnyInt {
            DafnyInt::from(workers().max(256))
        }

        /// Run the verified draw simulation independently for every input, in input order.
        pub fn RunBatch(
            inputs: &Sequence<(Rc<GameState>, Sequence<DafnyInt>)>,
            cards: &Sequence<Object<dyn CardBehavior>>,
            horizon: &DafnyInt,
        ) -> Sequence<Sequence<Rc<GameState>>> {
            let inputs = inputs.to_array();
            if inputs.is_empty() {
                return Sequence::from_array_owned(Vec::new());
            }
            let workers = workers().min(inputs.len());
            if workers == 1 {
                return Sequence::from_array_owned(
                    inputs
                        .iter()
                        .map(|(state, remaining)| {
                            Lookahead::_default::RunDrawTurns(state, remaining, cards, horizon)
                        })
                        .collect(),
                );
            }
            let pending = AtomicUsize::new(0);
            let run_worker = || {
                // Keep the catalog sequence's reference count local to the worker.
                let cards = Sequence::from_array_owned(cards.to_array().as_ref().clone());
                let mut results = Vec::new();
                loop {
                    let index = pending.fetch_add(1, Ordering::Relaxed);
                    let Some((state, remaining)) = inputs.get(index) else {
                        break;
                    };
                    results.push((
                        index,
                        Lookahead::_default::RunDrawTurns(state, remaining, &cards, horizon),
                    ));
                }
                results
            };
            let results = std::thread::scope(|scope| {
                let handles: Vec<_> = (1..workers).map(|_| scope.spawn(&run_worker)).collect();
                let mut results = vec![None; inputs.len()];
                for (index, turns) in run_worker().into_iter().chain(
                    handles
                        .into_iter()
                        .flat_map(|handle| handle.join().expect("draw simulation worker failed")),
                ) {
                    results[index] = Some(turns);
                }
                results
                    .into_iter()
                    .map(|result| result.expect("missing draw simulation"))
                    .collect()
            });
            Sequence::from_array_owned(results)
        }
    }
}
