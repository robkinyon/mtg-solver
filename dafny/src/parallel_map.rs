pub mod ParallelMap {
    use dafny_runtime::{DafnyInt, DafnyType, Sequence};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    pub struct _default;

    fn workers() -> usize {
        std::thread::available_parallelism().map_or(1, |count| count.get())
    }

    impl _default {
        /// Keep a bounded number of pending results while allowing all available cores to work.
        pub fn BatchSize() -> DafnyInt {
            DafnyInt::from(workers().max(256))
        }

        /// Apply a pure function to each input, keeping each result at its input's position.
        pub fn Map<A: DafnyType + Send + Sync, B: DafnyType + Send + Sync>(
            f: &Arc<dyn Fn(&A) -> B + Send + Sync>,
            inputs: &Sequence<A>,
        ) -> Sequence<B> {
            let inputs = inputs.to_array();
            let workers = workers().min(inputs.len());
            let pending = AtomicUsize::new(0);
            let run_worker = || {
                let mut results = Vec::new();
                loop {
                    let index = pending.fetch_add(1, Ordering::Relaxed);
                    let Some(input) = inputs.get(index) else {
                        break;
                    };
                    results.push((index, f(input)));
                }
                results
            };
            let results = std::thread::scope(|scope| {
                let handles: Vec<_> = (1..workers).map(|_| scope.spawn(&run_worker)).collect();
                let mut results = vec![None; inputs.len()];
                for (index, result) in run_worker().into_iter().chain(
                    handles
                        .into_iter()
                        .flat_map(|handle| handle.join().expect("parallel map worker failed")),
                ) {
                    results[index] = Some(result);
                }
                results
                    .into_iter()
                    .map(|result| result.expect("missing parallel result"))
                    .collect()
            });
            Sequence::from_array_owned(results)
        }
    }
}
