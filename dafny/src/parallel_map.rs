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

    #[cfg(test)]
    mod tests {
        use super::_default;
        use dafny_runtime::{DafnyInt, Sequence};
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::Arc;

        // Results keep their inputs' positions and every input is applied exactly once,
        // with fewer, as many, and more inputs than workers.
        #[test]
        fn applies_each_input_once_in_order() {
            for count in [0, 1, super::workers(), 1001] {
                let calls = Arc::new(AtomicUsize::new(0));
                let seen = calls.clone();
                let square: Arc<dyn Fn(&usize) -> usize + Send + Sync> = Arc::new(move |value| {
                    seen.fetch_add(1, Ordering::Relaxed);
                    value * value
                });
                let inputs = Sequence::from_array_owned((0..count).collect());
                let outputs = _default::Map(&square, &inputs);
                assert_eq!(
                    outputs.to_array().to_vec(),
                    (0..count).map(|i| i * i).collect::<Vec<_>>()
                );
                assert_eq!(calls.load(Ordering::Relaxed), count);
            }
        }

        #[test]
        fn batch_size_keeps_every_worker_busy() {
            assert!(_default::BatchSize() >= DafnyInt::from(super::workers().max(256)));
        }
    }
}
