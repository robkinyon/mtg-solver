pub mod NativeMap {
    use crate::Deal::Opening;
    use crate::Decks::Deck;
    use crate::GoldfishGame::State;
    use crate::Mana::{Color, ManaPool, TapSource};
    use crate::MatchPlay::{ActivePosition, MatchKey, Player, Side};
    use crate::TurnEngine::{GameState, PlayPhase};
    use dafny_runtime::{DafnyInt, DafnyType, Object, Sequence};
    use std::collections::HashMap;
    use std::sync::{Arc, Mutex};

    /// The memory limit applies to resident memory, observed while the program
    /// runs. A failed allocation cannot be handled as an error, so the program
    /// checks itself instead: near the limit, weight maps are told to keep fewer
    /// entries, and the solver counts what they shed as unknown. At the limit,
    /// which shedding cannot relieve when other data holds the memory, the
    /// program stops with a message.
    pub mod memory {
        use std::sync::atomic::{AtomicU64, Ordering};
        use std::sync::{Arc, Mutex};
        use std::time::Duration;

        const MEBIBYTE: u64 = 1 << 20;
        /// A map is never told to keep fewer entries than this.
        const FEWEST_ENTRIES: usize = 1024;
        /// Free system memory below which the program sheds entries, and stops.
        const SPARE_TO_SHED: u64 = 256 * MEBIBYTE;
        const SPARE_TO_STOP: u64 = 64 * MEBIBYTE;
        /// Measured memory per distinct opening hand dealt, to say what a run needs.
        const BYTES_PER_OPENING: u64 = 2304;
        const POLL_EVERY: Duration = Duration::from_millis(10);

        struct Shedding {
            entries: usize,
            largest: usize,
            mark: u64,
        }

        struct Gauge {
            limit: u64,
            used: AtomicU64,
            shedding: Mutex<Shedding>,
        }

        static CURRENT: Mutex<Option<Arc<Gauge>>> = Mutex::new(None);

        /// Distinct opening hands the run is about to deal.
        static OPENINGS: AtomicU64 = AtomicU64::new(0);

        impl Gauge {
            fn new(limit: u64) -> Self {
                Gauge {
                    limit,
                    used: AtomicU64::new(0),
                    shedding: Mutex::new(Shedding {
                        entries: usize::MAX,
                        largest: 0,
                        mark: limit / 100 * 85,
                    }),
                }
            }

            /// Record the memory in use and report whether the program must stop.
            fn observe(&self, used: u64, spare: u64) -> bool {
                let stop = used > self.limit - self.limit / 32 || spare < SPARE_TO_STOP;
                let used = if spare < SPARE_TO_SHED {
                    used.max(self.limit / 10 * 9)
                } else {
                    used
                };
                self.used.store(used, Ordering::Relaxed);
                stop
            }

            /// How many entries a map of the given size may keep.
            fn allow(&self, size: usize) -> usize {
                let used = self.used.load(Ordering::Relaxed);
                let mut shedding = self.shedding.lock().unwrap();
                shedding.largest = shedding.largest.max(size);
                if used > self.limit - self.limit / 12 {
                    shedding.entries = FEWEST_ENTRIES;
                } else if used > shedding.mark {
                    // Memory already taken is reused, so shrinking until use
                    // stops growing is enough.
                    let kept = shedding.entries.min(shedding.largest) / 4 * 3;
                    shedding.entries = kept.max(FEWEST_ENTRIES);
                    shedding.mark = used + self.limit / 50;
                }
                shedding.entries
            }

            fn message(&self, used: u64, spare: u64) -> String {
                let mut text = if spare < SPARE_TO_STOP {
                    "Out of memory: the system has no memory left for this run.".to_owned()
                } else {
                    format!(
                        "Out of memory: this run uses {} of the {} that --max-ram allows and cannot shrink.",
                        mebibytes(used),
                        mebibytes(self.limit)
                    )
                };
                // The runtime and the catalog alone need some tens of mebibytes.
                let mut need = self.limit.saturating_mul(2).max(64 * MEBIBYTE);
                let hands = OPENINGS.load(Ordering::Relaxed);
                let dealing = hands.saturating_mul(BYTES_PER_OPENING);
                if dealing > self.limit {
                    need = dealing / 4 * 5;
                    text += &format!(
                        " Dealing its {hands} distinct opening hands alone takes about {}.",
                        mebibytes(dealing)
                    );
                }
                text + &format!(" Raise --max-ram to about {} or more.", mebibytes(need))
            }
        }

        fn mebibytes(bytes: u64) -> String {
            format!("{} MiB", bytes.div_ceil(MEBIBYTE))
        }

        /// Add up the named fields of a /proc file, which are in kibibytes.
        fn proc_bytes(path: &str, missing: u64, fields: &[&str]) -> u64 {
            let Ok(text) = std::fs::read_to_string(path) else {
                return missing;
            };
            text.lines()
                .filter_map(|line| line.split_once(':'))
                .filter(|(name, _)| fields.contains(name))
                .filter_map(|(_, rest)| rest.trim().trim_end_matches(" kB").parse::<u64>().ok())
                .sum::<u64>()
                * 1024
        }

        /// Limit the resident memory of the program. Once a run cannot stay
        /// within `limit` bytes, `stop` is called with a message saying so.
        pub fn guard(limit: u64, stop: impl Fn(String) + Send + 'static) {
            let gauge = Arc::new(Gauge::new(limit));
            OPENINGS.store(0, Ordering::Relaxed);
            *CURRENT.lock().unwrap() = Some(gauge.clone());
            let check = move || {
                let used = proc_bytes("/proc/self/status", 0, &["VmRSS", "VmSwap"]);
                let spare = proc_bytes("/proc/meminfo", u64::MAX, &["MemAvailable"]);
                let full = gauge.observe(used, spare);
                if full {
                    stop(gauge.message(used, spare));
                }
                full
            };
            if !check() {
                std::thread::spawn(move || {
                    while !check() {
                        std::thread::sleep(POLL_EVERY);
                    }
                });
            }
        }

        /// Record how many distinct opening hands of `draw` cards the decks have,
        /// each a list of copies per card.
        pub fn expect(draw: usize, decks: &[&[usize]]) {
            let total = decks
                .iter()
                .map(|deck| {
                    let hand = draw.min(deck.iter().sum());
                    // ways[n] counts the hands of n cards from the types seen so far.
                    let mut ways = vec![0_u64; hand + 1];
                    ways[0] = 1;
                    for &copies in *deck {
                        for n in (1..=hand).rev() {
                            for taken in 1..=copies.min(n) {
                                ways[n] += ways[n - taken];
                            }
                        }
                    }
                    ways[hand]
                })
                .sum();
            OPENINGS.store(total, Ordering::Relaxed);
        }

        /// The most entries a map of the given size may keep, if a limit is set.
        pub(super) fn allowed(size: usize) -> Option<usize> {
            let current = CURRENT.lock().unwrap();
            current.as_ref().map(|gauge| gauge.allow(size))
        }

        #[cfg(test)]
        mod tests {
            use super::*;
            use crate::NativeMap::WeightMap;
            use dafny_runtime::DafnyInt;
            use std::sync::mpsc::channel;

            #[test]
            fn allowance_shrinks_as_memory_fills() {
                const LIMIT: u64 = 1200 * MEBIBYTE;
                let gauge = Gauge::new(LIMIT);
                for (used, size, want, stop) in [
                    (LIMIT / 2, 100_000, usize::MAX, false),
                    // Past the mark, keep three quarters of the largest map seen.
                    (LIMIT / 100 * 86, 80_000, 75_000, false),
                    // No further growth, no further shrinking.
                    (LIMIT / 100 * 86, 90_000, 75_000, false),
                    (LIMIT / 100 * 89, 90_000, 56_250, false),
                    (LIMIT - LIMIT / 16, 90_000, FEWEST_ENTRIES, false),
                    (LIMIT, 0, FEWEST_ENTRIES, true),
                ] {
                    assert_eq!(gauge.observe(used, u64::MAX), stop);
                    assert_eq!(gauge.allow(size), want, "used {used} size {size}");
                }
            }

            // A system short of memory sheds entries and then stops, whatever the limit.
            #[test]
            fn low_free_memory_counts_as_pressure() {
                let gauge = Gauge::new(1000 * MEBIBYTE);
                assert!(!gauge.observe(MEBIBYTE, SPARE_TO_SHED - 1));
                assert_eq!(gauge.allow(8000), 6000);
                assert!(gauge.observe(MEBIBYTE, SPARE_TO_STOP - 1));
                assert!(gauge.message(MEBIBYTE, 0).contains("no memory left"));
            }

            #[test]
            fn proc_fields_are_added_in_bytes() {
                assert!(proc_bytes("/proc/self/status", 0, &["VmRSS", "VmSwap"]) > MEBIBYTE);
                assert_eq!(proc_bytes("/proc/self/absent", 7, &["VmRSS"]), 7);
            }

            // One test, since the gauge and the count of opening hands are global.
            #[test]
            fn guard_bounds_a_map_stops_and_says_what_is_needed() {
                let store = WeightMap::<crate::GoldfishGame::State>::_allocate_object();
                let map = store.as_ref();
                let budget = DafnyInt::from(5_usize);
                assert_eq!(map.Allowance(&budget), budget);

                let (sender, stops) = channel();
                guard(MEBIBYTE, move |message| sender.send(message).unwrap());
                let message = stops.recv().unwrap();
                assert!(message.contains("Raise --max-ram to about 64 MiB"), "{message}");
                assert!(!message.contains("opening"), "{message}");
                assert_eq!(map.Allowance(&budget), budget);
                let huge = DafnyInt::from(1_usize << 40);
                assert_eq!(map.Allowance(&huge), DafnyInt::from(FEWEST_ENTRIES));

                // Seven of eight distinct cards, and every way to fill seven from two types.
                expect(7, &[&[1; 8], &[10, 10]]);
                assert_eq!(OPENINGS.load(Ordering::Relaxed), 16);
                expect(7, &[&[2, 1], &[]]);
                assert_eq!(OPENINGS.load(Ordering::Relaxed), 2);
                OPENINGS.store(1024, Ordering::Relaxed);
                let message = Gauge::new(MEBIBYTE).message(2 * MEBIBYTE, u64::MAX);
                for part in [
                    "1024 distinct opening hands alone takes about 3 MiB",
                    "about 3 MiB or more",
                ] {
                    assert!(message.contains(part), "{message}");
                }

                // A limit passed only later is caught by the watching thread.
                let limit = proc_bytes("/proc/self/status", 0, &["VmRSS"]) + 64 * MEBIBYTE;
                let (sender, stops) = channel();
                guard(limit, move |message| sender.send(message).unwrap());
                assert!(stops.recv_timeout(5 * POLL_EVERY).is_err());
                let filler = vec![1_u8; 128 << 20];
                assert!(stops.recv_timeout(Duration::from_secs(30)).is_ok());
                drop(std::hint::black_box(filler));
                *CURRENT.lock().unwrap() = None;
            }
        }
    }

    /// A key that a weight map stores as bytes. `pack` must be injective and lossless,
    /// and `unpack` reads back a packed value.
    pub trait PackedKey {
        fn pack(&self, out: &mut Vec<u8>);
        fn unpack(input: &mut &[u8]) -> Self;
    }

    fn byte(input: &mut &[u8]) -> u8 {
        let (&first, rest) = input.split_first().expect("truncated packed key");
        *input = rest;
        first
    }

    // A natural below the escape byte is one byte. A larger one is the escape, its
    // byte length, and its big-endian bytes, so no value is ever truncated.
    const ESCAPE: u8 = u8::MAX;

    fn pack_length(mut length: usize, out: &mut Vec<u8>) {
        while length >= 0x80 {
            out.push(length as u8 | 0x80);
            length >>= 7;
        }
        out.push(length as u8);
    }

    fn unpack_length(input: &mut &[u8]) -> usize {
        let mut length = 0;
        let mut shift = 0;
        loop {
            let next = byte(input);
            length |= usize::from(next & 0x7f) << shift;
            if next < 0x80 {
                return length;
            }
            shift += 7;
        }
    }

    // Counts are almost always tiny, so decoded keys share one value for each.
    thread_local! {
        static SMALL: Vec<DafnyInt> = (0..usize::from(ESCAPE)).map(DafnyInt::from).collect();
    }

    fn small(value: u8) -> DafnyInt {
        SMALL.with(|values| values[usize::from(value)].clone())
    }

    impl PackedKey for DafnyInt {
        fn pack(&self, out: &mut Vec<u8>) {
            assert!(*self >= small(0), "negative natural in a packed key");
            // The common case reads the value in place, without allocating.
            let number = self.as_ref();
            if number.bits() <= 8 {
                let value = number.iter_u32_digits().next().unwrap_or(0) as u8;
                if value < ESCAPE {
                    out.push(value);
                    return;
                }
            }
            let (_, magnitude) = number.to_bytes_be();
            out.push(ESCAPE);
            pack_length(magnitude.len(), out);
            out.extend_from_slice(&magnitude);
        }

        fn unpack(input: &mut &[u8]) -> Self {
            let first = byte(input);
            if first < ESCAPE {
                return small(first);
            }
            let radix = DafnyInt::from(256_usize);
            (0..unpack_length(input)).fold(DafnyInt::from(0_usize), |value, _| {
                value * radix.clone() + DafnyInt::from(usize::from(byte(input)))
            })
        }
    }

    impl<T: PackedKey> PackedKey for Arc<T> {
        fn pack(&self, out: &mut Vec<u8>) {
            self.as_ref().pack(out);
        }

        fn unpack(input: &mut &[u8]) -> Self {
            Arc::new(T::unpack(input))
        }
    }

    impl<T: PackedKey + DafnyType> PackedKey for Sequence<T> {
        fn pack(&self, out: &mut Vec<u8>) {
            let values = self.to_array();
            pack_length(values.len(), out);
            for value in values.iter() {
                value.pack(out);
            }
        }

        fn unpack(input: &mut &[u8]) -> Self {
            let length = unpack_length(input);
            Sequence::from_array_owned((0..length).map(|_| T::unpack(input)).collect())
        }
    }

    impl PackedKey for Color {
        fn pack(&self, out: &mut Vec<u8>) {
            out.push(match self {
                Color::White {} => 0,
                Color::Blue {} => 1,
                Color::Black {} => 2,
                Color::Red {} => 3,
                Color::Green {} => 4,
                Color::Colorless {} => 5,
            });
        }

        fn unpack(input: &mut &[u8]) -> Self {
            match byte(input) {
                0 => Color::White {},
                1 => Color::Blue {},
                2 => Color::Black {},
                3 => Color::Red {},
                4 => Color::Green {},
                5 => Color::Colorless {},
                other => panic!("unknown color {other} in a packed key"),
            }
        }
    }

    impl PackedKey for PlayPhase {
        fn pack(&self, out: &mut Vec<u8>) {
            out.push(match self {
                PlayPhase::LandPhase {} => 0,
                PlayPhase::SpellPhase {} => 1,
            });
        }

        fn unpack(input: &mut &[u8]) -> Self {
            match byte(input) {
                0 => PlayPhase::LandPhase {},
                1 => PlayPhase::SpellPhase {},
                other => panic!("unknown phase {other} in a packed key"),
            }
        }
    }

    impl PackedKey for Side {
        fn pack(&self, out: &mut Vec<u8>) {
            out.push(match self {
                Side::A {} => 0,
                Side::B {} => 1,
            });
        }

        fn unpack(input: &mut &[u8]) -> Self {
            match byte(input) {
                0 => Side::A {},
                1 => Side::B {},
                other => panic!("unknown side {other} in a packed key"),
            }
        }
    }

    impl PackedKey for bool {
        fn pack(&self, out: &mut Vec<u8>) {
            out.push(u8::from(*self));
        }

        fn unpack(input: &mut &[u8]) -> Self {
            match byte(input) {
                0 => false,
                1 => true,
                other => panic!("unknown flag {other} in a packed key"),
            }
        }
    }

    // Encode the fields in the order listed. The pattern names every field, so a
    // new field does not compile until it is encoded.
    // A field listed as zero is not encoded: every packed value holds zero there.
    macro_rules! packed_record {
        ($kind:ident { $($field:ident),+ } $(zero $($zero:ident),+)?) => {
            impl PackedKey for $kind {
                fn pack(&self, out: &mut Vec<u8>) {
                    let $kind::$kind { $($field,)+ $($($zero: _,)+)? } = self;
                    $($field.pack(out);)+
                }

                fn unpack(input: &mut &[u8]) -> Self {
                    $(let $field = PackedKey::unpack(input);)+
                    $kind::$kind { $($field,)+ $($($zero: Default::default(),)+)? }
                }
            }
        };
    }

    packed_record!(Deck { counts });
    packed_record!(Opening { hand, library });
    packed_record!(ManaPool {
        white,
        blue,
        black,
        red,
        green,
        colorless
    });
    packed_record!(TapSource {
        index,
        colors,
        copies
    });
    packed_record!(GameState {
        hand,
        permanents,
        mana,
        life,
        turn,
        landPlaysThisTurn,
        phase,
        sources,
        owed,
        milling
    } zero budget, seen, regrowths);
    packed_record!(State { game, remaining });
    packed_record!(ActivePosition {
        hand,
        permanents,
        library,
        life,
        turn
    });
    packed_record!(Player {
        hand,
        permanents,
        library,
        life,
        turn,
        tapped,
        readySources
    });
    packed_record!(MatchKey {
        position,
        defender,
        active,
        skipDraw,
        owed,
        milling
    });

    struct WeightStorage {
        positions: Option<HashMap<Arc<[u8]>, usize>>,
        entries: Vec<(Arc<[u8]>, DafnyInt)>,
        scratch: Vec<u8>,
        /// Whether the entries are ordered heaviest first, so that the last is lightest.
        ordered: bool,
    }

    /// A dense collection of weighted keys, each stored once as packed bytes. The
    /// hash table only indexes the entries, so consuming the collection needs no
    /// separate pending list.
    pub struct WeightMap<K> {
        storage: Mutex<WeightStorage>,
        key: std::marker::PhantomData<fn(K) -> K>,
    }

    impl<K: PackedKey> WeightMap<K> {
        pub fn _allocate_object() -> Object<Self> {
            Object::new(Self {
                storage: Mutex::new(WeightStorage {
                    positions: Some(HashMap::new()),
                    entries: Vec::new(),
                    scratch: Vec::new(),
                    ordered: false,
                }),
                key: std::marker::PhantomData,
            })
        }

        pub fn Empty(&self) -> bool {
            self.storage.lock().unwrap().entries.is_empty()
        }

        pub fn Size(&self) -> DafnyInt {
            DafnyInt::from(self.storage.lock().unwrap().entries.len())
        }

        /// Merge into an existing entry without allocating, or store the new key.
        pub fn AddWeight(&self, key: &K, amount: &DafnyInt) {
            let mut storage = self.storage.lock().unwrap();
            let WeightStorage {
                positions,
                entries,
                scratch,
                ordered,
            } = &mut *storage;
            *ordered = false;
            // Draining invalidates the index. Rebuild it only if a caller
            // interleaves insertion with removal.
            let index = positions.get_or_insert_with(|| {
                entries
                    .iter()
                    .enumerate()
                    .map(|(i, (key, _))| (key.clone(), i))
                    .collect()
            });
            scratch.clear();
            key.pack(scratch);
            if let Some(&position) = index.get(scratch.as_slice()) {
                let weight = &mut entries[position].1;
                *weight = weight.clone() + amount.clone();
            } else {
                let encoding: Arc<[u8]> = Arc::from(scratch.as_slice());
                index.insert(encoding.clone(), entries.len());
                entries.push((encoding, amount.clone()));
            }
        }

        /// The budget, or less when the process nears its memory limit.
        pub fn Allowance(&self, budget: &DafnyInt) -> DafnyInt {
            let size = self.storage.lock().unwrap().entries.len();
            // Called for every transition, so an unpressed map builds no integer.
            match memory::allowed(size) {
                Some(entries) if entries != usize::MAX => {
                    DafnyInt::from(entries).min(budget.clone())
                }
                _ => budget.clone(),
            }
        }

        /// The usual drain phase needs only the dense entries, not the lookup index.
        pub fn TakeWeight(&self) -> (K, DafnyInt) {
            let mut storage = self.storage.lock().unwrap();
            storage.positions = None;
            Self::decode(storage.entries.pop().expect("nonempty weight map"))
        }

        /// Remove an entry of least weight. The stable sort orders equal weights by
        /// insertion history, and the sorted order serves later calls. The index is
        /// kept, so that shedding between insertions does not rebuild it.
        pub fn TakeLightest(&self) -> (K, DafnyInt) {
            let mut storage = self.storage.lock().unwrap();
            let WeightStorage {
                positions,
                entries,
                ordered,
                ..
            } = &mut *storage;
            if !*ordered {
                entries.sort_by(|a, b| b.1.cmp(&a.1));
                if let Some(index) = positions {
                    for (position, (key, _)) in entries.iter().enumerate() {
                        index.insert(key.clone(), position);
                    }
                }
                *ordered = true;
            }
            let entry = entries.pop().expect("nonempty weight map");
            if let Some(index) = positions {
                index.remove(&entry.0);
            }
            Self::decode(entry)
        }

        fn decode((encoding, weight): (Arc<[u8]>, DafnyInt)) -> (K, DafnyInt) {
            let mut input = &encoding[..];
            let key = K::unpack(&mut input);
            assert!(input.is_empty(), "packed key has unread bytes");
            (key, weight)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{PackedKey, WeightMap};
        use crate::Deal::Opening;
        use crate::GoldfishGame::State;
        use crate::Mana::{Color, ManaPool, TapSource};
        use crate::MatchPlay::{ActivePosition, MatchKey, Player, Side};
        use crate::TurnEngine::{GameState, PlayPhase};
        use dafny_runtime::{DafnyInt, DafnyType, Sequence};
        use std::sync::Arc;

        impl PackedKey for &'static str {
            fn pack(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(self.as_bytes());
            }

            fn unpack(input: &mut &[u8]) -> Self {
                let name = std::mem::take(input);
                Box::leak(String::from_utf8(name.to_vec()).unwrap().into_boxed_str())
            }
        }

        fn number(text: &str) -> DafnyInt {
            DafnyInt::parse_bytes(text.as_bytes(), 10)
        }

        fn seq<T: DafnyType>(values: &[T]) -> Sequence<T> {
            Sequence::from_array_owned(values.to_vec())
        }

        /// Every key must come back equal, consume all its bytes, and encode differently.
        fn round_trips<K: PackedKey + PartialEq + std::fmt::Debug>(keys: &[K]) {
            let mut seen = std::collections::HashSet::new();
            for key in keys {
                let mut encoding = Vec::new();
                key.pack(&mut encoding);
                let mut input = encoding.as_slice();
                assert_eq!(&K::unpack(&mut input), key);
                assert!(input.is_empty());
                assert!(seen.insert(encoding), "unequal keys share an encoding");
            }
        }

        #[test]
        fn naturals_keep_every_bit() {
            round_trips(
                &[
                    "0",
                    "1",
                    "254",
                    "255",
                    "256",
                    "65536",
                    "18446744073709551615",
                    "18446744073709551616",
                    "340282366920938463463374607431768211457",
                ]
                .map(number),
            );
        }

        #[test]
        fn every_color_round_trips_with_its_own_byte() {
            round_trips(&[
                Color::White {},
                Color::Blue {},
                Color::Black {},
                Color::Red {},
                Color::Green {},
                Color::Colorless {},
            ]);
        }

        // A key that does not describe a value must stop the program, not decode to another one.
        #[test]
        fn corrupt_keys_stop_the_program() {
            fn message<T>(run: impl FnOnce() -> T + std::panic::UnwindSafe) -> String {
                let panic = std::panic::catch_unwind(run)
                    .err()
                    .expect("the corrupt key was accepted");
                panic
                    .downcast_ref::<String>()
                    .cloned()
                    .unwrap_or_else(|| (*panic.downcast_ref::<&str>().unwrap()).to_owned())
            }
            fn decode<T: PackedKey>(mut input: &[u8]) -> T {
                T::unpack(&mut input)
            }
            for (got, expected) in [
                (message(|| decode::<Color>(&[6])), "unknown color 6"),
                (message(|| decode::<PlayPhase>(&[2])), "unknown phase 2"),
                (message(|| decode::<Side>(&[2])), "unknown side 2"),
                (message(|| decode::<bool>(&[2])), "unknown flag 2"),
                (message(|| decode::<bool>(&[])), "truncated packed key"),
                (
                    message(|| number("-1").pack(&mut Vec::new())),
                    "negative natural",
                ),
                (
                    message(|| {
                        let store = WeightMap::_allocate_object();
                        store.as_ref().AddWeight(&Short, &number("1"));
                        store.as_ref().TakeWeight()
                    }),
                    "packed key has unread bytes",
                ),
            ] {
                assert!(got.contains(expected), "{got:?} lacks {expected:?}");
            }
        }

        /// A key that packs a byte it never reads back.
        struct Short;

        impl PackedKey for Short {
            fn pack(&self, out: &mut Vec<u8>) {
                out.push(0);
            }

            fn unpack(_: &mut &[u8]) -> Self {
                Short
            }
        }

        #[test]
        fn packed_states_round_trip_and_stay_distinct() {
            let large =
                seq(&["0", "254", "255", "340282366920938463463374607431768211456"].map(number));
            // More cards than one length byte holds.
            let many = seq(&(0..300_usize).map(DafnyInt::from).collect::<Vec<_>>());
            let empty = seq::<DafnyInt>(&[]);
            let source = Arc::new(TapSource::TapSource {
                index: number("255"),
                colors: seq(&[Arc::new(Color::Red {}), Arc::new(Color::Colorless {})]),
                copies: number("2"),
            });
            let sources = seq(&[source.clone(), source]);
            let draw = |hand: &Sequence<DafnyInt>,
                        permanents: &Sequence<DafnyInt>,
                        life: &str,
                        phase: PlayPhase| {
                Arc::new(State::State {
                    game: Arc::new(GameState::GameState {
                        hand: hand.clone(),
                        permanents: permanents.clone(),
                        mana: Arc::new(ManaPool::ManaPool {
                            white: number(life),
                            blue: number("1"),
                            black: number("2"),
                            red: number("3"),
                            green: number("4"),
                            colorless: number("5"),
                        }),
                        life: number(life),
                        turn: number("6"),
                        landPlaysThisTurn: number("7"),
                        phase: Arc::new(phase),
                        sources: sources.clone(),
                        budget: number("0"),
                        owed: number(life),
                        milling: number("9"),
                        seen: Sequence::from_array_owned(Vec::new()),
                        regrowths: number("0"),
                    }),
                    remaining: large.clone(),
                })
            };
            round_trips(&[
                draw(&empty, &empty, "0", PlayPhase::LandPhase {}),
                draw(&empty, &empty, "0", PlayPhase::SpellPhase {}),
                draw(
                    &large,
                    &many,
                    "18446744073709551616",
                    PlayPhase::LandPhase {},
                ),
                draw(
                    &large,
                    &many,
                    "18446744073709551617",
                    PlayPhase::LandPhase {},
                ),
                draw(&many, &large, "20", PlayPhase::SpellPhase {}),
            ]);

            let key = |hand: &Sequence<DafnyInt>,
                       tapped: &Sequence<DafnyInt>,
                       active: Side,
                       skipDraw: bool| {
                let library = Arc::new(crate::Decks::Deck::Deck {
                    counts: many.clone(),
                });
                Arc::new(MatchKey::MatchKey {
                    position: Arc::new(ActivePosition::ActivePosition {
                        hand: hand.clone(),
                        permanents: large.clone(),
                        library: library.clone(),
                        life: number("1"),
                        turn: number("2"),
                    }),
                    defender: Arc::new(Player::Player {
                        hand: large.clone(),
                        permanents: empty.clone(),
                        library,
                        life: number("3"),
                        turn: number("4"),
                        tapped: tapped.clone(),
                        readySources: sources.clone(),
                    }),
                    active: Arc::new(active),
                    skipDraw,
                    owed: number("5"),
                    milling: number("6"),
                })
            };
            let opening = |hand: &Sequence<DafnyInt>, counts: &Sequence<DafnyInt>| {
                Arc::new(Opening::Opening {
                    hand: hand.clone(),
                    library: Arc::new(crate::Decks::Deck::Deck {
                        counts: counts.clone(),
                    }),
                })
            };
            round_trips(&[
                opening(&empty, &empty),
                opening(&large, &many),
                opening(&many, &large),
            ]);
            round_trips(&[
                key(&empty, &empty, Side::A {}, false),
                key(&empty, &large, Side::A {}, false),
                key(&large, &empty, Side::A {}, false),
                key(&empty, &empty, Side::B {}, false),
                key(&empty, &empty, Side::A {}, true),
            ]);
        }

        /// Test threads have small stacks, so a deeply nested opening list overflows.
        #[test]
        fn dealing_a_large_deck_keeps_the_stack_shallow() {
            let counts = [12, 12, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
                .map(|count: usize| DafnyInt::from(count));
            let deck = Arc::new(crate::Decks::Deck::Deck {
                counts: seq(&counts),
            });
            let openers = crate::Deal::_default::Hands(&deck, &DafnyInt::from(7_usize));
            assert_eq!(openers.cardinality_usize(), 70800);
        }

        #[test]
        fn takes_lightest_keeping_merges_and_breaking_ties_by_insertion() {
            let store = WeightMap::_allocate_object();
            let map = store.as_ref();
            let weight = |value: usize| DafnyInt::from(value);
            for key in ["a", "b", "c", "d"] {
                map.AddWeight(&key, &weight(2));
            }
            map.AddWeight(&"a", &weight(1));
            assert_eq!(map.TakeLightest(), ("d", weight(2)));
            // The index survives shedding: kept keys merge and shed keys start again.
            map.AddWeight(&"b", &weight(5));
            map.AddWeight(&"d", &weight(1));
            assert_eq!(map.TakeLightest(), ("d", weight(1)));
            assert_eq!(map.TakeLightest(), ("c", weight(2)));
            assert_eq!(map.TakeLightest(), ("a", weight(3)));
            assert_eq!(map.TakeLightest(), ("b", weight(7)));
            assert!(map.Empty());
            // TakeWeight drops the index, which the sort must then leave absent.
            for key in ["a", "b", "c"] {
                map.AddWeight(&key, &weight(1));
            }
            assert_eq!(map.TakeWeight(), ("c", weight(1)));
            assert_eq!(map.TakeLightest(), ("b", weight(1)));
            assert_eq!(map.TakeLightest(), ("a", weight(1)));
        }

        #[test]
        fn merges_weights_and_consumes_each_key_once() {
            let store = WeightMap::_allocate_object();
            let map = store.as_ref();
            let large = DafnyInt::from(u128::MAX);
            map.AddWeight(&"a", &large);
            map.AddWeight(&"b", &DafnyInt::from(2_usize));
            map.AddWeight(&"a", &DafnyInt::from(1_usize));
            assert_eq!(map.Size(), DafnyInt::from(2_usize));
            assert_eq!(map.TakeWeight(), ("b", DafnyInt::from(2_usize)));
            map.AddWeight(&"a", &DafnyInt::from(2_usize));
            map.AddWeight(&"c", &DafnyInt::from(4_usize));
            assert_eq!(map.TakeWeight(), ("c", DafnyInt::from(4_usize)));
            assert_eq!(map.TakeWeight(), ("a", large + DafnyInt::from(3_usize)));
            assert!(map.Empty());
            map.AddWeight(&"a", &DafnyInt::from(3_usize));
            assert_eq!(map.TakeWeight(), ("a", DafnyInt::from(3_usize)));
            assert!(map.Empty());
        }
    }
}
