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
