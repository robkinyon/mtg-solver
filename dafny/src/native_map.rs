pub mod NativeMap {
    use dafny_runtime::{DafnyInt, Object};
    use std::collections::HashMap;
    use std::hash::Hash;
    use std::sync::Mutex;

    pub struct MutableMap<K, V> {
        entries: Mutex<HashMap<K, V>>,
    }

    impl<K: Clone + Eq + Hash, V: Clone> MutableMap<K, V> {
        /// Allocate one empty interior-mutable table using the object representation expected by
        /// generated Dafny code.
        pub fn _allocate_object() -> Object<Self> {
            Object::new(Self {
                entries: Mutex::new(HashMap::new()),
            })
        }

        /// Read the exact key and clone its value, reporting a miss separately from the fallback.
        pub fn Get(&self, key: &K, fallback: &V) -> (bool, V) {
            match self.entries.lock().unwrap().get(key) {
                Some(value) => (true, value.clone()),
                None => (false, fallback.clone()),
            }
        }

        /// Insert or replace the entry for a cloned key without changing other entries.
        pub fn Put(&self, key: &K, value: &V) {
            self.entries
                .lock()
                .unwrap()
                .insert(key.clone(), value.clone());
        }
    }

    struct WeightStorage<K> {
        positions: Option<HashMap<K, usize>>,
        entries: Vec<(K, DafnyInt)>,
    }

    /// A dense collection of weighted keys. The hash table only indexes the
    /// entries, so consuming the collection needs no separate pending list.
    pub struct WeightMap<K> {
        storage: Mutex<WeightStorage<K>>,
    }

    impl<K: Clone + Eq + Hash> WeightMap<K> {
        pub fn _allocate_object() -> Object<Self> {
            Object::new(Self {
                storage: Mutex::new(WeightStorage {
                    positions: Some(HashMap::new()),
                    entries: Vec::new(),
                }),
            })
        }

        pub fn Empty(&self) -> bool {
            self.storage.lock().unwrap().entries.is_empty()
        }

        pub fn Size(&self) -> DafnyInt {
            DafnyInt::from(self.storage.lock().unwrap().entries.len())
        }

        /// Use one hash-table entry operation for both lookup and insertion.
        pub fn AddWeight(&self, key: &K, amount: &DafnyInt) {
            use std::collections::hash_map::Entry;
            let mut storage = self.storage.lock().unwrap();
            let WeightStorage { positions, entries } = &mut *storage;
            // Draining invalidates the index. Rebuild it only if a caller
            // interleaves insertion with removal.
            let index = positions.get_or_insert_with(|| {
                entries
                    .iter()
                    .enumerate()
                    .map(|(i, (key, _))| (key.clone(), i))
                    .collect()
            });
            match index.entry(key.clone()) {
                Entry::Occupied(entry) => {
                    let weight = &mut entries[*entry.get()].1;
                    *weight = weight.clone() + amount.clone();
                }
                Entry::Vacant(entry) => {
                    entry.insert(entries.len());
                    entries.push((key.clone(), amount.clone()));
                }
            }
        }

        /// The usual drain phase needs only the dense entries, not the lookup index.
        pub fn TakeWeight(&self) -> (K, DafnyInt) {
            let mut storage = self.storage.lock().unwrap();
            storage.positions = None;
            storage.entries.pop().expect("nonempty weight map")
        }
    }

    #[cfg(test)]
    mod tests {
        use super::{MutableMap, WeightMap};
        use dafny_runtime::DafnyInt;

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

        #[test]
        fn distinguishes_missing_entries_from_stored_fallback_values() {
            let store = MutableMap::_allocate_object();
            let store = store.as_ref();
            assert_eq!(store.Get(&"state", &0), (false, 0));
            store.Put(&"state", &0);
            assert_eq!(store.Get(&"state", &0), (true, 0));
        }

        #[test]
        fn replaces_only_the_matching_key_and_keeps_instances_isolated() {
            let first = MutableMap::_allocate_object();
            let second = MutableMap::_allocate_object();
            first.as_ref().Put(&vec![1, 2], &10);
            first.as_ref().Put(&vec![2, 1], &20);
            first.as_ref().Put(&vec![1, 2], &30);
            assert_eq!(first.as_ref().Get(&vec![1, 2], &0), (true, 30));
            assert_eq!(first.as_ref().Get(&vec![2, 1], &0), (true, 20));
            assert_eq!(second.as_ref().Get(&vec![1, 2], &0), (false, 0));
        }
    }
}
