pub mod NativeFrontierWeights {
    use dafny_runtime::Object;
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::hash::Hash;

    pub struct WeightStore<K, V> {
        entries: RefCell<HashMap<K, V>>,
    }

    impl<K: Clone + Eq + Hash, V: Clone> WeightStore<K, V> {
        /// Allocate one empty interior-mutable table using the object representation expected by
        /// generated Dafny code.
        pub fn _allocate_object() -> Object<Self> {
            Object::new(Self {
                entries: RefCell::new(HashMap::new()),
            })
        }

        /// Read the exact key and clone its value, reporting a miss separately from the fallback.
        pub fn Get(&self, key: &K, fallback: &V) -> (bool, V) {
            match self.entries.borrow().get(key) {
                Some(value) => (true, value.clone()),
                None => (false, fallback.clone()),
            }
        }

        /// Insert or replace the entry for a cloned key without changing other entries.
        pub fn Put(&self, key: &K, value: &V) {
            self.entries.borrow_mut().insert(key.clone(), value.clone());
        }
    }

    #[cfg(test)]
    mod tests {
        use super::WeightStore;

        #[test]
        fn distinguishes_missing_entries_from_stored_fallback_values() {
            let store = WeightStore::_allocate_object();
            let store = store.as_ref();
            assert_eq!(store.Get(&"state", &0), (false, 0));
            store.Put(&"state", &0);
            assert_eq!(store.Get(&"state", &0), (true, 0));
        }

        #[test]
        fn replaces_only_the_matching_key_and_keeps_instances_isolated() {
            let first = WeightStore::_allocate_object();
            let second = WeightStore::_allocate_object();
            first.as_ref().Put(&vec![1, 2], &10);
            first.as_ref().Put(&vec![2, 1], &20);
            first.as_ref().Put(&vec![1, 2], &30);
            assert_eq!(first.as_ref().Get(&vec![1, 2], &0), (true, 30));
            assert_eq!(first.as_ref().Get(&vec![2, 1], &0), (true, 20));
            assert_eq!(second.as_ref().Get(&vec![1, 2], &0), (false, 0));
        }
    }
}
