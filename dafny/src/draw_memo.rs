pub mod NativeDrawMemo {
    use dafny_runtime::Object;
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::hash::Hash;

    pub struct Cache<K, V> {
        entries: RefCell<HashMap<K, V>>,
    }

    impl<K: Clone + Eq + Hash, V: Clone> Cache<K, V> {
        pub fn _allocate_object() -> Object<Self> {
            Object::new(Self {
                entries: RefCell::new(HashMap::new()),
            })
        }

        pub fn Get(&self, key: &K, fallback: &V) -> (bool, V) {
            match self.entries.borrow().get(key) {
                Some(value) => (true, value.clone()),
                None => (false, fallback.clone()),
            }
        }

        pub fn Put(&self, key: &K, value: &V) {
            self.entries.borrow_mut().insert(key.clone(), value.clone());
        }
    }
}
