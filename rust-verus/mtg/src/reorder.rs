//! Why the order a card file is written in changes nothing (CARDS-2.1).

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::statements::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// Spec: CARDS-2.1
// Why: the same things paired off are the same things however they are listed.
proof fn lemma_paired<A>(place: Seq<int>, v: Seq<A>, w: Seq<A>)
    requires
        place.len() == v.len() == w.len(),
        place.no_duplicates(),
        forall|i: int|
            0 <= i < v.len() ==> 0 <= #[trigger] place[i] < w.len() && w[place[i]] == v[i],
    ensures
        v.to_multiset() == w.to_multiset(),
    decreases v.len(),
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    if v.len() == 0 {
        assert(v =~= w);
    } else {
        let n = v.len() - 1;
        let j = place[n];
        let rest = w.remove(j);
        let front = v.drop_last();
        let moved = Seq::new(
            n as nat,
            |i: int|
                if place[i] > j {
                    place[i] - 1
                } else {
                    place[i]
                },
        );
        assert forall|i: int| 0 <= i < n implies place[i] != j by {
            assert(place[i] != place[n]);
        }
        assert forall|a: int, b: int| 0 <= a < n && 0 <= b < n && a != b implies moved[a]
            != moved[b] by {
            assert(place[a] != place[b]);
        }
        assert forall|i: int| 0 <= i < front.len() implies 0 <= #[trigger] moved[i] < rest.len()
            && rest[moved[i]] == front[i] by {
            assert(w[place[i]] == v[i]);
            assert(place[i] != j);
        }
        lemma_paired(moved, front, rest);
        assert(v =~= front.push(v.last()));
        w.to_multiset_ensures();
        assert(rest.to_multiset() =~= w.to_multiset().remove(w[j]));
        assert(w.to_multiset().count(w[j]) > 0);
        assert(v.to_multiset() =~= w.to_multiset());
    }
}

// Spec: CARDS-2.1
// Why: keys that are all different have one value each.
proof fn lemma_field(t: Seq<(Seq<char>, Toml)>, i: int)
    requires
        0 <= i < t.len(),
        keys_in(t).no_duplicates(),
    ensures
        field(t, t[i].0) == Some(t[i].1),
    decreases t.len(),
{
    if i > 0 {
        assert(keys_in(t)[0] != keys_in(t)[i]);
        assert(keys_in(t.drop_first()) =~= keys_in(t).drop_first());
        lemma_field(t.drop_first(), i - 1);
    }
}

// Spec: CARDS-2.1
// Why: a key that no entry has has no value.
proof fn lemma_no_field(t: Seq<(Seq<char>, Toml)>, key: Seq<char>)
    ensures
        field(t, key) is Some <==> exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == key,
        field(t, key) is Some ==> exists|i: int|
            0 <= i < t.len() && (#[trigger] t[i]) == (key, field(t, key)->0),
    decreases t.len(),
{
    if t.len() > 0 {
        let rest = t.drop_first();
        lemma_no_field(rest, key);
        if t[0].0 == key {
            assert(t[0] == (key, field(t, key)->0));
        } else {
            if field(rest, key) is Some {
                let i = choose|i: int|
                    0 <= i < rest.len() && (#[trigger] rest[i]) == (key, field(rest, key)->0);
                assert(t[i + 1] == rest[i]);
            }
            assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == key implies field(
                t,
                key,
            ) is Some by {
                assert(rest[i - 1] == t[i]);
            }
        }
    }
}

spec fn keys_in(t: Seq<(Seq<char>, Toml)>) -> Seq<Seq<char>> {
    t.map_values(|e: (Seq<char>, Toml)| e.0)
}

// Spec: CARDS-2.1
// Why: a table with its entries moved is accepted when it was, and gives for
// each key a value related to the one it gave.
proof fn lemma_tables(
    x: Seq<(Seq<char>, Toml)>,
    y: Seq<(Seq<char>, Toml)>,
    alike: spec_fn(Seq<char>, Toml, Toml) -> bool,
    allowed: Seq<Seq<char>>,
)
    requires
        shuffled_items(x, y, by_key(alike)),
    ensures
        table_of(Toml::Table(x), allowed) is Some <==> table_of(Toml::Table(y), allowed) is Some,
        x.len() == y.len(),
        table_of(Toml::Table(x), allowed) is Some ==> forall|key: Seq<char>|
            {
                &&& #[trigger] field(x, key) is Some <==> field(y, key) is Some
                &&& field(x, key) is Some ==> alike(key, field(x, key)->0, field(y, key)->0)
            },
{
    broadcast use group_to_multiset_ensures;

    let same = by_key(alike);
    let place = choose|place: Seq<int>| #[trigger] pairs(place, x, y, same);
    let kx = keys_in(x);
    let ky = keys_in(y);
    assert forall|i: int| 0 <= i < kx.len() implies 0 <= #[trigger] place[i] < ky.len()
        && ky[place[i]] == kx[i] by {
        assert(same(x[i], y[place[i]]));
    }
    lemma_paired(place, kx, ky);
    assert(kx.len() == kx.to_multiset().len());
    assert(ky.len() == ky.to_multiset().len());
    assert(kx.no_duplicates() == ky.no_duplicates()) by {
        if kx.no_duplicates() {
            kx.lemma_multiset_has_no_duplicates();
            ky.lemma_multiset_has_no_duplicates_conv();
        }
        if ky.no_duplicates() {
            ky.lemma_multiset_has_no_duplicates();
            kx.lemma_multiset_has_no_duplicates_conv();
        }
    }
    assert((forall|i: int| 0 <= i < x.len() ==> allowed.contains(#[trigger] x[i].0)) == (
    forall|i: int| 0 <= i < y.len() ==> allowed.contains(#[trigger] y[i].0))) by {
        if forall|i: int| 0 <= i < x.len() ==> allowed.contains(#[trigger] x[i].0) {
            assert forall|i: int| 0 <= i < y.len() implies allowed.contains(#[trigger] y[i].0) by {
                assert(ky.to_multiset().count(ky[i]) > 0);
                assert(kx.contains(ky[i]));
                let j = kx.index_of(ky[i]);
                assert(allowed.contains(x[j].0));
            }
        }
        if forall|i: int| 0 <= i < y.len() ==> allowed.contains(#[trigger] y[i].0) {
            assert forall|i: int| 0 <= i < x.len() implies allowed.contains(#[trigger] x[i].0) by {
                assert(same(x[i], y[place[i]]));
                assert(allowed.contains(y[place[i]].0));
            }
        }
    }
    if kx.no_duplicates() {
        assert forall|key: Seq<char>|
            {
                &&& #[trigger] field(x, key) is Some <==> field(y, key) is Some
                &&& field(x, key) is Some ==> alike(key, field(x, key)->0, field(y, key)->0)
            } by {
            lemma_no_field(x, key);
            lemma_no_field(y, key);
            if field(x, key) is Some {
                let i = choose|i: int| 0 <= i < x.len() && (#[trigger] x[i]).0 == key;
                assert(same(x[i], y[place[i]]));
                lemma_field(x, i);
                lemma_field(y, place[i]);
            }
            if field(y, key) is Some {
                let j = choose|j: int| 0 <= j < y.len() && (#[trigger] y[j]).0 == key;
                assert(ky.to_multiset().count(ky[j]) > 0);
                assert(kx.contains(ky[j]));
                let i = kx.index_of(ky[j]);
                assert(x[i].0 == key);
            }
        }
    }
}

// Spec: CARDS-2.1
// Why: items that read alike, in another order, read to the same things in
// another order.
proof fn lemma_read_moved<T>(
    x: Seq<Toml>,
    y: Seq<Toml>,
    alike: spec_fn(Toml, Toml) -> bool,
    read: spec_fn(Toml) -> Option<T>,
)
    requires
        shuffled_items(x, y, alike),
        forall|a: Toml, b: Toml| #[trigger] alike(a, b) ==> read(a) == read(b),
    ensures
        x.len() == y.len(),
        all_read(x, read) is Some <==> all_read(y, read) is Some,
        all_read(x, read) is Some ==> all_read(x, read)->0.to_multiset() == all_read(
            y,
            read,
        )->0.to_multiset(),
{
    broadcast use group_to_multiset_ensures;

    let place = choose|place: Seq<int>| #[trigger] pairs(place, x, y, alike);
    let kinds_x = Seq::new(x.len(), |i: int| read(x[i]));
    let kinds_y = Seq::new(y.len(), |i: int| read(y[i]));
    assert forall|i: int| 0 <= i < x.len() implies 0 <= #[trigger] place[i] < y.len()
        && kinds_y[place[i]] == kinds_x[i] by {
        assert(alike(x[i], y[place[i]]));
    }
    lemma_paired(place, kinds_x, kinds_y);
    assert((forall|i: int| 0 <= i < x.len() ==> read(#[trigger] x[i]) is Some) == (forall|i: int|
        0 <= i < y.len() ==> read(#[trigger] y[i]) is Some)) by {
        if forall|i: int| 0 <= i < x.len() ==> read(#[trigger] x[i]) is Some {
            assert forall|i: int| 0 <= i < y.len() implies read(#[trigger] y[i]) is Some by {
                assert(kinds_y.to_multiset().count(kinds_y[i]) > 0);
                assert(kinds_x.contains(kinds_y[i]));
                let j = kinds_x.index_of(kinds_y[i]);
                assert(read(x[j]) is Some);
            }
        }
        if forall|i: int| 0 <= i < y.len() ==> read(#[trigger] y[i]) is Some {
            assert forall|i: int| 0 <= i < x.len() implies read(#[trigger] x[i]) is Some by {
                assert(alike(x[i], y[place[i]]));
                assert(read(y[place[i]]) is Some);
            }
        }
    }
    if all_read(x, read) is Some {
        let a = all_read(x, read)->0;
        let b = all_read(y, read)->0;
        assert forall|i: int| 0 <= i < a.len() implies 0 <= #[trigger] place[i] < b.len()
            && b[place[i]] == a[i] by {
            assert(alike(x[i], y[place[i]]));
        }
        lemma_paired(place, a, b);
    }
}

// Spec: CARDS-2.1
// Why: a table of one key, or of an effect's keys, reads by key alone.
proof fn lemma_keys_moved(a: Toml, b: Toml)
    requires
        keys_moved()(a, b),
    ensures
        part_of(a) == part_of(b),
        effect_of(a) == effect_of(b),
{
    let equal = equal_values();
    match (a, b) {
        (Toml::Table(x), Toml::Table(y)) => {
            let part_keys = seq!["mana"@, "tap"@, "sacrifice"@];
            let effect_keys = seq![
                "add_mana"@,
                "damage"@,
                "pump"@,
                "grant"@,
                "destroy"@,
                "target"@,
                "nonblack"@,
                "nonartifact"@,
                "max_toughness"@,
            ];
            lemma_tables(x, y, equal, part_keys);
            lemma_tables(x, y, equal, effect_keys);
            if table_of(a, effect_keys) is Some {
                assert(field(x, "add_mana"@) == field(y, "add_mana"@));
                assert(field(x, "damage"@) == field(y, "damage"@));
                assert(field(x, "pump"@) == field(y, "pump"@));
                assert(field(x, "grant"@) == field(y, "grant"@));
                assert(field(x, "destroy"@) == field(y, "destroy"@));
                assert(field(x, "target"@) == field(y, "target"@));
                assert(field(x, "nonartifact"@) == field(y, "nonartifact"@));
                assert(field(x, "max_toughness"@) == field(y, "max_toughness"@));
                assert(field(x, "nonblack"@) == field(y, "nonblack"@));
            }
            if table_of(a, part_keys) is Some && x.len() == 1 {
                lemma_field(x, 0);
                lemma_no_field(y, x[0].0);
                lemma_field(y, 0);
                assert(field(x, x[0].0) == field(y, x[0].0));
                assert(y[0].0 == x[0].0);
            }
        },
        _ => {},
    }
}

// Spec: CARDS-2.1
// Why: a list of the same effects in the same places reads the same.
proof fn lemma_effects_moved(a: Option<Toml>, b: Option<Toml>)
    requires
        a is Some <==> b is Some,
        a is Some ==> in_step(a->0, b->0, keys_moved()),
    ensures
        effects_of(a) == effects_of(b),
{
    if let (Some(Toml::List(x)), Some(Toml::List(y))) = (a, b) {
        assert forall|i: int| 0 <= i < x.len() implies effect_of(#[trigger] x[i]) == effect_of(
            y[i],
        ) by {
            assert(keys_moved()(x[i], y[i]));
            lemma_keys_moved(x[i], y[i]);
        }
        let read = |item: Toml| effect_of(item);
        if all_read(x, read) is Some {
            assert forall|i: int| 0 <= i < y.len() implies read(#[trigger] y[i]) is Some by {
                assert(read(x[i]) is Some);
            }
            assert(all_read(x, read)->0 =~= all_read(y, read)->0);
        } else {
            let i = choose|i: int| 0 <= i < x.len() && !(read(#[trigger] x[i]) is Some);
            assert(read(y[i]) is None);
        }
    }
}

// Spec: CARDS-2.1
// Why: an ability's cost is put in order, whatever order it came in.
proof fn lemma_ability_moved(a: Toml, b: Toml)
    requires
        ability_moved()(a, b),
    ensures
        ability_of(a) == ability_of(b),
{
    broadcast use group_to_multiset_ensures;

    let alike = in_ability();
    if let (Toml::Table(x), Toml::Table(y)) = (a, b) {
        let keys = seq!["cost"@, "effect"@];
        lemma_tables(x, y, alike, keys);
        if table_of(a, keys) is Some {
            reveal_strlit("cost");
            reveal_strlit("effect");
            assert("cost"@ != "effect"@) by {
                assert("cost"@.len() != "effect"@.len());
            }
            assert(field(x, "cost"@) is Some <==> field(y, "cost"@) is Some);
            assert(field(x, "effect"@) is Some <==> field(y, "effect"@) is Some);
            lemma_effects_moved(field(x, "effect"@), field(y, "effect"@));
            if let (Some(Toml::List(l)), Some(Toml::List(m))) = (
                field(x, "cost"@),
                field(y, "cost"@),
            ) {
                let read = |item: Toml| part_of(item);
                assert forall|a: Toml, b: Toml| #[trigger] keys_moved()(a, b) implies read(a)
                    == read(b) by {
                    lemma_keys_moved(a, b);
                }
                lemma_read_moved(l, m, keys_moved(), read);
                if all_read(l, read) is Some {
                    let p = all_read(l, read)->0;
                    let q = all_read(m, read)->0;
                    p.to_multiset_ensures();
                    q.to_multiset_ensures();
                    assert(p.to_multiset().count(Part::Tap) == q.to_multiset().count(Part::Tap));
                    assert(p.to_multiset().count(Part::Sacrifice) == q.to_multiset().count(
                        Part::Sacrifice,
                    ));
                    assert(p.contains(Part::Tap) <==> q.contains(Part::Tap));
                    assert(p.contains(Part::Sacrifice) <==> q.contains(Part::Sacrifice));
                }
            }
        }
    }
}

// Spec: CARDS-2.1
// Why: a card's abilities are put in order, whatever order they came in.
proof fn lemma_card_moved(a: Toml, b: Toml)
    requires
        card_moved()(a, b),
    ensures
        card_of(a) == card_of(b),
{
    let alike = in_card();
    if let (Toml::Table(x), Toml::Table(y)) = (a, b) {
        reveal_strlit("name");
        reveal_strlit("type");
        reveal_strlit("mana_cost");
        reveal_strlit("colors");
        reveal_strlit("ability");
        reveal_strlit("power");
        reveal_strlit("toughness");
        reveal_strlit("keywords");
        reveal_strlit("supertypes");
        reveal_strlit("discount");
        reveal_strlit("effect");
        // Which type a card is does not depend on the order, and with a key
        // twice it is refused either way.
        let every = keys_of(Kind::Instant) + keys_of(Kind::Creature);
        lemma_tables(x, y, alike, every);
        lemma_tables(x, y, alike, keys_of(Kind::Land));
        lemma_tables(x, y, alike, keys_of(Kind::Creature));
        lemma_tables(x, y, alike, keys_of(Kind::Instant));
        assert("type"@ != "ability"@ && "type"@ != "effect"@) by {
            assert("type"@.len() != "ability"@.len() && "type"@.len() != "effect"@.len());
        }
        assert("name"@ != "ability"@ && "name"@ != "effect"@) by {
            assert("name"@.len() != "ability"@.len() && "name"@.len() != "effect"@.len());
        }
        assert("mana_cost"@ != "ability"@ && "mana_cost"@ != "effect"@) by {
            assert("mana_cost"@.len() != "ability"@.len() && "mana_cost"@.len() != "effect"@.len());
        }
        assert("colors"@ != "ability"@ && "colors"@ != "effect"@) by {
            assert("colors"@.len() == 6 && "effect"@.len() == 6);
            assert("colors"@[0] != "effect"@[0]);
            assert("colors"@.len() != "ability"@.len());
        }
        assert("power"@ != "ability"@ && "power"@ != "effect"@) by {
            assert("power"@.len() != "ability"@.len() && "power"@.len() != "effect"@.len());
        }
        assert("toughness"@ != "ability"@ && "toughness"@ != "effect"@) by {
            assert("toughness"@.len() != "ability"@.len() && "toughness"@.len() != "effect"@.len());
        }
        assert("keywords"@ != "ability"@ && "keywords"@ != "effect"@) by {
            assert("keywords"@.len() != "ability"@.len() && "keywords"@.len() != "effect"@.len());
        }
        assert("discount"@ != "ability"@ && "discount"@ != "effect"@) by {
            assert("discount"@.len() != "ability"@.len() && "discount"@.len() != "effect"@.len());
        }
        assert("supertypes"@ != "ability"@ && "supertypes"@ != "effect"@) by {
            assert("supertypes"@.len() != "ability"@.len() && "supertypes"@.len() != "effect"@.len());
        }
        assert("ability"@ != "effect"@) by {
            assert("ability"@.len() != "effect"@.len());
        }
        lemma_typed_moved(x, y, alike);
    }
}

// Spec: CARDS-2.1
// Why: what a card is read from is the same in either table.
proof fn lemma_typed_moved(
    x: Seq<(Seq<char>, Toml)>,
    y: Seq<(Seq<char>, Toml)>,
    alike: spec_fn(Seq<char>, Toml, Toml) -> bool,
)
    requires
        shuffled_items(x, y, by_key(alike)),
        forall|a: Toml, b: Toml| #[trigger] alike("name"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("type"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("mana_cost"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("colors"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("power"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("toughness"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("keywords"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("discount"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger] alike("supertypes"@, a, b) ==> a == b,
        forall|a: Toml, b: Toml| #[trigger]
            alike("ability"@, a, b) ==> any_order(a, b, ability_moved()),
        forall|a: Toml, b: Toml| #[trigger]
            alike("effect"@, a, b) ==> in_step(a, b, keys_moved()),
    ensures
        card_of(Toml::Table(x)) == card_of(Toml::Table(y)),
{
    let a = Toml::Table(x);
    let b = Toml::Table(y);
    // A kind's keys accept both tables or neither.
    assert forall|kind: Kind| table_of(a, #[trigger] keys_of(kind)) is Some <==> table_of(
        b,
        keys_of(kind),
    ) is Some by {
        lemma_tables(x, y, alike, keys_of(kind));
    }
    assert forall|kind: Kind| #[trigger] table_of(a, keys_of(kind)) is Some implies card_of(a)
        == card_of(b) || kind_of(field(x, "type"@)) != Some(kind) by {
        lemma_tables(x, y, alike, keys_of(kind));
        assert(field(x, "type"@) is Some <==> field(y, "type"@) is Some);
        assert(field(x, "name"@) is Some <==> field(y, "name"@) is Some);
        assert(field(x, "mana_cost"@) is Some <==> field(y, "mana_cost"@) is Some);
        assert(field(x, "colors"@) is Some <==> field(y, "colors"@) is Some);
        assert(field(x, "power"@) is Some <==> field(y, "power"@) is Some);
        assert(field(x, "toughness"@) is Some <==> field(y, "toughness"@) is Some);
        assert(field(x, "keywords"@) is Some <==> field(y, "keywords"@) is Some);
        assert(field(x, "discount"@) is Some <==> field(y, "discount"@) is Some);
        assert(field(x, "supertypes"@) is Some <==> field(y, "supertypes"@) is Some);
        assert(field(x, "ability"@) is Some <==> field(y, "ability"@) is Some);
        assert(field(x, "effect"@) is Some <==> field(y, "effect"@) is Some);
        assert(field(x, "type"@) == field(y, "type"@));
        assert(field(x, "name"@) == field(y, "name"@));
        assert(field(x, "mana_cost"@) == field(y, "mana_cost"@));
        assert(field(x, "colors"@) == field(y, "colors"@));
        assert(field(x, "power"@) == field(y, "power"@));
        assert(field(x, "toughness"@) == field(y, "toughness"@));
        assert(field(x, "keywords"@) == field(y, "keywords"@));
        assert(field(x, "discount"@) == field(y, "discount"@));
        assert(field(x, "supertypes"@) == field(y, "supertypes"@));
        lemma_effects_moved(field(x, "effect"@), field(y, "effect"@));
        lemma_abilities_moved(field(x, "ability"@), field(y, "ability"@));
    }
    // A table some kind's keys refuse for a key twice is refused by all, and one
    // they accept names its type once.
    if kind_of(field(x, "type"@)) is Some && table_of(a, keys_of(kind_of(field(x, "type"@))->0))
        is Some {
        let kind = kind_of(field(x, "type"@))->0;
        assert(table_of(a, keys_of(kind)) is Some);
    } else {
        assert(card_of(a) is None);
        if kind_of(field(y, "type"@)) is Some && table_of(b, keys_of(kind_of(field(y, "type"@))->0))
            is Some {
            let kind = kind_of(field(y, "type"@))->0;
            lemma_tables(x, y, alike, keys_of(kind));
            assert(field(x, "type"@) is Some <==> field(y, "type"@) is Some);
            assert(field(x, "type"@) == field(y, "type"@));
        }
    }
}

// Spec: CARDS-2.1
// Why: abilities read alike, in another order, are put in the same order.
proof fn lemma_abilities_moved(a: Option<Toml>, b: Option<Toml>)
    requires
        a is Some <==> b is Some,
        a is Some ==> any_order(a->0, b->0, ability_moved()),
    ensures
        abilities_of(a) == abilities_of(b),
{
    if let (Some(Toml::List(l)), Some(Toml::List(m))) = (a, b) {
        let read = |item: Toml| ability_of(item);
        assert forall|a: Toml, b: Toml| #[trigger] ability_moved()(a, b) implies read(a) == read(
            b,
        ) by {
            lemma_ability_moved(a, b);
        }
        lemma_read_moved(l, m, ability_moved(), read);
    }
}

// Spec: CARDS-2.1
// Why: the cards read are the same, and card order does not ask where they were.
pub proof fn lemma_file_moved()
    ensures
        CARDS_2_1(),
{
    assert forall|a: Toml, b: Toml| #[trigger] file_moved(a, b) implies catalog(a) == catalog(b) by {
        broadcast use group_to_multiset_ensures;

        let alike = in_file();
        if let (Toml::Table(x), Toml::Table(y)) = (a, b) {
            let keys = seq!["card"@];
            lemma_tables(x, y, alike, keys);
            if table_of(a, keys) is Some {
                assert(field(x, "card"@) is Some <==> field(y, "card"@) is Some);
                if let (Some(Toml::List(l)), Some(Toml::List(m))) = (
                    field(x, "card"@),
                    field(y, "card"@),
                ) {
                    let read = |item: Toml| card_of(item);
                    assert forall|a: Toml, b: Toml| #[trigger] card_moved()(a, b) implies read(a)
                        == read(b) by {
                        lemma_card_moved(a, b);
                    }
                    lemma_read_moved(l, m, card_moved(), read);
                    if all_read(l, read) is Some {
                        let p = all_read(l, read)->0;
                        let q = all_read(m, read)->0;
                        let name = |c: Face| c.name;
                        let place = choose|place: Seq<int>| #[trigger] pairs(
                            place,
                            l,
                            m,
                            card_moved(),
                        );
                        assert forall|i: int| 0 <= i < p.len() implies 0 <= #[trigger] place[i]
                            < q.len() && q.map_values(name)[place[i]] == p.map_values(name)[i] by {
                            assert(card_moved()(l[i], m[place[i]]));
                        }
                        let np = p.map_values(name);
                        let nq = q.map_values(name);
                        lemma_paired(place, np, nq);
                        assert(np.no_duplicates() == nq.no_duplicates()) by {
                            if np.no_duplicates() {
                                np.lemma_multiset_has_no_duplicates();
                                nq.lemma_multiset_has_no_duplicates_conv();
                            }
                            if nq.no_duplicates() {
                                nq.lemma_multiset_has_no_duplicates();
                                np.lemma_multiset_has_no_duplicates_conv();
                            }
                        }
                    }
                }
            }
        }
    }
}

} // verus!
