//! Why reading a card file gives what [`crate::cards`] says.

#[cfg(verus_only)]
use crate::cards::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// Spec: CARDS-3, the order of letters changes nothing.
// Why: the program counts letters as it goes.
pub proof fn lemma_count_start(text: Seq<u8>, byte: u8)
    ensures
        text.take(0).to_multiset().count(byte) == 0,
{
    broadcast use group_to_multiset_ensures;

    assert(text.take(0) =~= Seq::empty());
    assert(text.take(0).to_multiset().len() == 0);
}

// Spec: CARDS-3, the order of letters changes nothing.
// Why: each letter read adds one to its count.
pub proof fn lemma_count_next(text: Seq<u8>, i: int, byte: u8)
    requires
        0 <= i < text.len(),
    ensures
        text.take(i + 1).to_multiset().count(byte) == text.take(i).to_multiset().count(byte) + if text[i]
            == byte {
            1nat
        } else {
            0
        },
{
    broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

    assert(text.take(i + 1) =~= text.take(i).push(text[i]));
}

// Spec: CARDS-1, names are well formed.
// Why: a name holds no comma exactly when none is counted.
pub proof fn lemma_contains_count(text: Seq<u8>, byte: u8)
    ensures
        text.contains(byte) <==> text.to_multiset().count(byte) > 0,
{
    broadcast use group_to_multiset_ensures;

}

// Spec: SAFE-1, no number overflows.
// Why: more digits never write a smaller number.
pub proof fn lemma_value_grows(text: Seq<u8>, i: int)
    requires
        0 <= i <= text.len(),
        forall|j: int| 0 <= j < text.len() ==> is_digit(#[trigger] text[j]),
    ensures
        value(text.take(i)) <= value(text),
    decreases text.len() - i,
{
    if i < text.len() {
        lemma_value_grows(text, i + 1);
        assert(text.take(i + 1).drop_last() =~= text.take(i));
        assert(is_digit(text[i]));
    } else {
        assert(text.take(i) =~= text);
    }
}

// Spec: CARDS-2, the order of rows changes nothing.
// Why: a file has a first line, its header.
pub proof fn lemma_split_nonempty(text: Seq<u8>, sep: u8)
    ensures
        split(text, sep).len() > 0,
    decreases text.len(),
{
    if text.len() > 0 {
        lemma_split_nonempty(text.drop_last(), sep);
    }
}

// Spec: CARDS-2, the order of rows changes nothing.
// Why: the program reads the lines one at a time.
pub proof fn lemma_no_lines(lines: Seq<Seq<u8>>)
    ensures
        card_lines(lines.take(0)).all(|line: Seq<u8>| read(split(line, 9u8)) is Some),
        rows(lines.take(0)) =~= Seq::empty(),
        rows(lines.take(0)).map_values(|c: Row| c.name).no_duplicates(),
        rows(lines.take(0)).to_multiset() =~= vstd::multiset::Multiset::empty(),
{
    broadcast use group_to_multiset_ensures;

    reveal(Seq::filter);
    assert(lines.take(0) =~= Seq::empty());
    assert(rows(lines.take(0)).to_multiset().len() == 0);
}

// Spec: CARDS-2, the order of rows changes nothing.
// Why: each line read adds at most one card.
pub proof fn lemma_next_line(lines: Seq<Seq<u8>>, line: Seq<u8>)
    ensures
        card_lines(lines.push(line)) == if line.len() > 0 {
            card_lines(lines).push(line)
        } else {
            card_lines(lines)
        },
        rows(lines.push(line)) =~= if line.len() > 0 {
            rows(lines).push(read(split(line, 9u8))->0)
        } else {
            rows(lines)
        },
{
    reveal(Seq::filter);
    assert(lines.push(line).drop_last() =~= lines);
}

// Spec: CARDS-2, the file is refused if any line breaks a rule.
// Why: one bad line refuses the file.
pub proof fn lemma_line_refused(lines: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < lines.len(),
        lines[i].len() > 0,
        read(split(lines[i], 9u8)) is None,
    ensures
        load(lines) is None,
{
    broadcast use group_to_multiset_ensures;

    let holds = |line: Seq<u8>| line.len() > 0;
    assert(lines.contains(lines[i]));
    assert(holds(lines[i]));
    lines.lemma_filter_contains_rev(holds, lines[i]);
    assert(card_lines(lines).contains(lines[i]));
    let j = choose|j: int| 0 <= j < card_lines(lines).len() && card_lines(lines)[j] == lines[i];
    assert(read(split(card_lines(lines)[j], 9u8)) is None);
}

// Spec: CARDS-1, no two cards share a name.
// Why: a name met again refuses the file.
pub proof fn lemma_name_twice(lines: Seq<Seq<u8>>, i: int, earlier: Row, row: Row)
    requires
        0 <= i < lines.len(),
        lines[i].len() > 0,
        read(split(lines[i], 9u8)) == Some(row),
        rows(lines.take(i)).contains(earlier),
        earlier.name == row.name,
    ensures
        load(lines) is None,
{
    let holds = |line: Seq<u8>| line.len() > 0;
    let take = lines.take(i + 1);
    let rest = lines.skip(i + 1);
    assert(take =~= lines.take(i).push(lines[i]));
    lemma_next_line(lines.take(i), lines[i]);
    assert(take + rest =~= lines);
    Seq::filter_distributes_over_add(take, rest, holds);
    assert(rows(lines) =~= rows(take) + rows(rest));
    let j = choose|j: int| 0 <= j < rows(lines.take(i)).len() && rows(lines.take(i))[j] == earlier;
    let k = rows(lines.take(i)).len() as int;
    let names = rows(lines).map_values(|c: Row| c.name);
    assert(rows(lines)[j] == earlier);
    assert(rows(lines)[k] == row);
    assert(names[j] == names[k]);
}

// Spec: CARDS-1, no two cards share a name.
// Why: a card with a new name keeps the names apart.
pub proof fn lemma_new_name(sorted: Seq<Row>, read_so_far: Seq<Row>, row: Row)
    requires
        sorted.to_multiset() == read_so_far.to_multiset(),
        read_so_far.map_values(|c: Row| c.name).no_duplicates(),
        forall|k: int| 0 <= k < sorted.len() ==> (#[trigger] sorted[k]).name != row.name,
    ensures
        read_so_far.push(row).map_values(|c: Row| c.name).no_duplicates(),
        read_so_far.push(row).to_multiset() == read_so_far.to_multiset().insert(row),
{
    broadcast use group_to_multiset_ensures;

    let names = read_so_far.map_values(|c: Row| c.name);
    assert forall|i: int| 0 <= i < read_so_far.len() implies (#[trigger] read_so_far[i]).name
        != row.name by {
        assert(read_so_far.contains(read_so_far[i]));
        assert(sorted.to_multiset().count(read_so_far[i]) > 0);
        assert(sorted.contains(read_so_far[i]));
    }
    assert(read_so_far.push(row).map_values(|c: Row| c.name) =~= names.push(row.name));
}

// Spec: CARDS-2, the same cards in the same order.
// Why: card order is a total order.
pub proof fn lemma_card_order()
    ensures
        total_ordering(before()),
{
    let leq = before();
    assert forall|a: Row, b: Row| #[trigger] leq(a, b) && #[trigger] leq(b, a) implies a == b by {
        lemma_lex_antisymmetric(key(a), key(b));
        lemma_key_injective(a, b);
    }
    assert forall|a: Row| #[trigger] leq(a, a) by {
        lemma_lex_connected(key(a), key(a));
    }
    assert forall|a: Row, b: Row, c: Row| #[trigger] leq(a, b) && #[trigger] leq(b, c) implies leq(
        a,
        c,
    ) by {
        lemma_lex_transitive(key(a), key(b), key(c));
    }
    assert forall|a: Row, b: Row| #[trigger] leq(a, b) || #[trigger] leq(b, a) by {
        lemma_lex_connected(key(a), key(b));
    }
}

// Spec: CARDS-2, the same cards in the same order.
// Why: two cards with one key are one card.
proof fn lemma_key_injective(a: Row, b: Row)
    requires
        key(a) == key(b),
    ensures
        a == b,
{
    let x = key(a);
    let y = key(b);
    assert(x.len() == 21 + a.name.len());
    assert(y.len() == 21 + b.name.len());
    assert(a.name =~= b.name) by {
        assert forall|i: int| 0 <= i < a.name.len() implies a.name[i] == b.name[i] by {
            assert(x[21 + i] == a.name[i] as int);
            assert(y[21 + i] == b.name[i] as int);
        }
    }
    assert(x[0] == y[0] && x[1] == y[1] && x[2] == y[2] && x[3] == y[3] && x[4] == y[4]);
    assert(x[5] == y[5] && x[6] == y[6] && x[7] == y[7] && x[8] == y[8] && x[9] == y[9]);
    assert(x[10] == y[10] && x[11] == y[11] && x[12] == y[12] && x[13] == y[13]);
    assert(x[14] == y[14] && x[15] == y[15] && x[16] == y[16] && x[17] == y[17]);
    assert(x[18] == y[18] && x[19] == y[19] && x[20] == y[20]);
    assert(a.cost.pips =~= b.cost.pips);
    assert(a.cost =~= b.cost);
    assert(a.makes =~= b.makes);
    assert(a.colors =~= b.colors);
}

// Spec: SAFE-2 and CARDS-2, cards can be put in order.
// Why: the order of keys is antisymmetric.
pub proof fn lemma_lex_antisymmetric(a: Seq<int>, b: Seq<int>)
    requires
        lex_le(a, b),
        lex_le(b, a),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_antisymmetric(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    } else {
        assert(a =~= b);
    }
}

// Spec: CARDS-2, cards can be put in order.
// Why: the order of keys is transitive.
pub proof fn lemma_lex_transitive(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        lex_le(a, b),
        lex_le(b, c),
    ensures
        lex_le(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == c[0] {
        lemma_lex_transitive(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

// Spec: CARDS-2, cards can be put in order.
// Why: any two keys compare.
pub proof fn lemma_lex_connected(a: Seq<int>, b: Seq<int>)
    ensures
        lex_le(a, b) || lex_le(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_lex_connected(a.drop_first(), b.drop_first());
    }
}

// Spec: CARDS-2, the cards are in card order.
// Why: the program sorts them by inserting each in its place.
pub proof fn lemma_insert_sorted(cards: Seq<Row>, i: int, row: Row)
    requires
        0 <= i <= cards.len(),
        sorted_by(cards, before()),
        forall|j: int| 0 <= j < i ==> before()(#[trigger] cards[j], row),
        i < cards.len() ==> !before()(cards[i], row),
    ensures
        sorted_by(cards.insert(i, row), before()),
        cards.insert(i, row).to_multiset() == cards.to_multiset().insert(row),
{
    lemma_card_order();
    let after = cards.insert(i, row);
    assert(after.remove(i) =~= cards);
    assert(after[i] == row);
    assert(after.to_multiset() =~= cards.to_multiset().insert(row)) by {
        broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

        assert(after.remove(i).to_multiset() == after.to_multiset().remove(after[i]));
        assert(after.contains(row));
        assert(after.to_multiset().count(row) > 0);
    }
    let leq = before();
    assert forall|a: int, b: int| 0 <= a < b < after.len() implies #[trigger] leq(
        after[a],
        after[b],
    ) by {
        if b < i {
            assert(leq(cards[a], cards[b]));
        } else if b == i {
        } else if a > i {
            assert(leq(cards[a - 1], cards[b - 1]));
        } else {
            assert(leq(row, cards[i]));
            assert(leq(row, cards[b - 1])) by {
                if i < b - 1 {
                    assert(leq(cards[i], cards[b - 1]));
                    assert(leq(row, cards[b - 1]));
                }
            }
            if a < i {
                assert(leq(cards[a], row));
                assert(leq(cards[a], cards[b - 1]));
            }
        }
    }
}

// Spec: CARDS-2, the same cards in the same order.
// Why: only one list of the cards is in order.
pub proof fn lemma_loaded(lines: Seq<Seq<u8>>, sorted: Seq<Row>)
    requires
        card_lines(lines).all(|line: Seq<u8>| read(split(line, 9u8)) is Some),
        rows(lines).map_values(|c: Row| c.name).no_duplicates(),
        sorted_by(sorted, before()),
        sorted.to_multiset() == rows(lines).to_multiset(),
    ensures
        load(lines) == Some(sorted),
{
    lemma_card_order();
    rows(lines).lemma_sort_by_ensures(before());
    lemma_sorted_unique(sorted, rows(lines).sort_by(before()), before());
}

// Spec: SAFE-1, no number is out of range.
// Why: a line that is read keeps within the limits.
proof fn lemma_read_bounds(fields: Seq<Seq<u8>>)
    requires
        read(fields) is Some,
    ensures
        read(fields)->0.cost.total() <= MOST_COST,
        read(fields)->0.power <= 20,
{
}

// Spec: SAFE-1, no number is out of range.
// Why: the program's arithmetic on cards needs their sizes bounded.
pub proof fn lemma_catalog_bounds(text: Seq<u8>, faces: Seq<Face>)
    requires
        catalog(text) == Some(faces),
    ensures
        forall|c: int|
            0 <= c < faces.len() ==> (#[trigger] faces[c]).cost.total() <= MOST_COST
                && faces[c].power <= 20,
{
    broadcast use group_to_multiset_ensures;

    let lines = split(text, 10u8).drop_first();
    let read_rows = rows(lines);
    let sorted = read_rows.sort_by(before());
    lemma_card_order();
    read_rows.lemma_sort_by_ensures(before());
    assert(faces == sorted.map_values(|row: Row| face(row)));
    assert forall|c: int| 0 <= c < faces.len() implies (#[trigger] faces[c]).cost.total()
        <= MOST_COST && faces[c].power <= 20 by {
        assert(sorted.contains(sorted[c]));
        assert(sorted.to_multiset().count(sorted[c]) > 0);
        assert(read_rows.contains(sorted[c]));
        let i = choose|i: int| 0 <= i < read_rows.len() && read_rows[i] == sorted[c];
        let line = card_lines(lines)[i];
        assert(card_lines(lines).all(|line: Seq<u8>| read(split(line, 9u8)) is Some));
        assert(read(split(line, 9u8)) is Some);
        lemma_read_bounds(split(line, 9u8));
    }
}

} // verus!
