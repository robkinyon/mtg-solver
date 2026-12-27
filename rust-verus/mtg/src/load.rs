//! Reading a card file, held to [`crate::cards`].

use crate::cards::*;
#[cfg(verus_only)]
use crate::catalog::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::sorted_by;

verus! {

pub struct Card {
    pub name: Vec<u8>,
    pub land: bool,
    pub generic: u16,
    pub pips: Five<u16>,
    pub makes: Five<bool>,
    pub power: u8,
    pub toughness: u8,
    pub colors: Five<bool>,
}

pub open spec fn widen(n: Five<u16>) -> Five<nat> {
    five(|k: int| n.at(k) as nat)
}

impl View for Card {
    type V = Row;

    open spec fn view(&self) -> Row {
        Row {
            name: self.name@,
            land: self.land,
            cost: ManaCost { generic: self.generic as nat, pips: widen(self.pips) },
            makes: self.makes,
            power: self.power as nat,
            toughness: self.toughness as nat,
            colors: self.colors,
        }
    }
}

pub open spec fn views(cards: Seq<Card>) -> Seq<Row> {
    cards.map_values(|card: Card| card@)
}

/// The cards as the rules read them.
pub open spec fn faces_of(cards: Seq<Card>) -> Seq<Face> {
    cards.map_values(|card: Card| face(card@))
}

pub open spec fn texts(pieces: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    pieces.map_values(|piece: Vec<u8>| piece@)
}

/// Whether two byte strings are the same.
pub fn same(a: &[u8], b: &[u8]) -> (same: bool)
    ensures
        same == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len()
        invariant
            i <= a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

fn pieces(text: &[u8], sep: u8) -> (out: Vec<Vec<u8>>)
    ensures
        texts(out@) == split(text@, sep),
{
    let mut done: Vec<Vec<u8>> = Vec::new();
    let mut last: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < text.len()
        invariant
            i <= text@.len(),
            split(text@.take(i as int), sep) == texts(done@).push(last@),
        decreases text@.len() - i,
    {
        let byte = text[i];
        let ghost before = texts(done@);
        let ghost piece = last@;
        proof {
            assert(text@.take(i + 1).drop_last() =~= text@.take(i as int));
        }
        if byte == sep {
            done.push(last);
            last = Vec::new();
            assert(texts(done@) =~= before.push(piece));
        } else {
            last.push(byte);
            assert(before.push(piece).drop_last() =~= before);
        }
        i += 1;
    }
    let ghost before = texts(done@);
    let ghost piece = last@;
    done.push(last);
    assert(texts(done@) =~= before.push(piece));
    assert(text@.take(i as int) =~= text@);
    done
}

/// How many of `text` from `from` on are `byte`.
fn occurrences(text: &[u8], from: usize, byte: u8) -> (n: usize)
    requires
        from <= text@.len(),
    ensures
        n == text@.skip(from as int).to_multiset().count(byte),
        n <= text@.len() - from,
{
    let ghost rest = text@.skip(from as int);
    let mut n = 0;
    let mut i = from;
    proof {
        lemma_count_start(rest, byte);
    }
    while i < text.len()
        invariant
            from <= i <= text@.len(),
            rest == text@.skip(from as int),
            n == rest.take(i - from).to_multiset().count(byte),
            n <= i - from,
        decreases text@.len() - i,
    {
        proof {
            lemma_count_next(rest, i - from, byte);
        }
        if text[i] == byte {
            n += 1;
        }
        i += 1;
    }
    assert(rest.take(i - from) =~= rest);
    n
}

fn letter_of(k: usize) -> (byte: u8)
    requires
        k < 5,
    ensures
        byte == letter(k as int),
{
    let letters = [87u8, 85, 66, 82, 71];
    letters[k]
}

/// Whether every byte from `from` on is a colour letter.
fn all_letters(text: &[u8], from: usize) -> (all: bool)
    requires
        from <= text@.len(),
    ensures
        all == text@.skip(from as int).all(|byte: u8| is_letter(byte)),
{
    let mut i = from;
    while i < text.len()
        invariant
            from <= i <= text@.len(),
            forall|j: int| from <= j < i ==> is_letter(#[trigger] text@[j]),
        decreases text@.len() - i,
    {
        let byte = text[i];
        if !(byte == 87 || byte == 85 || byte == 66 || byte == 82 || byte == 71) {
            assert(text@.skip(from as int)[i - from] == byte);
            return false;
        }
        i += 1;
    }
    assert forall|j: int| 0 <= j < text@.len() - from implies is_letter(
        #[trigger] text@.skip(from as int)[j],
    ) by {
        assert(is_letter(text@[from + j]));
    }
    true
}

fn colour_set(text: &[u8]) -> (set: Option<Five<bool>>)
    ensures
        set == colours(text@),
{
    assert(text@.skip(0) =~= text@);
    if text.is_empty() || !all_letters(text, 0) {
        return None;
    }
    let set = Five {
        w: occurrences(text, 0, letter_of(0)) > 0,
        u: occurrences(text, 0, letter_of(1)) > 0,
        b: occurrences(text, 0, letter_of(2)) > 0,
        r: occurrences(text, 0, letter_of(3)) > 0,
        g: occurrences(text, 0, letter_of(4)) > 0,
    };
    Some(set)
}

/// The number that the first `n` bytes write, if it is at most `MOST_COST`.
fn decimal(text: &[u8], n: usize) -> (number: Option<u32>)
    requires
        n <= text@.len(),
        forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
    ensures
        match number {
            Some(x) => x == value(text@.take(n as int)) && x <= MOST_COST,
            None => value(text@.take(n as int)) > MOST_COST,
        },
{
    let mut x: u32 = 0;
    let mut i = 0;
    while i < n
        invariant
            i <= n <= text@.len(),
            forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
            x == value(text@.take(i as int)),
            x <= MOST_COST,
        decreases n - i,
    {
        proof {
            assert(text@.take(i + 1).drop_last() =~= text@.take(i as int));
            assert(is_digit(text@[i as int]));
        }
        x = 10 * x + (text[i] - 48) as u32;
        i += 1;
        if x > MOST_COST {
            proof {
                lemma_value_grows(text@.take(n as int), i as int);
                assert(text@.take(n as int).take(i as int) =~= text@.take(i as int));
            }
            return None;
        }
    }
    Some(x)
}

fn digit_run(text: &[u8]) -> (n: usize)
    ensures
        n == digits(text@),
        n <= text@.len(),
        forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
{
    let mut n = 0;
    assert(text@.skip(0) =~= text@);
    while n < text.len() && 48 <= text[n] && text[n] <= 57
        invariant
            n <= text@.len(),
            digits(text@) == n + digits(text@.skip(n as int)),
            forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
        decreases text@.len() - n,
    {
        assert(text@.skip(n as int).drop_first() =~= text@.skip(n + 1));
        n += 1;
    }
    n
}

fn small_number(text: &[u8], most: u8) -> (x: Option<u8>)
    ensures
        match x {
            Some(x) => number(text@, most as nat) == Some(x as nat),
            None => number(text@, most as nat) is None,
        },
{
    let n = digit_run(text);
    if n == 0 || n != text.len() {
        return None;
    }
    assert(text@.take(n as int) =~= text@);
    match decimal(text, n) {
        Some(x) if x <= most as u32 => Some(x as u8),
        _ => None,
    }
}

fn read_cost(text: &[u8]) -> (cost_read: Option<(u16, Five<u16>)>)
    ensures
        match cost_read {
            Some((generic, pips)) => cost(text@) == Some(
                ManaCost { generic: generic as nat, pips: widen(pips) },
            ),
            None => cost(text@) is None,
        },
{
    let n = digit_run(text);
    if text.is_empty() || !all_letters(text, n) {
        return None;
    }
    let generic = decimal(text, n);
    let w = occurrences(text, n, letter_of(0));
    let u = occurrences(text, n, letter_of(1));
    let b = occurrences(text, n, letter_of(2));
    let r = occurrences(text, n, letter_of(3));
    let g = occurrences(text, n, letter_of(4));
    let most = MOST_COST as usize;
    match generic {
        Some(generic) if w <= most && u <= most && b <= most && r <= most && g <= most => {
            let total = generic as usize + w + u + b + r + g;
            if total > most {
                return None;
            }
            let pips = Five { w: w as u16, u: u as u16, b: b as u16, r: r as u16, g: g as u16 };
            Some((generic as u16, pips))
        },
        _ => None,
    }
}

fn is_nought(text: &[u8]) -> (nought_is: bool)
    ensures
        nought_is == (text@ == nought()),
{
    let zero = [48u8];
    assert(zero@ =~= nought());
    same(text, zero.as_slice())
}

/// The card a line's fields describe.
fn read_card(f: &[Vec<u8>]) -> (card: Option<Card>)
    ensures
        match card {
            Some(card) => read(texts(f@)) == Some(card@),
            None => read(texts(f@)) is None,
        },
{
    if f.len() != 7 {
        return None;
    }
    let ghost t = texts(f@);
    assert(t[0] == f@[0]@ && t[1] == f@[1]@ && t[2] == f@[2]@ && t[3] == f@[3]@);
    assert(t[4] == f@[4]@ && t[5] == f@[5]@ && t[6] == f@[6]@);
    let land_word = [76u8, 97, 110, 100];
    let creature_word = [67u8, 114, 101, 97, 116, 117, 114, 101];
    assert(land_word@ =~= seq![76u8, 97, 110, 100]);
    assert(creature_word@ =~= seq![67u8, 114, 101, 97, 116, 117, 114, 101]);
    let land = same(f[1].as_slice(), land_word.as_slice());
    let creature = same(f[1].as_slice(), creature_word.as_slice());
    let name = f[0].as_slice();
    assert(name@.skip(0) =~= name@);
    let commas = occurrences(name, 0, 44);
    let equals = occurrences(name, 0, 61);
    proof {
        lemma_contains_count(name@, 44u8);
        lemma_contains_count(name@, 61u8);
    }
    if name.is_empty() || commas > 0 || equals > 0 || !(land || creature) {
        return None;
    }
    let makes = if is_nought(f[3].as_slice()) {
        Some(Five { w: false, u: false, b: false, r: false, g: false })
    } else if land {
        colour_set(f[3].as_slice())
    } else {
        None
    };
    let colors = if is_nought(f[6].as_slice()) {
        Some(Five { w: false, u: false, b: false, r: false, g: false })
    } else {
        colour_set(f[6].as_slice())
    };
    let most = if land {
        0
    } else {
        20
    };
    match (
        read_cost(f[2].as_slice()),
        makes,
        small_number(f[4].as_slice(), most),
        small_number(f[5].as_slice(), most),
        colors,
    ) {
        (Some((generic, pips)), Some(makes), Some(power), Some(toughness), Some(colors)) => {
            let nothing = generic == 0 && pips.w == 0 && pips.u == 0 && pips.b == 0 && pips.r == 0
                && pips.g == 0;
            if (land && !nothing) || (creature && toughness == 0) {
                return None;
            }
            let name = vstd::slice::slice_to_vec(name);
            Some(Card { name, land, generic, pips, makes, power, toughness, colors })
        },
        _ => None,
    }
}

fn count_flag(flag: bool) -> (n: i64)
    ensures
        n == if flag {
            1int
        } else {
            0
        },
{
    if flag {
        1
    } else {
        0
    }
}

/// [`key`], as numbers the program can compare.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
fn key_of(card: &Card) -> (out: Vec<i64>)
    ensures
        out@.map_values(|x: i64| x as int) == key(card@),
{
    let total = card.generic as i64 + card.pips.w as i64 + card.pips.u as i64 + card.pips.b as i64
        + card.pips.r as i64 + card.pips.g as i64;
    let makes = card.makes;
    let colors = card.colors;
    let mut out: Vec<i64> = vec![
        -total,
        -(card.power as i64),
        -(card.toughness as i64),
        count_flag(makes.w) + count_flag(makes.u) + count_flag(makes.b) + count_flag(makes.r)
            + count_flag(makes.g),
        count_flag(!card.land),
        card.generic as i64,
        card.pips.w as i64,
        card.pips.u as i64,
        card.pips.b as i64,
        card.pips.r as i64,
        card.pips.g as i64,
        count_flag(makes.w),
        count_flag(makes.u),
        count_flag(makes.b),
        count_flag(makes.r),
        count_flag(makes.g),
        count_flag(colors.w),
        count_flag(colors.u),
        count_flag(colors.b),
        count_flag(colors.r),
        count_flag(colors.g),
    ];
    let ghost head = out@;
    let mut i = 0;
    while i < card.name.len()
        invariant
            i <= card.name@.len(),
            out@ =~= head + card.name@.take(i as int).map_values(|byte: u8| byte as i64),
        decreases card.name@.len() - i,
    {
        out.push(card.name[i] as i64);
        i += 1;
    }
    assert(card.name@.take(i as int) =~= card.name@);
    assert(out@.map_values(|x: i64| x as int) =~= key(card@));
    out
}

pub fn lex_leq(a: &[i64], b: &[i64]) -> (le: bool)
    ensures
        le == lex_le(a@.map_values(|x: i64| x as int), b@.map_values(|x: i64| x as int)),
{
    let ghost x = a@.map_values(|x: i64| x as int);
    let ghost y = b@.map_values(|x: i64| x as int);
    let mut i = 0;
    assert(x.skip(0) =~= x && y.skip(0) =~= y);
    while i < a.len() && i < b.len()
        invariant
            i <= a@.len(),
            i <= b@.len(),
            x == a@.map_values(|x: i64| x as int),
            y == b@.map_values(|x: i64| x as int),
            lex_le(x, y) == lex_le(x.skip(i as int), y.skip(i as int)),
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        assert(x.skip(i as int).drop_first() =~= x.skip(i + 1));
        assert(y.skip(i as int).drop_first() =~= y.skip(i + 1));
        i += 1;
    }
    i == a.len()
}

/// Puts `card` in its place among `cards`, which are in card order.
fn insert(cards: &mut Vec<Card>, card: Card)
    requires
        sorted_by(views(old(cards)@), before()),
    ensures
        sorted_by(views(final(cards)@), before()),
        views(final(cards)@).to_multiset() == views(old(cards)@).to_multiset().insert(card@),
{
    let mine = key_of(&card);
    let mut i = 0;
    while i < cards.len() && lex_leq(key_of(&cards[i]).as_slice(), mine.as_slice())
        invariant
            i <= cards@.len(),
            cards@ == old(cards)@,
            mine@.map_values(|x: i64| x as int) == key(card@),
            forall|j: int| 0 <= j < i ==> before()(#[trigger] views(cards@)[j], card@),
        decreases cards@.len() - i,
    {
        i += 1;
    }
    proof {
        lemma_insert_sorted(views(cards@), i as int, card@);
    }
    let ghost old_views = views(cards@);
    let ghost row = card@;
    cards.insert(i, card);
    assert(views(cards@) =~= old_views.insert(i as int, row));
}

/// The cards of a card file in card order, or nothing if it is refused.
#[verifier::loop_isolation(false)]
pub fn read_catalog(text: &[u8]) -> (cards: Option<Vec<Card>>)
    ensures
        match cards {
            Some(cards) => catalog(text@) == Some(faces_of(cards@)),
            None => catalog(text@) is None,
        },
{
    let lines = pieces(text, 10);
    let ghost all = split(text@, 10u8);
    proof {
        lemma_split_nonempty(text@, 10u8);
    }
    let head = [
        110u8, 97, 109, 101, 9, 116, 121, 112, 101, 9, 99, 111, 115, 116, 9, 116, 97, 112, 95, 109,
        97, 110, 97, 9, 112, 111, 119, 101, 114, 9, 116, 111, 117, 103, 104, 110, 101, 115, 115, 9,
        99, 111, 108, 111, 114, 115,
    ];
    assert(head@ =~= header());
    assert(all[0] == lines@[0]@);
    if !same(lines[0].as_slice(), head.as_slice()) {
        return None;
    }
    let ghost lines_after = all.drop_first();
    let mut cards: Vec<Card> = Vec::new();
    let ghost mut read_so_far: Seq<Row> = Seq::empty();
    let mut i = 1;
    proof {
        lemma_no_lines(lines_after);
        assert(views(cards@) =~= read_so_far);
    }
    while i < lines.len()
        invariant
            1 <= i <= lines@.len(),
            all == texts(lines@),
            lines_after == all.drop_first(),
            catalog(text@) == match load(lines_after) {
                Some(sorted) => Some(sorted.map_values(|row: Row| face(row))),
                None => None,
            },
            card_lines(lines_after.take(i - 1)).all(|line: Seq<u8>| read(split(line, 9u8)) is Some),
            read_so_far == crate::cards::rows(lines_after.take(i - 1)),
            read_so_far.map_values(|c: Row| c.name).no_duplicates(),
            sorted_by(views(cards@), before()),
            views(cards@).to_multiset() == read_so_far.to_multiset(),
        decreases lines@.len() - i,
    {
        let line = lines[i].as_slice();
        proof {
            assert(line@ == lines_after[i - 1]);
            assert(lines_after.take(i as int) =~= lines_after.take(i - 1).push(line@));
            lemma_next_line(lines_after.take(i - 1), line@);
        }
        if !line.is_empty() {
            let fields = pieces(line, 9);
            match read_card(fields.as_slice()) {
                None => {
                    proof {
                        lemma_line_refused(lines_after, i - 1);
                    }
                    return None;
                },
                Some(card) => {
                    let ghost row = card@;
                    let mut j = 0;
                    while j < cards.len()
                        invariant
                            j <= cards@.len(),
                            row == card@,
                            forall|k: int| 0 <= k < j ==> (#[trigger] cards@[k]).name@ != row.name,
                        decreases cards@.len() - j,
                    {
                        if same(cards[j].name.as_slice(), card.name.as_slice()) {
                            proof {
                                broadcast use vstd::seq_lib::group_to_multiset_ensures;

                                let sorted = views(cards@);
                                assert(sorted[j as int] == cards@[j as int]@);
                                assert(sorted.contains(sorted[j as int]));
                                assert(read_so_far.to_multiset().count(sorted[j as int]) > 0);
                                assert(read_so_far.contains(sorted[j as int]));
                                lemma_name_twice(lines_after, i - 1, views(cards@)[j as int], row);
                            }
                            return None;
                        }
                        j += 1;
                    }
                    proof {
                        lemma_new_name(views(cards@), read_so_far, row);
                        read_so_far = read_so_far.push(row);
                    }
                    insert(&mut cards, card);
                },
            }
        }
        i += 1;
    }
    proof {
        assert(lines_after.take(i - 1) =~= lines_after);
        lemma_loaded(lines_after, views(cards@));
    }
    assert(views(cards@).map_values(|row: Row| face(row)) =~= faces_of(cards@));
    Some(cards)
}

} // verus!
