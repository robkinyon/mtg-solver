//! Cards: what one is, how a card file is read, and card order.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// The most cards a deck may hold.
pub const MOST_CARDS: usize = 10_000;

/// The greatest total cost a card may have: no deck holds lands for more.
pub const MOST_COST: u32 = 10_000;

/// One thing for each colour.
#[derive(Clone, Copy)]
pub struct Five<T> {
    pub w: T,
    pub u: T,
    pub b: T,
    pub r: T,
    pub g: T,
}

impl<T> Five<T> {
    /// By number: `W`, `U`, `B`, `R`, `G` are 0 to 4.
    pub open spec fn at(self, k: int) -> T {
        if k == 0 {
            self.w
        } else if k == 1 {
            self.u
        } else if k == 2 {
            self.b
        } else if k == 3 {
            self.r
        } else {
            self.g
        }
    }
}

pub open spec fn five<T>(f: spec_fn(int) -> T) -> Five<T> {
    Five { w: f(0), u: f(1), b: f(2), r: f(3), g: f(4) }
}

/// An amount of mana asked for: generic mana, and so many letters of each colour.
pub struct ManaCost {
    pub generic: nat,
    pub pips: Five<nat>,
}

impl ManaCost {
    pub open spec fn total(self) -> nat {
        self.generic + self.pips.w + self.pips.u + self.pips.b + self.pips.r + self.pips.g
    }

    pub open spec fn add(self, other: ManaCost) -> ManaCost {
        ManaCost {
            generic: self.generic + other.generic,
            pips: five(|k: int| (self.pips.at(k) + other.pips.at(k)) as nat),
        }
    }

    pub open spec fn zero() -> ManaCost {
        ManaCost { generic: 0, pips: five(|k: int| 0nat) }
    }
}

/// A card as its line of the card file describes it. Names are UTF-8, whose byte
/// order is the order of their characters.
pub struct Row {
    pub name: Seq<u8>,
    pub land: bool,
    pub cost: ManaCost,
    /// The colours it can make.
    pub makes: Five<bool>,
    pub power: nat,
    pub toughness: nat,
    pub colors: Five<bool>,
}

// ---- Cards as the rules read them. ----

/// One thing a cost asks for. A cost is a list of these, all to be paid.
pub enum Part {
    Mana(ManaCost),
    /// Tap the permanent that has the cost.
    Tap,
}

pub struct Face {
    pub name: Seq<u8>,
    pub land: bool,
    /// The mana that casting it costs.
    pub cost: ManaCost,
    /// Its mana abilities: for each colour, the cost of the ability that adds one
    /// mana of it, if it has one.
    pub mana: Five<Option<Seq<Part>>>,
    pub power: nat,
    pub toughness: nat,
    pub colors: Five<bool>,
}

/// What casting a card costs.
pub open spec fn casting_cost(c: Face) -> Seq<Part> {
    seq![Part::Mana(c.cost)]
}

/// The cost of the only kind of ability a card file gives.
pub open spec fn tapping() -> Seq<Part> {
    seq![Part::Tap]
}

/// The card a row describes: a mana ability, paid by tapping, for each colour it
/// makes.
pub open spec fn face(row: Row) -> Face {
    Face {
        name: row.name,
        land: row.land,
        cost: row.cost,
        mana: five(|k: int| if row.makes.at(k) { Some(tapping()) } else { None }),
        power: row.power,
        toughness: row.toughness,
        colors: row.colors,
    }
}

/// The colours a card can make by tapping and nothing else.
pub open spec fn makes(c: Face) -> Five<bool> {
    five(|k: int| c.mana.at(k) == Some(tapping()))
}

// ---- Card order. ----

pub open spec fn lex_le(a: Seq<int>, b: Seq<int>) -> bool
    decreases a.len(),
{
    a.len() == 0 || (b.len() > 0 && (a[0] < b[0] || (a[0] == b[0] && lex_le(
        a.drop_first(),
        b.drop_first(),
    ))))
}

/// What cards are ordered by, smallest first.
pub open spec fn key(c: Row) -> Seq<int> {
    let flag = |yes: bool| if yes { 1int } else { 0int };
    seq![
        -(c.cost.total() as int),
        -(c.power as int),
        -(c.toughness as int),
        flag(c.makes.w) + flag(c.makes.u) + flag(c.makes.b) + flag(c.makes.r) + flag(c.makes.g),
        flag(!c.land),
        c.cost.generic as int,
        c.cost.pips.w as int,
        c.cost.pips.u as int,
        c.cost.pips.b as int,
        c.cost.pips.r as int,
        c.cost.pips.g as int,
        flag(c.makes.w),
        flag(c.makes.u),
        flag(c.makes.b),
        flag(c.makes.r),
        flag(c.makes.g),
        flag(c.colors.w),
        flag(c.colors.u),
        flag(c.colors.b),
        flag(c.colors.r),
        flag(c.colors.g),
    ] + c.name.map_values(|byte: u8| byte as int)
}

/// Whether `a` comes no later than `b` in card order.
pub open spec fn before() -> spec_fn(Row, Row) -> bool {
    |a: Row, b: Row| lex_le(key(a), key(b))
}

// ---- The card file. ----

/// The letters `W`, `U`, `B`, `R`, `G`.
pub open spec fn letter(k: int) -> u8 {
    five(|i: int| seq![87u8, 85u8, 66u8, 82u8, 71u8][i]).at(k)
}

pub open spec fn is_letter(byte: u8) -> bool {
    byte == 87 || byte == 85 || byte == 66 || byte == 82 || byte == 71
}

pub open spec fn is_digit(byte: u8) -> bool {
    48 <= byte <= 57
}

/// `0`, which stands for none.
pub open spec fn nought() -> Seq<u8> {
    seq![48u8]
}

/// How long the run of digits at the front is.
pub open spec fn digits(text: Seq<u8>) -> nat
    decreases text.len(),
{
    if text.len() > 0 && is_digit(text[0]) {
        1 + digits(text.drop_first())
    } else {
        0
    }
}

/// The number that digits write.
pub open spec fn value(text: Seq<u8>) -> nat
    decreases text.len(),
{
    if text.len() == 0 {
        0
    } else {
        (10 * value(text.drop_last()) + text.last() - 48) as nat
    }
}

/// A number from 0 to `most`, in digits only.
pub open spec fn number(text: Seq<u8>, most: nat) -> Option<nat> {
    if text.len() > 0 && digits(text) == text.len() && value(text) <= most {
        Some(value(text))
    } else {
        None
    }
}

/// The colours that `text` names, if it is colour letters and at least one.
pub open spec fn colours(text: Seq<u8>) -> Option<Five<bool>> {
    if text.len() > 0 && text.all(|byte: u8| is_letter(byte)) {
        Some(five(|k: int| text.to_multiset().count(letter(k)) > 0))
    } else {
        None
    }
}

/// A number of generic mana, which may be left out, then colour letters.
pub open spec fn cost(text: Seq<u8>) -> Option<ManaCost> {
    let n = digits(text) as int;
    let letters = text.skip(n);
    let c = ManaCost {
        generic: value(text.take(n)),
        pips: five(|k: int| letters.to_multiset().count(letter(k))),
    };
    if text.len() > 0 && letters.all(|byte: u8| is_letter(byte)) && c.total() <= MOST_COST {
        Some(c)
    } else {
        None
    }
}

/// The card that a line's fields describe: name, type, cost, tap_mana, power,
/// toughness and colors.
pub open spec fn read(f: Seq<Seq<u8>>) -> Option<Row> {
    // "Land" and "Creature".
    let land = f[1] == seq![76u8, 97, 110, 100];
    let creature = f[1] == seq![67u8, 114, 101, 97, 116, 117, 114, 101];
    let makes = if f[3] == nought() {
        Some(five(|k: int| false))
    } else if land {
        colours(f[3])
    } else {
        None
    };
    let colors = if f[6] == nought() {
        Some(five(|k: int| false))
    } else {
        colours(f[6])
    };
    let most: nat = if land {
        0
    } else {
        20
    };
    if f.len() == 7 && f[0].len() > 0 && !f[0].contains(44u8) && !f[0].contains(61u8) && (land
        || creature) && cost(f[2]) is Some && (land ==> cost(f[2])->0.total() == 0) && makes is Some
        && number(f[4], most) is Some && number(f[5], most) is Some && (creature ==> number(f[5], most)->0 > 0)
        && colors is Some {
        Some(
            Row {
                name: f[0],
                land,
                cost: cost(f[2])->0,
                makes: makes->0,
                power: number(f[4], most)->0,
                toughness: number(f[5], most)->0,
                colors: colors->0,
            },
        )
    } else {
        None
    }
}

/// The pieces of `text` between each `sep`.
pub open spec fn split(text: Seq<u8>, sep: u8) -> Seq<Seq<u8>>
    decreases text.len(),
{
    if text.len() == 0 {
        seq![Seq::empty()]
    } else {
        let rest = split(text.drop_last(), sep);
        if text.last() == sep {
            rest.push(Seq::empty())
        } else {
            rest.drop_last().push(rest.last().push(text.last()))
        }
    }
}

/// The lines that describe cards: those that are not empty.
pub open spec fn card_lines(lines: Seq<Seq<u8>>) -> Seq<Seq<u8>> {
    lines.filter(|line: Seq<u8>| line.len() > 0)
}

/// The cards that lines describe, in the order of the lines.
pub open spec fn rows(lines: Seq<Seq<u8>>) -> Seq<Row> {
    card_lines(lines).map_values(|line: Seq<u8>| read(split(line, 9u8))->0)
}

/// The cards of the lines after the header, in card order; nothing if a line
/// breaks a rule or two cards share a name.
pub open spec fn load(lines: Seq<Seq<u8>>) -> Option<Seq<Row>> {
    if card_lines(lines).all(|line: Seq<u8>| read(split(line, 9u8)) is Some) && rows(
        lines,
    ).map_values(|c: Row| c.name).no_duplicates() {
        Some(rows(lines).sort_by(before()))
    } else {
        None
    }
}

/// "name	type	cost	tap_mana	power	toughness	colors"
pub open spec fn header() -> Seq<u8> {
    seq![
        110u8, 97, 109, 101, 9, 116, 121, 112, 101, 9, 99, 111, 115, 116, 9, 116, 97, 112, 95, 109,
        97, 110, 97, 9, 112, 111, 119, 101, 114, 9, 116, 111, 117, 103, 104, 110, 101, 115, 115, 9,
        99, 111, 108, 111, 114, 115,
    ]
}

/// The cards of a card file, or nothing if it is refused.
pub open spec fn catalog(text: Seq<u8>) -> Option<Seq<Face>> {
    let lines = split(text, 10u8);
    if lines[0] == header() && load(lines.drop_first()) is Some {
        Some(load(lines.drop_first())->0.map_values(|row: Row| face(row)))
    } else {
        None
    }
}

} // verus!
