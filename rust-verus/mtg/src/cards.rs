//! Cards: what one is, what a card file says, and card order.
//!
//! The card file is TOML. A TOML parser, which Verus does not check, turns it
//! into a [`Toml`] tree (`parse.rs`); what the tree means is given here.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::multiset::Multiset;
#[cfg(verus_only)]
use vstd::relations::sorted_by;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// The most cards a deck may hold.
pub const MOST_CARDS: usize = 10_000;

/// The greatest total cost a card may have: no deck holds lands for more.
pub const MOST_COST: usize = 10_000;

/// No ability's cost has more parts than this.
pub const MOST_PARTS: usize = 6;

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

// ---- Cards as the rules read them. ----

/// One thing a cost asks for. A cost is a list of these, all to be paid.
pub enum Part {
    Mana(ManaCost),
    /// Tap the permanent that has the cost.
    Tap,
    /// Put it into its owner's graveyard.
    Sacrifice,
}

#[derive(Clone, Copy, PartialEq, Eq, Structural)]
pub enum Grant {
    FirstStrike,
    Trample,
    Indestructible,
    Hexproof,
    Deathtouch,
    Lifelink,
    Vigilance,
}

pub open spec fn grant_rank(g: Grant) -> int {
    match g {
        Grant::FirstStrike => 0,
        Grant::Trample => 1,
        Grant::Indestructible => 2,
        Grant::Hexproof => 3,
        Grant::Deathtouch => 4,
        Grant::Lifelink => 5,
        Grant::Vigilance => 6,
    }
}

pub enum Effect {
    Grant(Grant),
    /// So much mana of each colour.
    AddMana(Five<nat>),
    /// To a player or a creature.
    Damage(nat),
    /// To a creature's power and toughness, until end of turn.
    Pump(nat, nat),
    /// Restrictions on color, artifact type and current toughness.
    Destroy(bool, bool, Option<nat>),
}

pub struct Ability {
    pub cost: Seq<Part>,
    pub effects: Seq<Effect>,
}

#[derive(Clone, Copy)]
pub enum Kind {
    Land,
    Creature,
    Instant,
}

#[derive(Clone, Copy)]
pub struct Supertypes {
    pub basic: bool,
    pub legendary: bool,
}

pub const NO_SUPERTYPES: Supertypes = Supertypes { basic: false, legendary: false };

#[derive(Clone, Copy)]
pub struct Keywords {
    pub flying: bool,
    pub reach: bool,
    pub defender: bool,
    pub vigilance: bool,
    pub hexproof: bool,
    pub indestructible: bool,
    pub deathtouch: bool,
    pub first_strike: bool,
    pub double_strike: bool,
    pub lifelink: bool,
    pub trample: bool,
    pub needs_companion: bool,
}

pub const NO_KEYWORDS: Keywords = Keywords {
    flying: false, reach: false, defender: false, vigilance: false, hexproof: false, indestructible: false, deathtouch: false,
    first_strike: false, double_strike: false, lifelink: false, trample: false, needs_companion: false,
};

pub open spec fn granted(k: Keywords, g: Grant) -> Keywords {
    match g {
        Grant::FirstStrike => Keywords { first_strike: true, ..k },
        Grant::Trample => Keywords { trample: true, ..k },
        Grant::Indestructible => Keywords { indestructible: true, ..k },
        Grant::Hexproof => Keywords { hexproof: true, ..k },
        Grant::Deathtouch => Keywords { deathtouch: true, ..k },
        Grant::Lifelink => Keywords { lifelink: true, ..k },
        Grant::Vigilance => Keywords { vigilance: true, ..k },
    }
}

pub struct Face {
    /// Card order's last word is the name, by character code.
    pub name: Seq<char>,
    pub kind: Kind,
    pub discount: nat,
    pub artifact: bool,
    pub supertypes: Supertypes,
    pub keywords: Keywords,
    /// The mana that casting it costs.
    pub cost: ManaCost,
    pub colors: Five<bool>,
    pub power: nat,
    pub toughness: nat,
    /// In ability order.
    pub abilities: Seq<Ability>,
    /// An instant's.
    pub effects: Seq<Effect>,
}

// ---- Orders. ----

pub open spec fn lex_le(a: Seq<int>, b: Seq<int>) -> bool
    decreases a.len(),
{
    a.len() == 0 || (b.len() > 0 && (a[0] < b[0] || (a[0] == b[0] && lex_le(
        a.drop_first(),
        b.drop_first(),
    ))))
}

pub open spec fn flag(yes: bool) -> int {
    if yes {
        1int
    } else {
        0int
    }
}

/// The colour letters of an amount, `W` first, ended by what sorts before any.
pub open spec fn letters(m: Five<nat>) -> Seq<int> {
    Seq::new(m.w, |i: int| 0int) + Seq::new(m.u, |i: int| 1int) + Seq::new(m.b, |i: int| 2int)
        + Seq::new(m.r, |i: int| 3int) + Seq::new(m.g, |i: int| 4int) + seq![-1int]
}

/// Cost items in the order of the chapter's table: mana (smaller numbers, then
/// earlier letters), tap, sacrifice.
pub open spec fn part_key(p: Part) -> Seq<int> {
    match p {
        Part::Mana(m) => seq![0int, m.generic as int] + letters(m.pips),
        Part::Tap => seq![1int],
        Part::Sacrifice => seq![2int],
    }
}

/// Effects in the order of the chapter's table.
pub open spec fn effect_key(e: Effect) -> Seq<int> {
    match e {
        Effect::AddMana(m) => seq![0int] + letters(m),
        Effect::Damage(n) => seq![1int, n as int],
        Effect::Grant(g) => seq![3int, grant_rank(g)],
        Effect::Pump(p, t) => seq![2int, p as int, t as int],
        Effect::Destroy(nonblack, nonartifact, limit) =>
            seq![4int, flag(nonblack), flag(nonartifact)] + match limit {
                Some(n) => seq![n as int],
                None => seq![-1int],
            },
    }
}

/// The keys of a cost's items one after another, ended by what sorts first.
pub open spec fn cost_key(cost: Seq<Part>) -> Seq<int>
    decreases cost.len(),
{
    if cost.len() == 0 {
        seq![-1int]
    } else {
        part_key(cost[0]) + cost_key(cost.drop_first())
    }
}

/// The keys of a list's effects one after another, ended as a cost's are.
pub open spec fn effects_key(effects: Seq<Effect>) -> Seq<int>
    decreases effects.len(),
{
    if effects.len() == 0 {
        seq![-1int]
    } else {
        effect_key(effects[0]) + effects_key(effects.drop_first())
    }
}

/// Abilities compare by their cost items and then their effects.
pub open spec fn ability_key(a: Ability) -> Seq<int> {
    cost_key(a.cost) + effects_key(a.effects)
}

pub open spec fn part_order() -> spec_fn(Part, Part) -> bool {
    |a: Part, b: Part| lex_le(part_key(a), part_key(b))
}

pub open spec fn ability_order() -> spec_fn(Ability, Ability) -> bool {
    |a: Ability, b: Ability| lex_le(ability_key(a), ability_key(b))
}

/// Whether the card adds mana of colour `k`, by a mana ability or, an instant,
/// by its effect.
pub open spec fn can_make(c: Face, k: int) -> bool {
    ||| exists|i: int|
        0 <= i < c.abilities.len() && makes(#[trigger] c.abilities[i].effects, k)
    ||| makes(c.effects, k)
}

/// Whether some effect of the list adds mana of colour `k`.
pub open spec fn makes(effects: Seq<Effect>, k: int) -> bool {
    exists|j: int|
        0 <= j < effects.len() && (#[trigger] effects[j] matches Effect::AddMana(m) && m.at(k) > 0)
}

/// Whether the effect takes the list's target.
pub open spec fn targeted(e: Effect) -> bool {
    !(e is AddMana)
}

/// Whether all the effects only add mana: such a list takes no target.
pub open spec fn mana_only(effects: Seq<Effect>) -> bool {
    forall|j: int| 0 <= j < effects.len() ==> !targeted(#[trigger] effects[j])
}

/// The mana all the effects add.
pub open spec fn added(effects: Seq<Effect>) -> Five<nat>
    decreases effects.len(),
{
    if effects.len() == 0 {
        five(|k: int| 0nat)
    } else {
        let before = added(effects.drop_last());
        match effects.last() {
            Effect::AddMana(mana) => five(|k: int| before.at(k) + mana.at(k)),
            _ => before,
        }
    }
}

/// The damage all the effects do.
pub open spec fn damage_total(effects: Seq<Effect>) -> nat
    decreases effects.len(),
{
    if effects.len() == 0 {
        0
    } else {
        damage_total(effects.drop_last()) + match effects.last() {
            Effect::Damage(n) => n,
            _ => 0,
        }
    }
}

pub open spec fn destroys(effects: Seq<Effect>) -> bool {
    exists|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is Destroy
}

/// Damage takes any target and every other targeted effect a creature, so a
/// list with both would name two targets.
pub open spec fn two_targets(effects: Seq<Effect>) -> bool {
    has_damage(effects) && has_creature_effect(effects)
}

/// Nothing is both made larger or given a keyword and destroyed.
pub open spec fn boosts_and_destroys(effects: Seq<Effect>) -> bool {
    has_boost(effects) && destroys(effects)
}

pub open spec fn has_boost(effects: Seq<Effect>) -> bool {
    exists|j: int|
        0 <= j < effects.len() && (#[trigger] effects[j] is Pump || effects[j] is Grant)
}

pub open spec fn has_damage(effects: Seq<Effect>) -> bool {
    exists|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is Damage
}

pub open spec fn has_creature_effect(effects: Seq<Effect>) -> bool {
    exists|j: int|
        0 <= j < effects.len() && targeted(#[trigger] effects[j]) && !(effects[j] is Damage)
}

pub open spec fn kind_rank(kind: Kind) -> int {
    match kind {
        Kind::Land => 0,
        Kind::Creature => 1,
        Kind::Instant => 2,
    }
}

/// What cards are ordered by, smallest first: card order.
pub open spec fn card_key(c: Face) -> Seq<int> {
    seq![
        -(c.cost.total() as int),
        -(c.power as int),
        -(c.toughness as int),
        flag(can_make(c, 0)) + flag(can_make(c, 1)) + flag(can_make(c, 2)) + flag(can_make(c, 3))
            + flag(can_make(c, 4)),
        kind_rank(c.kind),
        c.cost.generic as int,
        c.cost.pips.w as int,
        c.cost.pips.u as int,
        c.cost.pips.b as int,
        c.cost.pips.r as int,
        c.cost.pips.g as int,
        flag(can_make(c, 0)),
        flag(can_make(c, 1)),
        flag(can_make(c, 2)),
        flag(can_make(c, 3)),
        flag(can_make(c, 4)),
        flag(c.colors.w),
        flag(c.colors.u),
        flag(c.colors.b),
        flag(c.colors.r),
        flag(c.colors.g),
    ] + c.name.map_values(|letter: char| letter as int)
}

/// Whether `a` comes no later than `b` in card order.
pub open spec fn before() -> spec_fn(Face, Face) -> bool {
    |a: Face, b: Face| lex_le(card_key(a), card_key(b))
}

/// `items` arranged so that each is `leq` all that follow. There is only one
/// such arrangement when no two different items compare both ways.
pub open spec fn in_order<A>(items: Seq<A>, leq: spec_fn(A, A) -> bool) -> Seq<A> {
    arranged(items.to_multiset(), leq)
}

pub open spec fn arranged<A>(items: Multiset<A>, leq: spec_fn(A, A) -> bool) -> Seq<A> {
    choose|sorted: Seq<A>| #![auto] sorted_by(sorted, leq) && sorted.to_multiset() == items
}

// ---- The card file. ----

/// A TOML document, as far as a card file reads one. A table is its entries.
pub enum Toml {
    Text(Seq<char>),
    Number(int),
    Flag(bool),
    List(Seq<Toml>),
    Table(Seq<(Seq<char>, Toml)>),
    /// Anything else TOML holds.
    Other,
}

/// The value of a table's `key`.
pub open spec fn field(table: Seq<(Seq<char>, Toml)>, key: Seq<char>) -> Option<Toml>
    decreases table.len(),
{
    if table.len() == 0 {
        None
    } else if table[0].0 == key {
        Some(table[0].1)
    } else {
        field(table.drop_first(), key)
    }
}

pub open spec fn text_of(v: Option<Toml>) -> Option<Seq<char>> {
    match v {
        Some(Toml::Text(t)) => Some(t),
        _ => None,
    }
}

/// A whole number from `least` to `most`.
pub open spec fn number_of(v: Option<Toml>, least: int, most: int) -> Option<nat> {
    match v {
        Some(Toml::Number(n)) => if least <= n <= most {
            Some(n as nat)
        } else {
            None
        },
        _ => None,
    }
}

/// The entries of a table whose keys are among `allowed`, no key twice.
pub open spec fn table_of(v: Toml, allowed: Seq<Seq<char>>) -> Option<Seq<(Seq<char>, Toml)>> {
    match v {
        Toml::Table(t) => if (forall|i: int| 0 <= i < t.len() ==> allowed.contains(#[trigger] t[i].0))
            && t.map_values(|e: (Seq<char>, Toml)| e.0).no_duplicates() {
            Some(t)
        } else {
            None
        },
        _ => None,
    }
}

/// What `read` makes of every item, if it makes something of each.
pub open spec fn all_read<T>(list: Seq<Toml>, read: spec_fn(Toml) -> Option<T>) -> Option<Seq<T>> {
    if forall|i: int| 0 <= i < list.len() ==> read(#[trigger] list[i]) is Some {
        Some(Seq::new(list.len(), |i: int| read(list[i])->0))
    } else {
        None
    }
}

/// The letters `W`, `U`, `B`, `R`, `G`.
pub open spec fn letter(k: int) -> char {
    five(|i: int| seq!['W', 'U', 'B', 'R', 'G'][i]).at(k)
}

pub open spec fn is_letter(c: char) -> bool {
    c == 'W' || c == 'U' || c == 'B' || c == 'R' || c == 'G'
}

pub open spec fn is_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// How long the run of digits at the front is.
pub open spec fn digits(text: Seq<char>) -> nat
    decreases text.len(),
{
    if text.len() > 0 && is_digit(text[0]) {
        1 + digits(text.drop_first())
    } else {
        0
    }
}

/// The number that digits write.
pub open spec fn value(text: Seq<char>) -> nat
    decreases text.len(),
{
    if text.len() == 0 {
        0
    } else {
        (10 * value(text.drop_last()) + text.last() as int - '0' as int) as nat
    }
}

/// How many of each colour letter `text` holds.
pub open spec fn counted(text: Seq<char>) -> Five<nat> {
    five(|k: int| text.to_multiset().count(letter(k)))
}

/// Colour letters and nothing else; there may be none.
pub open spec fn colours(text: Seq<char>) -> Option<Five<bool>> {
    if text.all(|c: char| is_letter(c)) {
        Some(five(|k: int| text.to_multiset().count(letter(k)) > 0))
    } else {
        None
    }
}

/// A mana cost: a number of generic mana, which may be left out, then colour
/// letters. `0` is such a text.
pub open spec fn cost_of(text: Seq<char>) -> Option<ManaCost> {
    let n = digits(text) as int;
    let rest = text.skip(n);
    let c = ManaCost { generic: value(text.take(n)), pips: counted(rest) };
    if text.len() > 0 && rest.all(|c: char| is_letter(c)) && c.total() <= MOST_COST {
        Some(c)
    } else {
        None
    }
}

/// One cost item: a table of one key.
pub open spec fn part_of(v: Toml) -> Option<Part> {
    match table_of(v, seq!["mana"@, "tap"@, "sacrifice"@]) {
        Some(t) => if t.len() != 1 {
            None
        } else if t[0].0 == "mana"@ {
            match t[0].1 {
                Toml::Text(text) => match cost_of(text) {
                    Some(c) => Some(Part::Mana(c)),
                    None => None,
                },
                _ => None,
            }
        } else if t[0].1 != Toml::Flag(true) {
            None
        } else if t[0].0 == "tap"@ {
            Some(Part::Tap)
        } else {
            Some(Part::Sacrifice)
        },
        None => None,
    }
}

/// `target` must be `word`.
pub open spec fn aimed(t: Seq<(Seq<char>, Toml)>, word: Seq<char>) -> bool {
    text_of(field(t, "target"@)) == Some(word)
}

pub open spec fn effect_of(v: Toml) -> Option<Effect> {
    match table_of(v, seq!["add_mana"@, "damage"@, "pump"@, "grant"@, "destroy"@, "target"@, "nonblack"@, "nonartifact"@, "max_toughness"@]) {
        Some(t) => if field(t, "add_mana"@) is Some {
            // 1 to 20 letters, and no other key.
            match text_of(field(t, "add_mana"@)) {
                Some(text) => if t.len() == 1 && 1 <= text.len() <= 20 && colours(text) is Some {
                    Some(Effect::AddMana(counted(text)))
                } else {
                    None
                },
                None => None,
            }
        } else if field(t, "damage"@) is Some {
            match number_of(field(t, "damage"@), 1, 20) {
                Some(n) => if t.len() == 2 && aimed(t, "any"@) {
                    Some(Effect::Damage(n))
                } else {
                    None
                },
                None => None,
            }
        } else if field(t, "pump"@) is Some {
            match field(t, "pump"@) {
                Some(Toml::List(l)) => if t.len() == 2 && aimed(t, "creature"@) && l.len() == 2
                    && number_of(Some(l[0]), 0, 20) is Some && number_of(Some(l[1]), 0, 20) is Some
                    && (number_of(Some(l[0]), 0, 20)->0 > 0 || number_of(Some(l[1]), 0, 20)->0 > 0) {
                    Some(
                        Effect::Pump(
                            number_of(Some(l[0]), 0, 20)->0,
                            number_of(Some(l[1]), 0, 20)->0,
                        ),
                    )
                } else {
                    None
                },
                _ => None,
            }
        } else if field(t, "grant"@) is Some {
            if t.len() == 2 && aimed(t, "creature"@) {
                let name = text_of(field(t, "grant"@));
                if name == Some("first_strike"@) { Some(Effect::Grant(Grant::FirstStrike)) }
                else if name == Some("trample"@) { Some(Effect::Grant(Grant::Trample)) }
                else if name == Some("indestructible"@) { Some(Effect::Grant(Grant::Indestructible)) }
                else if name == Some("hexproof"@) { Some(Effect::Grant(Grant::Hexproof)) }
                else if name == Some("deathtouch"@) { Some(Effect::Grant(Grant::Deathtouch)) }
                else if name == Some("lifelink"@) { Some(Effect::Grant(Grant::Lifelink)) }
                else if name == Some("vigilance"@) { Some(Effect::Grant(Grant::Vigilance)) }
                else { None }
            } else { None }
        } else if field(t, "destroy"@) == Some(Toml::Flag(true)) && aimed(t, "creature"@) {
            let black = field(t, "nonblack"@);
            let artifact = field(t, "nonartifact"@);
            let limit = field(t, "max_toughness"@);
            let bound = number_of(limit, 0, 20);
            if (black is None || black->0 is Flag)
                && (artifact is None || artifact == Some(Toml::Flag(true)))
                && (limit is None || bound is Some) {
                Some(Effect::Destroy(black == Some(Toml::Flag(true)), artifact is Some, bound))
            } else {
                None
            }
        } else {
            None
        },
        None => None,
    }
}

/// A list of one to six effects with one target at most, in written order.
pub open spec fn effects_of(v: Option<Toml>) -> Option<Seq<Effect>> {
    match v {
        Some(Toml::List(l)) => match all_read(l, |item: Toml| effect_of(item)) {
            Some(effects) => if 1 <= l.len() <= MOST_PARTS && !two_targets(effects)
                && !boosts_and_destroys(effects) {
                Some(effects)
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// Its cost is not empty and taps or sacrifices, so that a turn ends. Its items
/// are put in order.
pub open spec fn ability_of(v: Toml) -> Option<Ability> {
    match table_of(v, seq!["cost"@, "effect"@]) {
        Some(t) => match field(t, "cost"@) {
            Some(Toml::List(l)) => match (
                all_read(l, |item: Toml| part_of(item)),
                effects_of(field(t, "effect"@)),
            ) {
                (Some(cost), Some(effects)) => if l.len() <= MOST_PARTS && (cost.contains(Part::Tap)
                    || cost.contains(Part::Sacrifice)) {
                    Some(Ability { cost: in_order(cost, part_order()), effects })
                } else {
                    None
                },
                _ => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// The card's abilities, in ability order; none if the key is absent.
pub open spec fn abilities_of(v: Option<Toml>) -> Option<Seq<Ability>> {
    match v {
        None => Some(Seq::empty()),
        Some(Toml::List(l)) => match all_read(l, |item: Toml| ability_of(item)) {
            Some(abilities) => Some(in_order(abilities, ability_order())),
            None => None,
        },
        _ => None,
    }
}

pub open spec fn kind_of(v: Option<Toml>) -> Option<Kind> {
    if text_of(v) == Some("Land"@) {
        Some(Kind::Land)
    } else if text_of(v) == Some("Creature"@) || text_of(v) == Some("Artifact Creature"@) {
        Some(Kind::Creature)
    } else if text_of(v) == Some("Instant"@) {
        Some(Kind::Instant)
    } else {
        None
    }
}

/// The keys a card of each type may have.
pub open spec fn keys_of(kind: Kind) -> Seq<Seq<char>> {
    let every = seq!["name"@, "type"@, "mana_cost"@, "colors"@, "supertypes"@];
    match kind {
        Kind::Land => every + seq!["ability"@],
        Kind::Creature => every + seq!["ability"@, "power"@, "toughness"@, "keywords"@],
        Kind::Instant => every + seq!["effect"@, "discount"@],
    }
}

/// `colors`, by default the letters of the cost.
pub open spec fn colors_of(v: Option<Toml>, cost: ManaCost) -> Option<Five<bool>> {
    match v {
        None => Some(five(|k: int| cost.pips.at(k) > 0)),
        Some(Toml::Text(text)) => colours(text),
        _ => None,
    }
}

pub open spec fn well_named(name: Seq<char>) -> bool {
    name.len() > 0 && !name.contains(',') && !name.contains('=')
}

/// Read each supertype once. A bad entry invalidates the whole list.
pub open spec fn supertype_prefix(items: Seq<Toml>, n: nat) -> Option<Supertypes>
    recommends n <= items.len(),
    decreases n,
{
    if n == 0 {
        Some(NO_SUPERTYPES)
    } else {
        match (supertype_prefix(items, (n - 1) as nat), items[n - 1]) {
            (Some(k), Toml::Text(name)) => if name == "Basic"@ && !k.basic {
                Some(Supertypes { basic: true, ..k })
            } else if name == "Legendary"@ && !k.legendary {
                Some(Supertypes { legendary: true, ..k })
            } else {
                None
            },
            _ => None,
        }
    }
}

pub open spec fn supertypes_of(value: Option<Toml>) -> Option<Supertypes> {
    match value {
        None => Some(NO_SUPERTYPES),
        Some(Toml::List(items)) => supertype_prefix(items, items.len()),
        _ => None,
    }
}

/// Read each keyword once. A bad entry invalidates the whole list.
pub open spec fn keyword_prefix(items: Seq<Toml>, n: nat) -> Option<Keywords>
    recommends n <= items.len(),
    decreases n,
{
    if n == 0 {
        Some(NO_KEYWORDS)
    } else {
        match (keyword_prefix(items, (n - 1) as nat), items[n - 1]) {
            (Some(k), Toml::Text(name)) => if name == "flying"@ && !k.flying {
                Some(Keywords { flying: true, ..k })
            } else if name == "reach"@ && !k.reach {
                Some(Keywords { reach: true, ..k })
            } else if name == "defender"@ && !k.defender {
                Some(Keywords { defender: true, ..k })
            } else if name == "vigilance"@ && !k.vigilance {
                Some(Keywords { vigilance: true, ..k })
            } else if name == "hexproof"@ && !k.hexproof {
                Some(Keywords { hexproof: true, ..k })
            } else if name == "indestructible"@ && !k.indestructible {
                Some(Keywords { indestructible: true, ..k })
            } else if name == "deathtouch"@ && !k.deathtouch {
                Some(Keywords { deathtouch: true, ..k })
            } else if name == "first_strike"@ && !k.first_strike {
                Some(Keywords { first_strike: true, ..k })
            } else if name == "double_strike"@ && !k.double_strike {
                Some(Keywords { double_strike: true, ..k })
            } else if name == "lifelink"@ && !k.lifelink {
                Some(Keywords { lifelink: true, ..k })
            } else if name == "trample"@ && !k.trample {
                Some(Keywords { trample: true, ..k })
            } else if name == "needs_companion"@ && !k.needs_companion {
                Some(Keywords { needs_companion: true, ..k })
            } else {
                None
            },
            _ => None,
        }
    }
}

pub open spec fn keywords_of(value: Option<Toml>) -> Option<Keywords> {
    match value {
        None => Some(NO_KEYWORDS),
        Some(Toml::List(items)) => keyword_prefix(items, items.len()),
        _ => None,
    }
}

/// Only instants can reduce their generic cost for a tapped target.
pub open spec fn discount_of(value: Option<Toml>) -> Option<nat> {
    match value {
        None => Some(0),
        Some(v) => match table_of(v, seq!["target"@, "generic"@]) {
            Some(t) if aimed(t, "tapped"@) => number_of(field(t, "generic"@), 0, 20),
            _ => None,
        },
    }
}

/// What a card of each type states beyond the keys every card has.
pub open spec fn typed(
    t: Seq<(Seq<char>, Toml)>,
    name: Seq<char>,
    kind: Kind,
    cost: ManaCost,
    colors: Five<bool>,
) -> Option<Face> {
    let types = supertypes_of(field(t, "supertypes"@));
    if types is None {
        None
    } else {
        let bare = Face {
            discount: 0,
            artifact: text_of(field(t, "type"@)) == Some("Artifact Creature"@),
            supertypes: types->0,
            keywords: NO_KEYWORDS,
            name,
            kind,
            cost,
            colors,
            power: 0,
            toughness: 0,
            abilities: Seq::empty(),
            effects: Seq::empty(),
        };
        match kind {
            Kind::Land => match abilities_of(field(t, "ability"@)) {
                Some(abilities) => if cost.total() == 0 {
                    Some(Face { abilities, ..bare })
                } else {
                    None
                },
                None => None,
            },
            Kind::Creature => match (
                number_of(field(t, "power"@), 0, 20),
                number_of(field(t, "toughness"@), 0, 20),
                keywords_of(field(t, "keywords"@)),
                abilities_of(field(t, "ability"@)),
            ) {
                (Some(power), Some(toughness), Some(keywords), Some(abilities)) => Some(
                    Face { power, toughness, keywords, abilities, ..bare },
                ),
                _ => None,
            },
            // Casting a legendary one asks for a legendary creature, which is not supported.
            Kind::Instant => match (effects_of(field(t, "effect"@)), discount_of(field(t, "discount"@))) {
                (Some(effects), Some(discount)) => if bare.supertypes.legendary {
                    None
                } else {
                    Some(Face { effects, discount, ..bare })
                },
                _ => None,
            },
        }
    }
}

/// One `[[card]]` table.
pub open spec fn card_of(v: Toml) -> Option<Face> {
    match v {
        Toml::Table(entries) => match kind_of(field(entries, "type"@)) {
            Some(kind) => match table_of(v, keys_of(kind)) {
                Some(t) => match (text_of(field(t, "name"@)), text_of(field(t, "mana_cost"@))) {
                    (Some(name), Some(mana)) => match cost_of(mana) {
                        Some(cost) => match colors_of(field(t, "colors"@), cost) {
                            Some(colors) => if well_named(name) {
                                typed(t, name, kind, cost, colors)
                            } else {
                                None
                            },
                            None => None,
                        },
                        None => None,
                    },
                    _ => None,
                },
                None => None,
            },
            None => None,
        },
        _ => None,
    }
}

/// The `card` tables of a file.
pub open spec fn card_list(doc: Toml) -> Option<Seq<Toml>> {
    match table_of(doc, seq!["card"@]) {
        Some(t) => match field(t, "card"@) {
            None => Some(Seq::empty()),
            Some(Toml::List(l)) => Some(l),
            _ => None,
        },
        None => None,
    }
}

/// The cards of a card file in card order, or nothing if it is refused.
pub open spec fn catalog(doc: Toml) -> Option<Seq<Face>> {
    match card_list(doc) {
        Some(list) => match all_read(list, |item: Toml| card_of(item)) {
            Some(cards) => if cards.map_values(|c: Face| c.name).no_duplicates() {
                Some(in_order(cards, before()))
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

} // verus!
