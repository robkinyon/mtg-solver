//! Reading a card file's tree, held to [`crate::cards`].

use crate::cards::*;
use crate::catalog::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::sorted_by;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// [`Toml`] as the program holds it.
pub enum Node {
    Text(Vec<char>),
    Number(i64),
    Flag(bool),
    List(Vec<Node>),
    Table(Vec<(Vec<char>, Node)>),
    Other,
}

pub open spec fn tree(node: Node) -> Toml
    decreases node,
{
    match node {
        Node::Text(text) => Toml::Text(text@),
        Node::Number(n) => Toml::Number(n as int),
        Node::Flag(flag) => Toml::Flag(flag),
        Node::List(items) => Toml::List(
            Seq::new(
                items@.len(),
                |i: int|
                    if 0 <= i < items@.len() {
                        tree(items@[i])
                    } else {
                        Toml::Other
                    },
            ),
        ),
        Node::Table(entries) => Toml::Table(
            Seq::new(
                entries@.len(),
                |i: int|
                    if 0 <= i < entries@.len() {
                        (entries@[i].0@, tree(entries@[i].1))
                    } else {
                        (Seq::empty(), Toml::Other)
                    },
            ),
        ),
        Node::Other => Toml::Other,
    }
}

pub open spec fn trees(items: Seq<Node>) -> Seq<Toml> {
    items.map_values(|node: Node| tree(node))
}

pub open spec fn entries_tree(entries: Seq<(Vec<char>, Node)>) -> Seq<(Seq<char>, Toml)> {
    entries.map_values(|e: (Vec<char>, Node)| (e.0@, tree(e.1)))
}

/// A [`ManaCost`].
#[derive(Clone, Copy)]
pub struct Cost {
    pub generic: usize,
    pub pips: Five<usize>,
}

pub open spec fn widen(n: Five<usize>) -> Five<nat> {
    five(|k: int| n.at(k) as nat)
}

impl View for Cost {
    type V = ManaCost;

    open spec fn view(&self) -> ManaCost {
        ManaCost { generic: self.generic as nat, pips: widen(self.pips) }
    }
}

/// A [`Part`].
#[derive(Clone, Copy)]
pub enum Item {
    Mana(Cost),
    Tap,
    Sacrifice,
}

impl View for Item {
    type V = Part;

    open spec fn view(&self) -> Part {
        match *self {
            Item::Mana(cost) => Part::Mana(cost@),
            Item::Tap => Part::Tap,
            Item::Sacrifice => Part::Sacrifice,
        }
    }
}

/// An [`Effect`].
#[derive(Clone, Copy)]
pub enum Deed {
    AddMana(Five<usize>),
    Damage(usize),
    Pump(usize, usize),
    Grant(Grant),
    Destroy(bool, bool, Option<usize>),
}

impl View for Deed {
    type V = Effect;

    open spec fn view(&self) -> Effect {
        match *self {
            Deed::AddMana(mana) => Effect::AddMana(widen(mana)),
            Deed::Damage(n) => Effect::Damage(n as nat),
            Deed::Grant(g) => Effect::Grant(g),
            Deed::Pump(p, t) => Effect::Pump(p as nat, t as nat),
            Deed::Destroy(nonblack, nonartifact, limit) => Effect::Destroy(nonblack, nonartifact,
                match limit { Some(n) => Some(n as nat), None => None }),
        }
    }
}

/// An [`Ability`].
pub struct Skill {
    pub cost: Vec<Item>,
    pub effects: Vec<Deed>,
}

pub open spec fn parts(items: Seq<Item>) -> Seq<Part> {
    viewed(items)
}

impl View for Skill {
    type V = Ability;

    open spec fn view(&self) -> Ability {
        Ability { cost: parts(self.cost@), effects: deeds(self.effects@) }
    }
}

/// A [`Face`].
pub struct Card {
    pub name: Vec<char>,
    pub kind: Kind,
    pub discount: usize,
    pub artifact: bool,
    pub supertypes: Supertypes,
    pub keywords: Keywords,
    pub cost: Cost,
    pub colors: Five<bool>,
    pub power: usize,
    pub toughness: usize,
    pub abilities: Vec<Skill>,
    pub effects: Vec<Deed>,
}

pub open spec fn deeds(effects: Seq<Deed>) -> Seq<Effect> {
    viewed(effects)
}

/// What a card file keeps a list of effects to.
pub open spec fn deeds_limited(effects: Seq<Deed>) -> bool {
    &&& effects.len() <= MOST_PARTS
    &&& forall|j: int| 0 <= j < effects.len() ==> (#[trigger] effects[j]).small()
}

pub open spec fn skills(abilities: Seq<Skill>) -> Seq<Ability> {
    viewed(abilities)
}

impl View for Card {
    type V = Face;

    open spec fn view(&self) -> Face {
        Face {
            name: self.name@,
            kind: self.kind,
            discount: self.discount as nat,
            artifact: self.artifact,
            supertypes: self.supertypes,
            keywords: self.keywords,
            cost: self.cost@,
            colors: self.colors,
            power: self.power as nat,
            toughness: self.toughness as nat,
            abilities: skills(self.abilities@),
            effects: deeds(self.effects@),
        }
    }
}

pub open spec fn faces_of(cards: Seq<Card>) -> Seq<Face> {
    viewed(cards)
}

// ---- Words and tables. ----

/// Whether the characters are those of `word`.
pub fn is_word(text: &[char], word: &str) -> (same: bool)
    ensures
        same == (text@ == word@),
{
    if text.len() != word.unicode_len() {
        return false;
    }
    let mut i = 0;
    while i < text.len()
        invariant
            i <= text@.len() == word@.len(),
            forall|j: int| 0 <= j < i ==> text@[j] == word@[j],
        decreases text@.len() - i,
    {
        if text[i] != word.get_char(i) {
            return false;
        }
        i += 1;
    }
    assert(text@ =~= word@);
    true
}

/// Whether two names are the same.
pub fn same(a: &[char], b: &[char]) -> (same: bool)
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

fn find_field<'a>(entries: &'a [(Vec<char>, Node)], key: &str) -> (value: Option<&'a Node>)
    ensures
        match value {
            Some(node) => field(entries_tree(entries@), key@) == Some(tree(*node)),
            None => field(entries_tree(entries@), key@) is None,
        },
{
    let ghost all = entries_tree(entries@);
    let mut i = 0;
    assert(all.skip(0) =~= all);
    while i < entries.len()
        invariant
            i <= entries@.len(),
            all == entries_tree(entries@),
            field(all, key@) == field(all.skip(i as int), key@),
        decreases entries@.len() - i,
    {
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        if is_word(entries[i].0.as_slice(), key) {
            return Some(&entries[i].1);
        }
        i += 1;
    }
    None
}

/// Whether `key` is one of `allowed`.
fn among(key: &[char], allowed: &[&str]) -> (found: bool)
    ensures
        found == allowed@.map_values(|word: &str| word@).contains(key@),
{
    let ghost words = allowed@.map_values(|word: &str| word@);
    let mut i = 0;
    while i < allowed.len()
        invariant
            i <= allowed@.len(),
            words == allowed@.map_values(|word: &str| word@),
            forall|j: int| 0 <= j < i ==> words[j] != key@,
        decreases allowed@.len() - i,
    {
        if is_word(key, allowed[i]) {
            assert(words[i as int] == key@);
            return true;
        }
        i += 1;
    }
    false
}

fn table<'a>(node: &'a Node, allowed: &[&str]) -> (entries: Option<&'a Vec<(Vec<char>, Node)>>)
    ensures
        match entries {
            Some(entries) => table_of(tree(*node), allowed@.map_values(|word: &str| word@)) == Some(
                entries_tree(entries@),
            ) && *node == Node::Table(*entries),
            None => table_of(tree(*node), allowed@.map_values(|word: &str| word@)) is None,
        },
{
    let ghost words = allowed@.map_values(|word: &str| word@);
    let entries = match node {
        Node::Table(entries) => entries,
        _ => return None,
    };
    let ghost all = entries_tree(entries@);
    let ghost keys = all.map_values(|e: (Seq<char>, Toml)| e.0);
    assert(tree(*node)->Table_0 =~= all);
    let mut i = 0;
    while i < entries.len()
        invariant
            i <= entries@.len(),
            all == entries_tree(entries@),
            keys == all.map_values(|e: (Seq<char>, Toml)| e.0),
            words == allowed@.map_values(|word: &str| word@),
            tree(*node) == Toml::Table(all),
            forall|j: int| 0 <= j < i ==> words.contains(#[trigger] all[j].0),
            forall|j: int, k: int| 0 <= j < k < i ==> keys[j] != keys[k],
        decreases entries@.len() - i,
    {
        let key = entries[i].0.as_slice();
        assert(all[i as int].0 == key@);
        if !among(key, allowed) {
            return None;
        }
        let mut j = 0;
        while j < i
            invariant
                j <= i < entries@.len(),
                all == entries_tree(entries@),
                keys == all.map_values(|e: (Seq<char>, Toml)| e.0),
                tree(*node) == Toml::Table(all),
                key@ == keys[i as int],
                forall|k: int| 0 <= k < j ==> keys[k] != keys[i as int],
            decreases i - j,
        {
            if same(entries[j].0.as_slice(), key) {
                assert(keys[j as int] == keys[i as int]);
                return None;
            }
            j += 1;
        }
        i += 1;
    }
    assert(keys.no_duplicates());
    Some(entries)
}

fn text_field<'a>(entries: &'a [(Vec<char>, Node)], key: &str) -> (text: Option<&'a Vec<char>>)
    ensures
        match text {
            Some(text) => text_of(field(entries_tree(entries@), key@)) == Some(text@),
            None => text_of(field(entries_tree(entries@), key@)) is None,
        },
{
    match find_field(entries, key) {
        Some(Node::Text(text)) => Some(text),
        _ => None,
    }
}

fn number(value: Option<&Node>, least: i64, most: i64) -> (n: Option<usize>)
    requires
        0 <= least <= most <= 20,
    ensures
        ({
            let v = match value {
                Some(node) => Some(tree(*node)),
                None => None,
            };
            match n {
                Some(n) => number_of(v, least as int, most as int) == Some(n as nat) && n <= most,
                None => number_of(v, least as int, most as int) is None,
            }
        }),
{
    match value {
        Some(Node::Number(n)) => if least <= *n && *n <= most {
            Some(*n as usize)
        } else {
            None
        },
        _ => None,
    }
}

// ---- Letters and costs. ----

/// How many of `text` from `from` on are `c`.
fn occurrences(text: &[char], from: usize, c: char) -> (n: usize)
    requires
        from <= text@.len(),
    ensures
        n == text@.skip(from as int).to_multiset().count(c),
        n <= text@.len() - from,
{
    let ghost rest = text@.skip(from as int);
    let mut n = 0;
    let mut i = from;
    proof {
        lemma_count_start(rest, c);
    }
    while i < text.len()
        invariant
            from <= i <= text@.len(),
            rest == text@.skip(from as int),
            n == rest.take(i - from).to_multiset().count(c),
            n <= i - from,
        decreases text@.len() - i,
    {
        proof {
            lemma_count_next(rest, i - from, c);
        }
        if text[i] == c {
            n += 1;
        }
        i += 1;
    }
    assert(rest.take(i - from) =~= rest);
    n
}

/// How many of each colour letter there are from `from` on.
fn letter_counts(text: &[char], from: usize) -> (counts: Five<usize>)
    requires
        from <= text@.len(),
    ensures
        widen(counts) == counted(text@.skip(from as int)),
        counts.w <= text@.len(),
        counts.u <= text@.len(),
        counts.b <= text@.len(),
        counts.r <= text@.len(),
        counts.g <= text@.len(),
        counts.w + counts.u + counts.b + counts.r + counts.g <= text@.len() - from,
{
    let counts = Five {
        w: occurrences(text, from, 'W'),
        u: occurrences(text, from, 'U'),
        b: occurrences(text, from, 'B'),
        r: occurrences(text, from, 'R'),
        g: occurrences(text, from, 'G'),
    };
    assert(widen(counts) =~= counted(text@.skip(from as int)));
    proof {
        lemma_five_counts(text@.skip(from as int));
    }
    counts
}

/// Whether every character from `from` on is a colour letter.
fn all_letters(text: &[char], from: usize) -> (all: bool)
    requires
        from <= text@.len(),
    ensures
        all == text@.skip(from as int).all(|c: char| is_letter(c)),
{
    let mut i = from;
    while i < text.len()
        invariant
            from <= i <= text@.len(),
            forall|j: int| from <= j < i ==> is_letter(#[trigger] text@[j]),
        decreases text@.len() - i,
    {
        let c = text[i];
        if !(c == 'W' || c == 'U' || c == 'B' || c == 'R' || c == 'G') {
            assert(text@.skip(from as int)[i - from] == c);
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

fn colour_set(text: &[char]) -> (set: Option<Five<bool>>)
    ensures
        set == colours(text@),
{
    assert(text@.skip(0) =~= text@);
    if !all_letters(text, 0) {
        return None;
    }
    let n = letter_counts(text, 0);
    let set = Five { w: n.w > 0, u: n.u > 0, b: n.b > 0, r: n.r > 0, g: n.g > 0 };
    assert(set == colours(text@)->0);
    Some(set)
}

/// The number that the first `n` characters write, if it is at most
/// `MOST_COST`.
fn decimal(text: &[char], n: usize) -> (number: Option<usize>)
    requires
        n <= text@.len(),
        forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
    ensures
        match number {
            Some(x) => x == value(text@.take(n as int)) && x <= MOST_COST,
            None => value(text@.take(n as int)) > MOST_COST,
        },
{
    let mut x: usize = 0;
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
        x = 10 * x + (text[i] as u32 - '0' as u32) as usize;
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

fn digit_run(text: &[char]) -> (n: usize)
    ensures
        n == digits(text@),
        n <= text@.len(),
        forall|i: int| 0 <= i < n ==> is_digit(#[trigger] text@[i]),
{
    let mut n = 0;
    assert(text@.skip(0) =~= text@);
    while n < text.len() && '0' <= text[n] && text[n] <= '9'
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

fn read_cost(text: &[char]) -> (cost: Option<Cost>)
    ensures
        match cost {
            Some(cost) => cost_of(text@) == Some(cost@) && cost@.total() <= MOST_COST,
            None => cost_of(text@) is None,
        },
{
    let n = digit_run(text);
    if text.is_empty() || !all_letters(text, n) {
        return None;
    }
    let generic = decimal(text, n);
    let pips = letter_counts(text, n);
    let most = MOST_COST;
    match generic {
        Some(generic) if pips.w <= most && pips.u <= most && pips.b <= most && pips.r <= most
            && pips.g <= most => {
            let total = generic + pips.w + pips.u + pips.b + pips.r + pips.g;
            if total > most {
                return None;
            }
            Some(Cost { generic, pips })
        },
        _ => None,
    }
}

// ---- Costs, effects and abilities. ----

// Verus takes no constructor as a function.
#[allow(clippy::manual_map)]
fn read_part(node: &Node) -> (part: Option<Item>)
    ensures
        match part {
            Some(part) => part_of(tree(*node)) == Some(part@) && (part matches Item::Mana(cost)
                ==> cost@.total() <= MOST_COST),
            None => part_of(tree(*node)) is None,
        },
{
    let allowed = ["mana", "tap", "sacrifice"];
    assert(allowed@.map_values(|word: &str| word@) =~= seq!["mana"@, "tap"@, "sacrifice"@]);
    let entries = table(node, allowed.as_slice())?;
    if entries.len() != 1 {
        return None;
    }
    assert(entries_tree(entries@)[0] == (entries@[0].0@, tree(entries@[0].1)));
    let key = entries[0].0.as_slice();
    let value = &entries[0].1;
    if is_word(key, "mana") {
        return match value {
            Node::Text(text) => match read_cost(text.as_slice()) {
            Some(cost) => Some(Item::Mana(cost)),
            None => None,
        },
            _ => None,
        };
    }
    match value {
        Node::Flag(true) => {},
        _ => return None,
    }
    if is_word(key, "tap") {
        Some(Item::Tap)
    } else {
        Some(Item::Sacrifice)
    }
}

fn aimed_at(entries: &[(Vec<char>, Node)], word: &str) -> (aimed_there: bool)
    ensures
        aimed_there == aimed(entries_tree(entries@), word@),
{
    match text_field(entries, "target") {
        Some(text) => is_word(text.as_slice(), word),
        None => false,
    }
}

fn read_effect(node: &Node) -> (effect: Option<Deed>)
    ensures
        match effect {
            Some(effect) => effect_of(tree(*node)) == Some(effect@) && effect.small(),
            None => effect_of(tree(*node)) is None,
        },
{
    let allowed = ["add_mana", "damage", "pump", "grant", "destroy", "target", "nonblack", "nonartifact", "max_toughness"];
    assert(allowed@.map_values(|word: &str| word@) =~= seq![
        "add_mana"@,
        "damage"@,
        "pump"@,
        "grant"@,
        "destroy"@,
        "target"@,
        "nonblack"@,
        "nonartifact"@,
        "max_toughness"@,
    ]);
    let entries = table(node, allowed.as_slice())?;
    let entries = entries.as_slice();
    let ghost t = entries_tree(entries@);
    if find_field(entries, "add_mana").is_some() {
        return match text_field(entries, "add_mana") {
            Some(text) => {
                if entries.len() == 1 && !text.is_empty() && text.len() <= 20 && colour_set(
                    text.as_slice(),
                ).is_some() {
                    assert(text@.skip(0) =~= text@);
                    Some(Deed::AddMana(letter_counts(text.as_slice(), 0)))
                } else {
                    None
                }
            },
            None => None,
        };
    }
    if find_field(entries, "damage").is_some() {
        return match number(find_field(entries, "damage"), 1, 20) {
            Some(n) => if entries.len() == 2 && aimed_at(entries, "any") {
                Some(Deed::Damage(n))
            } else {
                None
            },
            None => None,
        };
    }
    let pump = find_field(entries, "pump");
    if pump.is_some() {
        return match pump {
            Some(Node::List(l)) => {
                if entries.len() == 2 && aimed_at(entries, "creature") && l.len() == 2 {
                    let ghost items = tree(*pump->0)->List_0;
                    assert(items[0] == tree(l@[0]) && items[1] == tree(l@[1]));
                    match (number(Some(&l[0]), 0, 20), number(Some(&l[1]), 0, 20)) {
                        (Some(p), Some(q)) => if p > 0 || q > 0 { Some(Deed::Pump(p, q)) } else { None },
                        _ => None,
                    }
                } else {
                    None
                }
            },
            _ => None,
        };
    }
    if find_field(entries, "grant").is_some() {
        if entries.len() != 2 || !aimed_at(entries, "creature") {
            return None;
        }
        let name = text_field(entries, "grant")?;
        return if is_word(name.as_slice(), "first_strike") { Some(Deed::Grant(Grant::FirstStrike)) }
        else if is_word(name.as_slice(), "trample") { Some(Deed::Grant(Grant::Trample)) }
        else if is_word(name.as_slice(), "indestructible") { Some(Deed::Grant(Grant::Indestructible)) }
        else if is_word(name.as_slice(), "hexproof") { Some(Deed::Grant(Grant::Hexproof)) }
        else if is_word(name.as_slice(), "deathtouch") { Some(Deed::Grant(Grant::Deathtouch)) }
        else if is_word(name.as_slice(), "lifelink") { Some(Deed::Grant(Grant::Lifelink)) }
        else if is_word(name.as_slice(), "vigilance") { Some(Deed::Grant(Grant::Vigilance)) }
        else { None };
    }
    let destroy = matches!(find_field(entries, "destroy"), Some(Node::Flag(true)));
    if destroy && aimed_at(entries, "creature") {
        let nonblack = match find_field(entries, "nonblack") {
            None => false,
            Some(Node::Flag(value)) => *value,
            _ => return None,
        };
        let nonartifact = match find_field(entries, "nonartifact") {
            None => false,
            Some(Node::Flag(true)) => true,
            _ => return None,
        };
        let limit = find_field(entries, "max_toughness");
        let bound = if limit.is_some() { Some(number(limit, 0, 20)?) } else { None };
        Some(Deed::Destroy(nonblack, nonartifact, bound))
    } else {
        None
    }
}

impl Deed {
    /// The sizes a card file keeps effects to.
    pub open spec fn small(self) -> bool {
        match self {
            Deed::AddMana(m) => m.w <= 20 && m.u <= 20 && m.b <= 20 && m.r <= 20 && m.g <= 20
                && m.w + m.u + m.b + m.r + m.g <= 20,
            Deed::Damage(n) => n <= 20,
            Deed::Pump(p, t) => p <= 20 && t <= 20,
            Deed::Grant(_) | Deed::Destroy(..) => true,
        }
    }
}

#[verifier::loop_isolation(false)]
fn read_effects(value: Option<&Node>) -> (effects: Option<Vec<Deed>>)
    ensures
        ({
            let v = match value {
                Some(node) => Some(tree(*node)),
                None => None,
            };
            match effects {
                Some(effects) => effects_of(v) == Some(deeds(effects@)) && deeds_limited(effects@),
                None => effects_of(v) is None,
            }
        }),
{
    let list = match value {
        Some(Node::List(list)) => list,
        _ => return None,
    };
    let ghost items = tree(Node::List(*list))->List_0;
    assert(items =~= trees(list@));
    if list.is_empty() || list.len() > MOST_PARTS {
        return None;
    }
    let ghost read = |item: Toml| effect_of(item);
    let mut effects: Vec<Deed> = Vec::new();
    let mut damage = false;
    let mut other = false;
    let mut boost = false;
    let mut destroy = false;
    let mut i = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            effects@.len() == i,
            forall|j: int| 0 <= j < i ==> read(#[trigger] items[j]) == Some(deeds(effects@)[j]),
            forall|j: int| 0 <= j < i ==> (#[trigger] effects@[j]).small(),
            damage == has_damage(deeds(effects@)),
            other == has_creature_effect(deeds(effects@)),
            boost == has_boost(deeds(effects@)),
            destroy == destroys(deeds(effects@)),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        let effect = match read_effect(&list[i]) {
            Some(effect) => effect,
            None => {
                assert(read(items[i as int]) is None);
                return None;
            },
        };
        let ghost before = deeds(effects@);
        match effect {
            Deed::Damage(_) => damage = true,
            Deed::AddMana(_) => {},
            _ => other = true,
        }
        match effect {
            Deed::Pump(..) | Deed::Grant(_) => boost = true,
            Deed::Destroy(..) => destroy = true,
            _ => {},
        }
        effects.push(effect);
        proof {
            let after = deeds(effects@);
            assert(after =~= before.push(effect@));
            assert(after[i as int] == effect@);
            assert(forall|j: int| 0 <= j < i ==> #[trigger] after[j] == before[j]);
            lemma_listed(before, effect@);
        }
        i += 1;
    }
    proof {
        lemma_all_read(items, read, deeds(effects@));
    }
    if damage && other || boost && destroy {
        return None;
    }
    Some(effects)
}

// Spec: CARDS-1
// Why: whether a list names two targets is found as it is read, effect by effect.
proof fn lemma_listed(before: Seq<Effect>, effect: Effect)
    ensures
        has_damage(before.push(effect)) == (has_damage(before) || effect is Damage),
        has_creature_effect(before.push(effect)) == (has_creature_effect(before) || (targeted(effect)
            && !(effect is Damage))),
        has_boost(before.push(effect)) == (has_boost(before) || effect is Pump || effect is Grant),
        destroys(before.push(effect)) == (destroys(before) || effect is Destroy),
{
    let after = before.push(effect);
    let n = before.len() as int;
    assert(after[n] == effect);
    assert forall|j: int| 0 <= j < n implies #[trigger] after[j] == before[j] by {}
    if has_boost(before) {
        let j = choose|j: int|
            0 <= j < n && (#[trigger] before[j] is Pump || before[j] is Grant);
        assert(after[j] == before[j]);
    }
    if destroys(before) {
        let j = choose|j: int| 0 <= j < n && #[trigger] before[j] is Destroy;
        assert(after[j] is Destroy);
    }
    if has_boost(after) && !(effect is Pump || effect is Grant) {
        let j = choose|j: int|
            0 <= j < after.len() && (#[trigger] after[j] is Pump || after[j] is Grant);
        assert(before[j] == after[j]);
    }
    if destroys(after) && !(effect is Destroy) {
        let j = choose|j: int| 0 <= j < after.len() && #[trigger] after[j] is Destroy;
        assert(before[j] is Destroy);
    }
    if has_damage(before) {
        let j = choose|j: int| 0 <= j < n && #[trigger] before[j] is Damage;
        assert(after[j] is Damage);
    }
    if has_creature_effect(before) {
        let j = choose|j: int|
            0 <= j < n && targeted(#[trigger] before[j]) && !(before[j] is Damage);
        assert(targeted(after[j]));
    }
    if has_damage(after) && !(effect is Damage) {
        let j = choose|j: int| 0 <= j < after.len() && #[trigger] after[j] is Damage;
        assert(before[j] is Damage);
    }
    if has_creature_effect(after) && !(targeted(effect) && !(effect is Damage)) {
        let j = choose|j: int|
            0 <= j < after.len() && targeted(#[trigger] after[j]) && !(after[j] is Damage);
        assert(targeted(before[j]));
    }
}

/// What a card file keeps an ability to.
pub open spec fn skill_limited(skill: Skill) -> bool {
    &&& deeds_limited(skill.effects@)
    &&& skill.cost@.len() <= MOST_PARTS
    &&& forall|i: int|
        0 <= i < skill.cost@.len() ==> (#[trigger] skill.cost@[i] matches Item::Mana(cost)
            ==> cost@.total() <= MOST_COST)
}

#[verifier::loop_isolation(false)]
fn read_ability(node: &Node) -> (ability: Option<Skill>)
    ensures
        match ability {
            Some(skill) => ability_of(tree(*node)) == Some(skill@) && skill_limited(skill),
            None => ability_of(tree(*node)) is None,
        },
{
    let allowed = ["cost", "effect"];
    assert(allowed@.map_values(|word: &str| word@) =~= seq!["cost"@, "effect"@]);
    let entries = table(node, allowed.as_slice())?;
    let list = match find_field(entries.as_slice(), "cost") {
        Some(Node::List(list)) => list,
        _ => return None,
    };
    let ghost items = tree(Node::List(*list))->List_0;
    assert(items =~= trees(list@));
    if list.len() > MOST_PARTS {
        return None;
    }
    let ghost read = |item: Toml| part_of(item);
    let ghost rank = |p: Part| part_key(p);
    let mut cost: Vec<Item> = Vec::new();
    let mut keys: Vec<Vec<i128>> = Vec::new();
    let ghost mut seen: Seq<Part> = Seq::empty();
    let mut ends = false;
    let mut i = 0;
    proof {
        lemma_nothing_sorted(parts(cost@), rank);
        assert(parts(cost@) =~= seen);
    }
    while i < list.len()
        invariant
            i <= list@.len(),
            seen.len() == i,
            forall|j: int| 0 <= j < i ==> read(#[trigger] items[j]) == Some(seen[j]),
            sorted_by(parts(cost@), ranked_by(rank)),
            parts(cost@).to_multiset() == seen.to_multiset(),
            keyed(parts(cost@), keys@, rank),
            ends == (seen.contains(Part::Tap) || seen.contains(Part::Sacrifice)),
            forall|j: int|
                0 <= j < cost@.len() ==> (#[trigger] cost@[j] matches Item::Mana(c) ==> c@.total()
                    <= MOST_COST),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        let part = match read_part(&list[i]) {
            Some(part) => part,
            None => {
                assert(read(items[i as int]) is None);
                return None;
            },
        };
        proof {
            lemma_contains_push(seen, part@, Part::Tap);
            lemma_contains_push(seen, part@, Part::Sacrifice);
            lemma_push_multiset(seen, part@);
            seen = seen.push(part@);
        }
        ends = ends || matches!(part, Item::Tap | Item::Sacrifice);
        let key = part_key_of(&part);
        insert(&mut cost, &mut keys, part, key, Ghost(rank));
        i += 1;
    }
    proof {
        lemma_all_read(items, read, seen);
    }
    let effects = read_effects(find_field(entries.as_slice(), "effect"))?;
    if !ends {
        return None;
    }
    proof {
        lemma_part_order();
        lemma_in_order(seen, rank, parts(cost@));
        assert(ranked_by(rank) =~= part_order());
    }
    proof {
        // Ordering the parts kept as many as the list has.
        broadcast use vstd::seq_lib::group_to_multiset_ensures;

        assert(parts(cost@).len() == parts(cost@).to_multiset().len());
        assert(seen.len() == seen.to_multiset().len());
    }
    Some(Skill { cost, effects })
}

#[verifier::loop_isolation(false)]
fn read_abilities(value: Option<&Node>) -> (abilities: Option<Vec<Skill>>)
    ensures
        ({
            let v = match value {
                Some(node) => Some(tree(*node)),
                None => None,
            };
            match abilities {
                Some(skills_read) => abilities_of(v) == Some(skills(skills_read@)) && forall|j: int|
                    0 <= j < skills_read@.len() ==> skill_limited(#[trigger] skills_read@[j]),
                None => abilities_of(v) is None,
            }
        }),
{
    let mut abilities: Vec<Skill> = Vec::new();
    let list = match value {
        None => {
            assert(skills(abilities@) =~= Seq::empty());
            return Some(abilities);
        },
        Some(Node::List(list)) => list,
        _ => return None,
    };
    let ghost items = tree(*value->0)->List_0;
    assert(items =~= trees(list@));
    let ghost read = |item: Toml| ability_of(item);
    let ghost rank = |a: Ability| ability_key(a);
    let mut keys: Vec<Vec<i128>> = Vec::new();
    let ghost mut seen: Seq<Ability> = Seq::empty();
    let mut i = 0;
    proof {
        lemma_nothing_sorted(skills(abilities@), rank);
        assert(skills(abilities@) =~= seen);
    }
    while i < list.len()
        invariant
            i <= list@.len(),
            seen.len() == i,
            forall|j: int| 0 <= j < i ==> read(#[trigger] items[j]) == Some(seen[j]),
            sorted_by(skills(abilities@), ranked_by(rank)),
            skills(abilities@).to_multiset() == seen.to_multiset(),
            keyed(skills(abilities@), keys@, rank),
            forall|j: int| 0 <= j < abilities@.len() ==> skill_limited(#[trigger] abilities@[j]),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        let skill = match read_ability(&list[i]) {
            Some(skill) => skill,
            None => {
                assert(read(items[i as int]) is None);
                return None;
            },
        };
        proof {
            lemma_push_multiset(seen, skill@);
            seen = seen.push(skill@);
        }
        let key = ability_key_of(&skill);
        insert(&mut abilities, &mut keys, skill, key, Ghost(rank));
        i += 1;
    }
    proof {
        lemma_all_read(items, read, seen);
        lemma_ability_order();
        lemma_in_order(seen, rank, skills(abilities@));
        assert(ranked_by(rank) =~= ability_order());
    }
    Some(abilities)
}

// ---- Cards. ----

/// What a card file keeps a card to.
pub open spec fn card_limited(card: Card) -> bool {
    &&& card.cost@.total() <= MOST_COST
    &&& card.power <= 20 && card.toughness <= 20
    &&& forall|j: int| 0 <= j < card.abilities@.len() ==> skill_limited(#[trigger] card.abilities@[j])
    &&& deeds_limited(card.effects@)
}

fn read_kind(entries: &[(Vec<char>, Node)]) -> (kind: Option<Kind>)
    ensures
        kind == kind_of(field(entries_tree(entries@), "type"@)),
{
    match text_field(entries, "type") {
        Some(text) => if is_word(text.as_slice(), "Land") {
            Some(Kind::Land)
        } else if is_word(text.as_slice(), "Creature") || is_word(text.as_slice(), "Artifact Creature") {
            Some(Kind::Creature)
        } else if is_word(text.as_slice(), "Instant") {
            Some(Kind::Instant)
        } else {
            None
        },
        None => None,
    }
}

fn kind_table(node: &Node, kind: Kind) -> (entries: Option<&Vec<(Vec<char>, Node)>>)
    ensures
        match entries {
            Some(entries) => table_of(tree(*node), keys_of(kind)) == Some(entries_tree(entries@)),
            None => table_of(tree(*node), keys_of(kind)) is None,
        },
{
    match kind {
        Kind::Land => {
            let allowed = ["name", "type", "mana_cost", "colors", "supertypes", "ability"];
            assert(allowed@.map_values(|word: &str| word@) =~= keys_of(kind));
            table(node, allowed.as_slice())
        },
        Kind::Creature => {
            let allowed = ["name", "type", "mana_cost", "colors", "supertypes", "ability", "power", "toughness", "keywords"];
            assert(allowed@.map_values(|word: &str| word@) =~= keys_of(kind));
            table(node, allowed.as_slice())
        },
        Kind::Instant => {
            let allowed = ["name", "type", "mana_cost", "colors", "supertypes", "effect", "discount"];
            assert(allowed@.map_values(|word: &str| word@) =~= keys_of(kind));
            table(node, allowed.as_slice())
        },
    }
}

fn read_name(text: &[char]) -> (name: Option<Vec<char>>)
    ensures
        match name {
            Some(name) => name@ == text@ && well_named(text@),
            None => !well_named(text@),
        },
{
    assert(text@.skip(0) =~= text@);
    let commas = occurrences(text, 0, ',');
    let equals = occurrences(text, 0, '=');
    proof {
        lemma_contains_count(text@, ',');
        lemma_contains_count(text@, '=');
    }
    if text.is_empty() || commas > 0 || equals > 0 {
        return None;
    }
    Some(vstd::slice::slice_to_vec(text))
}

fn read_supertypes(value: Option<&Node>) -> (result: Option<Supertypes>)
    ensures
        result == supertypes_of(match value {
            Some(node) => Some(tree(*node)),
            None => None,
        }),
{
    let list = match value {
        None => return Some(NO_SUPERTYPES),
        Some(Node::List(items)) => items,
        _ => return None,
    };
    let ghost items = tree(*value->0)->List_0;
    assert(items =~= trees(list@));
    let mut result = Some(NO_SUPERTYPES);
    let mut i = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            items == trees(list@),
            result == supertype_prefix(items, i as nat),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        result = match (result, &list[i]) {
            (Some(k), Node::Text(name)) => if is_word(name.as_slice(), "Basic") && !k.basic {
                Some(Supertypes { basic: true, ..k })
            } else if is_word(name.as_slice(), "Legendary") && !k.legendary {
                Some(Supertypes { legendary: true, ..k })
            } else {
                None
            },
            _ => None,
        };
        i += 1;
    }
    result
}

fn read_keywords(value: Option<&Node>) -> (result: Option<Keywords>)
    ensures
        result == keywords_of(match value {
            Some(node) => Some(tree(*node)),
            None => None,
        }),
{
    let list = match value {
        None => return Some(NO_KEYWORDS),
        Some(Node::List(items)) => items,
        _ => return None,
    };
    let ghost items = tree(*value->0)->List_0;
    assert(items =~= trees(list@));
    let mut result = Some(NO_KEYWORDS);
    let mut i = 0;
    while i < list.len()
        invariant
            i <= list@.len(),
            items == trees(list@),
            result == keyword_prefix(items, i as nat),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        result = match (result, &list[i]) {
            (Some(k), Node::Text(name)) => if is_word(name.as_slice(), "flying") && !k.flying {
                Some(Keywords { flying: true, ..k })
            } else if is_word(name.as_slice(), "reach") && !k.reach {
                Some(Keywords { reach: true, ..k })
            } else if is_word(name.as_slice(), "defender") && !k.defender {
                Some(Keywords { defender: true, ..k })
            } else if is_word(name.as_slice(), "vigilance") && !k.vigilance {
                Some(Keywords { vigilance: true, ..k })
            } else if is_word(name.as_slice(), "hexproof") && !k.hexproof {
                Some(Keywords { hexproof: true, ..k })
            } else if is_word(name.as_slice(), "indestructible") && !k.indestructible {
                Some(Keywords { indestructible: true, ..k })
            } else if is_word(name.as_slice(), "deathtouch") && !k.deathtouch {
                Some(Keywords { deathtouch: true, ..k })
            } else if is_word(name.as_slice(), "first_strike") && !k.first_strike {
                Some(Keywords { first_strike: true, ..k })
            } else if is_word(name.as_slice(), "double_strike") && !k.double_strike {
                Some(Keywords { double_strike: true, ..k })
            } else if is_word(name.as_slice(), "lifelink") && !k.lifelink {
                Some(Keywords { lifelink: true, ..k })
            } else if is_word(name.as_slice(), "trample") && !k.trample {
                Some(Keywords { trample: true, ..k })
            } else if is_word(name.as_slice(), "needs_companion") && !k.needs_companion {
                Some(Keywords { needs_companion: true, ..k })

            } else {
                None
            },
            _ => None,
        };
        i += 1;
    }
    result
}

fn read_discount(value: Option<&Node>) -> (result: Option<usize>)
    ensures
        discount_of(match value { Some(node) => Some(tree(*node)), None => None })
            == match result { Some(n) => Some(n as nat), None => None },
{
    let node = match value {
        None => return Some(0),
        Some(node) => node,
    };
    let allowed = ["target", "generic"];
    assert(allowed@.map_values(|word: &str| word@) =~= seq!["target"@, "generic"@]);
    let entries = table(node, allowed.as_slice())?.as_slice();
    if aimed_at(entries, "tapped") {
        number(find_field(entries, "generic"), 0, 20)
    } else {
        None
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn read_card(node: &Node) -> (card: Option<Card>)
    ensures
        match card {
            Some(card) => card_of(tree(*node)) == Some(card@) && card_limited(card),
            None => card_of(tree(*node)) is None,
        },
{
    let all = match node {
        Node::Table(all) => all,
        _ => return None,
    };
    assert(tree(*node)->Table_0 =~= entries_tree(all@));
    let kind = read_kind(all.as_slice())?;
    let entries = {
        let entries = kind_table(node, kind)?;
        entries.as_slice()
    };
    let (name, mana) = match (text_field(entries, "name"), text_field(entries, "mana_cost")) {
        (Some(name), Some(mana)) => (name, mana),
        _ => return None,
    };
    let cost = read_cost(mana.as_slice())?;
    let colors = match find_field(entries, "colors") {
        None => {
            let p = cost.pips;
            let colors = Five { w: p.w > 0, u: p.u > 0, b: p.b > 0, r: p.r > 0, g: p.g > 0 };
            assert(colors == five(|k: int| cost@.pips.at(k) > 0));
            colors
        },
        Some(Node::Text(text)) => colour_set(text.as_slice())?,
        _ => return None,
    };
    let name = read_name(name.as_slice())?;
    assert(entries_tree(entries@) == entries_tree(all@));
    read_typed(entries, name, kind, cost, colors)
}

/// The rest of a card, once what every type has is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
fn read_typed(
    entries: &[(Vec<char>, Node)],
    name: Vec<char>,
    kind: Kind,
    cost: Cost,
    colors: Five<bool>,
) -> (card: Option<Card>)
    requires
        cost@.total() <= MOST_COST,
        text_of(field(entries_tree(entries@), "type"@)) is Some,
    ensures
        match card {
            Some(card) => typed(entries_tree(entries@), name@, kind, cost@, colors) == Some(card@)
                && card_limited(card),
            None => typed(entries_tree(entries@), name@, kind, cost@, colors) is None,
        },
{
    let artifact = is_word(text_field(entries, "type")?.as_slice(), "Artifact Creature");
    let supertypes = read_supertypes(find_field(entries, "supertypes"))?;
    match kind {
        Kind::Land => match read_abilities(find_field(entries, "ability")) {
            Some(abilities) => {
                let p = cost.pips;
                if cost.generic == 0 && p.w == 0 && p.u == 0 && p.b == 0 && p.r == 0 && p.g == 0 {
                    let effects: Vec<Deed> = Vec::new();
                    assert(deeds(effects@) =~= Seq::empty());
                    Some(
                        Card {
                            name,
                            kind,
                            cost,
                            colors,
                            artifact, supertypes, keywords: NO_KEYWORDS, discount: 0,
                            power: 0,
                            toughness: 0,
                            abilities,
                            effects,
                        },
                    )
                } else {
                    None
                }
            },
            None => None,
        },
        Kind::Creature => match (
            number(find_field(entries, "power"), 0, 20),
            number(find_field(entries, "toughness"), 0, 20),
            read_keywords(find_field(entries, "keywords")),
            read_abilities(find_field(entries, "ability")),
        ) {
            (Some(power), Some(toughness), Some(keywords), Some(abilities)) => {
                let effects: Vec<Deed> = Vec::new();
                assert(deeds(effects@) =~= Seq::empty());
                Some(
                    Card { name, kind, cost, colors, power, toughness, discount: 0, artifact, supertypes, keywords, abilities, effects },
                )
            },
            _ => None,
        },
        Kind::Instant => match read_effects(find_field(entries, "effect")) {
            Some(effects) => {
                if supertypes.legendary {
                    return None;
                }
                let abilities: Vec<Skill> = Vec::new();
                assert(skills(abilities@) =~= Seq::empty());
                Some(
                    Card {
                        name,
                        kind,
                        cost,
                        colors,
                        artifact, supertypes, keywords: NO_KEYWORDS,
                        discount: read_discount(find_field(entries, "discount"))?,
                        power: 0,
                        toughness: 0,
                        abilities,
                        effects,
                    },
                )
            },
            None => None,
        },
    }
}

/// The cards of a list of `[[card]]` tables, in card order.
#[verifier::loop_isolation(false)]
fn read_cards(list: &[Node]) -> (cards: Option<Vec<Card>>)
    ensures
        ({
            let read = |item: Toml| card_of(item);
            match cards {
                Some(cards) => {
                    &&& all_read(trees(list@), read) matches Some(seen) && seen.map_values(
                        |c: Face| c.name,
                    ).no_duplicates() && in_order(seen, before()) == faces_of(cards@)
                    &&& forall|j: int| 0 <= j < cards@.len() ==> card_limited(#[trigger] cards@[j])
                },
                None => all_read(trees(list@), read) matches Some(seen) ==> !seen.map_values(
                    |c: Face| c.name,
                ).no_duplicates(),
            }
        }),
{
    let ghost items = trees(list@);
    let ghost read = |item: Toml| card_of(item);
    let ghost rank = |c: Face| card_key(c);
    let mut cards: Vec<Card> = Vec::new();
    let mut keys: Vec<Vec<i128>> = Vec::new();
    let ghost mut seen: Seq<Face> = Seq::empty();
    let mut i = 0;
    proof {
        lemma_nothing_sorted(faces_of(cards@), rank);
        assert(faces_of(cards@) =~= seen);
    }
    while i < list.len()
        invariant
            i <= list@.len(),
            seen.len() == i,
            forall|j: int| 0 <= j < i ==> read(#[trigger] items[j]) == Some(seen[j]),
            seen.map_values(|c: Face| c.name).no_duplicates(),
            sorted_by(faces_of(cards@), ranked_by(rank)),
            faces_of(cards@).to_multiset() == seen.to_multiset(),
            keyed(faces_of(cards@), keys@, rank),
            forall|j: int| 0 <= j < cards@.len() ==> card_limited(#[trigger] cards@[j]),
        decreases list@.len() - i,
    {
        assert(items[i as int] == tree(list@[i as int]));
        let card = match read_card(&list[i]) {
            Some(card) => card,
            None => {
                assert(read(items[i as int]) is None);
                return None;
            },
        };
        let mut j = 0;
        while j < cards.len()
            invariant
                j <= cards@.len(),
                forall|k: int| 0 <= k < j ==> (#[trigger] cards@[k]).name@ != card.name@,
            decreases cards@.len() - j,
        {
            if same(cards[j].name.as_slice(), card.name.as_slice()) {
                proof {
                    // The names so far and this one are not all different.
                    let held = faces_of(cards@)[j as int];
                    lemma_same_members(faces_of(cards@), seen, held);
                    let k = choose|k: int| 0 <= k < seen.len() && seen[k] == held;
                    assert(read(items[k]) == Some(held));
                    lemma_name_twice(items, read, k, i as int, card@);
                }
                return None;
            }
            j += 1;
        }
        proof {
            lemma_new_name(faces_of(cards@), seen, card@);
            lemma_push_multiset(seen, card@);
            seen = seen.push(card@);
        }
        let key = card_key_of(&card);
        insert(&mut cards, &mut keys, card, key, Ghost(rank));
        i += 1;
    }
    proof {
        lemma_all_read(items, read, seen);
        lemma_in_cards(seen, faces_of(cards@));
    }
    Some(cards)
}

/// The cards of a card file in card order, or nothing if it is refused.
pub fn read_catalog(document: &Node) -> (cards: Option<Vec<Card>>)
    ensures
        match cards {
            Some(cards) => catalog(tree(*document)) == Some(faces_of(cards@)) && forall|j: int|
                0 <= j < cards@.len() ==> card_limited(#[trigger] cards@[j]),
            None => catalog(tree(*document)) is None,
        },
{
    let allowed = ["card"];
    assert(allowed@.map_values(|word: &str| word@) =~= seq!["card"@]);
    let entries = table(document, allowed.as_slice())?;
    match find_field(entries.as_slice(), "card") {
        None => {
            let none: Vec<Node> = Vec::new();
            let cards = read_cards(none.as_slice());
            assert(trees(none@) =~= Seq::empty());
            cards
        },
        Some(node) => match node {
            Node::List(list) => {
                assert(tree(*node)->List_0 =~= trees(list@));
                read_cards(list.as_slice())
            },
            _ => None,
        },
    }
}

} // verus!

#[cfg(test)]
mod tests;
