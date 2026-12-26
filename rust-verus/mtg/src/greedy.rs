//! The program's strategy, held to [`crate::strategy`]: it chooses exactly what
//! `choice` says.

#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::Five;
use crate::cards::ManaCost;
#[cfg(verus_only)]
use crate::choices::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::deck_list::*;
use crate::game::{Action, Magic, Seen};
#[cfg(verus_only)]
use crate::game::{all_cards, all_known, card_in, cards_of, field_of, hand_of, permanent};
use crate::load::Card;
#[cfg(verus_only)]
use crate::load::{faces_of, widen};
#[cfg(verus_only)]
use crate::mana::*;
#[cfg(verus_only)]
use crate::moves::*;
use crate::rules::{HandCard, Permanent, Phase};
#[cfg(verus_only)]
use crate::rules::*;
use crate::strategy::Greedy;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
#[cfg(verus_only)]
use turn_game::Game;
use turn_game::Strategy;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::relations::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// Room enough for the untapped lands of any battlefield, and one more.
#[cfg_attr(not(verus_only), allow(dead_code))]
const MOST_LANDS: u64 = 20_000;

/// The smaller of two numbers.
pub fn least(a: u32, b: u32) -> (least: u32)
    ensures
        least == if a < b {
            a
        } else {
            b
        },
{
    if a < b {
        a
    } else {
        b
    }
}

// ---- The card file, ranked. ----

pub struct Catalog {
    pub cards: Vec<Card>,
    /// The cards in the order creatures are considered.
    pub ranked: Vec<usize>,
}

/// What a card file keeps to.
pub open spec fn limited(faces: Seq<Face>) -> bool {
    forall|c: int|
        0 <= c < faces.len() ==> (#[trigger] faces[c]).cost.total() <= MOST_COST && faces[c].power
            <= 20
}

/// Whether `a` is considered no later than `b`.
fn ranks_before(cards: &[Card], a: usize, b: usize) -> (before: bool)
    requires
        a < cards@.len(),
        b < cards@.len(),
        limited(faces_of(cards@)),
    ensures
        before == by_rank(faces_of(cards@))(a as nat, b as nat),
{
    proof {
        reveal_with_fuel(lex_le, 4);
        let faces = faces_of(cards@);
        assert(faces[a as int].cost.total() <= MOST_COST);
        assert(faces[b as int].cost.total() <= MOST_COST);
        let x = rank(faces, a as nat);
        let y = rank(faces, b as nat);
        assert(x.drop_first() =~= seq![x[1], x[2]]);
        assert(y.drop_first() =~= seq![y[1], y[2]]);
        assert(x.drop_first().drop_first() =~= seq![x[2]]);
        assert(y.drop_first().drop_first() =~= seq![y[2]]);
        assert(x.drop_first().drop_first().drop_first() =~= Seq::empty());
    }
    let one = price_of(&cards[a]);
    let two = price_of(&cards[b]);
    let total_a = one.generic + one.pips.w + one.pips.u + one.pips.b + one.pips.r + one.pips.g;
    let total_b = two.generic + two.pips.w + two.pips.u + two.pips.b + two.pips.r + two.pips.g;
    let power_a = cards[a].power;
    let power_b = cards[b].power;
    power_a > power_b || (power_a == power_b && (total_a < total_b || (total_a == total_b && a
        <= b)))
}

impl Catalog {
    pub open spec fn wf(&self) -> bool {
        &&& limited(faces_of(self.cards@))
        &&& cards_of(self.ranked@) == ranked(faces_of(self.cards@))
    }

    pub fn new(cards: Vec<Card>) -> (catalog: Catalog)
        requires
            limited(faces_of(cards@)),
        ensures
            catalog.wf(),
            catalog.cards == cards,
    {
        let ghost faces = faces_of(cards@);
        let ghost leq = by_rank(faces);
        let ghost ids = Seq::new(faces.len(), |c: int| c as nat);
        proof {
            lemma_rank_order(faces);
        }
        let mut ranked: Vec<usize> = Vec::new();
        assert(cards_of(ranked@) =~= ids.take(0));
        let mut c = 0;
        while c < cards.len()
            invariant
                c <= cards@.len(),
                faces == faces_of(cards@),
                leq == by_rank(faces),
                ids == Seq::new(faces.len(), |c: int| c as nat),
                limited(faces),
                total_ordering(leq),
                sorted_by(cards_of(ranked@), leq),
                cards_of(ranked@).to_multiset() == ids.take(c as int).to_multiset(),
                forall|i: int| 0 <= i < ranked@.len() ==> #[trigger] ranked@[i] < cards@.len(),
            decreases cards@.len() - c,
        {
            let mut i = 0;
            while i < ranked.len() && ranks_before(&cards, ranked[i], c)
                invariant
                    i <= ranked@.len(),
                    c < cards@.len(),
                    faces == faces_of(cards@),
                    leq == by_rank(faces),
                    limited(faces),
                    forall|j: int| 0 <= j < ranked@.len() ==> #[trigger] ranked@[j] < cards@.len(),
                    forall|j: int| 0 <= j < i ==> leq(#[trigger] cards_of(ranked@)[j], c as nat),
                decreases ranked@.len() - i,
            {
                i += 1;
            }
            let ghost had = cards_of(ranked@);
            let ghost old_ranked = ranked@;
            ranked.insert(i, c);
            proof {
                broadcast use group_to_multiset_ensures;

                let now = cards_of(ranked@);
                let x = c as nat;
                assert(now =~= had.insert(i as int, x));
                assert(now.remove(i as int) =~= had);
                assert(now[i as int] == x);
                assert(now.remove(i as int).to_multiset() == now.to_multiset().remove(x));
                assert(now.contains(x));
                assert(now.to_multiset().count(x) > 0);
                assert(now.to_multiset() =~= had.to_multiset().insert(x));
                assert(ids.take(c + 1) =~= ids.take(c as int).push(x));
                assert forall|a: int, b: int| 0 <= a < b < now.len() implies #[trigger] leq(
                    now[a],
                    now[b],
                ) by {
                    if b < i {
                        assert(leq(had[a], had[b]));
                    } else if b == i {
                    } else if a > i {
                        assert(leq(had[a - 1], had[b - 1]));
                    } else if a == i {
                        assert(leq(x, had[i as int]));
                        if i < b - 1 {
                            assert(leq(had[i as int], had[b - 1]));
                        }
                    } else {
                        assert(leq(had[a], had[b - 1]));
                    }
                }
                assert forall|j: int| 0 <= j < ranked@.len() implies #[trigger] ranked@[j]
                    < cards@.len() by {
                    if j < i {
                        assert(ranked@[j] == old_ranked[j]);
                    } else if j > i {
                        assert(ranked@[j] == old_ranked[j - 1]);
                    }
                }
            }
            c += 1;
        }
        proof {
            assert(ids.take(c as int) =~= ids);
            ids.lemma_sort_by_ensures(leq);
            lemma_sorted_unique(cards_of(ranked@), ids.sort_by(leq), leq);
        }
        Catalog { cards, ranked }
    }
}

// ---- Costs. ----

/// [`ManaCost`], as the program counts it.
#[derive(Clone, Copy)]
pub struct Price {
    generic: u32,
    pips: Five<u32>,
}

impl View for Price {
    type V = ManaCost;

    closed spec fn view(&self) -> ManaCost {
        ManaCost {
            generic: self.generic as nat,
            pips: five(|k: int| self.pips.at(k) as nat),
        }
    }
}

fn price_of(card: &Card) -> (price: Price)
    requires
        card@.cost.total() <= MOST_COST,
    ensures
        price@ == card@.cost,
{
    let pips = card.pips;
    let price = Price {
        generic: card.generic as u32,
        pips: Five {
            w: pips.w as u32,
            u: pips.u as u32,
            b: pips.b as u32,
            r: pips.r as u32,
            g: pips.g as u32,
        },
    };
    assert(price@.pips =~= card@.cost.pips);
    price
}

/// The combined cost of the creatures of `list` from `from` on.
fn combined(cards: &[Card], list: &[usize], from: usize) -> (price: Price)
    requires
        limited(faces_of(cards@)),
        from <= list@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < cards@.len(),
    ensures
        price@ == together(faces_of(cards@), cards_of(list@).skip(from as int)),
        price@.total() <= MOST_COST * (list@.len() - from),
{
    let ghost faces = faces_of(cards@);
    let ghost all = cards_of(list@);
    let mut sum = Price { generic: 0, pips: Five { w: 0, u: 0, b: 0, r: 0, g: 0 } };
    let mut i = list.len();
    assert(sum@.pips =~= ManaCost::zero().pips);
    assert(all.skip(i as int) =~= Seq::empty());
    while i > from
        invariant
            from <= i <= list@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            all == cards_of(list@),
            limited(faces),
            forall|j: int| 0 <= j < list@.len() ==> #[trigger] list@[j] < cards@.len(),
            sum@ == together(faces, all.skip(i as int)),
            sum@.total() <= MOST_COST * (list@.len() - i),
        decreases i,
    {
        i -= 1;
        let card = list[i];
        assert(faces[card as int].cost.total() <= MOST_COST);
        let cost = price_of(&cards[card]);
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        let ghost had = sum@;
        sum = Price {
            generic: sum.generic + cost.generic,
            pips: Five {
                w: cost.pips.w + sum.pips.w,
                u: cost.pips.u + sum.pips.u,
                b: cost.pips.b + sum.pips.b,
                r: cost.pips.r + sum.pips.r,
                g: cost.pips.g + sum.pips.g,
            },
        };
        assert(sum@.pips =~= cost@.add(had).pips);
    }
    sum
}

/// What is left of `price` once the mana in `pool` is counted against it.
fn left_over(price: Price, pool: Five<u16>) -> (left: Price)
    requires
        mana_total(widen(pool)) <= MOST_CARDS,
    ensures
        left@ == rest(price@, widen(pool)),
        left@.total() <= price@.total(),
        forall|k: int| 0 <= k < 5 ==> #[trigger] left@.pips.at(k) <= price@.pips.at(k),
        left@.generic <= price@.generic,
{
    let pips = price.pips;
    let used = Five {
        w: least(pips.w, pool.w as u32),
        u: least(pips.u, pool.u as u32),
        b: least(pips.b, pool.b as u32),
        r: least(pips.r, pool.r as u32),
        g: least(pips.g, pool.g as u32),
    };
    let held = pool.w as u32 + pool.u as u32 + pool.b as u32 + pool.r as u32 + pool.g as u32;
    let spare = held - (used.w + used.u + used.b + used.r + used.g);
    let left = Price {
        generic: price.generic - if price.generic < spare {
            price.generic
        } else {
            spare
        },
        pips: Five {
            w: pips.w - used.w,
            u: pips.u - used.u,
            b: pips.b - used.b,
            r: pips.r - used.r,
            g: pips.g - used.g,
        },
    };
    assert(left@.pips =~= rest(price@, widen(pool)).pips);
    left
}

fn total_of(price: Price) -> (total: u64)
    ensures
        total == price@.total(),
{
    price.generic as u64 + price.pips.w as u64 + price.pips.u as u64 + price.pips.b as u64
        + price.pips.r as u64 + price.pips.g as u64
}

/// What lands must still pay for `list`, the pool's mana being for the first.
fn still_needed(cards: &[Card], pool: Five<u16>, list: &[usize]) -> (price: Price)
    requires
        limited(faces_of(cards@)),
        0 < list@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < list@.len() ==> #[trigger] list@[i] < cards@.len(),
        mana_total(widen(pool)) <= MOST_CARDS,
    ensures
        price@ == needed(faces_of(cards@), widen(pool), cards_of(list@)),
{
    let ghost faces = faces_of(cards@);
    let card = list[0];
    assert(faces[card as int].cost.total() <= MOST_COST);
    let first = left_over(price_of(&cards[card]), pool);
    let others = combined(cards, list, 1);
    assert(cards_of(list@).skip(1) =~= cards_of(list@).drop_first());
    assert(others@.total() <= MOST_COST * MOST_CARDS);
    let sum = Price {
        generic: first.generic + others.generic,
        pips: Five {
            w: first.pips.w + others.pips.w,
            u: first.pips.u + others.pips.u,
            b: first.pips.b + others.pips.b,
            r: first.pips.r + others.pips.r,
            g: first.pips.g + others.pips.g,
        },
    };
    assert(sum@.pips =~= first@.add(others@).pips);
    sum
}

// ---- Lands. ----

pub open spec fn nats(v: Seq<u32>) -> Seq<nat> {
    v.map_values(|x: u32| x as nat)
}

fn makes_any(card: &Card) -> (any: bool)
    ensures
        any == meets(makes(face(card@)), any_colour()),
{
    proof {
        lemma_makes(card@);
    }
    let m = card.makes;
    m.w || m.u || m.b || m.r || m.g
}

fn makes_colour(card: &Card, k: usize) -> (does: bool)
    requires
        k < 5,
    ensures
        does == makes(face(card@)).at(k as int),
{
    proof {
        lemma_makes(card@);
    }
    let m = card.makes;
    if k == 0 {
        m.w
    } else if k == 1 {
        m.u
    } else if k == 2 {
        m.b
    } else if k == 3 {
        m.r
    } else {
        m.g
    }
}

/// The untapped lands that make some mana, so many of each card.
fn lands_of(cards: &[Card], battlefield: &[Permanent<usize>]) -> (lands: Vec<u32>)
    requires
        all_cards(battlefield@, cards@.len()),
        battlefield@.len() <= MOST_CARDS,
    ensures
        nats(lands@) == untapped_lands(faces_of(cards@), field_of(battlefield@)),
        total(nats(lands@)) <= battlefield@.len(),
{
    let ghost faces = faces_of(cards@);
    let ghost field = field_of(battlefield@);
    let mut lands: Vec<u32> = Vec::new();
    while lands.len() < cards.len()
        invariant
            lands@.len() <= cards@.len(),
            forall|c: int| 0 <= c < lands@.len() ==> #[trigger] lands@[c] == 0,
        decreases cards@.len() - lands@.len(),
    {
        lands.push(0);
    }
    proof {
        lemma_total_zero(nats(lands@));
        assert forall|c: int| 0 <= c < cards@.len() implies #[trigger] field.take(0).filter(
            untapped_card(c),
        ).len() == 0 by {
            assert(field.take(0) =~= Seq::empty());
            reveal(Seq::filter);
        }
    }
    let mut i = 0;
    while i < battlefield.len()
        invariant
            i <= battlefield@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            field == field_of(battlefield@),
            all_cards(battlefield@, cards@.len()),
            lands@.len() == cards@.len(),
            total(nats(lands@)) <= i,
            forall|c: int|
                0 <= c < cards@.len() ==> #[trigger] lands@[c] == if faces[c].land && meets(
                    makes(faces[c]),
                    any_colour(),
                ) {
                    field.take(i as int).filter(untapped_card(c)).len()
                } else {
                    0
                },
        decreases battlefield@.len() - i,
    {
        let p = battlefield[i];
        assert(p.card < cards@.len());
        assert(field.take(i + 1) =~= field.take(i as int).push(permanent(p)));
        assert forall|c: int| 0 <= c < cards@.len() implies #[trigger] field.take(i + 1).filter(
            untapped_card(c),
        ).len() == field.take(i as int).filter(untapped_card(c)).len() + if !p.tapped && p.card == c {
            1nat
        } else {
            0
        } by {
            lemma_filter_added(field.take(i as int), permanent(p), untapped_card(c));
        }
        let land = cards[p.card].land && makes_any(&cards[p.card]);
        assert(faces[p.card as int] == face(cards@[p.card as int]@));
        if !p.tapped && land {
            let ghost had = nats(lands@);
            assert(had[p.card as int] <= total(had)) by {
                lemma_total_has(had, p.card as int);
            }
            let count = lands[p.card] + 1;
            lands.set(p.card, count);
            proof {
                lemma_total_update(had, p.card as int, count as nat);
                assert(nats(lands@) =~= had.update(p.card as int, count as nat));
            }
        }
        i += 1;
    }
    proof {
        assert(field.take(i as int) =~= field);
        assert(nats(lands@) =~= untapped_lands(faces, field));
    }
    lands
}

/// The number of `lands` that make a colour of `colours`.
fn supply_of(cards: &[Card], lands: &[u32], colours: Five<bool>) -> (sum: u64)
    requires
        lands@.len() == cards@.len(),
        total(nats(lands@)) <= MOST_LANDS,
    ensures
        sum == supply(faces_of(cards@), nats(lands@), colours),
        sum <= total(nats(lands@)),
{
    let ghost faces = faces_of(cards@);
    let ghost of = Seq::new(
        faces.len(),
        |c: int|
            if meets(makes(faces[c]), colours) {
                nats(lands@)[c]
            } else {
                0
            },
    );
    proof {
        lemma_total_le(of, nats(lands@));
    }
    let mut sum: u64 = 0;
    let mut c = 0;
    assert(of.take(0) =~= Seq::empty());
    while c < cards.len()
        invariant
            c <= cards@.len() == lands@.len(),
            faces == faces_of(cards@),
            of == Seq::new(
                faces.len(),
                |c: int|
                    if meets(makes(faces[c]), colours) {
                        nats(lands@)[c]
                    } else {
                        0
                    },
            ),
            total(of) <= MOST_LANDS,
            sum == total(of.take(c as int)),
        decreases cards@.len() - c,
    {
        proof {
            assert(of.take(c + 1).drop_last() =~= of.take(c as int));
            lemma_total_take(of, c + 1);
            lemma_makes(cards@[c as int]@);
            assert(faces[c as int] == face(cards@[c as int]@));
        }
        let m = cards[c].makes;
        if m.w && colours.w || m.u && colours.u || m.b && colours.b || m.r && colours.r || m.g
            && colours.g {
            sum += lands[c] as u64;
        }
        c += 1;
    }
    assert(of.take(c as int) =~= of);
    sum
}

/// Whether some set of `lands` can pay `price`, by Hall's condition.
fn can_pay(cards: &[Card], lands: &[u32], price: Price) -> (can: bool)
    requires
        lands@.len() == cards@.len(),
        total(nats(lands@)) <= MOST_LANDS,
    ensures
        can == payable(faces_of(cards@), nats(lands@), price@),
{
    let ghost faces = faces_of(cards@);
    let ghost all = nats(lands@);
    proof {
        lemma_payable_is_hall(faces, all, price@);
    }
    let ghost any = Five { w: true, u: true, b: true, r: true, g: true };
    let mut count: u64 = 0;
    let mut c = 0;
    assert(all.take(0) =~= Seq::empty());
    while c < lands.len()
        invariant
            c <= lands@.len(),
            all == nats(lands@),
            total(all) <= MOST_LANDS,
            count == total(all.take(c as int)),
        decreases lands@.len() - c,
    {
        proof {
            assert(all.take(c + 1).drop_last() =~= all.take(c as int));
            lemma_total_take(all, c + 1);
        }
        count += lands[c] as u64;
        c += 1;
    }
    assert(all.take(c as int) =~= all);
    if total_of(price) > count {
        return false;
    }
    let mut m: u32 = 0;
    while m < 32
        invariant
            m <= 32,
            lands@.len() == cards@.len(),
            faces == faces_of(cards@),
            all == nats(lands@),
            total(all) <= MOST_LANDS,
            price@.total() <= total(all),
            payable(faces, all, price@) == hall(faces, all, price@),
            forall|j: int|
                0 <= j < m ==> demand(price@, #[trigger] set_of(j)) <= supply(
                    faces,
                    all,
                    set_of(j),
                ),
        decreases 32 - m,
    {
        let set = Five {
            w: m % 2 == 1,
            u: (m / 2) % 2 == 1,
            b: (m / 4) % 2 == 1,
            r: (m / 8) % 2 == 1,
            g: (m / 16) % 2 == 1,
        };
        assert(set == set_of(m as int));
        let asked = (if set.w {
            price.pips.w as u64
        } else {
            0
        }) + (if set.u {
            price.pips.u as u64
        } else {
            0
        }) + (if set.b {
            price.pips.b as u64
        } else {
            0
        }) + (if set.r {
            price.pips.r as u64
        } else {
            0
        }) + (if set.g {
            price.pips.g as u64
        } else {
            0
        });
        assert(asked == demand(price@, set));
        if asked > supply_of(cards, lands, set) {
            return false;
        }
        m += 1;
    }
    assert forall|s: Five<bool>| demand(price@, s) <= #[trigger] supply(faces, all, s) by {
        let j = lemma_set_index(s);
        assert(demand(price@, set_of(j)) <= supply(faces, all, set_of(j)));
    }
    true
}

// ---- Which creatures. ----

/// How many cards of `hand` are known to be `card`.
fn copies_held(hand: &[HandCard<usize>], card: usize) -> (copies: usize)
    ensures
        copies == copies_in(hand_of(hand@), card as nat),
        copies <= hand@.len(),
{
    let ghost all = hand_of(hand@);
    let ghost wanted = HandCard::Known(card as nat);
    let mut copies = 0;
    let mut i = 0;
    proof {
        broadcast use group_to_multiset_ensures;

        assert(all.take(0) =~= Seq::empty());
        assert(all.take(0).to_multiset().len() == 0);
    }
    while i < hand.len()
        invariant
            i <= hand@.len(),
            all == hand_of(hand@),
            wanted == HandCard::Known(card as nat),
            copies == all.take(i as int).to_multiset().count(wanted),
            copies <= i,
        decreases hand@.len() - i,
    {
        proof {
            broadcast use group_to_multiset_ensures, vstd::multiset::group_multiset_axioms;

            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            assert(all[i as int] == card_in(hand@[i as int]));
        }
        let held = matches!(hand[i], HandCard::Known(held) if held == card);
        if held {
            copies += 1;
        }
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    copies
}

/// The creature cards held, in the order they are considered.
fn creatures_held(catalog: &Catalog, hand: &[HandCard<usize>]) -> (queue: Vec<usize>)
    requires
        catalog.wf(),
        hand@.len() <= MOST_CARDS,
    ensures
        cards_of(queue@) == candidates(faces_of(catalog.cards@), hand_of(hand@)),
        queue@.len() <= hand@.len(),
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < catalog.cards@.len(),
{
    let ghost faces = faces_of(catalog.cards@);
    let ghost held = hand_of(hand@);
    let ghost order = ranked(faces);
    let ghost all = runs(faces, held, order);
    proof {
        lemma_ranked(faces);
        lemma_copies_bound(faces, held, order);
        lemma_listing_len(all);
        assert(candidates(faces, held) =~= listing(all));
    }
    let mut queue: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(cards_of(queue@) =~= listing(all.take(0)));
    while i < catalog.ranked.len()
        invariant
            i <= catalog.ranked@.len(),
            catalog.wf(),
            faces == faces_of(catalog.cards@),
            held == hand_of(hand@),
            order == ranked(faces),
            order.len() == faces.len(),
            forall|j: int| 0 <= j < order.len() ==> #[trigger] order[j] < faces.len(),
            all == runs(faces, held, order),
            cards_of(queue@) == listing(all.take(i as int)),
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < catalog.cards@.len(),
        decreases catalog.ranked@.len() - i,
    {
        let card = catalog.ranked[i];
        assert(cards_of(catalog.ranked@)[i as int] == card as nat);
        assert(order[i as int] < faces.len());
        assert(faces[card as int] == face(catalog.cards@[card as int]@));
        let count = if catalog.cards[card].land {
            0
        } else {
            copies_held(hand, card)
        };
        assert(all[i as int] == (card as nat, count as nat));
        let mut copy = 0;
        while copy < count
            invariant
                copy <= count,
                card < catalog.cards@.len(),
                cards_of(queue@) == listing(all.take(i as int)) + Seq::new(
                    copy as nat,
                    |j: int| card as nat,
                ),
                forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < catalog.cards@.len(),
            decreases count - copy,
        {
            let ghost had = queue@;
            queue.push(card);
            copy += 1;
            assert(cards_of(queue@) =~= cards_of(had).push(card as nat));
            assert(cards_of(queue@) =~= listing(all.take(i as int)) + Seq::new(
                copy as nat,
                |j: int| card as nat,
            ));
        }
        assert(all.take(i + 1).drop_last() =~= all.take(i as int));
        i += 1;
    }
    assert(all.take(i as int) =~= all);
    assert(cards_of(queue@).len() == queue@.len());
    queue
}

/// Goes through `queue`, choosing each one whose cost, combined with those
/// already chosen, can be paid.
fn choose_from(cards: &[Card], lands: &[u32], pool: Five<u16>, queue: &[usize]) -> (chosen: Vec<
    usize,
>)
    requires
        limited(faces_of(cards@)),
        lands@.len() == cards@.len(),
        total(nats(lands@)) <= MOST_LANDS,
        mana_total(widen(pool)) <= MOST_CARDS,
        queue@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < queue@.len() ==> #[trigger] queue@[i] < cards@.len(),
    ensures
        cards_of(chosen@) == walk(
            faces_of(cards@),
            nats(lands@),
            widen(pool),
            cards_of(queue@),
            Seq::empty(),
        ),
        chosen@.len() <= queue@.len(),
        forall|i: int| 0 <= i < chosen@.len() ==> #[trigger] chosen@[i] < cards@.len(),
{
    let ghost faces = faces_of(cards@);
    let ghost all = cards_of(queue@);
    let ghost goal = walk(faces, nats(lands@), widen(pool), all, Seq::empty());
    let mut chosen: Vec<usize> = Vec::new();
    let mut i = 0;
    assert(all.skip(0) =~= all);
    assert(cards_of(chosen@) =~= Seq::empty());
    while i < queue.len()
        invariant
            i <= queue@.len() <= MOST_CARDS,
            faces == faces_of(cards@),
            all == cards_of(queue@),
            limited(faces),
            lands@.len() == cards@.len(),
            total(nats(lands@)) <= MOST_LANDS,
            mana_total(widen(pool)) <= MOST_CARDS,
            forall|j: int| 0 <= j < queue@.len() ==> #[trigger] queue@[j] < cards@.len(),
            forall|j: int| 0 <= j < chosen@.len() ==> #[trigger] chosen@[j] < cards@.len(),
            chosen@.len() <= i,
            walk(faces, nats(lands@), widen(pool), all.skip(i as int), cards_of(chosen@)) == goal,
        decreases queue@.len() - i,
    {
        let card = queue[i];
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        assert(all.skip(i as int)[0] == card as nat);
        let ghost had = chosen@;
        chosen.push(card);
        assert(cards_of(chosen@) =~= cards_of(had).push(card as nat));
        if !can_pay(cards, lands, still_needed(cards, pool, chosen.as_slice())) {
            chosen.pop();
            assert(chosen@ =~= had);
        }
        i += 1;
    }
    assert(all.skip(i as int) =~= Seq::empty());
    chosen
}

// ---- Making mana. ----

fn wanted(price: Price) -> (colour: Option<usize>)
    ensures
        match colour {
            Some(k) => wanted_colour(price@, 0) == Some(k as int) && k < 5 && price@.pips.at(
                k as int,
            ) > 0,
            None => wanted_colour(price@, 0) is None && price@.total() == price@.generic,
        },
{
    proof {
        reveal_with_fuel(wanted_colour, 6);
    }
    if price.pips.w > 0 {
        Some(0)
    } else if price.pips.u > 0 {
        Some(1)
    } else if price.pips.b > 0 {
        Some(2)
    } else if price.pips.r > 0 {
        Some(3)
    } else if price.pips.g > 0 {
        Some(4)
    } else {
        None
    }
}

fn one_less(price: Price, colour: Option<usize>) -> (after: Price)
    requires
        match colour {
            Some(k) => k < 5 && price@.pips.at(k as int) > 0,
            None => price@.generic > 0,
        },
    ensures
        after@ == less(
            price@,
            match colour {
                Some(k) => Some(k as int),
                None => None,
            },
        ),
{
    let mut after = price;
    match colour {
        Some(k) => {
            if k == 0 {
                after.pips.w -= 1;
            } else if k == 1 {
                after.pips.u -= 1;
            } else if k == 2 {
                after.pips.b -= 1;
            } else if k == 3 {
                after.pips.r -= 1;
            } else {
                after.pips.g -= 1;
            }
            assert(after@.pips =~= less(price@, Some(k as int)).pips);
        },
        None => {
            after.generic -= 1;
            assert(after@.pips =~= price@.pips);
        },
    }
    after
}

/// The first land in card order whose tapping for `colour` leaves `after`
/// payable.
fn serving_land(cards: &[Card], lands: &[u32], colour: Option<usize>, after: Price) -> (land:
    Option<usize>)
    requires
        lands@.len() == cards@.len(),
        total(nats(lands@)) <= MOST_LANDS,
        colour matches Some(k) ==> k < 5,
    ensures
        ({
            let k = match colour {
                Some(k) => Some(k as int),
                None => None,
            };
            first_land(faces_of(cards@), nats(lands@), k, after@, 0) == match land {
                Some(c) => Some(c as int),
                None => None,
            }
        }),
        land matches Some(c) ==> c < cards@.len() && lands@[c as int] > 0,
{
    let ghost faces = faces_of(cards@);
    let ghost all = nats(lands@);
    let ghost k = match colour {
        Some(k) => Some(k as int),
        None => None,
    };
    let mut fewer = vstd::slice::slice_to_vec(lands);
    assert(fewer@ =~= lands@);
    let mut found = None;
    let mut c = 0;
    while found.is_none() && c < cards.len()
        invariant
            c <= cards@.len() == lands@.len(),
            fewer@ == lands@,
            faces == faces_of(cards@),
            all == nats(lands@),
            total(all) <= MOST_LANDS,
            colour matches Some(j) ==> j < 5,
            k == match colour {
                Some(j) => Some(j as int),
                None => None::<int>,
            },
            found is None ==> first_land(faces, all, k, after@, 0) == first_land(
                faces,
                all,
                k,
                after@,
                c as int,
            ),
            found matches Some(d) ==> d < cards@.len() && lands@[d as int] > 0 && first_land(
                faces,
                all,
                k,
                after@,
                0,
            ) == Some(d as int),
        decreases cards@.len() - c,
    {
        assert(faces[c as int] == face(cards@[c as int]@));
        let count = lands[c];
        let makes = match colour {
            Some(colour) => makes_colour(&cards[c], colour),
            None => true,
        };
        if count > 0 && makes {
            fewer.set(c, count - 1);
            proof {
                assert(nats(fewer@) =~= one_fewer(all, c as int));
                lemma_total_update(all, c as int, (count - 1) as nat);
            }
            if can_pay(cards, fewer.as_slice(), after) {
                found = Some(c);
            }
            fewer.set(c, count);
            assert(fewer@ =~= lands@);
        }
        c += 1;
    }
    found
}

/// The first colour a card makes.
fn first_colour(card: &Card) -> (colour: usize)
    ensures
        colour == first_made(makes(face(card@)), 0),
{
    proof {
        lemma_makes(card@);
        reveal_with_fuel(first_made, 6);
    }
    let m = card.makes;
    if m.w {
        0
    } else if m.u {
        1
    } else if m.b {
        2
    } else if m.r {
        3
    } else {
        4
    }
}

/// Where the earliest untapped permanent of `card` is.
fn untapped_place(battlefield: &[Permanent<usize>], card: usize) -> (place: usize)
    ensures
        place == first_untapped(field_of(battlefield@), card as int, 0),
{
    let ghost field = field_of(battlefield@);
    let mut i = 0;
    while i < battlefield.len() && !(!battlefield[i].tapped && battlefield[i].card == card)
        invariant
            i <= battlefield@.len(),
            field == field_of(battlefield@),
            first_untapped(field, card as int, 0) == first_untapped(field, card as int, i as int),
        decreases battlefield@.len() - i,
    {
        assert(field[i as int] == permanent(battlefield@[i as int]));
        i += 1;
    }
    proof {
        if i < battlefield@.len() {
            assert(field[i as int] == permanent(battlefield@[i as int]));
        }
    }
    i
}

/// What is taken from `pool` to pay `price`.
fn taken(pool: Five<u16>, price: Price) -> (spend: Five<u16>)
    requires
        pays_mana(widen(pool), spending(widen(pool), price@), price@),
        forall|k: int| 0 <= k < 5 ==> #[trigger] price@.pips.at(k) <= widen(pool).at(k),
    ensures
        widen(spend) == spending(widen(pool), price@),
{
    proof {
        assert(price@.pips.at(0) <= widen(pool).at(0) && price@.pips.at(1) <= widen(pool).at(1));
        assert(price@.pips.at(2) <= widen(pool).at(2) && price@.pips.at(3) <= widen(pool).at(3));
        assert(price@.pips.at(4) <= widen(pool).at(4));
    }
    let pips = price.pips;
    let generic = price.generic;
    // Generic mana is taken from each colour in turn.
    let w = least(pool.w as u32 - pips.w, generic);
    let u = least(pool.u as u32 - pips.u, generic - w);
    let b = least(pool.b as u32 - pips.b, generic - w - u);
    let r = least(pool.r as u32 - pips.r, generic - w - u - b);
    let g = least(pool.g as u32 - pips.g, generic - w - u - b - r);
    let spend = Five {
        w: (pips.w + w) as u16,
        u: (pips.u + u) as u16,
        b: (pips.b + b) as u16,
        r: (pips.r + r) as u16,
        g: (pips.g + g) as u16,
    };
    assert(widen(spend) =~= spending(widen(pool), price@));
    spend
}

/// The next move towards casting the first creature of `plan`.
fn towards(catalog: &Catalog, seen: &Seen, lands: &[u32], plan: &[usize]) -> (m: Action)
    requires
        catalog.wf(),
        lands@.len() == catalog.cards@.len(),
        total(nats(lands@)) <= MOST_LANDS,
        mana_total(widen(seen.my_pool)) <= MOST_CARDS,
        0 < plan@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < plan@.len() ==> #[trigger] plan@[i] < catalog.cards@.len(),
        faces_of(catalog.cards@) == Magic::sight(*seen).cards,
        nats(lands@) == untapped_lands(Magic::sight(*seen).cards, field_of(seen.my_battlefield@)),
    ensures
        m@ == casting(Magic::sight(*seen), cards_of(plan@)),
{
    let ghost v = Magic::sight(*seen);
    let card = plan[0];
    assert(cards_of(plan@)[0] == card as nat);
    assert(v.cards[card as int].cost.total() <= MOST_COST) by {
        assert(faces_of(catalog.cards@)[card as int].cost.total() <= MOST_COST);
    }
    assert(v.cards[card as int] == face(catalog.cards@[card as int]@));
    let cost = price_of(&catalog.cards[card]);
    let left = left_over(cost, seen.my_pool);
    if total_of(left) == 0 {
        proof {
            lemma_spending(v.my_pool, cost@);
            assert forall|k: int| 0 <= k < 5 implies #[trigger] cost@.pips.at(k) <= widen(
                seen.my_pool,
            ).at(k) by {
                assert(spending(v.my_pool, cost@).at(k) <= v.my_pool.at(k));
                assert(cost@.pips.at(k) <= spending(v.my_pool, cost@).at(k));
            }
        }
        let spend = taken(seen.my_pool, cost);
        return Action::Cast(card, spend);
    }
    let colour = wanted(left);
    let all = still_needed(&catalog.cards, seen.my_pool, plan);
    proof {
        let others = together(v.cards, cards_of(plan@).drop_first());
        assert(all@ == left@.add(others));
        if let Some(k) = colour {
            assert(all@.pips.at(k as int) >= left@.pips.at(k as int));
        }
    }
    let after = one_less(all, colour);
    let Some(land) = serving_land(&catalog.cards, lands, colour, after) else { return Action::Pass };
    let made = match colour {
        Some(colour) => colour,
        None => first_colour(&catalog.cards[land]),
    };
    let place = untapped_place(seen.my_battlefield.as_slice(), land);
    let none = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };
    assert(widen(none) =~= no_mana());
    assert(v.cards[land as int] == face(catalog.cards@[land as int]@));
    Action::Activate(place, made, none)
}

// ---- Which land. ----

/// `a * (d + 1) + m`, with a land of card `land` counted as on the battlefield.
fn worth_of(catalog: &Catalog, seen: &Seen, lands: &[u32], held: Price, land: usize) -> (value: u64)
    requires
        catalog.wf(),
        faces_of(catalog.cards@) == Magic::sight(*seen).cards,
        nats(lands@) == untapped_lands(Magic::sight(*seen).cards, field_of(seen.my_battlefield@)),
        total(nats(lands@)) <= MOST_CARDS,
        lands@.len() == catalog.cards@.len(),
        land < catalog.cards@.len(),
        seen.my_hand@.len() <= MOST_CARDS,
        held@ == together(
            Magic::sight(*seen).cards,
            candidates(Magic::sight(*seen).cards, Magic::sight(*seen).my_hand),
        ),
        held@.total() <= MOST_COST * MOST_CARDS,
        faces_of(catalog.cards@)[land as int].land,
        meets(makes(faces_of(catalog.cards@)[land as int]), any_colour()),
    ensures
        value == worth(Magic::sight(*seen), land as nat),
{
    let ghost v = Magic::sight(*seen);
    let ghost faces = v.cards;
    let cards = &catalog.cards;
    let mut with = vstd::slice::slice_to_vec(lands);
    assert(with@ =~= lands@);
    assert(faces[land as int] == face(cards@[land as int]@));
    let ghost more = untapped_lands(faces, v.my_battlefield.push(arriving(land as nat)));
    proof {
        assert forall|c: int| 0 <= c < faces.len() implies #[trigger] more[c] == nats(lands@)[c] + if c
            == land && faces[c].land && meets(makes(faces[c]), any_colour()) {
            1nat
        } else {
            0
        } by {
            lemma_filter_added(v.my_battlefield, arriving(land as nat), untapped_card(c));
        }
    }
    proof {
        lemma_total_has(nats(lands@), land as int);
    }
    let count = lands[land] + 1;
    with.set(land, count);
    proof {
        lemma_total_update(nats(lands@), land as int, count as nat);
        assert(nats(with@) =~= nats(lands@).update(land as int, count as nat));
    }
    assert(nats(with@) =~= more);
    assert(total(nats(with@)) <= MOST_LANDS);
    let ghost of = Seq::new(
        faces.len(),
        |c: int|
            if !faces[c].land && payable(faces, more, faces[c].cost) {
                copies_in(v.my_hand, c as nat)
            } else {
                0
            },
    );
    proof {
        let ids = Seq::new(faces.len(), |c: int| c as nat);
        lemma_copies_bound(faces, v.my_hand, ids);
        let counts = runs(faces, v.my_hand, ids).map_values(|run: (nat, nat)| run.1);
        lemma_total_le(of, counts);
        assert(of.take(0) =~= Seq::empty());
    }
    let mut a: u64 = 0;
    let mut c = 0;
    while c < cards.len()
        invariant
            c <= cards@.len(),
            catalog.wf(),
            cards == &catalog.cards,
            faces == faces_of(cards@),
            v == Magic::sight(*seen),
            with@.len() == cards@.len(),
            nats(with@) == more,
            total(more) <= MOST_LANDS,
            of == Seq::new(
                faces.len(),
                |c: int|
                    if !faces[c].land && payable(faces, more, faces[c].cost) {
                        copies_in(v.my_hand, c as nat)
                    } else {
                        0
                    },
            ),
            total(of) <= seen.my_hand@.len() <= MOST_CARDS,
            a == total(of.take(c as int)),
        decreases cards@.len() - c,
    {
        proof {
            assert(of.take(c + 1).drop_last() =~= of.take(c as int));
            lemma_total_take(of, c + 1);
            assert(faces[c as int] == face(cards@[c as int]@));
            assert(faces[c as int].cost.total() <= MOST_COST);
        }
        if !cards[c].land && can_pay(cards, with.as_slice(), price_of(&cards[c])) {
            a += copies_held(seen.my_hand.as_slice(), c) as u64;
        }
        c += 1;
    }
    assert(of.take(c as int) =~= of);
    let pips = held.pips;
    let w = supply_of(cards, with.as_slice(), Five { w: true, u: false, b: false, r: false, g: false });
    let u = supply_of(cards, with.as_slice(), Five { w: false, u: true, b: false, r: false, g: false });
    let b = supply_of(cards, with.as_slice(), Five { w: false, u: false, b: true, r: false, g: false });
    let r = supply_of(cards, with.as_slice(), Five { w: false, u: false, b: false, r: true, g: false });
    let g = supply_of(cards, with.as_slice(), Five { w: false, u: false, b: false, r: false, g: true });
    proof {
        assert(only(0) =~= (Five { w: true, u: false, b: false, r: false, g: false }));
        assert(only(1) =~= (Five { w: false, u: true, b: false, r: false, g: false }));
        assert(only(2) =~= (Five { w: false, u: false, b: true, r: false, g: false }));
        assert(only(3) =~= (Five { w: false, u: false, b: false, r: true, g: false }));
        assert(only(4) =~= (Five { w: false, u: false, b: false, r: false, g: true }));
    }
    let d = pips.w as u64 + pips.u as u64 + pips.b as u64 + pips.r as u64 + pips.g as u64;
    let least = |x: u64, y: u64| -> (z: u64)
        ensures
            z == smaller(x as nat, y as nat),
        {
            if x < y {
                x
            } else {
                y
            }
        };
    let m = least(w, pips.w as u64) + least(u, pips.u as u64) + least(b, pips.b as u64) + least(
        r,
        pips.r as u64,
    ) + least(g, pips.g as u64);
    proof {
        assert(a * (d + 1) <= 10_000 * 100_000_001) by (nonlinear_arith)
            requires
                a <= 10_000,
                d <= 100_000_000,
        ;
    }
    a * (d + 1) + m
}

/// The best land with a mana ability held; ties go to the earlier.
fn best_held(catalog: &Catalog, seen: &Seen, lands: &[u32], held: Price) -> (best: Option<usize>)
    requires
        catalog.wf(),
        faces_of(catalog.cards@) == Magic::sight(*seen).cards,
        nats(lands@) == untapped_lands(Magic::sight(*seen).cards, field_of(seen.my_battlefield@)),
        total(nats(lands@)) <= MOST_CARDS,
        lands@.len() == catalog.cards@.len(),
        seen.my_hand@.len() <= MOST_CARDS,
        held@ == together(
            Magic::sight(*seen).cards,
            candidates(Magic::sight(*seen).cards, Magic::sight(*seen).my_hand),
        ),
        held@.total() <= MOST_COST * MOST_CARDS,
    ensures
        best_land(Magic::sight(*seen), Magic::sight(*seen).cards.len()) == match best {
            Some(c) => Some(c as nat),
            None => None,
        },
{
    let ghost v = Magic::sight(*seen);
    let mut best: Option<usize> = None;
    let mut value: u64 = 0;
    let mut c = 0;
    while c < catalog.cards.len()
        invariant
            c <= catalog.cards@.len(),
            v == Magic::sight(*seen),
            catalog.wf(),
            faces_of(catalog.cards@) == v.cards,
            nats(lands@) == untapped_lands(v.cards, field_of(seen.my_battlefield@)),
            total(nats(lands@)) <= MOST_CARDS,
            lands@.len() == catalog.cards@.len(),
            seen.my_hand@.len() <= MOST_CARDS,
            held@ == together(v.cards, candidates(v.cards, v.my_hand)),
            held@.total() <= MOST_COST * MOST_CARDS,
            best_land(v, c as nat) == match best {
                Some(b) => Some(b as nat),
                None => None::<nat>,
            },
            best matches Some(b) ==> value == worth(v, b as nat),
        decreases catalog.cards@.len() - c,
    {
        assert(v.cards[c as int] == face(catalog.cards@[c as int]@));
        let card = &catalog.cards[c];
        if card.land && makes_any(card) && copies_held(seen.my_hand.as_slice(), c) > 0 {
            let new = worth_of(catalog, seen, lands, held, c);
            if best.is_none() || new > value {
                best = Some(c);
                value = new;
            }
        }
        c += 1;
    }
    best
}

/// Some creature of the player's deck, or the creatures held together, could not
/// be paid for with the untapped lands.
fn wants_land(catalog: &Catalog, seen: &Seen, lands: &[u32], held: Price) -> (wants: bool)
    requires
        catalog.wf(),
        faces_of(catalog.cards@) == Magic::sight(*seen).cards,
        nats(lands@) == untapped_lands(Magic::sight(*seen).cards, field_of(seen.my_battlefield@)),
        total(nats(lands@)) <= MOST_CARDS,
        lands@.len() == catalog.cards@.len(),
        seen.my_deck@.len() == catalog.cards@.len(),
        held@ == together(
            Magic::sight(*seen).cards,
            candidates(Magic::sight(*seen).cards, Magic::sight(*seen).my_hand),
        ),
    ensures
        wants == land_wanted(Magic::sight(*seen)),
{
    let ghost v = Magic::sight(*seen);
    let cards = &catalog.cards;
    let mut c = 0;
    while c < cards.len()
        invariant
            c <= cards@.len(),
            v == Magic::sight(*seen),
            catalog.wf(),
            cards == &catalog.cards,
            faces_of(cards@) == v.cards,
            nats(lands@) == untapped_lands(v.cards, field_of(seen.my_battlefield@)),
            total(nats(lands@)) <= MOST_CARDS,
            lands@.len() == cards@.len(),
            seen.my_deck@.len() == cards@.len(),
            forall|d: int|
                0 <= d < c && !(#[trigger] v.cards[d]).land && v.my_deck[d] > 0 ==> payable(
                    v.cards,
                    nats(lands@),
                    v.cards[d].cost,
                ),
        decreases cards@.len() - c,
    {
        assert(v.cards[c as int] == face(cards@[c as int]@));
        assert(v.cards[c as int].cost.total() <= MOST_COST) by {
            assert(faces_of(cards@)[c as int].cost.total() <= MOST_COST);
        }
        assert(v.my_deck[c as int] == seen.my_deck@[c as int] as nat);
        if !cards[c].land && seen.my_deck[c] > 0 && !can_pay(cards, lands, price_of(&cards[c])) {
            return true;
        }
        c += 1;
    }
    !can_pay(cards, lands, held)
}

/// Whether casting has begun this turn: a land is tapped.
fn has_begun(cards: &[Card], battlefield: &[Permanent<usize>]) -> (begun: bool)
    requires
        all_cards(battlefield@, cards@.len()),
    ensures
        begun == exists|i: int|
            0 <= i < field_of(battlefield@).len() && (#[trigger] field_of(battlefield@)[i]).tapped
                && faces_of(cards@)[field_of(battlefield@)[i].card as int].land,
{
    let ghost field = field_of(battlefield@);
    let mut i = 0;
    while i < battlefield.len()
        invariant
            i <= battlefield@.len(),
            field == field_of(battlefield@),
            all_cards(battlefield@, cards@.len()),
            forall|j: int|
                0 <= j < i ==> !((#[trigger] field[j]).tapped
                    && faces_of(cards@)[field[j].card as int].land),
        decreases battlefield@.len() - i,
    {
        let p = battlefield[i];
        assert(field[i as int] == permanent(p));
        assert(p.card < cards@.len());
        assert(faces_of(cards@)[p.card as int] == face(cards@[p.card as int]@));
        if p.tapped && cards[p.card].land {
            return true;
        }
        i += 1;
    }
    false
}

// ---- The choice. ----

impl Strategy<Magic> for Greedy {
    open spec fn choice(&self, sight: Sight) -> Move {
        choice(sight)
    }

    // Spec: PLAY-1, only legal moves are made.
    // Why: whatever state shows this sight, the move picked is legal in it.
    proof fn lemma_choice(&self, s: State) {
        lemma_legal_choice(s);
    }

    fn choose(&self, seen: &Seen) -> (m: Action) {
        let ghost v = Magic::sight(*seen);
        match seen.phase {
            Phase::SecondMain => {},
            _ => return Action::Pass,
        }
        let catalog: &Catalog = &seen.catalog;
        let cards = &catalog.cards;
        let lands = lands_of(cards, seen.my_battlefield.as_slice());
        assert(nats(lands@).len() == lands@.len());
        let queue = creatures_held(catalog, seen.my_hand.as_slice());
        let held = combined(cards, queue.as_slice(), 0);
        assert(cards_of(queue@).skip(0) =~= cards_of(queue@));
        let land = if seen.my_lands_played < seen.my_land_allowance && !has_begun(
            cards,
            seen.my_battlefield.as_slice(),
        ) && wants_land(catalog, seen, lands.as_slice(), held) {
            best_held(catalog, seen, lands.as_slice(), held)
        } else {
            None
        };
        if let Some(land) = land {
            return Action::PlayLand(land);
        }
        let chosen = choose_from(cards, lands.as_slice(), seen.my_pool, queue.as_slice());
        assert(cards_of(chosen@) == plan(v));
        assert(cards_of(chosen@).len() == chosen@.len());
        if !chosen.is_empty() {
            towards(catalog, seen, lands.as_slice(), chosen.as_slice())
        } else {
            Action::Pass
        }
    }
}

} // verus!
