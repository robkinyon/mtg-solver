//! Why the lands can pay a cost exactly when no set of colours asks for more
//! lands than make one of them (Hall's condition), which the program checks.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use crate::sums::*;
use vstd::prelude::*;

verus! {

/// How many letters of the colours of `s` the cost has.
pub open spec fn demand(cost: ManaCost, s: Five<bool>) -> nat {
    (if s.w { cost.pips.w } else { 0 }) + (if s.u { cost.pips.u } else { 0 }) + (if s.b {
        cost.pips.b
    } else {
        0
    }) + (if s.r { cost.pips.r } else { 0 }) + (if s.g { cost.pips.g } else { 0 })
}

pub open spec fn hall(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost) -> bool {
    &&& lands.len() == cards.len()
    &&& cost.total() <= total(lands)
    &&& forall|s: Five<bool>| demand(cost, s) <= #[trigger] supply(cards, lands, s)
}

pub open spec fn union(a: Five<bool>, b: Five<bool>) -> Five<bool> {
    Five { w: a.w || b.w, u: a.u || b.u, b: a.b || b.b, r: a.r || b.r, g: a.g || b.g }
}

pub open spec fn inter(a: Five<bool>, b: Five<bool>) -> Five<bool> {
    Five { w: a.w && b.w, u: a.u && b.u, b: a.b && b.b, r: a.r && b.r, g: a.g && b.g }
}

/// The `m`th set of colours.
pub open spec fn set_of(m: int) -> Five<bool> {
    Five {
        w: m % 2 == 1,
        u: (m / 2) % 2 == 1,
        b: (m / 4) % 2 == 1,
        r: (m / 8) % 2 == 1,
        g: (m / 16) % 2 == 1,
    }
}

// Spec: MANA-1, only mana that was there.
// Why: the program tries the sets of colours by number.
pub proof fn lemma_set_index(s: Five<bool>) -> (m: int)
    ensures
        0 <= m < 32,
        set_of(m) == s,
{
    let m = (if s.w { 1int } else { 0 }) + (if s.u { 2int } else { 0 }) + (if s.b {
        4int
    } else {
        0
    }) + (if s.r { 8int } else { 0 }) + (if s.g { 16int } else { 0 });
    assert(set_of(m).w == s.w);
    assert(set_of(m).u == s.u);
    assert(set_of(m).b == s.b);
    assert(set_of(m).r == s.r);
    assert(set_of(m).g == s.g);
    m
}

// Spec: MANA-1.3
// Why: taking a land away lowers the supply of the colours it makes by one.
pub proof fn lemma_supply_fewer(cards: Seq<Face>, lands: Seq<nat>, c: int, s: Five<bool>)
    requires
        lands.len() == cards.len(),
        0 <= c < cards.len(),
        lands[c] > 0,
    ensures
        supply(cards, one_fewer(lands, c), s) + (if meets(makes(cards[c]), s) {
            1nat
        } else {
            0
        }) == supply(cards, lands, s),
        total(one_fewer(lands, c)) + 1 == total(lands),
{
    let of = |l: Seq<nat>|
        Seq::new(cards.len(), |i: int| if meets(makes(cards[i]), s) { l[i] } else { 0 });
    let before = of(lands);
    let x = if meets(makes(cards[c]), s) { (lands[c] - 1) as nat } else { 0 };
    assert(of(one_fewer(lands, c)) =~= before.update(c, x));
    lemma_total_update(before, c, x);
    lemma_total_update(lands, c, (lands[c] - 1) as nat);
    assert(supply(cards, lands, s) == total(before));
    assert(supply(cards, one_fewer(lands, c), s) == total(of(one_fewer(lands, c))));
}

// Spec: MANA-1.3
// Why: a cost that asks for no more of any colour, or in all, is still payable.
pub proof fn lemma_less_demanding(cards: Seq<Face>, lands: Seq<nat>, more: ManaCost, less: ManaCost)
    requires
        hall(cards, lands, more),
        less.total() <= more.total(),
        forall|k: int| 0 <= k < 5 ==> #[trigger] less.pips.at(k) <= more.pips.at(k),
    ensures
        hall(cards, lands, less),
{
    assert(less.pips.at(0) <= more.pips.at(0));
    assert(less.pips.at(1) <= more.pips.at(1));
    assert(less.pips.at(2) <= more.pips.at(2));
    assert(less.pips.at(3) <= more.pips.at(3));
    assert(less.pips.at(4) <= more.pips.at(4));
    assert forall|s: Five<bool>| demand(less, s) <= #[trigger] supply(cards, lands, s) by {
        assert(demand(more, s) <= supply(cards, lands, s));
    }
}

// Spec: MANA-1.2
// Why: lands that pay a cost meet Hall's condition.
pub proof fn lemma_payable_hall(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost)
    requires
        payable(cards, lands, cost),
    ensures
        hall(cards, lands, cost),
{
    let tap = choose|tap: Seq<nat>| within(tap, lands) && #[trigger] lands_pay(cards, tap, cost);
    let letters = choose|letters: Five<Seq<nat>>| assigns(cards, tap, cost, letters);
    assert forall|i: int| 0 <= i < tap.len() implies #[trigger] tap[i] <= lands[i] by {}
    lemma_total_le(tap, lands);
    assert(letters.at(0).len() == cards.len() && letters.at(1).len() == cards.len());
    assert(letters.at(2).len() == cards.len() && letters.at(3).len() == cards.len());
    assert(letters.at(4).len() == cards.len());
    assert(total(letters.at(0)) == cost.pips.at(0) && total(letters.at(1)) == cost.pips.at(1));
    assert(total(letters.at(2)) == cost.pips.at(2) && total(letters.at(3)) == cost.pips.at(3));
    assert(total(letters.at(4)) == cost.pips.at(4));
    assert forall|s: Five<bool>| demand(cost, s) <= #[trigger] supply(cards, lands, s) by {
        let n = cards.len();
        let part = |v: Seq<nat>, yes: bool| Seq::new(n, |i: int| if yes { v[i] } else { 0 });
        let w = part(letters.w, s.w);
        let u = part(letters.u, s.u);
        let b = part(letters.b, s.b);
        let r = part(letters.r, s.r);
        let g = part(letters.g, s.g);
        let add = |x: Seq<nat>, y: Seq<nat>| Seq::new(n, |i: int| x[i] + y[i]);
        let wu = add(w, u);
        let wub = add(wu, b);
        let wubr = add(wub, r);
        let all = add(wubr, g);
        lemma_total_add(w, u, wu);
        lemma_total_add(wu, b, wub);
        lemma_total_add(wub, r, wubr);
        lemma_total_add(wubr, g, all);
        lemma_part(letters.w, s.w, w);
        lemma_part(letters.u, s.u, u);
        lemma_part(letters.b, s.b, b);
        lemma_part(letters.r, s.r, r);
        lemma_part(letters.g, s.g, g);
        let made = Seq::new(n, |i: int| if meets(makes(cards[i]), s) { lands[i] } else { 0 });
        assert forall|i: int| 0 <= i < n implies #[trigger] all[i] <= made[i] by {
            assert(letters.at(0)[i] > 0 ==> makes(cards[i]).at(0));
            assert(letters.at(1)[i] > 0 ==> makes(cards[i]).at(1));
            assert(letters.at(2)[i] > 0 ==> makes(cards[i]).at(2));
            assert(letters.at(3)[i] > 0 ==> makes(cards[i]).at(3));
            assert(letters.at(4)[i] > 0 ==> makes(cards[i]).at(4));
            assert(tap[i] <= lands[i]);
        }
        lemma_total_le(all, made);
    }
}

// Spec: MANA-1.2
// Why: the letters of a colour not in a set count nothing towards it.
proof fn lemma_part(v: Seq<nat>, yes: bool, part: Seq<nat>)
    requires
        part.len() == v.len(),
        forall|i: int| 0 <= i < v.len() ==> #[trigger] part[i] == if yes {
            v[i]
        } else {
            0
        },
    ensures
        total(part) == if yes {
            total(v)
        } else {
            0
        },
{
    if yes {
        assert(part =~= v);
    } else {
        lemma_total_zero(part);
    }
}

/// The union of the sets, among the first `m`, that lack colour `k` and use all
/// their supply.
pub open spec fn tight_union(
    cards: Seq<Face>,
    lands: Seq<nat>,
    cost: ManaCost,
    k: int,
    m: int,
) -> Five<bool>
    decreases m,
{
    if m <= 0 {
        five(|i: int| false)
    } else {
        let u = tight_union(cards, lands, cost, k, m - 1);
        let s = set_of(m - 1);
        if !s.at(k) && demand(cost, s) == supply(cards, lands, s) {
            union(u, s)
        } else {
            u
        }
    }
}

// Spec: MANA-1.3
// Why: two sets that use all their supply do so together too.
proof fn lemma_tight_together(
    cards: Seq<Face>,
    lands: Seq<nat>,
    cost: ManaCost,
    a: Five<bool>,
    b: Five<bool>,
)
    requires
        hall(cards, lands, cost),
        demand(cost, a) == supply(cards, lands, a),
        demand(cost, b) == supply(cards, lands, b),
    ensures
        demand(cost, union(a, b)) == supply(cards, lands, union(a, b)),
{
    let n = cards.len();
    let of = |s: Five<bool>|
        Seq::new(n, |i: int| if meets(makes(cards[i]), s) { lands[i] } else { 0 });
    let add = |x: Seq<nat>, y: Seq<nat>| Seq::new(n, |i: int| x[i] + y[i]);
    let joined = add(of(union(a, b)), of(inter(a, b)));
    let apart = add(of(a), of(b));
    lemma_total_add(of(union(a, b)), of(inter(a, b)), joined);
    lemma_total_add(of(a), of(b), apart);
    assert forall|i: int| 0 <= i < n implies #[trigger] joined[i] <= apart[i] by {
        lemma_meets_modular(makes(cards[i]), a, b);
    }
    lemma_total_le(joined, apart);
    lemma_demand_modular(cost, a, b);
    assert(demand(cost, union(a, b)) <= supply(cards, lands, union(a, b)));
    assert(demand(cost, inter(a, b)) <= supply(cards, lands, inter(a, b)));
}

// Spec: MANA-1.3
// Why: a land counts towards two sets as often as towards their union and overlap,
// or more.
proof fn lemma_meets_modular(m: Five<bool>, a: Five<bool>, b: Five<bool>)
    ensures
        meets(m, union(a, b)) ==> meets(m, a) || meets(m, b),
        meets(m, inter(a, b)) ==> meets(m, a) && meets(m, b),
{
}

// Spec: MANA-1.3
// Why: letters add up exactly.
proof fn lemma_demand_modular(cost: ManaCost, a: Five<bool>, b: Five<bool>)
    ensures
        demand(cost, union(a, b)) + demand(cost, inter(a, b)) == demand(cost, a) + demand(cost, b),
{
}

// Spec: MANA-1.3
// Why: the sets that use all their supply have a largest union.
proof fn lemma_tight_union(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost, k: int, m: int)
    requires
        hall(cards, lands, cost),
        0 <= k < 5,
        0 <= m <= 32,
    ensures
        ({
            let u = tight_union(cards, lands, cost, k, m);
            &&& !u.at(k)
            &&& demand(cost, u) == supply(cards, lands, u)
            &&& forall|i: int, j: int|
                0 <= i < m && !set_of(i).at(k) && demand(cost, set_of(i)) == supply(
                    cards,
                    lands,
                    set_of(i),
                ) && #[trigger] set_of(i).at(j) && 0 <= j < 5 ==> #[trigger] u.at(j)
        }),
    decreases m,
{
    if m == 0 {
        let none = five(|i: int| false);
        let of = Seq::new(
            cards.len(),
            |i: int| if meets(makes(cards[i]), none) { lands[i] } else { 0 },
        );
        lemma_total_zero(of);
    } else {
        lemma_tight_union(cards, lands, cost, k, m - 1);
        let u = tight_union(cards, lands, cost, k, m - 1);
        let s = set_of(m - 1);
        if !s.at(k) && demand(cost, s) == supply(cards, lands, s) {
            lemma_tight_together(cards, lands, cost, u, s);
        }
        let now = tight_union(cards, lands, cost, k, m);
        assert forall|i: int, j: int|
            0 <= i < m && !set_of(i).at(k) && demand(cost, set_of(i)) == supply(
                cards,
                lands,
                set_of(i),
            ) && #[trigger] set_of(i).at(j) && 0 <= j < 5 implies #[trigger] now.at(j) by {
            if i < m - 1 {
                assert(u.at(j));
            }
        }
    }
}

// Spec: MANA-1.3, no payment leaves a later one unpayable.
// Why: some land can pay the next letter and keep Hall's condition.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_hall_letter(
    cards: Seq<Face>,
    lands: Seq<nat>,
    cost: ManaCost,
    k: int,
) -> (c: int)
    requires
        hall(cards, lands, cost),
        0 <= k < 5,
        cost.pips.at(k) > 0,
    ensures
        0 <= c < cards.len(),
        lands[c] > 0,
        makes(cards[c]).at(k),
        hall(cards, one_fewer(lands, c), less(cost, Some(k))),
{
    lemma_tight_union(cards, lands, cost, k, 32);
    let u = tight_union(cards, lands, cost, k, 32);
    let with = union(u, only(k));
    let n = cards.len();
    let of = |s: Five<bool>|
        Seq::new(n, |i: int| if meets(makes(cards[i]), s) { lands[i] } else { 0 });
    assert(demand(cost, with) == demand(cost, u) + cost.pips.at(k));
    assert(demand(cost, with) <= supply(cards, lands, with));
    let gain = Seq::new(
        n,
        |i: int| if meets(makes(cards[i]), with) && !meets(makes(cards[i]), u) { lands[i] } else { 0 },
    );
    lemma_total_add(of(u), gain, of(with));
    let c = lemma_total_positive(gain);
    let after = less(cost, Some(k));
    assert(after.total() + 1 == cost.total());
    lemma_supply_fewer(cards, lands, c, u);
    assert forall|s: Five<bool>| demand(after, s) <= #[trigger] supply(
        cards,
        one_fewer(lands, c),
        s,
    ) by {
        lemma_supply_fewer(cards, lands, c, s);
        assert(demand(cost, s) <= supply(cards, lands, s));
        assert(demand(after, s) + (if s.at(k) { 1nat } else { 0 }) == demand(cost, s));
        if !s.at(k) && meets(makes(cards[c]), s) && demand(cost, s) == supply(cards, lands, s) {
            let m = lemma_set_index(s);
            assert(set_of(m).at(0) ==> u.at(0));
            assert(set_of(m).at(1) ==> u.at(1));
            assert(set_of(m).at(2) ==> u.at(2));
            assert(set_of(m).at(3) ==> u.at(3));
            assert(set_of(m).at(4) ==> u.at(4));
            assert(meets(makes(cards[c]), u));
        }
    }
    c
}

// Spec: MANA-1.3
// Why: lands that meet Hall's condition pay the cost.
pub proof fn lemma_hall_payable(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost)
    requires
        hall(cards, lands, cost),
    ensures
        payable(cards, lands, cost),
    decreases cost.total(),
{
    let n = cards.len();
    let zero = Seq::new(n, |i: int| 0nat);
    if cost.total() == 0 {
        let letters = five(|k: int| zero);
        lemma_total_zero(zero);
        assert(assigns(cards, zero, cost, letters));
        assert(lands_pay(cards, zero, cost));
        assert(within(zero, lands));
    } else {
        let k = wanted_colour(cost, 0);
        let c = if cost.pips.w > 0 {
            lemma_hall_letter(cards, lands, cost, 0)
        } else if cost.pips.u > 0 {
            lemma_hall_letter(cards, lands, cost, 1)
        } else if cost.pips.b > 0 {
            lemma_hall_letter(cards, lands, cost, 2)
        } else if cost.pips.r > 0 {
            lemma_hall_letter(cards, lands, cost, 3)
        } else if cost.pips.g > 0 {
            lemma_hall_letter(cards, lands, cost, 4)
        } else {
            let c = lemma_total_positive(lands);
            let after = less(cost, None);
            assert forall|s: Five<bool>| demand(after, s) <= #[trigger] supply(
                cards,
                one_fewer(lands, c),
                s,
            ) by {}
            lemma_total_update(lands, c, (lands[c] - 1) as nat);
            c
        };
        reveal_with_fuel(wanted_colour, 6);
        let after = less(cost, k);
        assert(hall(cards, one_fewer(lands, c), after));
        lemma_hall_payable(cards, one_fewer(lands, c), after);
        lemma_add_land(cards, lands, c, k, cost);
    }
}

// Spec: MANA-1.2
// Why: a land added back pays the mana it was taken for.
pub proof fn lemma_add_land(cards: Seq<Face>, lands: Seq<nat>, c: int, k: Option<int>, cost: ManaCost)
    requires
        lands.len() == cards.len(),
        0 <= c < cards.len(),
        lands[c] > 0,
        match k {
            Some(k) => 0 <= k < 5 && cost.pips.at(k) > 0 && makes(cards[c]).at(k),
            None => cost.generic > 0,
        },
        payable(cards, one_fewer(lands, c), less(cost, k)),
    ensures
        payable(cards, lands, cost),
{
    let after = less(cost, k);
    let fewer = one_fewer(lands, c);
    let tap = choose|tap: Seq<nat>| within(tap, fewer) && #[trigger] lands_pay(cards, tap, after);
    let letters = choose|letters: Five<Seq<nat>>| assigns(cards, tap, after, letters);
    let more = tap.update(c, tap[c] + 1);
    let added = five(
        |i: int|
            if k == Some(i) {
                letters.at(i).update(c, letters.at(i)[c] + 1)
            } else {
                letters.at(i)
            },
    );
    lemma_total_update(tap, c, tap[c] + 1);
    assert forall|i: int| #![trigger added.at(i)] 0 <= i < 5 implies {
        &&& added.at(i).len() == cards.len()
        &&& total(added.at(i)) == cost.pips.at(i)
        &&& forall|d: int| 0 <= d < cards.len() && #[trigger] added.at(i)[d] > 0 ==> makes(cards[d]).at(i)
    } by {
        assert(letters.at(i).len() == cards.len());
        if k == Some(i) {
            lemma_total_update(letters.at(i), c, letters.at(i)[c] + 1);
        }
        assert forall|d: int| 0 <= d < cards.len() && #[trigger] added.at(i)[d] > 0 implies makes(cards[d]).at(
            i,
        ) by {
            if !(k == Some(i) && d == c) {
                assert(letters.at(i)[d] > 0);
            }
        }
    }
    assert(letters.at(0).len() == cards.len() && letters.at(1).len() == cards.len());
    assert(letters.at(2).len() == cards.len() && letters.at(3).len() == cards.len());
    assert(letters.at(4).len() == cards.len());
    assert forall|d: int| 0 <= d < cards.len() implies added.w[d] + added.u[d] + added.b[d]
        + added.r[d] + added.g[d] <= #[trigger] more[d] by {
        assert(letters.w[d] + letters.u[d] + letters.b[d] + letters.r[d] + letters.g[d] <= tap[d]);
        assert(added.w == added.at(0) && added.u == added.at(1) && added.b == added.at(2));
        assert(added.r == added.at(3) && added.g == added.at(4));
    }
    assert(assigns(cards, more, cost, added));
    assert(lands_pay(cards, more, cost));
    assert forall|d: int| 0 <= d < more.len() implies #[trigger] more[d] <= lands[d] by {
        assert(tap[d] <= fewer[d]);
    }
    assert(within(more, lands));
}

// Spec: MANA-1.3
// Why: what Hall's condition says is what the program may rely on.
pub proof fn lemma_payable_is_hall(cards: Seq<Face>, lands: Seq<nat>, cost: ManaCost)
    ensures
        payable(cards, lands, cost) == hall(cards, lands, cost),
{
    if payable(cards, lands, cost) {
        lemma_payable_hall(cards, lands, cost);
    }
    if hall(cards, lands, cost) {
        lemma_hall_payable(cards, lands, cost);
    }
}

} // verus!
