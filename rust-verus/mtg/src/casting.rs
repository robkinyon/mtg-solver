//! Why the strategy casts all it chooses (MANA-1.3): the mana it makes for one
//! creature never leaves a later one unpayable.

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use turn_game::spec::Step;
use vstd::prelude::*;

verus! {

// Spec: MANA-1.3
// Why: casting a creature kills nothing, so nothing leaves.
pub proof fn lemma_nothing_dies(cards: Seq<Face>, p: Player)
    requires
        all_alive(cards, p.battlefield),
    ensures
        bury(cards, p) == p,
{
    let lives = |x: Permanent<nat>| !dies(cards, x);
    let died = |x: Permanent<nat>| dies(cards, x);
    lemma_filter_kept(p.battlefield, lives, died);
    assert(p.graveyard + Seq::<nat>::empty() =~= p.graveyard);
    assert(p.battlefield.filter(died).map_values(|x: Permanent<nat>| x.card) =~= Seq::empty());
}

// Spec: MANA-1.3
// Why: a filter that keeps everything changes nothing, and its opposite keeps
// nothing.
proof fn lemma_filter_kept<A>(v: Seq<A>, yes: spec_fn(A) -> bool, no: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < v.len() ==> yes(#[trigger] v[i]) && !no(v[i]),
    ensures
        v.filter(yes) == v,
        v.filter(no) == Seq::<A>::empty(),
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        lemma_filter_kept(v.drop_last(), yes, no);
        assert(v.drop_last().push(v.last()) =~= v);
    }
}

// Spec: MANA-1.3
// Why: a move to a state where no creature is due to die is what it says.
pub proof fn lemma_settled_alive(s: State, m: Move, t: State)
    requires
        effect_of_move(s, m) == Step::Next(t),
        t.a.life > 0 && t.b.life > 0,
        all_alive(t.cards, t.a.battlefield),
        all_alive(t.cards, t.b.battlefield),
    ensures
        apply(s, m) == Step::Next(t),
{
    lemma_nothing_dies(t.cards, t.a);
    lemma_nothing_dies(t.cards, t.b);
}

} // verus!
