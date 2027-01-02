//! Why a move's events replay it (LOG-1): what applying them does, function for
//! function of `rules.rs`.

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::casting::lemma_filter_kept;
#[cfg(verus_only)]
use crate::events::*;
#[cfg(verus_only)]
use crate::invariants::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::statements::*;
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::Step;

verus! {

// ---- Lists of events. ----

// Spec: LOG-1, applying the events in order.
// Why: one event is replayed as it is recorded.
pub proof fn lemma_one(s: State, e: Event)
    ensures
        replay(s, seq![e]) == record(s, e),
{
    assert(seq![e].drop_first() =~= Seq::<Event>::empty());
    reveal_with_fuel(replay, 2);
}

// Spec: LOG-1, applying the events in order.
// Why: one list after another is replayed from where the first leaves off.
pub proof fn lemma_then(s: State, x: Seq<Event>, y: Seq<Event>, t: State)
    requires
        replay(s, x) == Some(Step::Next(t)),
    ensures
        replay(s, x + y) == replay(t, y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        assert((x + y)[0] == x[0]);
        assert((x + y).drop_first() =~= x.drop_first() + y);
        if let Some(Step::Next(u)) = record(s, x[0]) {
            lemma_then(u, x.drop_first(), y, t);
        }
    }
}

// ---- Nothing reported is refused. ----

/// What is remembered after all of the events.
pub open spec fn recall(s: State, m: Memory, events: Seq<Event>) -> Memory
    decreases events.len(),
{
    if events.len() == 0 {
        m
    } else {
        match record(s, events[0]) {
            Some(Step::Next(t)) => recall(t, note(m, s, events[0]), events.drop_first()),
            _ => blank(),
        }
    }
}

// Spec: LOG-1.1, an event that disagrees with the state is refused.
// Why: one event that fits.
pub proof fn lemma_check_one(s: State, m: Memory, e: Event)
    requires
        fits(s, m, e),
    ensures
        check(s, m, seq![e]),
        recall(s, m, seq![e]) == if record(s, e) matches Some(Step::Next(_)) {
            note(m, s, e)
        } else {
            blank()
        },
{
    assert(seq![e].drop_first() =~= Seq::<Event>::empty());
    reveal_with_fuel(check, 2);
    reveal_with_fuel(recall, 2);
}

// Spec: LOG-1.1, the same.
// Why: one list that fits, then another.
pub proof fn lemma_check_then(s: State, m: Memory, x: Seq<Event>, y: Seq<Event>, t: State)
    requires
        replay(s, x) == Some(Step::Next(t)),
        check(s, m, x),
        check(t, recall(s, m, x), y),
    ensures
        check(s, m, x + y),
        recall(s, m, x + y) == recall(t, recall(s, m, x), y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        assert((x + y)[0] == x[0]);
        assert((x + y).drop_first() =~= x.drop_first() + y);
        if let Some(Step::Next(u)) = record(s, x[0]) {
            lemma_check_then(u, note(m, s, x[0]), x.drop_first(), y, t);
        }
    }
}

/// Every event fits, and nothing is remembered after the last.
pub open spec fn settles(s: State, m: Memory, events: Seq<Event>) -> bool {
    check(s, m, events) && recall(s, m, events) == blank()
}

/// Every event fits, and what was remembered still is after the last.
pub open spec fn keeps(s: State, m: Memory, events: Seq<Event>) -> bool {
    check(s, m, events) && recall(s, m, events) == m
}

/// The events that name no player or card to disagree with, and are not
/// remembered.
pub open spec fn free(e: Event) -> bool {
    e is BecameTapped || e is Damaged || e is CombatDealt || e is Pumped || e is Granting
        || e is Destroyed || e is IllegalTarget || e is Declared || e is Blocked || e is Assigned
        || e is CombatEnded || e is CleanedUp || (e matches Event::Died(_, _, _, why) && !(why
        is Legend))
}

/// Whether that player is the one to receive priority.
pub open spec fn handed(s: State, m: Memory, side: Side, passed: bool) -> bool {
    side == if passed {
        s.actor().spec_other()
    } else {
        holder(s, m)
    }
}

// Spec: LOG-1.1, the same.
// Why: events that fit wherever they come, and change nothing remembered.
pub proof fn lemma_check_steady(s: State, m: Memory, events: Seq<Event>)
    requires
        replay(s, events) matches Some(Step::Next(_)),
        forall|k: int, t: State|
            0 <= k < events.len() ==> #[trigger] fits(t, m, events[k]) && note(m, t, events[k])
                == m,
    ensures
        check(s, m, events),
        recall(s, m, events) == m,
    decreases events.len(),
{
    if events.len() > 0 {
        assert(fits(s, m, events[0]));
        let rest = events.drop_first();
        assert forall|k: int, t: State| 0 <= k < rest.len() implies #[trigger] fits(t, m, rest[k])
            && note(m, t, rest[k]) == m by {
            assert(rest[k] == events[k + 1]);
            assert(fits(t, m, events[k + 1]));
        }
        if let Some(Step::Next(u)) = record(s, events[0]) {
            lemma_check_steady(u, m, rest);
        }
    }
}

// Spec: LOG-1.1, the same.
// Why: a list of events with no one to disagree with.
pub proof fn lemma_check_free(s: State, m: Memory, events: Seq<Event>)
    requires
        replay(s, events) matches Some(Step::Next(_)),
        forall|k: int| 0 <= k < events.len() ==> free(#[trigger] events[k]),
    ensures
        check(s, m, events),
        recall(s, m, events) == m,
{
    assert forall|k: int, t: State| 0 <= k < events.len() implies #[trigger] fits(t, m, events[k])
        && note(m, t, events[k]) == m by {
        assert(free(events[k]));
    }
    lemma_check_steady(s, m, events);
}

// Spec: LOG-1.1, the same.
// Why: the legends that go are remembered as one kept.
pub proof fn lemma_check_legends(s: State, m: Memory, events: Seq<Event>)
    requires
        replay(s, events) matches Some(Step::Next(_)),
        events.len() > 0,
        forall|k: int|
            0 <= k < events.len() ==> (#[trigger] events[k] matches Event::Died(_, _, _, why)
                && why is Legend),
    ensures
        check(s, m, events),
        recall(s, m, events) == (Memory { begun: true, ..m }),
    decreases events.len(),
{
    let e = events[0];
    let rest = events.drop_first();
    let first = seq![e];
    assert(events =~= first + rest);
    assert(e is Died);
    assert(record(s, e) matches Some(Step::Next(_))) by {
        reveal_with_fuel(replay, 1);
    }
    let u = record(s, e)->Some_0->Next_0;
    lemma_one(s, e);
    assert(note(m, s, e) == (Memory { begun: true, ..m }));
    lemma_check_one(s, m, e);
    if rest.len() > 0 {
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k] matches Event::Died(
            _,
            _,
            _,
            why,
        ) && why is Legend) by {
            assert(rest[k] == events[k + 1]);
        }
        assert(replay(u, rest) matches Some(Step::Next(_))) by {
            lemma_then(s, first, rest, u);
        }
        lemma_check_legends(u, Memory { begun: true, ..m }, rest);
        lemma_check_then(s, m, first, rest, u);
    } else {
        assert(events =~= first);
    }
}

// Spec: LOG-1.1, `mana` for a mana ability.
// Why: its controller is the player moving.
pub proof fn lemma_check_mana(s: State, m: Memory, side: Side, events: Seq<Event>)
    requires
        m.resolving is None,
        s.actor() == side,
        forall|k: int|
            0 <= k < events.len() ==> (#[trigger] events[k] matches Event::ManaAdded(by, _) && by
                == side),
    ensures
        check(s, m, events),
        recall(s, m, events) == m,
    decreases events.len(),
{
    if events.len() > 0 {
        assert(events[0] is ManaAdded);
        let t = record(s, events[0])->Some_0->Next_0;
        let rest = events.drop_first();
        assert forall|k: int| 0 <= k < rest.len() implies (
        #[trigger] rest[k] matches Event::ManaAdded(by, _) && by == side) by {
            assert(rest[k] == events[k + 1]);
        }
        lemma_check_mana(t, m, side, rest);
    }
}

// Spec: LOG-1.1, effects.
// Why: an effect's events are free, or mana for the controller.
pub proof fn lemma_effects_plain(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    ensures
        forall|k: int|
            0 <= k < effect_events(s, item, effects).len() ==> {
                let e = #[trigger] effect_events(s, item, effects)[k];
                free(e) || (e matches Event::ManaAdded(by, _) && by == item.controller)
                    || (e matches Event::LifeGained(by, _) && by == item.controller)
            },
    decreases effects.len(),
{
    if effects.len() > 0 {
        let less = effects.drop_last();
        lemma_effects_plain(s, item, less);
        let first = effect_events(s, item, less);
        let last = act_events(run_effects(s, item, less), item, effects.last());
        assert forall|k: int| 0 <= k < (first + last).len() implies {
            let e = #[trigger] (first + last)[k];
            free(e) || (e matches Event::ManaAdded(by, _) && by == item.controller) || (e matches Event::LifeGained(
                by,
                _,
            ) && by == item.controller)
        } by {
            if k < first.len() {
                assert((first + last)[k] == first[k]);
            } else {
                assert((first + last)[k] == last[k - first.len()]);
            }
        }
    }
}

// ---- Permanents that leave. ----

pub open spec fn apart_on(field: Seq<Permanent<nat>>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < field.len() ==> (#[trigger] field[i]).number != (#[trigger] field[j]).number
}

// Spec: LOG-1, the events reproduce the game.
// Why: the sides' numbers are apart when all are.
pub proof fn lemma_apart_on(s: State, side: Side)
    requires
        apart(s),
    ensures
        apart_on(s.player(side).battlefield),
{
    let field = s.player(side).battlefield;
    assert forall|i: int, j: int| 0 <= i < j < field.len() implies (#[trigger] field[i]).number
        != (#[trigger] field[j]).number by {
        assert(numbers(field)[i] == field[i].number && numbers(field)[j] == field[j].number);
    }
}

pub open spec fn its_card() -> spec_fn(Permanent<nat>) -> nat {
    |p: Permanent<nat>| p.card
}

// Spec: LOG-1, the events reproduce the game.
// Why: a filter takes the first element and then the rest.
pub proof fn lemma_filter_front<A>(v: Seq<A>, holds: spec_fn(A) -> bool)
    requires
        v.len() > 0,
    ensures
        v.filter(holds) == (if holds(v[0]) {
            seq![v[0]]
        } else {
            Seq::empty()
        }) + v.drop_first().filter(holds),
{
    let head = seq![v[0]];
    assert(v =~= head + v.drop_first());
    Seq::filter_distributes_over_add(head, v.drop_first(), holds);
    assert(head.drop_last() =~= Seq::<A>::empty());
    reveal_with_fuel(Seq::filter, 2);
    assert(head.filter(holds) =~= if holds(v[0]) {
        head
    } else {
        Seq::empty()
    });
}

// Spec: LOG-1, `die`, `sacrifice` and `destroy`, battlefield to graveyard.
// Why: a number names the one permanent that leaves.
pub proof fn lemma_first_leaves(
    s: State,
    side: Side,
    kept: Seq<Permanent<nat>>,
    x: Permanent<nat>,
    tail: Seq<Permanent<nat>>,
)
    requires
        s.player(side).battlefield == kept.push(x) + tail,
        apart_on(s.player(side).battlefield),
    ensures
        leaves(s, side, x.number, x.card) == Some(
            s.with(side, destroyed(s.player(side), x.number)),
        ),
        destroyed(s.player(side), x.number).battlefield == kept + tail,
        destroyed(s.player(side), x.number).graveyard == s.player(side).graveyard.push(x.card),
        apart_on(kept + tail),
{
    let field = s.player(side).battlefield;
    let at = kept.len() as int;
    assert(field[at] == x);
    lemma_find(field, x.number);
    assert(find(field, x.number) == at);
    assert(field.remove(at) =~= kept + tail);
    let left = kept + tail;
    assert forall|i: int, j: int| 0 <= i < j < left.len() implies (#[trigger] left[i]).number != (
    #[trigger] left[j]).number by {
        let i0 = if i < at {
            i
        } else {
            i + 1
        };
        let j0 = if j < at {
            j
        } else {
            j + 1
        };
        assert(left[i] == field[i0] && left[j] == field[j0]);
    }
}

// Spec: LOG-1, `die`, `sacrifice` and `destroy`, battlefield to graveyard.
// Why: removing one after another, in order, removes them all.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_leaving(
    s: State,
    side: Side,
    kept: Seq<Permanent<nat>>,
    rest: Seq<Permanent<nat>>,
    goes: spec_fn(Permanent<nat>) -> bool,
    stays: spec_fn(Permanent<nat>) -> bool,
    said: spec_fn(Permanent<nat>) -> Event,
)
    requires
        s.player(side).battlefield == kept + rest,
        apart_on(kept + rest),
        forall|p: Permanent<nat>| #[trigger] stays(p) == !goes(p),
        forall|t: State, p: Permanent<nat>|
            #[trigger] record(t, said(p)) == next(leaves(t, side, p.number, p.card)),
    ensures
        replay(s, rest.filter(goes).map_values(said)) == Some(
            Step::Next(
                s.with(
                    side,
                    Player {
                        battlefield: kept + rest.filter(stays),
                        graveyard: s.player(side).graveyard + rest.filter(goes).map_values(
                            its_card(),
                        ),
                        ..s.player(side)
                    },
                ),
            ),
        ),
    decreases rest.len(),
{
    let me = s.player(side);
    if rest.len() == 0 {
        reveal(Seq::filter);
        assert(rest.filter(goes) =~= Seq::empty());
        assert(rest.filter(stays) =~= Seq::empty());
        assert(kept + rest.filter(stays) =~= me.battlefield);
        assert(me.graveyard + rest.filter(goes).map_values(its_card()) =~= me.graveyard);
        assert(rest.filter(goes).map_values(said) =~= Seq::empty());
        assert(s.with(side, me) == s);
    } else {
        let x = rest[0];
        let tail = rest.drop_first();
        lemma_filter_front(rest, goes);
        lemma_filter_front(rest, stays);
        if goes(x) {
            assert(kept + rest =~= kept.push(x) + tail);
            lemma_first_leaves(s, side, kept, x, tail);
            let t = s.with(side, destroyed(me, x.number));
            lemma_leaving(t, side, kept, tail, goes, stays, said);
            assert(rest.filter(goes).map_values(said) =~= seq![said(x)] + tail.filter(
                goes,
            ).map_values(said));
            lemma_one(s, said(x));
            lemma_then(s, seq![said(x)], tail.filter(goes).map_values(said), t);
            assert(rest.filter(stays) =~= tail.filter(stays));
            assert(me.graveyard.push(x.card) + tail.filter(goes).map_values(its_card())
                =~= me.graveyard + rest.filter(goes).map_values(its_card()));
        } else {
            assert(kept.push(x) + tail =~= kept + rest);
            lemma_leaving(s, side, kept.push(x), tail, goes, stays, said);
            assert(rest.filter(goes) =~= tail.filter(goes));
            assert(kept.push(x) + tail.filter(stays) =~= kept + rest.filter(stays));
        }
    }
}

// ---- The rule an event says applied. ----

/// Each event's rule applies where the event is applied.
pub open spec fn fair(s: State, events: Seq<Event>) -> bool
    decreases events.len(),
{
    events.len() == 0 || (justified(s, events[0]) && (record(s, events[0]) matches Some(
        Step::Next(t),
    ) ==> fair(t, events.drop_first())))
}

/// No event that says a rule.
pub open spec fn quiet(events: Seq<Event>) -> bool {
    forall|i: int|
        0 <= i < events.len() ==> !((#[trigger] events[i]) is Died) && !(events[i] is Lost)
}

// Spec: LOG-1, the rule on `die` and `lose`.
// Why: other events say no rule.
pub proof fn lemma_quiet(s: State, events: Seq<Event>)
    requires
        quiet(events),
    ensures
        fair(s, events),
    decreases events.len(),
{
    if events.len() > 0 {
        assert(!(events[0] is Died) && !(events[0] is Lost));
        if let Some(Step::Next(t)) = record(s, events[0]) {
            let rest = events.drop_first();
            assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] rest[i]) is Died) && !(
            rest[i] is Lost) by {
                assert(rest[i] == events[i + 1]);
            }
            lemma_quiet(t, rest);
        }
    }
}

// Spec: LOG-1, the rule on `die` and `lose`.
// Why: it holds of two lists, one after the other.
pub proof fn lemma_fair_then(s: State, x: Seq<Event>, y: Seq<Event>, t: State)
    requires
        replay(s, x) == Some(Step::Next(t)),
        fair(s, x),
        fair(t, y),
    ensures
        fair(s, x + y),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        assert((x + y)[0] == x[0]);
        assert((x + y).drop_first() =~= x.drop_first() + y);
        if let Some(Step::Next(u)) = record(s, x[0]) {
            lemma_fair_then(u, x.drop_first(), y, t);
        }
    }
}

// Spec: LOG-1, the rule on `die` and `lose`.
// Why: one event is fair when its rule applies.
pub proof fn lemma_fair_one(s: State, e: Event)
    requires
        justified(s, e),
    ensures
        fair(s, seq![e]),
{
    assert(seq![e].drop_first() =~= Seq::<Event>::empty());
    reveal_with_fuel(fair, 2);
}

// Spec: LOG-1, `die`: its rule is the one that applied.
// Why: removing others in turn takes no permanent's reason away.
pub proof fn lemma_fair_leaving(
    s: State,
    t: State,
    side: Side,
    kept: Seq<Permanent<nat>>,
    rest: Seq<Permanent<nat>>,
    goes: spec_fn(Permanent<nat>) -> bool,
    said: spec_fn(Permanent<nat>) -> Event,
)
    requires
        t.cards == s.cards,
        t.player(side).battlefield == kept + rest,
        apart_on(kept + rest),
        forall|u: State, p: Permanent<nat>|
            #[trigger] record(u, said(p)) == next(leaves(u, side, p.number, p.card)),
        forall|q: Permanent<nat>|
            s.player(side).battlefield.contains(q) && !goes(q) ==> #[trigger] t.player(
                side,
            ).battlefield.contains(q),
        forall|j: int| 0 <= j < rest.len() ==> s.player(side).battlefield.contains(
            #[trigger] rest[j],
        ),
        forall|u: State, p: Permanent<nat>|
            u.cards == s.cards && goes(p) && s.player(side).battlefield.contains(p)
                && u.player(side).battlefield.contains(p) && (forall|q: Permanent<nat>|
                s.player(side).battlefield.contains(q) && !goes(q) ==> #[trigger] u.player(
                    side,
                ).battlefield.contains(q)) ==> #[trigger] justified(u, said(p)),
    ensures
        fair(t, rest.filter(goes).map_values(said)),
    decreases rest.len(),
{
    if rest.len() == 0 {
        reveal(Seq::filter);
        assert(rest.filter(goes).map_values(said) =~= Seq::empty());
    } else {
        let x = rest[0];
        let tail = rest.drop_first();
        lemma_filter_front(rest, goes);
        assert forall|j: int| 0 <= j < tail.len() implies s.player(side).battlefield.contains(
            #[trigger] tail[j],
        ) by {
            assert(tail[j] == rest[j + 1]);
        }
        if goes(x) {
            let field = t.player(side).battlefield;
            assert(kept + rest =~= kept.push(x) + tail);
            lemma_first_leaves(t, side, kept, x, tail);
            let u = t.with(side, destroyed(t.player(side), x.number));
            assert(field[kept.len() as int] == x);
            assert(field.contains(x));
            assert(justified(t, said(x)));
            assert forall|q: Permanent<nat>|
                s.player(side).battlefield.contains(q) && !goes(q) implies #[trigger] u.player(
                side,
            ).battlefield.contains(q) by {
                assert(field.contains(q));
                let k = choose|k: int| 0 <= k < field.len() && field[k] == q;
                let at = kept.len() as int;
                assert(k != at);
                let left = kept + tail;
                if k < at {
                    assert(left[k] == q);
                } else {
                    assert(left[k - 1] == q);
                }
            }
            lemma_fair_leaving(s, u, side, kept, tail, goes, said);
            lemma_fair_one(t, said(x));
            lemma_one(t, said(x));
            lemma_fair_then(t, seq![said(x)], tail.filter(goes).map_values(said), u);
            assert(rest.filter(goes).map_values(said) =~= seq![said(x)] + tail.filter(
                goes,
            ).map_values(said));
        } else {
            assert(kept.push(x) + tail =~= kept + rest);
            lemma_fair_leaving(s, t, side, kept.push(x), tail, goes, said);
            assert(rest.filter(goes) =~= tail.filter(goes));
        }
    }
}

// ---- Priority. ----

// Spec: LOG-1, priority: a `die` for each creature that dies, A's first.
// Why: those events are state-based actions.
pub proof fn lemma_deaths(s: State, side: Side)
    requires
        apart(s),
    ensures
        replay(s, deaths(s.cards, s.player(side), side)) == Some(
            Step::Next(s.with(side, bury(s.cards, s.player(side)))),
        ),
        fair(s, deaths(s.cards, s.player(side), side)),
{
    let cards = s.cards;
    let field = s.player(side).battlefield;
    let goes = |x: Permanent<nat>| dies(cards, x);
    let stays = |x: Permanent<nat>| !dies(cards, x);
    lemma_apart_on(s, side);
    assert(Seq::<Permanent<nat>>::empty() + field =~= field);
    lemma_leaving(s, side, Seq::empty(), field, goes, stays, died(cards, side));
    let said = died(cards, side);
    assert forall|u: State, p: Permanent<nat>|
        u.cards == s.cards && goes(p) && u.player(side).battlefield.contains(p)
        implies #[trigger] justified(u, said(p)) by {
        let k = choose|k: int|
            0 <= k < u.player(side).battlefield.len() && u.player(side).battlefield[k] == p;
        assert(u.player(side).battlefield[k] == p);
    }
    lemma_fair_leaving(s, s, side, Seq::empty(), field, goes, said);
    assert(Seq::<Permanent<nat>>::empty() + field.filter(stays) =~= field.filter(stays));
    assert(field.filter(goes).map_values(its_card()) =~= field.filter(goes).map_values(
        |x: Permanent<nat>| x.card,
    ));
}

/// State-based actions' removals.
pub open spec fn buried(s: State) -> State {
    State { a: bury(s.cards, s.a), b: bury(s.cards, s.b), ..s }
}

// Spec: LOG-1, applying the events gives each state and the winner.
// Why: the events of priority are `settle`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_grant(s: State, side: Side, passed: bool, m: Memory)
    requires
        apart(s),
        passed ==> chooser(buried(s)) is None,
    ensures
        replay(s, grant_events(s, side, passed)) == Some(
            settle(State { priority: Some(side), passed, ..s }),
        ),
        fair(s, grant_events(s, side, passed)),
        handed(s, m, side, passed) ==> settles(s, m, grant_events(s, side, passed)),
{
    if s.a.life == 0 {
        lemma_one(s, Event::Lost(Side::A, Loss::NoLife));
        lemma_fair_one(s, Event::Lost(Side::A, Loss::NoLife));
    } else if s.b.life == 0 {
        lemma_one(s, Event::Lost(Side::B, Loss::NoLife));
        lemma_fair_one(s, Event::Lost(Side::B, Loss::NoLife));
    } else {
        let t = s.with(Side::A, bury(s.cards, s.a));
        let u = t.with(Side::B, bury(s.cards, s.b));
        assert(u == buried(s));
        lemma_deaths(s, Side::A);
        assert(apart(t)) by {
            lemma_buried_apart(s, t);
        }
        lemma_deaths(t, Side::B);
        let first = deaths(s.cards, s.a, Side::A);
        let second = deaths(s.cards, s.b, Side::B);
        lemma_then(s, first, second, t);
        let last = match chooser(u) {
            Some(owner) => Event::Await(owner, Awaited::Keep(side)),
            None => Event::GivenPriority(side, passed),
        };
        lemma_then(s, first + second, seq![last], u);
        lemma_one(u, last);
        lemma_fair_then(s, first, second, t);
        lemma_fair_one(u, last);
        lemma_fair_then(s, first + second, seq![last], u);
    }
    if handed(s, m, side, passed) {
        if s.a.life == 0 {
            lemma_check_one(s, m, Event::Lost(Side::A, Loss::NoLife));
        } else if s.b.life == 0 {
            lemma_check_one(s, m, Event::Lost(Side::B, Loss::NoLife));
        } else {
            let t = s.with(Side::A, bury(s.cards, s.a));
            let u = t.with(Side::B, bury(s.cards, s.b));
            lemma_deaths(s, Side::A);
            lemma_buried_apart(s, t);
            lemma_deaths(t, Side::B);
            let first = deaths(s.cards, s.a, Side::A);
            let second = deaths(s.cards, s.b, Side::B);
            let last = match chooser(u) {
                Some(owner) => Event::Await(owner, Awaited::Keep(side)),
                None => Event::GivenPriority(side, passed),
            };
            lemma_check_free(s, m, first);
            lemma_check_free(t, m, second);
            lemma_check_then(s, m, first, second, t);
            lemma_then(s, first, second, t);
            lemma_check_one(u, m, last);
            lemma_check_then(s, m, first + second, seq![last], u);
        }
    }
}

// Spec: LOG-1, the events reproduce the game.
// Why: burying one side's dead leaves the numbers apart.
pub proof fn lemma_buried_apart(s: State, t: State)
    requires
        apart(s),
        t == s.with(Side::A, bury(s.cards, s.a)),
    ensures
        apart(t),
{
    let holds = |x: Permanent<nat>| !dies(s.cards, x);
    let field = s.a.battlefield;
    let left = field.filter(holds);
    assert(t.a.battlefield == left);
    lemma_apart_on(s, Side::A);
    lemma_filter_apart(field, holds);
    assert(numbers(left).no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < numbers(left).len() && 0 <= j < numbers(left).len() && i != j implies numbers(
            left,
        )[i] != numbers(left)[j] by {
            if i < j {
                assert(left[i].number != left[j].number);
            } else {
                assert(left[j].number != left[i].number);
            }
        }
    }
    assert forall|i: int| 0 <= i < numbers(left).len() implies #[trigger] numbers(left)[i]
        < s.next && forall|j: int|
        0 <= j < numbers(s.b.battlefield).len() ==> numbers(left)[i] != #[trigger] numbers(
            s.b.battlefield,
        )[j] by {
        let k = choose|k: int| 0 <= k < field.len() && field[k] == left[i];
        assert(numbers(field)[k] == numbers(left)[i]);
    }
}

// Spec: LOG-1, the events reproduce the game.
// Why: what is left of a field is as apart as the field.
pub proof fn lemma_filter_apart(field: Seq<Permanent<nat>>, holds: spec_fn(Permanent<nat>) -> bool)
    requires
        apart_on(field),
    ensures
        apart_on(field.filter(holds)),
        forall|i: int|
            0 <= i < field.filter(holds).len() ==> exists|k: int|
                0 <= k < field.len() && field[k] == #[trigger] field.filter(holds)[i],
    decreases field.len(),
{
    reveal(Seq::filter);
    if field.len() > 0 {
        let less = field.drop_last();
        lemma_filter_apart(less, holds);
        let out = field.filter(holds);
        let small = less.filter(holds);
        assert forall|i: int| 0 <= i < out.len() implies exists|k: int|
            0 <= k < field.len() && field[k] == #[trigger] out[i] by {
            if i < small.len() {
                let k = choose|k: int| 0 <= k < less.len() && less[k] == small[i];
                assert(field[k] == out[i]);
            } else {
                assert(field[field.len() - 1] == out[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies (#[trigger] out[i]).number != (
        #[trigger] out[j]).number by {
            assert(out[i] == small[i]);
            if j >= small.len() {
                let k = choose|k: int| 0 <= k < less.len() && less[k] == small[i];
                assert(field[k].number != field[field.len() - 1].number);
            }
        }
    }
}

// Spec: LOG-1, the events reproduce the game.
// Why: the events before priority reach the move's own state, but for who has
// priority, which the last of them says.
pub proof fn lemma_then_grant(s: State, said: Seq<Event>, u: State, after: State, m: Memory)
    requires
        replay(s, said) == Some(Step::Next(u)),
        fair(s, said),
        after.priority is Some,
        u == (State { priority: u.priority, passed: u.passed, ..after }),
        apart(after),
        after.passed ==> chooser(buried(after)) is None,
    ensures
        replay(s, said + grant_events(after, after.priority->0, after.passed)) == Some(
            settle(after),
        ),
        fair(s, said + grant_events(after, after.priority->0, after.passed)),
        check(s, m, said) && handed(u, recall(s, m, said), after.priority->0, after.passed)
                ==> settles(
                s,
                m,
                said + grant_events(after, after.priority->0, after.passed),
            ),
{
    let side = after.priority->0;
    assert(apart(u));
    assert(chooser(buried(u)) == chooser(buried(after)));
    lemma_grant(u, side, after.passed, recall(s, m, said));
    assert(grant_events(u, side, after.passed) =~= grant_events(after, side, after.passed));
    assert((State { priority: Some(side), passed: after.passed, ..u }) == after);
    lemma_then(s, said, grant_events(after, side, after.passed), u);
    lemma_fair_then(s, said, grant_events(after, side, after.passed), u);
    if check(s, m, said) && handed(u, recall(s, m, said), side, after.passed) {
        assert(settles(u, recall(s, m, said), grant_events(u, side, after.passed)));
        lemma_check_then(s, m, said, grant_events(after, side, after.passed), u);
    }
}

/// Every event fits, and that a step has begun is remembered after the last.
pub open spec fn begins(s: State, m: Memory, events: Seq<Event>) -> bool {
    check(s, m, events) && recall(s, m, events) == (Memory { begun: true, ..m })
}

// Spec: LOG-1, the step ends: `empty` for A and then B, `step` for the next one.
// Why: those events drain the pools and change the step.
pub proof fn lemma_enter(s: State, phase: Phase, m: Memory)
    ensures
        replay(s, enter_events(s, phase)) == Some(
            Step::Next(
                State { phase, attacked: !(phase is DeclareAttackers) && s.attacked, ..drained(s) },
            ),
        ),
        begins(s, m, enter_events(s, phase)),
{
    let first: Seq<Event> = if s.a.pool == no_mana() {
        Seq::empty()
    } else {
        seq![Event::PoolEmptied(Side::A)]
    };
    let second: Seq<Event> = if s.b.pool == no_mana() {
        Seq::empty()
    } else {
        seq![Event::PoolEmptied(Side::B)]
    };
    let t = State { a: Player { pool: no_mana(), ..s.a }, ..s };
    assert(replay(s, first) == Some(Step::Next(t))) by {
        if s.a.pool != no_mana() {
            lemma_one(s, Event::PoolEmptied(Side::A));
        }
    }
    assert(replay(t, second) == Some(Step::Next(drained(s)))) by {
        if s.b.pool != no_mana() {
            lemma_one(t, Event::PoolEmptied(Side::B));
        }
    }
    lemma_then(s, first, second, t);
    lemma_then(s, first + second, seq![Event::StepBegun(phase)], drained(s));
    lemma_one(drained(s), Event::StepBegun(phase));
    let said = enter_events(s, phase);
    {
        assert(check(s, m, first) && recall(s, m, first) == m) by {
            if s.a.pool != no_mana() {
                lemma_check_one(s, m, Event::PoolEmptied(Side::A));
            } else {
                reveal_with_fuel(check, 1);
                reveal_with_fuel(recall, 1);
            }
        }
        assert(check(t, m, second) && recall(t, m, second) == m) by {
            if s.b.pool != no_mana() {
                lemma_check_one(t, m, Event::PoolEmptied(Side::B));
            } else {
                reveal_with_fuel(check, 1);
                reveal_with_fuel(recall, 1);
            }
        }
        lemma_check_then(s, m, first, second, t);
        lemma_check_one(drained(s), m, Event::StepBegun(phase));
        lemma_check_then(s, m, first + second, seq![Event::StepBegun(phase)], drained(s));
    }
}

// Spec: LOG-1, entering cleanup: `cleanup`, `turn`, `untap`, `step` upkeep,
// then priority.
// Why: those events are `end_turn`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_turn_ends(s: State, m: Memory)
    requires
        apart(end_turn(s)),
    ensures
        replay(s, finish_turn_events(s)) == Some(settle(end_turn(s))),
        fair(s, finish_turn_events(s)),
        settles(s, m, finish_turn_events(s)),
{
    let other = s.active.spec_other();
    let t = State {
        a: all_permanents(s.a, |p: Permanent<nat>| mend(p)),
        b: all_permanents(s.b, |p: Permanent<nat>| mend(p)),
        grants: Seq::empty(),
        ..s
    };
    let u = State { turn: s.turn + 1, active: other, ..t };
    let p = all_permanents(u.player(other), |p: Permanent<nat>| untapped(p));
    let v = u.with(other, Player { lands_played: 0, ..p });
    let begun = seq![Event::CleanedUp, Event::TurnBegun(s.turn + 1, other), Event::Untapped(other)];
    assert(replay(s, begun) == Some(Step::Next(v))) by {
        assert(begun.drop_first() =~= seq![
            Event::TurnBegun(s.turn + 1, other),
            Event::Untapped(other),
        ]);
        assert(begun.drop_first().drop_first() =~= seq![Event::Untapped(other)]);
        reveal_with_fuel(replay, 4);
        lemma_one(u, Event::Untapped(other));
    }
    lemma_enter(v, Phase::Upkeep, m);
    assert(enter_events(v, Phase::Upkeep) =~= enter_events(s, Phase::Upkeep));
    let w = State { phase: Phase::Upkeep, attacked: v.attacked, ..drained(v) };
    lemma_then(s, begun, enter_events(s, Phase::Upkeep), v);
    let after = end_turn(s);
    assert(w.a.battlefield =~= after.a.battlefield);
    assert(w.b.battlefield =~= after.b.battlefield);
    assert(w == (State { priority: w.priority, passed: w.passed, ..after }));
    assert(quiet(begun + enter_events(s, Phase::Upkeep)));
    lemma_quiet(s, begun + enter_events(s, Phase::Upkeep));
    lemma_then_grant(s, begun + enter_events(s, Phase::Upkeep), w, after, m);
    {
        let cleaned = seq![Event::CleanedUp, Event::TurnBegun(s.turn + 1, other)];
        let turned = seq![Event::TurnBegun(s.turn + 1, other)];
        let untap = Event::Untapped(other);
        assert(replay(s, cleaned) == Some(Step::Next(u))) by {
            assert(cleaned.drop_first() =~= seq![Event::TurnBegun(s.turn + 1, other)]);
            reveal_with_fuel(replay, 3);
        }
        assert(cleaned =~= seq![Event::CleanedUp] + turned);
        assert(replay(s, seq![Event::CleanedUp]) == Some(Step::Next(t))) by {
            lemma_one(s, Event::CleanedUp);
        }
        lemma_check_one(s, m, Event::CleanedUp);
        lemma_check_one(t, m, Event::TurnBegun(s.turn + 1, other));
        lemma_check_then(s, m, seq![Event::CleanedUp], turned, t);
        lemma_check_one(u, m, untap);
        lemma_check_then(s, m, cleaned, seq![untap], u);
        assert(begun =~= cleaned + seq![untap]);
        let entering = enter_events(s, Phase::Upkeep);
        assert(begins(v, m, entering));
        lemma_check_then(s, m, begun, entering, v);
    }
}

// ---- Resolving. ----

// Spec: LOG-1, `mana` for a mana ability, one for each of its effects.
// Why: added one at a time they make the whole.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mana(s: State, side: Side, effects: Seq<Effect>, said: spec_fn(Effect) -> Event)
    requires
        mana_only(effects),
        forall|m: Five<nat>| #[trigger] said(Effect::AddMana(m)) == Event::ManaAdded(side, m),
    ensures
        replay(s, effects.map_values(said)) == Some(
            Step::Next(add_mana(s, side, added(effects))),
        ),
    decreases effects.len(),
{
    let me = s.player(side);
    if effects.len() == 0 {
        assert(effects.map_values(said) =~= Seq::empty());
        let t = add_mana(s, side, added(effects));
        assert(t.player(side).pool == me.pool);
        assert(t == s);
    } else {
        let less = effects.drop_last();
        let last = effects.last();
        assert forall|j: int| 0 <= j < less.len() implies !targeted(#[trigger] less[j]) by {
            assert(less[j] == effects[j]);
        }
        assert(!targeted(effects[effects.len() - 1]));
        lemma_mana(s, side, less, said);
        let t = add_mana(s, side, added(less));
        let m = last->AddMana_0;
        assert(effects.map_values(said) =~= less.map_values(said) + seq![
            Event::ManaAdded(side, m),
        ]);
        lemma_then(s, less.map_values(said), seq![Event::ManaAdded(side, m)], t);
        lemma_one(t, Event::ManaAdded(side, m));
        let u = add_mana(t, side, m);
        let v = add_mana(s, side, added(effects));
        assert(u.player(side).pool == v.player(side).pool);
        assert(u == v);
    }
}

// Spec: LOG-1, effects: `pump`, `grant`, `destroy`, or `damage`, preceded by
// `gain` when its source has lifelink.
// Why: those are what `affect` does to a target still there.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_affect(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>)
    requires
        apart(s),
        targeted(effect),
        still_there(s, target),
    ensures
        replay(s, affect_events(s, item, effect, target)) == Some(
            Step::Next(affect(s, item, effect, target)),
        ),
{
    let traits = s.cards[item.card as int].keywords;
    let said = affect_events(s, item, effect, target);
    match effect {
        Effect::Damage(n) => {
            let link = traits.lifelink || source_has(s, item, Grant::Lifelink);
            let deathly = traits.deathtouch || source_has(s, item, Grant::Deathtouch);
            let source = if item.ability is None {
                Source::Spell(item.card)
            } else {
                Source::Permanent(item.source)
            };
            let own = s.player(item.controller);
            let t = if link {
                s.with(item.controller, Player { life: own.life + n, ..own })
            } else {
                s
            };
            let first = gained(item.controller, if link { n } else { 0 });
            let second = dealt(source, target, n, deathly);
            assert(replay(s, first) == Some(Step::Next(t))) by {
                if link && n > 0 {
                    lemma_one(s, Event::LifeGained(item.controller, n));
                } else {
                    assert(t == s);
                }
            }
            lemma_then(s, first, second, t);
            let after = affect(s, item, effect, target);
            match target {
                Target::Player(side) => {
                    if n > 0 {
                        lemma_one(t, Event::Damaged(source, target, n, deathly));
                    } else {
                        assert(after == t);
                    }
                },
                Target::Creature(c) => {
                    assert(t.a.battlefield == s.a.battlefield && t.b.battlefield
                        == s.b.battlefield);
                    lemma_find(s.a.battlefield, c);
                    lemma_find(s.b.battlefield, c);
                    if n > 0 {
                        lemma_one(t, Event::Damaged(source, target, n, deathly));
                        let u = on_creature(
                            t,
                            c,
                            |p: Permanent<nat>|
                                Permanent {
                                    damage: p.damage + n,
                                    touched: p.touched || (n > 0 && deathly),
                                    ..p
                                },
                        );
                        assert(u.a.battlefield =~= after.a.battlefield);
                        assert(u.b.battlefield =~= after.b.battlefield);
                        assert(u == after);
                    } else {
                        assert(after.a.battlefield =~= t.a.battlefield);
                        assert(after.b.battlefield =~= t.b.battlefield);
                        assert(after == t);
                    }
                },
            }
        },
        Effect::Grant(g) => {
            if let Target::Creature(c) = target {
                lemma_one(s, Event::Granting(c, g));
            }
        },
        Effect::Pump(p, t) => {
            if let Target::Creature(c) = target {
                lemma_one(s, Event::Pumped(c, p, t));
            }
        },
        Effect::Destroy(..) => {
            if let Target::Creature(c) = target {
                let side = if on_field(s.a.battlefield, c) {
                    Side::A
                } else {
                    Side::B
                };
                let field = s.player(side).battlefield;
                lemma_find(field, c);
                let q = field[find(field, c)];
                lemma_one(s, Event::Destroyed(side, c, q.card));
            }
        },
        Effect::AddMana(_) => {},
    }
}

// Spec: LOG-1, each effect's events, in the order of the list.
// Why: they follow the effects one at a time.
pub proof fn lemma_effects(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    requires
        formed(s),
    ensures
        replay(s, effect_events(s, item, effects)) == Some(
            Step::Next(run_effects(s, item, effects)),
        ),
        quiet(effect_events(s, item, effects)),
    decreases effects.len(),
{
    if effects.len() > 0 {
        let less = effects.drop_last();
        let last = effects.last();
        lemma_effects(s, item, less);
        lemma_run_formed(s, item, less);
        let t = run_effects(s, item, less);
        lemma_then(s, effect_events(s, item, less), act_events(t, item, last), t);
        assert(quiet(act_events(t, item, last)));
        match last {
            Effect::AddMana(mana) => {
                lemma_one(t, Event::ManaAdded(item.controller, mana));
            },
            _ => {
                if let Some(target) = item.target {
                    if still_there(t, target) {
                        lemma_parts(t);
                        lemma_affect(t, item, last, target);
                    }
                }
            },
        }
    }
}

/// `s` with who has priority taken from `t`.
pub open spec fn held_by(s: State, t: State) -> State {
    State { priority: t.priority, passed: t.passed, ..s }
}

// Spec: LOG-1, applying the events gives each state and the winner.
// Why: who has priority changes nothing one effect does.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_act_whoever(s: State, t: State, item: StackItem<nat>, effect: Effect)
    ensures
        act(held_by(s, t), item, effect) == held_by(act(s, item, effect), t),
{
    let u = held_by(s, t);
    match effect {
        Effect::AddMana(mana) => {},
        _ => {
            if let Some(target) = item.target {
                assert(still_there(u, target) == still_there(s, target));
                if still_there(s, target) {
                    assert(source_has(u, item, Grant::Lifelink) == source_has(
                        s,
                        item,
                        Grant::Lifelink,
                    ));
                    assert(source_has(u, item, Grant::Deathtouch) == source_has(
                        s,
                        item,
                        Grant::Deathtouch,
                    ));
                    let x = affect(u, item, effect, target);
                    let y = held_by(affect(s, item, effect, target), t);
                    assert(x.a.battlefield =~= y.a.battlefield);
                    assert(x.b.battlefield =~= y.b.battlefield);
                    assert(x.a.graveyard =~= y.a.graveyard);
                    assert(x.b.graveyard =~= y.b.graveyard);
                    assert(x == y);
                }
            }
        },
    }
}

// Spec: LOG-1, applying the events gives each state and the winner.
// Why: nor does it change what a list of them does.
pub proof fn lemma_effects_whoever(
    s: State,
    t: State,
    item: StackItem<nat>,
    effects: Seq<Effect>,
)
    ensures
        run_effects(held_by(s, t), item, effects) == held_by(run_effects(s, item, effects), t),
    decreases effects.len(),
{
    reveal_with_fuel(run_effects, 1);
    if effects.len() > 0 {
        lemma_effects_whoever(s, t, item, effects.drop_last());
        lemma_act_whoever(run_effects(s, item, effects.drop_last()), t, item, effects.last());
    }
}

// Spec: LOG-1.1, a resolution.
// Why: what resolves is remembered to the end of it.
pub proof fn lemma_resolves_kept(s: State, u: State, r: Memory, middle: Seq<Event>)
    requires
        formed(u),
        s.stack.len() > 0,
        r.resolving == Some(s.stack.last()),
        u == (State { stack: s.stack.drop_last(), ..s }),
        ({
            let item = s.stack.last();
            let effects = effects_of_item(s.cards, item);
            middle == if creature_spell(s.cards, item) {
                seq![Event::Entering(item.controller, item.card, s.next)]
            } else {
                (if mana_only(effects) || has_legal_target(u, item) {
                    effect_events(u, item, effects)
                } else {
                    seq![Event::IllegalTarget]
                }) + (if item.ability is None {
                    seq![Event::PutInGraveyard(item.controller, item.card)]
                } else {
                    Seq::empty()
                })
            }
        }),
    ensures
        check(u, r, middle),
        recall(u, r, middle) == r,
{
    let item = s.stack.last();
    let effects = effects_of_item(s.cards, item);
    if creature_spell(s.cards, item) {
        lemma_check_one(u, r, Event::Entering(item.controller, item.card, s.next));
    } else {
        let runs = mana_only(effects) || has_legal_target(u, item);
        let done: Seq<Event> = if runs {
            effect_events(u, item, effects)
        } else {
            seq![Event::IllegalTarget]
        };
        let w = if runs {
            run_effects(u, item, effects)
        } else {
            u
        };
        if runs {
            lemma_effects(u, item, effects);
            lemma_effects_plain(u, item, effects);
        } else {
            lemma_one(u, Event::IllegalTarget);
        }
        assert forall|k: int, t: State| 0 <= k < done.len() implies #[trigger] fits(t, r, done[k])
            && note(r, t, done[k]) == r by {
            if runs {
                assert(free(effect_events(u, item, effects)[k]) || done[k] is ManaAdded
                    || done[k] is LifeGained);
            }
        }
        lemma_check_steady(u, r, done);
        if item.ability is None {
            let last = Event::PutInGraveyard(item.controller, item.card);
            lemma_check_one(w, r, last);
            lemma_check_then(u, r, done, seq![last], w);
            assert(middle =~= done + seq![last]);
        } else {
            assert(middle =~= done);
        }
    }
}

// Spec: LOG-1, second pass, stack not empty: `resolve`, then `enter`, or each
// effect's events or `illegal_target`, then for an instant `graveyard`.
// Why: those events are the resolution.
#[verifier::spinoff_prover]
#[verifier::rlimit(90)]
pub proof fn lemma_resolution(s: State) -> (r: (Seq<Event>, State))
    requires
        formed(s),
        s.stack.len() > 0,
        formed(resolve(s)),
    ensures
        ({
            let (middle, v) = r;
            let item = s.stack.last();
            let u = State { stack: s.stack.drop_last(), ..s };
            let effects = effects_of_item(s.cards, item);
            let said = seq![Event::Resolving] + middle;
            &&& replay(s, seq![Event::Resolving]) == Some(Step::Next(u))
            &&& replay(s, said) == Some(Step::Next(v))
            &&& fair(s, said)
            &&& v == (State { priority: v.priority, passed: v.passed, ..resolve(s) })
            &&& v.active == s.active
            &&& resolve(s).priority == Some(s.active)
            &&& !resolve(s).passed
            &&& apart(resolve(s))
            &&& resolve_events(s) == said + grant_events(resolve(s), s.active, false)
            &&& middle == if creature_spell(s.cards, item) {
                seq![Event::Entering(item.controller, item.card, s.next)]
            } else {
                (if mana_only(effects) || has_legal_target(u, item) {
                    effect_events(u, item, effects)
                } else {
                    seq![Event::IllegalTarget]
                }) + (if item.ability is None {
                    seq![Event::PutInGraveyard(item.controller, item.card)]
                } else {
                    Seq::empty()
                })
            }
        }),
{
    let item = s.stack.last();
    let u = State { stack: s.stack.drop_last(), ..s };
    let popped = give(u, s.active);
    let effects = effects_of_item(s.cards, item);
    let first = seq![Event::Resolving];
    lemma_one(s, Event::Resolving);
    let (middle, v) = if creature_spell(s.cards, item) {
        let e = Event::Entering(item.controller, item.card, s.next);
        lemma_one(u, e);
        (seq![e], arrive(u, item.controller, item.card))
    } else {
        assert(has_legal_target(u, item) == has_legal_target(popped, item)) by {
            if let Some(target) = item.target {
                assert(legal_aim(u, item.controller, effects, target) == legal_aim(
                    popped,
                    item.controller,
                    effects,
                    target,
                )) by {
                    assert forall|j: int|
                        0 <= j < effects.len() implies #[trigger] targetable(
                        u,
                        item.controller,
                        effects[j],
                        target,
                    ) == targetable(popped, item.controller, effects[j], target) by {}
                }
            }
        }
        let runs = mana_only(effects) || has_legal_target(u, item);
        let done: Seq<Event> = if runs {
            effect_events(u, item, effects)
        } else {
            seq![Event::IllegalTarget]
        };
        let w = if runs {
            run_effects(u, item, effects)
        } else {
            u
        };
        assert(formed(u));
        assert(replay(u, done) == Some(Step::Next(w))) by {
            if runs {
                lemma_effects(u, item, effects);
            } else {
                lemma_one(u, Event::IllegalTarget);
            }
        }
        let last: Seq<Event> = if item.ability is None {
            seq![Event::PutInGraveyard(item.controller, item.card)]
        } else {
            Seq::empty()
        };
        assert(replay(w, last) == Some(Step::Next(spent(w, item)))) by {
            if item.ability is None {
                lemma_one(w, Event::PutInGraveyard(item.controller, item.card));
            }
        }
        lemma_then(u, done, last, w);
        lemma_effects_whoever(u, popped, item, effects);
        assert(held_by(u, popped) == popped);
        (done + last, spent(w, item))
    };
    lemma_then(s, first, middle, u);
    assert(quiet(middle)) by {
        if !creature_spell(s.cards, item) && (mana_only(effects) || has_legal_target(u, item)) {
            lemma_effects(u, item, effects);
        }
    }
    assert(quiet(first + middle));
    lemma_quiet(s, first + middle);
    lemma_parts(resolve(s));
    assert(v == (State { priority: v.priority, passed: v.passed, ..resolve(s) }));
    lemma_run_in_step(popped, item, effects);
    assert(resolve_events(s) =~= first + middle + grant_events(resolve(s), s.active, false));
    (middle, v)
}

// Spec: LOG-1, the same, with the priority after it.
// Why: those events and the priority are the move.
pub proof fn lemma_resolves(s: State, m: Memory)
    requires
        formed(s),
        s.stack.len() > 0,
        formed(resolve(s)),
    ensures
        replay(s, resolve_events(s)) == Some(settle(resolve(s))),
        fair(s, resolve_events(s)),
        settles(s, m, resolve_events(s)),
{
    hide(check);
    hide(recall);
    let (middle, v) = lemma_resolution(s);
    let u = State { stack: s.stack.drop_last(), ..s };
    let first = seq![Event::Resolving];
    let r = note(m, s, Event::Resolving);
    assert(r.resolving == Some(s.stack.last()));
    lemma_parts(resolve(s));
    lemma_then_grant(s, first + middle, v, resolve(s), m);
    lemma_check_one(s, m, Event::Resolving);
    lemma_resolves_kept(s, u, r, middle);
    lemma_check_then(s, m, first, middle, u);
}

// ---- Combat damage. ----

/// What one event deals to `to`.
pub open spec fn hurts(e: Event, to: Target<nat>) -> nat {
    match e {
        Event::Damaged(_, at, amount, _) if at == to => amount,
        _ => 0,
    }
}

/// All the damage a list of events deals to `to`.
pub open spec fn sum_to(events: Seq<Event>, to: Target<nat>) -> nat
    decreases events.len(),
{
    if events.len() == 0 {
        0
    } else {
        hurts(events[0], to) + sum_to(events.drop_first(), to)
    }
}

pub open spec fn fatal(e: Event, number: nat) -> bool {
    e matches Event::Damaged(_, Target::Creature(n), amount, true) && n == number && amount > 0
}

/// Whether one of them is damage with deathtouch to the creature.
pub open spec fn deadly_to(events: Seq<Event>, number: nat) -> bool {
    exists|i: int| 0 <= i < events.len() && fatal(#[trigger] events[i], number)
}

pub open spec fn wounded(cards: Seq<Face>, p: Player, side: Side, events: Seq<Event>) -> Player {
    Player {
        life: less_by(p.life, sum_to(events, Target::Player(side))),
        battlefield: p.battlefield.map_values(
            |q: Permanent<nat>|
                Permanent {
                    damage: q.damage + sum_to(events, Target::Creature(q.number)),
                    touched: q.touched || deadly_to(events, q.number),
                    ..q
                },
        ),
        ..p
    }
}

/// Damage to a player, or to a creature on a battlefield.
pub open spec fn lands(s: State, e: Event) -> bool {
    e matches Event::Damaged(_, to, _, _) && (to matches Target::Creature(n) ==> on_field(
        s.a.battlefield,
        n,
    ) || on_field(s.b.battlefield, n))
}

// Spec: LOG-1, combat damage.
// Why: a creature is found where its number is.
pub proof fn lemma_in_place(field: Seq<Permanent<nat>>, i: int)
    requires
        apart_on(field),
        0 <= i < field.len(),
    ensures
        find(field, field[i].number) == i,
        on_field(field, field[i].number),
{
    let n = field[i].number;
    lemma_find(field, n);
    let k = find(field, n);
    if k < i {
        assert(field[k].number != field[i].number);
    }
}

// Spec: LOG-1, `damage`: a player loses life, to no less than 0, or damage is
// marked.
// Why: one hit does that to the one it names and nothing to the others.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_one_hit(s: State, e: Event) -> (t: State)
    requires
        apart(s),
        lands(s, e),
    ensures
        record(s, e) == Some(Step::Next(t)),
        t == (State {
            a: wounded(s.cards, s.a, Side::A, seq![e]),
            b: wounded(s.cards, s.b, Side::B, seq![e]),
            ..s
        }),
{
    let one = seq![e];
    assert(one.drop_first() =~= Seq::<Event>::empty());
    reveal_with_fuel(sum_to, 2);
    assert forall|to: Target<nat>| #[trigger] sum_to(one, to) == hurts(e, to) by {}
    assert forall|n: nat| #[trigger] deadly_to(one, n) == fatal(e, n) by {
        assert(one[0] == e);
    }
    lemma_apart_on(s, Side::A);
    lemma_apart_on(s, Side::B);
    let t = match record(s, e) {
        Some(Step::Next(t)) => t,
        _ => s,
    };
    let a = wounded(s.cards, s.a, Side::A, one);
    let b = wounded(s.cards, s.b, Side::B, one);
    match e {
        Event::Damaged(_, Target::Player(side), amount, _) => {
            assert(a.battlefield =~= s.a.battlefield);
            assert(b.battlefield =~= s.b.battlefield);
        },
        Event::Damaged(_, Target::Creature(n), amount, deathtouch) => {
            lemma_find(s.a.battlefield, n);
            lemma_find(s.b.battlefield, n);
            if on_field(s.a.battlefield, n) {
                let i = find(s.a.battlefield, n);
                lemma_one_side(s, Side::A, i);
                assert(t.a.battlefield =~= a.battlefield);
                assert(b.battlefield =~= s.b.battlefield);
            } else {
                let i = find(s.b.battlefield, n);
                assert(t.b.battlefield =~= b.battlefield);
                assert(a.battlefield =~= s.a.battlefield) by {
                    assert forall|k: int| 0 <= k < s.a.battlefield.len() implies (
                    #[trigger] s.a.battlefield[k]).number != n by {
                        lemma_in_place(s.a.battlefield, k);
                    }
                }
            }
        },
        _ => {},
    }
    assert(t.a == a);
    assert(t.b == b);
    t
}

// Spec: LOG-1, combat damage.
// Why: a number on one side is on no other place.
pub proof fn lemma_one_side(s: State, side: Side, i: int)
    requires
        apart(s),
        0 <= i < s.player(side).battlefield.len(),
    ensures
        forall|k: int|
            0 <= k < s.player(side.spec_other()).battlefield.len() ==> (
            #[trigger] s.player(side.spec_other()).battlefield[k]).number != s.player(
                side,
            ).battlefield[i].number,
        forall|k: int|
            0 <= k < s.player(side).battlefield.len() && k != i ==> (#[trigger] s.player(
                side,
            ).battlefield[k]).number != s.player(side).battlefield[i].number,
{
    let mine = s.player(side).battlefield;
    let theirs = s.player(side.spec_other()).battlefield;
    assert forall|k: int| 0 <= k < theirs.len() implies (#[trigger] theirs[k]).number
        != mine[i].number by {
        assert(numbers(mine)[i] == mine[i].number && numbers(theirs)[k] == theirs[k].number);
    }
    assert forall|k: int| 0 <= k < mine.len() && k != i implies (#[trigger] mine[k]).number
        != mine[i].number by {
        assert(numbers(mine)[i] == mine[i].number && numbers(mine)[k] == mine[k].number);
    }
}

// Spec: LOG-1, combat damage: each attacker, then each blocker.
// Why: hits add up, whatever their order.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_hits(s: State, events: Seq<Event>)
    requires
        apart(s),
        forall|i: int| 0 <= i < events.len() ==> lands(s, #[trigger] events[i]),
    ensures
        replay(s, events) == Some(
            Step::Next(
                State {
                    a: wounded(s.cards, s.a, Side::A, events),
                    b: wounded(s.cards, s.b, Side::B, events),
                    ..s
                },
            ),
        ),
    decreases events.len(),
{
    let whole = State {
        a: wounded(s.cards, s.a, Side::A, events),
        b: wounded(s.cards, s.b, Side::B, events),
        ..s
    };
    if events.len() == 0 {
        assert(whole.a.battlefield =~= s.a.battlefield);
        assert(whole.b.battlefield =~= s.b.battlefield);
        assert(whole == s);
    } else {
        let e = events[0];
        let rest = events.drop_first();
        let t = lemma_one_hit(s, e);
        assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
        assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
        assert forall|i: int| 0 <= i < rest.len() implies lands(t, #[trigger] rest[i]) by {
            assert(rest[i] == events[i + 1]);
            if let Event::Damaged(_, Target::Creature(n), _, _) = rest[i] {
                lemma_same_places(s.a.battlefield, t.a.battlefield, n);
                lemma_same_places(s.b.battlefield, t.b.battlefield, n);
            }
        }
        lemma_hits(t, rest);
        assert(events =~= seq![e] + rest);
        lemma_one(s, e);
        lemma_then(s, seq![e], rest, t);
        let after = State {
            a: wounded(t.cards, t.a, Side::A, rest),
            b: wounded(t.cards, t.b, Side::B, rest),
            ..t
        };
        lemma_wounds_add(s.cards, s.a, Side::A, e, rest);
        lemma_wounds_add(s.cards, s.b, Side::B, e, rest);
        assert(after == whole);
    }
}

// Spec: LOG-1, combat damage.
// Why: marking damage moves nobody.
pub proof fn lemma_same_places(f: Seq<Permanent<nat>>, g: Seq<Permanent<nat>>, number: nat)
    requires
        numbers(f) =~= numbers(g),
    ensures
        find(f, number) == find(g, number),
        f.len() == g.len(),
    decreases f.len(),
{
    assert(numbers(f).len() == numbers(g).len());
    if f.len() > 0 {
        assert(numbers(f)[0] == numbers(g)[0]);
        assert(numbers(f.drop_first()) =~= numbers(g.drop_first())) by {
            assert forall|i: int| 0 <= i < f.len() - 1 implies numbers(f.drop_first())[i]
                == numbers(g.drop_first())[i] by {
                assert(numbers(f)[i + 1] == numbers(g)[i + 1]);
            }
        }
        lemma_same_places(f.drop_first(), g.drop_first(), number);
    }
}

// Spec: LOG-1, combat damage.
// Why: one hit and then the rest are all of them.
pub proof fn lemma_wounds_add(
    cards: Seq<Face>,
    p: Player,
    side: Side,
    e: Event,
    rest: Seq<Event>,
)
    ensures
        wounded(cards, wounded(cards, p, side, seq![e]), side, rest) == wounded(
            cards,
            p,
            side,
            seq![e] + rest,
        ),
{
    let one = seq![e];
    let all = one + rest;
    assert forall|to: Target<nat>| #[trigger] sum_to(all, to) == sum_to(one, to) + sum_to(
        rest,
        to,
    ) by {
        lemma_sum_add(one, rest, to);
    }
    assert forall|n: nat| #[trigger] deadly_to(all, n) == (deadly_to(one, n) || deadly_to(
        rest,
        n,
    )) by {
        lemma_deadly_add(one, rest, n);
    }
    let x = wounded(cards, wounded(cards, p, side, one), side, rest);
    let y = wounded(cards, p, side, all);
    assert(x.battlefield =~= y.battlefield);
}

// Spec: LOG-1, combat damage.
// Why: the damage of two lists is the damage of each.
pub proof fn lemma_sum_add(x: Seq<Event>, y: Seq<Event>, to: Target<nat>)
    ensures
        sum_to(x + y, to) == sum_to(x, to) + sum_to(y, to),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + y =~= y);
    } else {
        assert((x + y)[0] == x[0]);
        assert((x + y).drop_first() =~= x.drop_first() + y);
        lemma_sum_add(x.drop_first(), y, to);
    }
}

// Spec: LOG-1, combat damage.
// Why: so is whether any was with deathtouch.
pub proof fn lemma_deadly_add(x: Seq<Event>, y: Seq<Event>, n: nat)
    ensures
        deadly_to(x + y, n) == (deadly_to(x, n) || deadly_to(y, n)),
{
    let all = x + y;
    if deadly_to(x, n) {
        let i = choose|i: int| 0 <= i < x.len() && fatal(#[trigger] x[i], n);
        assert(all[i] == x[i]);
    }
    if deadly_to(y, n) {
        let i = choose|i: int| 0 <= i < y.len() && fatal(#[trigger] y[i], n);
        assert(all[x.len() + i] == y[i]);
    }
    if deadly_to(all, n) {
        let i = choose|i: int| 0 <= i < all.len() && fatal(#[trigger] all[i], n);
        if i < x.len() {
            assert(x[i] == all[i]);
        } else {
            assert(y[i - x.len()] == all[i]);
        }
    }
}

// ---- Sums over many lists. ----

// Spec: LOG-1, combat damage.
// Why: a total may be taken from the front.
pub proof fn lemma_total_front(v: Seq<nat>)
    requires
        v.len() > 0,
    ensures
        total(v) == v[0] + total(v.drop_first()),
    decreases v.len(),
{
    if v.len() == 1 {
        assert(v.drop_last() =~= Seq::<nat>::empty());
        assert(v.drop_first() =~= Seq::<nat>::empty());
        reveal_with_fuel(total, 2);
    } else {
        lemma_total_front(v.drop_last());
        assert(v.drop_last().drop_first() =~= v.drop_first().drop_last());
    }
}

// Spec: LOG-1, combat damage.
// Why: one nonzero part is the whole.
pub proof fn lemma_total_only(v: Seq<nat>, k: int)
    requires
        forall|i: int| 0 <= i < v.len() && i != k ==> #[trigger] v[i] == 0,
    ensures
        total(v) == if 0 <= k < v.len() {
            v[k]
        } else {
            0
        },
    decreases v.len(),
{
    if v.len() > 0 {
        let less = v.drop_last();
        assert forall|i: int| 0 <= i < less.len() && i != k implies #[trigger] less[i] == 0 by {
            assert(less[i] == v[i]);
        }
        lemma_total_only(less, k);
    }
}

// Spec: LOG-1, combat damage.
// Why: each one's hits add up to the hits of all.
pub proof fn lemma_sum_flat(lists: Seq<Seq<Event>>, to: Target<nat>, each: Seq<nat>)
    requires
        each.len() == lists.len(),
        forall|i: int| 0 <= i < lists.len() ==> #[trigger] each[i] == sum_to(lists[i], to),
    ensures
        sum_to(lists.flatten(), to) == total(each),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        let tail = each.drop_first();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] tail[i] == sum_to(
            rest[i],
            to,
        ) by {
            assert(tail[i] == each[i + 1] && rest[i] == lists[i + 1]);
        }
        lemma_sum_flat(rest, to, tail);
        lemma_sum_add(lists[0], rest.flatten(), to);
        lemma_total_front(each);
    }
}

// Spec: LOG-1, combat damage.
// Why: a hit of all is a hit of one.
pub proof fn lemma_deadly_flat(lists: Seq<Seq<Event>>, n: nat)
    ensures
        deadly_to(lists.flatten(), n) == exists|i: int|
            0 <= i < lists.len() && deadly_to(#[trigger] lists[i], n),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        lemma_deadly_flat(rest, n);
        lemma_deadly_add(lists[0], rest.flatten(), n);
        if exists|i: int| 0 <= i < rest.len() && deadly_to(#[trigger] rest[i], n) {
            let i = choose|i: int| 0 <= i < rest.len() && deadly_to(#[trigger] rest[i], n);
            assert(rest[i] == lists[i + 1]);
        }
        if exists|i: int| 0 <= i < lists.len() && deadly_to(#[trigger] lists[i], n) {
            let i = choose|i: int| 0 <= i < lists.len() && deadly_to(#[trigger] lists[i], n);
            if i > 0 {
                assert(rest[i - 1] == lists[i]);
            }
        }
    }
}

// Spec: LOG-1, combat damage.
// Why: a total over those that match counts nothing for the others.
pub proof fn lemma_total_filtered<A>(
    v: Seq<A>,
    holds: spec_fn(A) -> bool,
    f: spec_fn(A) -> nat,
    g: spec_fn(A) -> nat,
)
    requires
        forall|x: A| #[trigger]
            g(x) == if holds(x) {
                f(x)
            } else {
                0
            },
    ensures
        total(v.filter(holds).map_values(f)) == total(v.map_values(g)),
    decreases v.len(),
{
    reveal(Seq::filter);
    if v.len() > 0 {
        let less = v.drop_last();
        lemma_total_filtered(less, holds, f, g);
        assert(v.map_values(g).drop_last() =~= less.map_values(g));
        if holds(v.last()) {
            assert(v.filter(holds).map_values(f).drop_last() =~= less.filter(holds).map_values(f));
        }
    }
}

// ---- A damage step. ----

// Spec: LOG-1, combat damage.
// Why: what holds of every event of every list holds of them all in turn.
pub proof fn lemma_flat_all(lists: Seq<Seq<Event>>, holds: spec_fn(Event) -> bool)
    requires
        forall|i: int, j: int|
            0 <= i < lists.len() && 0 <= j < lists[i].len() ==> holds(#[trigger] lists[i][j]),
    ensures
        forall|k: int| 0 <= k < lists.flatten().len() ==> holds(#[trigger] lists.flatten()[k]),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        assert forall|i: int, j: int|
            0 <= i < rest.len() && 0 <= j < rest[i].len() implies holds(#[trigger] rest[i][j]) by {
            assert(rest[i] == lists[i + 1]);
        }
        lemma_flat_all(rest, holds);
        let all = lists.flatten();
        assert forall|k: int| 0 <= k < all.len() implies holds(#[trigger] all[k]) by {
            if k < lists[0].len() {
                assert(all[k] == lists[0][k]);
            } else {
                assert(all[k] == rest.flatten()[k - lists[0].len()]);
            }
        }
    }
}

// Spec: LOG-1, no `damage` of 0.
// Why: what is dealt is the amount, to the one it is dealt to.
pub proof fn lemma_dealt_to(source: Source, at: Target<nat>, amount: nat, deathtouch: bool)
    ensures
        forall|to: Target<nat>| #[trigger]
            sum_to(dealt(source, at, amount, deathtouch), to) == if at == to {
                amount
            } else {
                0
            },
        forall|n: nat| #[trigger]
            deadly_to(dealt(source, at, amount, deathtouch), n) == (at == Target::Creature(n)
                && amount > 0 && deathtouch),
{
    let list = dealt(source, at, amount, deathtouch);
    if amount > 0 {
        assert(list.drop_first() =~= Seq::<Event>::empty());
        reveal_with_fuel(sum_to, 2);
        assert forall|n: nat| #[trigger]
            deadly_to(list, n) == (at == Target::Creature(n) && deathtouch) by {
            assert(list[0] == Event::Damaged(source, at, amount, deathtouch));
        }
    }
}

/// What `p`, if attacking, deals its blocker `q`, if that is `to`.
pub open spec fn to_blocker(s: State, p: Permanent<nat>, to: Target<nat>) -> spec_fn(
    Permanent<nat>,
) -> nat {
    |q: Permanent<nat>|
        if blocks(q, p.number) && to == Target::Creature(q.number) {
            dealt_to(
                s.phase,
                s.cards,
                s.player(s.active).battlefield,
                s.player(s.active.spec_other()).battlefield,
                q,
            )
        } else {
            0
        }
}

// Spec: LOG-1, each attacker, to the player or to its blockers.
// Why: its events are its hits.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_attacker(s: State, p: Permanent<nat>, to: Target<nat>)
    ensures
        sum_to(attacker_events(s, p), to) == if p.combat is Attacking {
            total(s.player(s.active.spec_other()).battlefield.map_values(to_blocker(s, p, to))) + (
            if to == Target::<nat>::Player(s.active.spec_other()) {
                player_damage(s, p)
            } else {
                0
            })
        } else {
            0
        },
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    if p.combat is Attacking {
        let by = blockers(blocking, p.number);
        let one = |q: Permanent<nat>|
            dealt(
                Source::Permanent(p.number),
                Target::Creature(q.number),
                dealt_to(s.phase, s.cards, attackers, blocking, q),
                has_deathtouch(s.cards, p),
            );
        let lists = by.map_values(one);
        let amount = |q: Permanent<nat>|
            if to == Target::Creature(q.number) {
                dealt_to(s.phase, s.cards, attackers, blocking, q)
            } else {
                0
            };
        let each = by.map_values(amount);
        assert forall|i: int| 0 <= i < lists.len() implies #[trigger] each[i] == sum_to(
            lists[i],
            to,
        ) by {
            let q = by[i];
            lemma_dealt_to(
                Source::Permanent(p.number),
                Target::Creature(q.number),
                dealt_to(s.phase, s.cards, attackers, blocking, q),
                has_deathtouch(s.cards, p),
            );
        }
        lemma_sum_flat(lists, to, each);
        lemma_total_filtered(
            blocking,
            |q: Permanent<nat>| blocks(q, p.number),
            amount,
            to_blocker(s, p, to),
        );
        assert(by =~= blocking.filter(|q: Permanent<nat>| blocks(q, p.number)));
        let last = dealt(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        lemma_dealt_to(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        lemma_sum_add(lists.flatten(), last, to);
        assert(attacker_events(s, p) =~= lists.flatten() + last);
    }
}

// Spec: LOG-1, combat damage.
// Why: an attacker's damage is marked with deathtouch when it has it.
pub proof fn lemma_attacker_deadly(s: State, p: Permanent<nat>, n: nat)
    ensures
        deadly_to(attacker_events(s, p), n) == (p.combat is Attacking && has_deathtouch(s.cards, p)
            && exists|j: int|
            0 <= j < s.player(s.active.spec_other()).battlefield.len() && {
                let q = #[trigger] s.player(s.active.spec_other()).battlefield[j];
                blocks(q, p.number) && q.number == n && dealt_to(
                    s.phase,
                    s.cards,
                    s.player(s.active).battlefield,
                    s.player(s.active.spec_other()).battlefield,
                    q,
                ) > 0
            }),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    if p.combat is Attacking {
        let holds = |q: Permanent<nat>| blocks(q, p.number);
        let by = blocking.filter(holds);
        assert(by =~= blockers(blocking, p.number));
        let amount = |q: Permanent<nat>| dealt_to(s.phase, s.cards, attackers, blocking, q);
        let one = |q: Permanent<nat>|
            dealt(
                Source::Permanent(p.number),
                Target::Creature(q.number),
                dealt_to(s.phase, s.cards, attackers, blocking, q),
                has_deathtouch(s.cards, p),
            );
        let lists = by.map_values(one);
        let last = dealt(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        assert(attacker_events(s, p) =~= lists.flatten() + last);
        lemma_dealt_to(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        lemma_deadly_add(lists.flatten(), last, n);
        lemma_deadly_flat(lists, n);
        assert forall|i: int| 0 <= i < by.len() implies #[trigger] deadly_to(lists[i], n) == (
        by[i].number == n && amount(by[i]) > 0 && has_deathtouch(s.cards, p)) by {
            lemma_dealt_to(
                Source::Permanent(p.number),
                Target::Creature(by[i].number),
                amount(by[i]),
                has_deathtouch(s.cards, p),
            );
        }
        if deadly_to(lists.flatten(), n) {
            let i = choose|i: int| 0 <= i < lists.len() && deadly_to(#[trigger] lists[i], n);
            blocking.lemma_filter_contains_rev(holds, by[i]);
            assert(by.contains(by[i]));
            let j = choose|j: int| 0 <= j < blocking.len() && blocking[j] == by[i];
            assert(blocks(blocking[j], p.number));
        }
        if has_deathtouch(s.cards, p) && exists|j: int|
            0 <= j < blocking.len() && {
                let q = #[trigger] blocking[j];
                blocks(q, p.number) && q.number == n && amount(q) > 0
            } {
            let j = choose|j: int|
                0 <= j < blocking.len() && {
                    let q = #[trigger] blocking[j];
                    blocks(q, p.number) && q.number == n && amount(q) > 0
                };
            blocking.lemma_filter_contains(holds, j);
            let i = choose|i: int| 0 <= i < by.len() && by[i] == blocking[j];
            assert(deadly_to(lists[i], n));
        }
    }
}

// Spec: LOG-1, combat damage: then each blocker.
// Why: a blocker's events are its one hit.
pub proof fn lemma_blocker(s: State, q: Permanent<nat>)
    ensures
        forall|to: Target<nat>| #[trigger]
            sum_to(blocker_events(s, q), to) == if hits_back(s, q) && to == Target::Creature(
                q.combat->Blocking_attacker,
            ) {
                combat_power(s.cards, q, s.phase)
            } else {
                0
            },
        forall|n: nat| #[trigger]
            deadly_to(blocker_events(s, q), n) == (hits_back(s, q) && q.combat->Blocking_attacker
                == n && combat_power(s.cards, q, s.phase) > 0 && has_deathtouch(s.cards, q)),
{
    if hits_back(s, q) {
        lemma_dealt_to(
            Source::Permanent(q.number),
            Target::Creature(q.combat->Blocking_attacker),
            combat_power(s.cards, q, s.phase),
            has_deathtouch(s.cards, q),
        );
    }
}

/// Whether `q` blocks a creature that is still there attacking.
pub open spec fn hits_back(s: State, q: Permanent<nat>) -> bool {
    let attackers = s.player(s.active).battlefield;
    q.combat matches Combat::Blocking { attacker, .. } && find(attackers, attacker)
        < attackers.len() && attackers[find(attackers, attacker)].combat is Attacking
}

// Spec: LOG-1, combat damage.
// Why: every hit is on a player or a creature there is.
pub proof fn lemma_strikes_land(s: State, v: State)
    requires
        apart(s),
        numbers(v.a.battlefield) =~= numbers(s.a.battlefield),
        numbers(v.b.battlefield) =~= numbers(s.b.battlefield),
    ensures
        forall|k: int|
            0 <= k < attacker_lists(s).flatten().len() ==> lands(
                v,
                #[trigger] attacker_lists(s).flatten()[k],
            ),
        forall|k: int|
            0 <= k < blocker_lists(s).flatten().len() ==> lands(
                v,
                #[trigger] blocker_lists(s).flatten()[k],
            ),
{
    let side = s.active;
    let attackers = s.player(side).battlefield;
    let blocking = s.player(side.spec_other()).battlefield;
    lemma_apart_on(s, side);
    lemma_apart_on(s, side.spec_other());
    assert forall|n: nat|
        on_field(attackers, n) || on_field(blocking, n) implies #[trigger] there(v, n) by {
        lemma_same_places(s.a.battlefield, v.a.battlefield, n);
        lemma_same_places(s.b.battlefield, v.b.battlefield, n);
    }
    let mine = attacker_lists(s);
    assert forall|i: int, j: int|
        0 <= i < mine.len() && 0 <= j < mine[i].len() implies lands(v, #[trigger] mine[i][j]) by {
        let p = attackers[i];
        lemma_attacker_lands(s, v, p);
    }
    lemma_flat_all(mine, |e: Event| lands(v, e));
    let theirs = blocker_lists(s);
    assert forall|i: int, j: int|
        0 <= i < theirs.len() && 0 <= j < theirs[i].len() implies lands(
        v,
        #[trigger] theirs[i][j],
    ) by {
        let q = blocking[i];
        if hits_back(s, q) {
            let n = q.combat->Blocking_attacker;
            lemma_find(attackers, n);
            assert(on_field(attackers, n));
            assert(there(v, n));
        }
    }
    lemma_flat_all(theirs, |e: Event| lands(v, e));
}

pub open spec fn there(s: State, n: nat) -> bool {
    on_field(s.a.battlefield, n) || on_field(s.b.battlefield, n)
}

// Spec: LOG-1, combat damage.
// Why: an attacker hits its blockers and the player.
pub proof fn lemma_attacker_lands(s: State, v: State, p: Permanent<nat>)
    requires
        apart_on(s.player(s.active.spec_other()).battlefield),
        forall|n: nat|
            on_field(s.player(s.active.spec_other()).battlefield, n) ==> #[trigger] there(v, n),
    ensures
        forall|j: int|
            0 <= j < attacker_events(s, p).len() ==> lands(v, #[trigger] attacker_events(s, p)[j]),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    if p.combat is Attacking {
        let holds = |q: Permanent<nat>| blocks(q, p.number);
        let by = blocking.filter(holds);
        assert(by =~= blockers(blocking, p.number));
        let one = |q: Permanent<nat>|
            dealt(
                Source::Permanent(p.number),
                Target::Creature(q.number),
                dealt_to(s.phase, s.cards, attackers, blocking, q),
                has_deathtouch(s.cards, p),
            );
        let lists = by.map_values(one);
        let last = dealt(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        assert(attacker_events(s, p) =~= lists.flatten() + last);
        assert forall|i: int, j: int|
            0 <= i < lists.len() && 0 <= j < lists[i].len() implies lands(
            v,
            #[trigger] lists[i][j],
        ) by {
            blocking.lemma_filter_contains_rev(holds, by[i]);
            assert(by.contains(by[i]));
            let k = choose|k: int| 0 <= k < blocking.len() && blocking[k] == by[i];
            lemma_in_place(blocking, k);
            assert(there(v, by[i].number));
        }
        lemma_flat_all(lists, |e: Event| lands(v, e));
        let all = attacker_events(s, p);
        assert forall|j: int| 0 <= j < all.len() implies lands(v, #[trigger] all[j]) by {
            if j < lists.flatten().len() {
                assert(all[j] == lists.flatten()[j]);
            } else {
                assert(all[j] == last[j - lists.flatten().len()]);
            }
        }
    }
}

pub open spec fn attacker_lists(s: State) -> Seq<Seq<Event>> {
    s.player(s.active).battlefield.map_values(|p: Permanent<nat>| attacker_events(s, p))
}

pub open spec fn blocker_lists(s: State) -> Seq<Seq<Event>> {
    s.player(s.active.spec_other()).battlefield.map_values(
        |q: Permanent<nat>| blocker_events(s, q),
    )
}

// Spec: LOG-1, combat damage.
// Why: an attacker is dealt what its blockers have of power.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_on_attacker(s: State, i: int)
    requires
        apart(s),
        0 <= i < s.player(s.active).battlefield.len(),
    ensures
        ({
            let p = s.player(s.active).battlefield[i];
            let all = attacker_lists(s).flatten() + blocker_lists(s).flatten();
            let blocking = s.player(s.active.spec_other()).battlefield;
            &&& sum_to(all, Target::Creature(p.number)) == blocking_power(
                s.phase,
                s.cards,
                blocking,
                p,
            )
            &&& deadly_to(all, p.number) == (p.combat is Attacking && touched_by_blockers(
                s.phase,
                s.cards,
                blocking,
                p.number,
                blocking.len() as int,
            ))
        }),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    let p = attackers[i];
    let n = p.number;
    let to = Target::Creature(n);
    lemma_apart_on(s, s.active);
    lemma_in_place(attackers, i);
    lemma_one_side(s, s.active, i);
    let mine = attacker_lists(s);
    let theirs = blocker_lists(s);
    let none = Seq::new(mine.len(), |k: int| 0nat);
    assert forall|k: int| 0 <= k < mine.len() implies #[trigger] none[k] == sum_to(mine[k], to)
        && !deadly_to(mine[k], n) by {
        lemma_attacker(s, attackers[k], to);
        lemma_attacker_deadly(s, attackers[k], n);
        let zero = blocking.map_values(to_blocker(s, attackers[k], to));
        lemma_total_only(zero, -1);
    }
    lemma_sum_flat(mine, to, none);
    lemma_total_only(none, -1);
    lemma_deadly_flat(mine, n);
    assert(!deadly_to(mine.flatten(), n)) by {
        if deadly_to(mine.flatten(), n) {
            let k = choose|k: int| 0 <= k < mine.len() && deadly_to(#[trigger] mine[k], n);
            assert(none[k] == sum_to(mine[k], to));
        }
    }
    let amount = |q: Permanent<nat>|
        if p.combat is Attacking && blocks(q, n) {
            combat_power(s.cards, q, s.phase)
        } else {
            0
        };
    let each = blocking.map_values(amount);
    assert forall|k: int| 0 <= k < theirs.len() implies #[trigger] each[k] == sum_to(
        theirs[k],
        to,
    ) && deadly_to(theirs[k], n) == (p.combat is Attacking && blocks(blocking[k], n)
        && combat_power(s.cards, blocking[k], s.phase) > 0 && has_deathtouch(s.cards, blocking[k])) by {
        lemma_blocker(s, blocking[k]);
    }
    lemma_sum_flat(theirs, to, each);
    lemma_deadly_flat(theirs, n);
    lemma_sum_add(mine.flatten(), theirs.flatten(), to);
    lemma_deadly_add(mine.flatten(), theirs.flatten(), n);
    if p.combat is Attacking {
        let holds = |q: Permanent<nat>| blocks(q, n);
        let power = |q: Permanent<nat>| combat_power(s.cards, q, s.phase);
        lemma_total_filtered(blocking, holds, power, amount);
        assert(blocking.filter(holds) =~= blockers(blocking, n));
        assert(blockers(blocking, n).map_values(power) =~= blockers(blocking, n).map_values(
            |q: Permanent<nat>| combat_power(s.cards, q, s.phase),
        ));
    } else {
        lemma_total_only(each, -1);
    }
    let touched = touched_by_blockers(s.phase, s.cards, blocking, n, blocking.len() as int);
    if p.combat is Attacking && touched {
        let k = choose|j: int|
            0 <= j < blocking.len() && blocks(#[trigger] blocking[j], n) && combat_power(
                s.cards,
                blocking[j],
                s.phase,
            ) > 0 && (s.cards[blocking[j].card as int].keywords.deathtouch
                || blocking[j].granted.deathtouch);
        assert(each[k] == sum_to(theirs[k], to));
        assert(deadly_to(theirs[k], n));
    }
    if deadly_to(theirs.flatten(), n) {
        let k = choose|k: int| 0 <= k < theirs.len() && deadly_to(#[trigger] theirs[k], n);
        assert(each[k] == sum_to(theirs[k], to));
        assert(blocks(blocking[k], n));
    }
}

// Spec: LOG-1, combat damage.
// Why: a blocker is dealt what its attacker gives it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_on_blocker(s: State, j: int)
    requires
        apart(s),
        0 <= j < s.player(s.active.spec_other()).battlefield.len(),
    ensures
        ({
            let attackers = s.player(s.active).battlefield;
            let blocking = s.player(s.active.spec_other()).battlefield;
            let q = blocking[j];
            let all = attacker_lists(s).flatten() + blocker_lists(s).flatten();
            let amount = dealt_to(s.phase, s.cards, attackers, blocking, q);
            &&& sum_to(all, Target::Creature(q.number)) == amount
            &&& deadly_to(all, q.number) == (q.combat matches Combat::Blocking { attacker, .. }
                && amount > 0 && has_deathtouch(s.cards, attackers[find(attackers, attacker)]))
        }),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    let q = blocking[j];
    let n = q.number;
    let to = Target::Creature(n);
    let amount = dealt_to(s.phase, s.cards, attackers, blocking, q);
    lemma_apart_on(s, s.active);
    lemma_apart_on(s, s.active.spec_other());
    lemma_one_side(s, s.active.spec_other(), j);
    // The place of the creature it blocks, if that is there attacking.
    let at: int = if hits_back(s, q) {
        find(attackers, q.combat->Blocking_attacker)
    } else {
        -1
    };
    if hits_back(s, q) {
        lemma_find(attackers, q.combat->Blocking_attacker);
    } else if let Combat::Blocking { attacker, .. } = q.combat {
        assert(amount == 0);
    }
    let mine = attacker_lists(s);
    let theirs = blocker_lists(s);
    let each = Seq::new(
        mine.len(),
        |k: int| if k == at {
            amount
        } else {
            0nat
        },
    );
    assert forall|k: int| 0 <= k < mine.len() implies #[trigger] each[k] == sum_to(mine[k], to)
        && deadly_to(mine[k], n) == (k == at && amount > 0 && has_deathtouch(s.cards, attackers[k])) by {
        let p = attackers[k];
        lemma_attacker(s, p, to);
        lemma_attacker_deadly(s, p, n);
        let list = blocking.map_values(to_blocker(s, p, to));
        assert forall|i: int| 0 <= i < list.len() && i != j implies #[trigger] list[i] == 0 by {
            assert(blocking[i].number != n);
        }
        lemma_total_only(list, j);
        if hits_back(s, q) && blocks(q, p.number) {
            lemma_in_place(attackers, k);
        }
        if k == at {
            assert(blocks(q, p.number));
        }
        if deadly_to(mine[k], n) {
            let i = choose|i: int|
                0 <= i < blocking.len() && {
                    let r = #[trigger] blocking[i];
                    blocks(r, p.number) && r.number == n && dealt_to(
                        s.phase,
                        s.cards,
                        attackers,
                        blocking,
                        r,
                    ) > 0
                };
            assert(i == j);
        }
    }
    lemma_sum_flat(mine, to, each);
    lemma_total_only(each, at);
    lemma_deadly_flat(mine, n);
    let none = Seq::new(theirs.len(), |k: int| 0nat);
    assert forall|k: int| 0 <= k < theirs.len() implies #[trigger] none[k] == sum_to(
        theirs[k],
        to,
    ) && !deadly_to(theirs[k], n) by {
        lemma_blocker(s, blocking[k]);
        if hits_back(s, blocking[k]) {
            let m = blocking[k].combat->Blocking_attacker;
            lemma_find(attackers, m);
            lemma_one_side(s, s.active, find(attackers, m));
            assert(m != n);
        }
    }
    lemma_sum_flat(theirs, to, none);
    lemma_total_only(none, -1);
    lemma_deadly_flat(theirs, n);
    assert(!deadly_to(theirs.flatten(), n)) by {
        if deadly_to(theirs.flatten(), n) {
            let k = choose|k: int| 0 <= k < theirs.len() && deadly_to(#[trigger] theirs[k], n);
            assert(none[k] == sum_to(theirs[k], to));
        }
    }
    lemma_sum_add(mine.flatten(), theirs.flatten(), to);
    lemma_deadly_add(mine.flatten(), theirs.flatten(), n);
    if 0 <= at && amount > 0 && has_deathtouch(s.cards, attackers[at]) {
        assert(each[at] == sum_to(mine[at], to));
        assert(deadly_to(mine[at], n));
    }
    if deadly_to(mine.flatten(), n) {
        let k = choose|k: int| 0 <= k < mine.len() && deadly_to(#[trigger] mine[k], n);
        assert(each[k] == sum_to(mine[k], to));
    }
}

// Spec: LOG-1, combat damage.
// Why: a player is dealt what comes through.
pub proof fn lemma_on_player(s: State, side: Side)
    ensures
        sum_to(
            attacker_lists(s).flatten() + blocker_lists(s).flatten(),
            Target::Player(side),
        ) == if side == s.active {
            0
        } else {
            to_player(s)
        },
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    let to: Target<nat> = Target::Player(side);
    let mine = attacker_lists(s);
    let theirs = blocker_lists(s);
    let each = attackers.map_values(
        |p: Permanent<nat>| if side == s.active {
            0
        } else {
            player_damage(s, p)
        },
    );
    assert forall|k: int| 0 <= k < mine.len() implies #[trigger] each[k] == sum_to(mine[k], to) by {
        let p = attackers[k];
        lemma_attacker(s, p, to);
        let list = blocking.map_values(to_blocker(s, p, to));
        lemma_total_only(list, -1);
    }
    lemma_sum_flat(mine, to, each);
    let none = Seq::new(theirs.len(), |k: int| 0nat);
    assert forall|k: int| 0 <= k < theirs.len() implies #[trigger] none[k] == sum_to(
        theirs[k],
        to,
    ) by {
        lemma_blocker(s, blocking[k]);
    }
    lemma_sum_flat(theirs, to, none);
    lemma_total_only(none, -1);
    lemma_sum_add(mine.flatten(), theirs.flatten(), to);
    if side == s.active {
        lemma_total_only(each, -1);
    } else {
        assert(each =~= attackers.map_values(|p: Permanent<nat>| player_damage(s, p)));
    }
}

// Spec: LOG-1, combat damage.
// Why: what each permanent is dealt sums to what the rules deal it.
pub proof fn lemma_combat_wounds(s: State, x: State)
    requires
        apart(s),
        x == (State {
            a: Player {
                life: s.a.life + gain(s, Side::A),
                ..all_permanents(s.a, noted(s.cards, s.phase))
            },
            b: Player {
                life: s.b.life + gain(s, Side::B),
                ..all_permanents(s.b, noted(s.cards, s.phase))
            },
            ..s
        }),
    ensures
        ({
            let hits = attacker_lists(s).flatten() + blocker_lists(s).flatten();
            combat_damage(s) == (State {
                a: wounded(x.cards, x.a, Side::A, hits),
                b: wounded(x.cards, x.b, Side::B, hits),
                ..x
            })
        }),
{
    let side = s.active;
    let other = side.spec_other();
    let hits = attacker_lists(s).flatten() + blocker_lists(s).flatten();
    let y = State {
        a: wounded(x.cards, x.a, Side::A, hits),
        b: wounded(x.cards, x.b, Side::B, hits),
        ..x
    };
    let z = combat_damage(s);
    lemma_on_player(s, Side::A);
    lemma_on_player(s, Side::B);
    assert forall|i: int| 0 <= i < s.player(side).battlefield.len() implies #[trigger] y.player(
        side,
    ).battlefield[i] == z.player(side).battlefield[i] by {
        lemma_on_attacker(s, i);
    }
    assert forall|j: int| 0 <= j < s.player(other).battlefield.len() implies #[trigger] y.player(
        other,
    ).battlefield[j] == z.player(other).battlefield[j] by {
        lemma_on_blocker(s, j);
    }
    assert(y.player(side).battlefield =~= z.player(side).battlefield);
    assert(y.player(other).battlefield =~= z.player(other).battlefield);
    assert(y.player(side) == z.player(side));
    assert(y.player(other) == z.player(other));
    assert(y == z);
}

// Spec: LOG-1.1, combat damage.
// Why: a gain is of a player with lifelink there, and the rest names nobody.
pub proof fn lemma_combat_kept(
    s: State,
    m: Memory,
    v: State,
    w: State,
    x: State,
    hits: Seq<Event>,
)
    requires
        m.resolving is None,
        v == (State {
            a: all_permanents(s.a, noted(s.cards, s.phase)),
            b: all_permanents(s.b, noted(s.cards, s.phase)),
            ..s
        }),
        w == (State { a: Player { life: v.a.life + gain(s, Side::A), ..v.a }, ..v }),
        x == (State { b: Player { life: w.b.life + gain(s, Side::B), ..w.b }, ..w }),
        replay(s, seq![Event::CombatDealt]) == Some(Step::Next(v)),
        replay(v, gained(Side::A, gain(s, Side::A))) == Some(Step::Next(w)),
        replay(w, gained(Side::B, gain(s, Side::B))) == Some(Step::Next(x)),
        replay(x, hits) matches Some(Step::Next(_)),
        forall|k: int| 0 <= k < hits.len() ==> free(#[trigger] hits[k]),
    ensures
        keeps(
            s,
            m,
            seq![Event::CombatDealt] + gained(Side::A, gain(s, Side::A)) + gained(
                Side::B,
                gain(s, Side::B),
            ) + hits,
        ),
{
    let first = seq![Event::CombatDealt];
    let ga = gain(s, Side::A);
    let gb = gain(s, Side::B);
    lemma_check_one(s, m, Event::CombatDealt);
    assert(check(v, m, gained(Side::A, ga)) && recall(v, m, gained(Side::A, ga)) == m) by {
        if ga > 0 {
            let powers = s.a.battlefield.map_values(
                |p: Permanent<nat>| linked_power(s, Side::A, p),
            );
            let k = crate::sums::lemma_total_positive(powers);
            assert(linked_there(v.cards, v.a.battlefield[k]));
            lemma_check_one(v, m, Event::LifeGained(Side::A, ga));
        } else {
            reveal_with_fuel(check, 1);
            reveal_with_fuel(recall, 1);
        }
    }
    assert(check(w, m, gained(Side::B, gb)) && recall(w, m, gained(Side::B, gb)) == m) by {
        if gb > 0 {
            let powers = s.b.battlefield.map_values(
                |p: Permanent<nat>| linked_power(s, Side::B, p),
            );
            let k = crate::sums::lemma_total_positive(powers);
            assert(linked_there(w.cards, w.b.battlefield[k]));
            lemma_check_one(w, m, Event::LifeGained(Side::B, gb));
        } else {
            reveal_with_fuel(check, 1);
            reveal_with_fuel(recall, 1);
        }
    }
    lemma_check_free(x, m, hits);
    lemma_then(s, first, gained(Side::A, ga), v);
    lemma_then(s, first + gained(Side::A, ga), gained(Side::B, gb), w);
    lemma_check_then(s, m, first, gained(Side::A, ga), v);
    lemma_check_then(s, m, first + gained(Side::A, ga), gained(Side::B, gb), w);
    lemma_check_then(s, m, first + gained(Side::A, ga) + gained(Side::B, gb), hits, x);
}

// Spec: LOG-1, combat damage: `combat_damage`, the gains, then each attacker's
// damage and each blocker's.
// Why: together they are the simultaneous damage.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_combat(s: State, m: Memory)
    requires
        apart(s),
    ensures
        replay(s, combat_events(s)) == Some(Step::Next(combat_damage(s))),
        quiet(combat_events(s)),
        m.resolving is None ==> keeps(s, m, combat_events(s)),
{
    let side = s.active;
    let other = side.spec_other();
    let first = seq![Event::CombatDealt];
    let v = State {
        a: all_permanents(s.a, noted(s.cards, s.phase)),
        b: all_permanents(s.b, noted(s.cards, s.phase)),
        ..s
    };
    lemma_one(s, Event::CombatDealt);
    let ga = gain(s, Side::A);
    let gb = gain(s, Side::B);
    let w = State { a: Player { life: v.a.life + ga, ..v.a }, ..v };
    let x = State { b: Player { life: w.b.life + gb, ..w.b }, ..w };
    assert(replay(v, gained(Side::A, ga)) == Some(Step::Next(w))) by {
        if ga > 0 {
            lemma_one(v, Event::LifeGained(Side::A, ga));
        } else {
            assert(w == v);
        }
    }
    assert(replay(w, gained(Side::B, gb)) == Some(Step::Next(x))) by {
        if gb > 0 {
            lemma_one(w, Event::LifeGained(Side::B, gb));
        } else {
            assert(x == w);
        }
    }
    let mine = attacker_lists(s).flatten();
    let theirs = blocker_lists(s).flatten();
    let hits = mine + theirs;
    assert(numbers(x.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(x.b.battlefield) =~= numbers(s.b.battlefield));
    assert(apart(x));
    lemma_strikes_land(s, x);
    assert forall|k: int| 0 <= k < hits.len() implies lands(x, #[trigger] hits[k]) by {
        if k < mine.len() {
            assert(hits[k] == mine[k]);
        } else {
            assert(hits[k] == theirs[k - mine.len()]);
        }
    }
    lemma_hits(x, hits);
    lemma_then(s, first, gained(Side::A, ga), v);
    lemma_then(s, first + gained(Side::A, ga), gained(Side::B, gb), w);
    lemma_then(s, first + gained(Side::A, ga) + gained(Side::B, gb), hits, x);
    assert(combat_events(s) =~= first + gained(Side::A, ga) + gained(Side::B, gb) + hits);
    assert forall|k: int| 0 <= k < combat_events(s).len() implies !((
    #[trigger] combat_events(s)[k]) is Died) && !(combat_events(s)[k] is Lost) by {
        let before = first + gained(Side::A, ga) + gained(Side::B, gb);
        assert(combat_events(s) =~= before + hits);
        if k >= before.len() {
            assert(combat_events(s)[k] == hits[k - before.len()]);
            assert(lands(x, hits[k - before.len()]));
        }
    }
    assert(x == (State {
        a: Player { life: s.a.life + ga, ..all_permanents(s.a, noted(s.cards, s.phase)) },
        b: Player { life: s.b.life + gb, ..all_permanents(s.b, noted(s.cards, s.phase)) },
        ..s
    }));
    lemma_combat_wounds(s, x);
    if m.resolving is None {
        assert forall|k: int| 0 <= k < hits.len() implies free(#[trigger] hits[k]) by {
            assert(lands(x, hits[k]));
        }
        lemma_combat_kept(s, m, v, w, x, hits);
    }
}

// Spec: LOG-1, combat damage and priority.
// Why: a damage step's events end with the priority after it.
pub proof fn lemma_strike(s: State, m: Memory)
    requires
        apart(s),
        apart(combat_damage(s)),
    ensures
        replay(s, strike_events(s)) == Some(settle(give(combat_damage(s), s.active))),
        fair(s, strike_events(s)),
        m.resolving is None && holder(s, m) == s.active ==> settles(
                s,
                m,
                strike_events(s),
            ),
{
    lemma_combat(s, m);
    let after = give(combat_damage(s), s.active);
    assert(apart(after));
    lemma_quiet(s, combat_events(s));
    lemma_then_grant(s, combat_events(s), combat_damage(s), after, m);
    assert(strike_events(s) =~= combat_events(s) + grant_events(after, s.active, false));
    if m.resolving is None && holder(s, m) == s.active {
        assert(keeps(s, m, combat_events(s)));
    }
}

// ---- The steps. ----

// Spec: LOG-1, priority.
// Why: nobody has died or lost where someone has priority.
pub proof fn lemma_all_stand(s: State)
    requires
        playable(s),
        s.priority is Some,
    ensures
        buried(s) == s,
{
    let cards = s.cards;
    let goes = |x: Permanent<nat>| dies(cards, x);
    let stays = |x: Permanent<nat>| !dies(cards, x);
    lemma_filter_kept(s.a.battlefield, stays, goes);
    lemma_filter_kept(s.b.battlefield, stays, goes);
    assert(s.a.graveyard + s.a.battlefield.filter(goes).map_values(its_card()) =~= s.a.graveyard);
    assert(s.b.graveyard + s.b.battlefield.filter(goes).map_values(its_card()) =~= s.b.graveyard);
    assert(s.a.battlefield.filter(goes).map_values(|x: Permanent<nat>| x.card) =~= Seq::empty());
    assert(s.b.battlefield.filter(goes).map_values(|x: Permanent<nat>| x.card) =~= Seq::empty());
    assert(bury(cards, s.a).graveyard =~= s.a.graveyard);
    assert(bury(cards, s.b).graveyard =~= s.b.graveyard);
}

// Spec: LOG-1, priority given without a change of step.
// Why: the events are `settle` of the state the events before them reach.
pub proof fn lemma_given(s: State, after: State, m: Memory)
    requires
        after.priority is Some,
        s == (State { priority: s.priority, passed: s.passed, ..after }),
        apart(after),
        after.passed ==> chooser(buried(after)) is None,
    ensures
        replay(s, grant_events(after, after.priority->0, after.passed)) == Some(settle(after)),
        fair(s, grant_events(after, after.priority->0, after.passed)),
        handed(s, m, after.priority->0, after.passed) ==> settles(
                s,
                m,
                grant_events(after, after.priority->0, after.passed),
            ),
{
    lemma_then_grant(s, Seq::empty(), s, after, m);
    assert(Seq::<Event>::empty() + grant_events(after, after.priority->0, after.passed)
        =~= grant_events(after, after.priority->0, after.passed));
    if handed(s, m, after.priority->0, after.passed) {
        assert(check(s, m, Seq::<Event>::empty()));
    }
}

// Spec: LOG-1, a step begins: `empty`, `step`, then priority.
// Why: those events are the change of step.
pub proof fn lemma_begin(s: State, phase: Phase, m: Memory)
    requires
        apart(s),
        !(phase is DeclareAttackers),
    ensures
        replay(
            s,
            enter_events(s, phase) + grant_events(give(enter(s, phase), s.active), s.active, false),
        ) == Some(settle(give(enter(s, phase), s.active))),
        fair(
            s,
            enter_events(s, phase) + grant_events(give(enter(s, phase), s.active), s.active, false),
        ),
        settles(s, m, enter_events(s, phase) + grant_events(give(enter(s, phase), s.active), s.active, false)),
{
    lemma_enter(s, phase, m);
    let after = give(enter(s, phase), s.active);
    assert(apart(after));
    assert(quiet(enter_events(s, phase)));
    lemma_quiet(s, enter_events(s, phase));
    lemma_then_grant(s, enter_events(s, phase), enter(s, phase), after, m);
    {
        assert(begins(s, m, enter_events(s, phase)));
    }
}

// Spec: LOG-1, the draw step begins.
// Why: one of the steps `advance` takes.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_after_upkeep(s: State, m: Memory)
    requires
        playable(s),
        s.priority is Some,
        s.phase is Upkeep,
        advance(s) matches Step::Next(t) ==> apart(t),
    ensures
        replay(s, advance_events(s)) == Some(
            match advance(s) {
                Step::Next(t) => if t.priority is Some {
                    settle(t)
                } else {
                    Step::Next(t)
                },
                Step::Won(side) => Step::Won(side),
            },
        ),
        fair(s, advance_events(s)),
        settles(s, m, advance_events(s)),
{
    lemma_parts(s);
    assert forall|phase: Phase| #[trigger] quiet(enter_events(s, phase)) by {}
    let t = give(enter(s, Phase::Draw), s.active);
    let p = t.player(t.active);
    if t.turn == 1 {
        lemma_begin(s, Phase::Draw, m);
    } else {
        lemma_enter(s, Phase::Draw, m);
        let u = enter(s, Phase::Draw);
        if p.library.len() == 0 {
            let lost = Event::Lost(t.active, Loss::EmptyLibrary);
            lemma_one(u, lost);
            lemma_then(s, enter_events(s, Phase::Draw), seq![lost], u);
            assert(quiet(enter_events(s, Phase::Draw)));
            lemma_quiet(s, enter_events(s, Phase::Draw));
            lemma_fair_one(u, lost);
            lemma_fair_then(s, enter_events(s, Phase::Draw), seq![lost], u);
        } else {
            let drawn = Event::Drawn(t.active, p.library[0]);
            let v = u.with(t.active, draw(u.player(t.active)));
            let after = t.with(t.active, draw(p));
            lemma_one(u, drawn);
            lemma_then(s, enter_events(s, Phase::Draw), seq![drawn], u);
            assert(apart(after));
            assert(quiet(enter_events(s, Phase::Draw)));
            assert(quiet(enter_events(s, Phase::Draw) + seq![drawn]));
            lemma_quiet(s, enter_events(s, Phase::Draw) + seq![drawn]);
            lemma_then_grant(s, enter_events(s, Phase::Draw) + seq![drawn], v, after, m);
        }
    }
    {
        let entering = enter_events(s, Phase::Draw);
        if t.turn != 1 {
            assert(begins(s, m, entering));
            let u = enter(s, Phase::Draw);
            if p.library.len() == 0 {
                let lost = Event::Lost(t.active, Loss::EmptyLibrary);
                lemma_check_one(u, Memory { begun: true, ..m }, lost);
                lemma_check_then(s, m, entering, seq![lost], u);
            } else {
                let drawn = Event::Drawn(t.active, p.library[0]);
                lemma_check_one(u, Memory { begun: true, ..m }, drawn);
                lemma_check_then(s, m, entering, seq![drawn], u);
            }
        }
    }
}

// Spec: LOG-1, a damage step begins.
// Why: one of the steps `advance` takes.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_to_damage(s: State, m: Memory)
    requires
        playable(s),
        s.priority is Some,
        s.phase is DeclareBlockers || s.phase is EarlyDamage,
        advance(s) matches Step::Next(t) ==> apart(t),
    ensures
        replay(s, advance_events(s)) == Some(
            match advance(s) {
                Step::Next(t) => if t.priority is Some {
                    settle(t)
                } else {
                    Step::Next(t)
                },
                Step::Won(side) => Step::Won(side),
            },
        ),
        fair(s, advance_events(s)),
        m.resolving is None ==> settles(s, m, advance_events(s)),
{
    hide(check);
    hide(recall);
    lemma_parts(s);
    assert forall|phase: Phase| #[trigger] quiet(enter_events(s, phase)) by {}
    let phase = next_damage(s);
    let t = enter(s, phase);
    let d = enter_damage(s);
    lemma_enter(s, phase, m);
    assert(d == (State { priority: None, ..t }));
    assert(left_to_give(d) == left_to_give(t)) by {
        let field = t.player(t.active).battlefield;
        assert(Seq::new(field.len(), |i: int| to_give(d, field[i].number)) =~= Seq::new(
            field.len(),
            |i: int| to_give(t, field[i].number),
        ));
    }
    if left_to_give(t) > 0 {
        let e = Event::Await(s.active, Awaited::Division);
        lemma_one(t, e);
        lemma_then(s, enter_events(s, phase), seq![e], t);
        assert(quiet(enter_events(s, phase)));
        assert(quiet(enter_events(s, phase) + seq![e]));
        lemma_quiet(s, enter_events(s, phase) + seq![e]);
    } else {
        let field = t.player(t.active).battlefield;
        assert(field.map_values(|p: Permanent<nat>| player_damage(d, p)) =~= field.map_values(
            |p: Permanent<nat>| player_damage(t, p),
        ));
        assert(to_player(d) == to_player(t));
        assert forall|side: Side| #[trigger] gain(d, side) == gain(t, side) by {
            let mine = t.player(side).battlefield;
            assert(mine.map_values(|p: Permanent<nat>| linked_power(d, side, p)) =~= mine.map_values(
                |p: Permanent<nat>| linked_power(t, side, p),
            ));
        }
        let x = give(combat_damage(t), s.active);
        let y = give(combat_damage(d), s.active);
        assert(x.a.battlefield =~= y.a.battlefield);
        assert(x.b.battlefield =~= y.b.battlefield);
        assert(x == y);
        assert(apart(t));
        assert(apart(combat_damage(t)));
        lemma_strike(t, Memory { begun: true, ..m });
        lemma_then(s, enter_events(s, phase), strike_events(t), t);
        assert(quiet(enter_events(s, phase)));
        lemma_quiet(s, enter_events(s, phase));
        lemma_fair_then(s, enter_events(s, phase), strike_events(t), t);
    }
    if m.resolving is None {
        let entering = enter_events(s, phase);
        assert(begins(s, m, entering));
        if left_to_give(t) > 0 {
            let e = Event::Await(s.active, Awaited::Division);
            lemma_check_one(t, Memory { begun: true, ..m }, e);
            lemma_check_then(s, m, entering, seq![e], t);
        } else {
            assert(settles(t, Memory { begun: true, ..m }, strike_events(t)));
            lemma_check_then(s, m, entering, strike_events(t), t);
        }
    }
}

// Spec: LOG-1, the second main phase begins.
// Why: one of the steps `advance` takes.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_after_combat(s: State, m: Memory)
    requires
        playable(s),
        s.priority is Some,
        s.phase is EndCombat,
        advance(s) matches Step::Next(t) ==> apart(t),
    ensures
        replay(s, advance_events(s)) == Some(
            match advance(s) {
                Step::Next(t) => if t.priority is Some {
                    settle(t)
                } else {
                    Step::Next(t)
                },
                Step::Won(side) => Step::Won(side),
            },
        ),
        fair(s, advance_events(s)),
        settles(s, m, advance_events(s)),
{
    lemma_parts(s);
    assert forall|phase: Phase| #[trigger] quiet(enter_events(s, phase)) by {}
    let t = give(enter(s, Phase::SecondMain), s.active);
    let after = State {
        a: all_permanents(t.a, |p: Permanent<nat>| leave_combat(p)),
        b: all_permanents(t.b, |p: Permanent<nat>| leave_combat(p)),
        ..t
    };
    lemma_enter(s, Phase::SecondMain, m);
    let u = enter(s, Phase::SecondMain);
    let v = State {
        a: all_permanents(u.a, |p: Permanent<nat>| leave_combat(p)),
        b: all_permanents(u.b, |p: Permanent<nat>| leave_combat(p)),
        ..u
    };
    lemma_one(u, Event::CombatEnded);
    lemma_then(s, enter_events(s, Phase::SecondMain), seq![Event::CombatEnded], u);
    assert(quiet(enter_events(s, Phase::SecondMain)));
    assert(quiet(enter_events(s, Phase::SecondMain) + seq![Event::CombatEnded]));
    lemma_quiet(s, enter_events(s, Phase::SecondMain) + seq![Event::CombatEnded]);
    assert(numbers(after.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(after.b.battlefield) =~= numbers(s.b.battlefield));
    lemma_then_grant(
        s,
        enter_events(s, Phase::SecondMain) + seq![Event::CombatEnded],
        v,
        after, m);
    {
        let entering = enter_events(s, Phase::SecondMain);
        assert(begins(s, m, entering));
        lemma_check_one(u, Memory { begun: true, ..m }, Event::CombatEnded);
        lemma_check_then(s, m, entering, seq![Event::CombatEnded], u);
    }
}

// Spec: LOG-1, cleanup begins.
// Why: one of the steps `advance` takes.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_after_end(s: State, m: Memory)
    requires
        playable(s),
        s.priority is Some,
        s.phase is End,
        advance(s) matches Step::Next(t) ==> apart(t),
    ensures
        replay(s, advance_events(s)) == Some(
            match advance(s) {
                Step::Next(t) => if t.priority is Some {
                    settle(t)
                } else {
                    Step::Next(t)
                },
                Step::Won(side) => Step::Won(side),
            },
        ),
        fair(s, advance_events(s)),
        settles(s, m, advance_events(s)),
{
    lemma_parts(s);
    assert forall|phase: Phase| #[trigger] quiet(enter_events(s, phase)) by {}
    let t = enter(s, Phase::Cleanup);
    lemma_enter(s, Phase::Cleanup, m);
    if t.player(t.active).hand.len() > HAND_LIMIT {
        let e = Event::Await(t.active, Awaited::Discard);
        lemma_one(t, e);
        lemma_then(s, enter_events(s, Phase::Cleanup), seq![e], t);
        assert(quiet(enter_events(s, Phase::Cleanup)));
        assert(quiet(enter_events(s, Phase::Cleanup) + seq![e]));
        lemma_quiet(s, enter_events(s, Phase::Cleanup) + seq![e]);
    } else {
        lemma_turn_ends(t, Memory { begun: true, ..m });
        lemma_then(s, enter_events(s, Phase::Cleanup), finish_turn_events(t), t);
        assert(quiet(enter_events(s, Phase::Cleanup)));
        lemma_quiet(s, enter_events(s, Phase::Cleanup));
        lemma_fair_then(s, enter_events(s, Phase::Cleanup), finish_turn_events(t), t);
    }
    {
        let entering = enter_events(s, Phase::Cleanup);
        assert(begins(s, m, entering));
        if t.player(t.active).hand.len() > HAND_LIMIT {
            let e = Event::Await(t.active, Awaited::Discard);
            lemma_check_one(t, Memory { begun: true, ..m }, e);
            lemma_check_then(s, m, entering, seq![e], t);
        } else {
            assert(settles(t, Memory { begun: true, ..m }, finish_turn_events(t)));
            lemma_check_then(s, m, entering, finish_turn_events(t), t);
        }
    }
}

// Spec: LOG-1, second pass, stack empty: what the next step does.
// Why: each step's events are `advance`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_steps(s: State, m: Memory)
    requires
        playable(s),
        s.priority is Some,
        advance(s) matches Step::Next(t) ==> apart(t),
    ensures
        replay(s, advance_events(s)) == Some(
            match advance(s) {
                Step::Next(t) => if t.priority is Some {
                    settle(t)
                } else {
                    Step::Next(t)
                },
                Step::Won(side) => Step::Won(side),
            },
        ),
        fair(s, advance_events(s)),
        m.resolving is None ==> settles(s, m, advance_events(s)),
{
    lemma_parts(s);
    assert forall|phase: Phase| #[trigger] quiet(enter_events(s, phase)) by {}
    match s.phase {
        Phase::Upkeep => lemma_after_upkeep(s, m),
        Phase::Draw => lemma_begin(s, Phase::FirstMain, m),
        Phase::FirstMain => lemma_begin(s, Phase::BeginCombat, m),
        Phase::BeginCombat => {
            lemma_enter(s, Phase::DeclareAttackers, m);
            let u = State { phase: Phase::DeclareAttackers, attacked: false, ..drained(s) };
            let e = Event::Await(s.active, Awaited::Attacks);
            lemma_one(u, e);
            lemma_then(s, enter_events(s, Phase::DeclareAttackers), seq![e], u);
            assert(quiet(enter_events(s, Phase::DeclareAttackers)));
            assert(quiet(enter_events(s, Phase::DeclareAttackers) + seq![e]));
            lemma_quiet(s, enter_events(s, Phase::DeclareAttackers) + seq![e]);
            {
                let entering = enter_events(s, Phase::DeclareAttackers);
                assert(begins(s, m, entering));
                lemma_check_one(u, m, e);
                lemma_check_then(s, m, entering, seq![e], u);
            }
        },
        Phase::DeclareAttackers => if s.attacked {
            lemma_enter(s, Phase::DeclareBlockers, m);
            let u = enter(s, Phase::DeclareBlockers);
            let e = Event::Await(s.active.spec_other(), Awaited::Blocks);
            lemma_one(u, e);
            lemma_then(s, enter_events(s, Phase::DeclareBlockers), seq![e], u);
            assert(quiet(enter_events(s, Phase::DeclareBlockers)));
            assert(quiet(enter_events(s, Phase::DeclareBlockers) + seq![e]));
            lemma_quiet(s, enter_events(s, Phase::DeclareBlockers) + seq![e]);
            {
                let entering = enter_events(s, Phase::DeclareBlockers);
                assert(begins(s, m, entering));
                lemma_check_one(u, m, e);
                lemma_check_then(s, m, entering, seq![e], u);
            }
        } else {
            lemma_begin(s, Phase::EndCombat, m);
        },
        Phase::DeclareBlockers | Phase::EarlyDamage => lemma_to_damage(s, m),
        Phase::CombatDamage => lemma_begin(s, Phase::EndCombat, m),
        Phase::EndCombat => lemma_after_combat(s, m),
        Phase::SecondMain => lemma_begin(s, Phase::End, m),
        Phase::End => lemma_after_end(s, m),
        Phase::Untap | Phase::Cleanup => {},
    }
}

// ---- The moves. ----

// Spec: LOG-1, activating: `spend`, `tap` and `sacrifice` for the costs paid.
// Why: a cost with no mana part spends nothing.
pub proof fn lemma_no_mana_part(cost: Seq<Part>)
    requires
        cost.filter(|part: Part| part is Mana).len() == 0,
    ensures
        mana_in(cost).total() == 0,
    decreases cost.len(),
{
    reveal(Seq::filter);
    if cost.len() > 0 {
        lemma_no_mana_part(cost.drop_last());
    }
}

// Spec: LOG-1, `spend`.
// Why: spending nothing leaves the player as they were.
pub proof fn lemma_spend_nothing(p: Player, spend: Five<nat>)
    requires
        mana_total(spend) == 0,
    ensures
        spend_mana(p, spend) == p,
{
    let q = spend_mana(p, spend);
    assert(q.pool == p.pool);
}

// Spec: LOG-1, `tap`.
// Why: a number finds its own permanent, on its own side.
pub proof fn lemma_alter_own(
    s: State,
    side: Side,
    i: int,
    change: spec_fn(Permanent<nat>) -> Permanent<nat>,
)
    requires
        apart(s),
        0 <= i < s.player(side).battlefield.len(),
    ensures
        alter(s, s.player(side).battlefield[i].number, change) == Some(
            s.with(
                side,
                Player {
                    battlefield: s.player(side).battlefield.update(
                        i,
                        change(s.player(side).battlefield[i]),
                    ),
                    ..s.player(side)
                },
            ),
        ),
{
    let number = s.player(side).battlefield[i].number;
    lemma_apart_on(s, side);
    lemma_in_place(s.player(side).battlefield, i);
    if side == Side::B {
        lemma_one_side(s, side, i);
        lemma_find(s.a.battlefield, number);
    }
}

// Spec: LOG-1.1, `pay`.
// Why: mana spent by the player moving fits, and nothing of it is remembered.
pub proof fn lemma_fits_paid(s: State, side: Side, first: Seq<Event>)
    requires
        replay(s, first) matches Some(Step::Next(_)),
        side == s.actor(),
        first.len() == 0 || (first.len() == 1 && (first[0] matches Event::ManaSpent(by, _) && by
            == side)),
    ensures
        keeps(s, blank(), first),
{
    if first.len() == 1 {
        assert(first =~= seq![first[0]]);
        lemma_check_one(s, blank(), first[0]);
    } else {
        lemma_check_free(s, blank(), first);
    }
}

// Spec: LOG-1.1, `sacrifice`.
// Why: it is remembered, for the activation that names it.
pub proof fn lemma_fits_gone(s: State, side: Side, number: nat, card: nat)
    requires
        record(s, Event::Sacrificed(side, number, card)) matches Some(Step::Next(_)),
    ensures
        check(s, blank(), seq![Event::Sacrificed(side, number, card)]),
        recall(s, blank(), seq![Event::Sacrificed(side, number, card)]) == (Memory {
            sacrificed: Some((side, number, card)),
            ..blank()
        }),
{
    lemma_check_one(s, blank(), Event::Sacrificed(side, number, card));
}

// Spec: LOG-1.1, `activate`.
// Why: its source is on the battlefield, or was just sacrificed.
pub proof fn lemma_fits_activation(
    s: State,
    m: Memory,
    side: Side,
    number: nat,
    card: nat,
    ability: nat,
    target: Option<Target<nat>>,
)
    requires
        side == s.actor(),
        ability < s.cards[card as int].abilities.len(),
        m.sacrificed == Some((side, number, card)) || (on_field(
            s.player(side).battlefield,
            number,
        ) && s.player(side).battlefield[find(s.player(side).battlefield, number)].card == card),
    ensures
        check(s, m, seq![Event::Activation(side, number, card, ability, target)]),
{
    lemma_check_one(s, m, Event::Activation(side, number, card, ability, target));
}

// Spec: LOG-1.1, paying for an ability.
// Why: its three lists, one after another, remember what the last one does.
pub proof fn lemma_check_cost(
    s: State,
    first: Seq<Event>,
    second: Seq<Event>,
    third: Seq<Event>,
    t1: State,
    t2: State,
    t3: State,
)
    requires
        replay(s, first) == Some(Step::Next(t1)),
        replay(t1, second) == Some(Step::Next(t2)),
        replay(t2, third) == Some(Step::Next(t3)),
        keeps(s, blank(), first),
        keeps(t1, blank(), second),
        check(t2, blank(), third),
    ensures
        check(s, blank(), first + second + third),
        recall(s, blank(), first + second + third) == recall(t2, blank(), third),
{
    lemma_check_then(s, blank(), first, second, t1);
    lemma_then(s, first, second, t1);
    lemma_check_then(s, blank(), first + second, third, t2);
}

// Spec: LOG-1.1, activating.
// Why: each part names the player moving, or the permanent they sacrificed.
pub proof fn lemma_activate_kept(
    s: State,
    t1: State,
    t2: State,
    t3: State,
    first: Seq<Event>,
    second: Seq<Event>,
    third: Seq<Event>,
    last: Seq<Event>,
    side: Side,
    i: int,
    number: nat,
    card: nat,
    ability: nat,
    target: Option<Target<nat>>,
    gone: bool,
    mana: bool,
)
    requires
        replay(s, first) == Some(Step::Next(t1)),
        replay(t1, second) == Some(Step::Next(t2)),
        replay(t2, third) == Some(Step::Next(t3)),
        side == s.actor(),
        side == t3.actor(),
        first.len() == 0 || (first.len() == 1 && (first[0] matches Event::ManaSpent(by, _) && by
            == side)),
        forall|k: int| 0 <= k < second.len() ==> free(#[trigger] second[k]),
        third == if gone {
            seq![Event::Sacrificed(side, number, card)]
        } else {
            Seq::empty()
        },
        apart(t2),
        0 <= i < t2.player(side).battlefield.len(),
        t2.player(side).battlefield[i].number == number,
        t2.player(side).battlefield[i].card == card,
        ability < s.cards[card as int].abilities.len(),
        t3.cards == s.cards,
        mana ==> forall|k: int|
            0 <= k < last.len() ==> (#[trigger] last[k] matches Event::ManaAdded(by, _) && by
                == side),
        !mana ==> last == seq![Event::Activation(side, number, card, ability, target)],
    ensures
        check(s, blank(), first + second + third + last),
{
    hide(check);
    hide(recall);
    lemma_fits_paid(s, side, first);
    lemma_check_free(t1, blank(), second);
    let held = if gone {
        lemma_one(t2, Event::Sacrificed(side, number, card));
        lemma_fits_gone(t2, side, number, card);
        Memory { sacrificed: Some((side, number, card)), ..blank() }
    } else {
        lemma_check_free(t2, blank(), third);
        blank()
    };
    if mana {
        lemma_check_mana(t3, held, side, last);
    } else {
        if !gone {
            assert(t3 == t2);
            lemma_apart_on(t2, side);
            lemma_in_place(t3.player(side).battlefield, i);
        }
        lemma_fits_activation(t3, held, side, number, card, ability, target);
    }
    lemma_then(s, first, second, t1);
    lemma_then(s, first + second, third, t2);
    lemma_check_cost(s, first, second, third, t1, t2, t3);
    lemma_check_then(s, blank(), first + second + third, last, t3);
}

// Spec: LOG-1, activating an ability.
// Why: paying and what follows are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_activate(s: State, m: Move) -> (u: State)
    requires
        playable(s),
        legal(s, m),
        m is Activate,
    ensures
        replay(s, activate_events(s, m)) == Some(Step::Next(u)),
        effect_of_move(s, m) matches Step::Next(after) && u == held_by(after, u),
        check(s, blank(), activate_events(s, m)),
{
    let side = s.actor();
    let me = s.player(side);
    let number = m->Activate_0;
    let ability = m->Activate_1;
    let spend = m->Activate_2;
    let target = m->Activate_3;
    let i = find(me.battlefield, number);
    lemma_parts(s);
    lemma_find(me.battlefield, number);
    let card = me.battlefield[i].card;
    let used = s.cards[card as int].abilities[ability as int];
    let mana_part = used.cost.filter(|part: Part| part is Mana).len() > 0;

    let paid = spend_mana(me, spend);
    let t1 = s.with(side, paid);
    let first: Seq<Event> = if mana_part {
        seq![Event::ManaSpent(side, spend)]
    } else {
        Seq::empty()
    };
    assert(replay(s, first) == Some(Step::Next(t1))) by {
        if mana_part {
            lemma_one(s, Event::ManaSpent(side, spend));
        } else {
            lemma_no_mana_part(used.cost);
            lemma_spend_nothing(me, spend);
            assert(t1 == s);
        }
    }

    let tapped = taps_in(used.cost) > 0;
    let t2 = if tapped {
        t1.with(
            side,
            Player {
                battlefield: paid.battlefield.update(
                    i,
                    Permanent { tapped: true, ..paid.battlefield[i] },
                ),
                ..paid
            },
        )
    } else {
        t1
    };
    let second: Seq<Event> = if tapped {
        seq![Event::BecameTapped(number)]
    } else {
        Seq::empty()
    };
    assert(replay(t1, second) == Some(Step::Next(t2))) by {
        if tapped {
            assert(apart(t1));
            lemma_alter_own(t1, side, i, |p: Permanent<nat>| Permanent { tapped: true, ..p });
            lemma_one(t1, Event::BecameTapped(number));
        }
    }

    let gone = sacrifices_in(used.cost) > 0;
    let t3 = if gone {
        t2.with(side, destroyed(t2.player(side), number))
    } else {
        t2
    };
    let third: Seq<Event> = if gone {
        seq![Event::Sacrificed(side, number, card)]
    } else {
        Seq::empty()
    };
    assert(numbers(t2.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(t2.b.battlefield) =~= numbers(s.b.battlefield));
    assert(apart(t2));
    assert(replay(t2, third) == Some(Step::Next(t3))) by {
        if gone {
            lemma_apart_on(t2, side);
            lemma_in_place(t2.player(side).battlefield, i);
            lemma_one(t2, Event::Sacrificed(side, number, card));
        }
    }
    if gone {
        lemma_apart_on(t2, side);
        lemma_in_place(t2.player(side).battlefield, i);
        assert(t2.player(side).battlefield.remove(i) =~= paid.battlefield.remove(i));
    }
    assert(t3.player(side) == pay(me, used.cost, i, spend));
    assert(t3 == s.with(side, pay(me, used.cost, i, spend)));

    lemma_then(s, first, second, t1);
    lemma_then(s, first + second, third, t2);
    let said = |e: Effect|
        match e {
            Effect::AddMana(mana) => Event::ManaAdded(side, mana),
            _ => Event::IllegalTarget,
        };
    let (last, u) = if mana_only(used.effects) {
        lemma_mana(t3, side, used.effects, said);
        (used.effects.map_values(said), add_mana(t3, side, added(used.effects)))
    } else {
        let e = Event::Activation(side, number, card, ability, target);
        lemma_one(t3, e);
        let item = StackItem {
            controller: side,
            card,
            ability: Some(ability),
            source: number,
            target,
        };
        (seq![e], State { stack: t3.stack.push(item), ..t3 })
    };
    lemma_then(s, first + second + third, last, t3);
    assert(activate_events(s, m) =~= first + second + third + last);

    assert(t3.actor() == side);
    if mana_only(used.effects) {
        assert forall|k: int| 0 <= k < last.len() implies (
        #[trigger] last[k] matches Event::ManaAdded(by, _) && by == side) by {
            assert(!targeted(used.effects[k]));
        }
    }
    lemma_activate_kept(
        s,
        t1,
        t2,
        t3,
        first,
        second,
        third,
        last,
        side,
        i,
        number,
        card,
        ability,
        target,
        gone,
        mana_only(used.effects),
    );
    u
}

/// Replaying the move's events gives what making it gives, each rule said
/// applies, and none is refused.
pub open spec fn shown(s: State, m: Move) -> bool {
    &&& replay(s, events(s, m)) == Some(apply(s, m))
    &&& fair(s, events(s, m))
    &&& if apply(s, m) is Next {
        settles(s, blank(), events(s, m))
    } else {
        check(s, blank(), events(s, m))
    }
}

// Spec: LOG-1.1, a land.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_land(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is PlayLand,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let card = m->PlayLand_0;
    let after = effect_of_move(s, m)->Next_0;
    let e = Event::LandPlayed(side, card, s.next);
    let p = Player { hand: without(me.hand, card), ..me };
    let u = arrive(
        s.with(side, Player { lands_played: p.lands_played + 1, ..p }),
        side,
        card,
    );
    lemma_one(s, e);
    lemma_quiet(s, seq![e]);
    lemma_then_grant(s, seq![e], u, after, blank());
    lemma_check_one(s, blank(), e);
}

// Spec: LOG-1.1, casting.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_cast(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Cast,
    ensures
        shown(s, m),
{
    hide(check);
    hide(recall);
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let card = m->Cast_0;
    let spend = m->Cast_1;
    let target = m->Cast_2;
    let after = effect_of_move(s, m)->Next_0;
    let first = Event::SpellCast(side, card, target);
    let second = Event::ManaSpent(side, spend);
    let p = Player { hand: without(me.hand, card), ..me };
    let item = StackItem { controller: side, card, ability: None, source: 0, target };
    let v = State { stack: s.stack.push(item), ..s.with(side, p) };
    let u = v.with(side, spend_mana(p, spend));
    assert(record(s, first) == Some(Step::Next(v)));
    assert(record(v, second) == Some(Step::Next(u)));
    assert(u == held_by(after, u));
    lemma_one(s, first);
    lemma_one(v, second);
    lemma_then(s, seq![first], seq![second], v);
    assert(seq![first, second] =~= seq![first] + seq![second]);
    lemma_quiet(s, seq![first, second]);
    lemma_then_grant(s, seq![first, second], u, after, blank());
    lemma_check_one(s, blank(), first);
    lemma_check_one(v, blank(), second);
    lemma_check_then(s, blank(), seq![first], seq![second], v);
}

// Spec: LOG-1.1, activating.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_activate(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Activate,
    ensures
        shown(s, m),
{
    hide(check);
    hide(recall);
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let after = effect_of_move(s, m)->Next_0;
    let u = lemma_activate(s, m);
    lemma_quiet(s, activate_events(s, m));
    lemma_then_grant(s, activate_events(s, m), u, after, blank());
}

// Spec: LOG-1.1, an attack.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_attack(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Attack,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let number = m->Attack_0;
    let after = effect_of_move(s, m)->Next_0;
    let i = find(me.battlefield, number);
    lemma_find(me.battlefield, number);
    let p = me.battlefield[i];
    let still = s.cards[p.card as int].keywords.vigilance || p.granted.vigilance;
    let first: Seq<Event> = if still {
        Seq::empty()
    } else {
        seq![Event::BecameTapped(number)]
    };
    let q = Permanent { tapped: !still, ..p };
    let t = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
    assert(replay(s, first) == Some(Step::Next(t))) by {
        if still {
            assert(me.battlefield.update(i, q) =~= me.battlefield);
            assert(t == s);
        } else {
            lemma_alter_own(s, side, i, |p: Permanent<nat>| Permanent { tapped: true, ..p });
            lemma_one(s, Event::BecameTapped(number));
        }
    }
    let v = State { attacked: true, ..t };
    assert(numbers(v.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(v.b.battlefield) =~= numbers(s.b.battlefield));
    assert(apart(v));
    lemma_alter_own(
        v,
        side,
        i,
        |p: Permanent<nat>| Permanent { combat: Combat::Attacking { blocked: false }, ..p },
    );
    lemma_one(t, Event::Declared(number));
    lemma_then(s, first, seq![Event::Declared(number)], t);
    assert(quiet(first + seq![Event::Declared(number)]));
    lemma_quiet(s, first + seq![Event::Declared(number)]);
    assert(me.battlefield.update(i, q).update(
        i,
        Permanent { combat: Combat::Attacking { blocked: false }, ..q },
    ) =~= me.battlefield.update(i, declared_attacker(s.cards, p)));
    let said = events(s, m);
    assert forall|k: int| 0 <= k < said.len() implies free(#[trigger] said[k]) by {}
    lemma_check_free(s, blank(), said);
}

// Spec: LOG-1.1, a block.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_block(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Block,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let blocker = m->Block_0;
    let attacker = m->Block_1;
    let i = find(me.battlefield, blocker);
    lemma_find(me.battlefield, blocker);
    let change = |p: Permanent<nat>|
        Permanent { combat: Combat::Blocking { attacker, assigned: 0 }, ..p };
    lemma_alter_own(s, side, i, change);
    let q = change(me.battlefield[i]);
    let t = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
    let theirs = s.player(s.active).battlefield;
    assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
    lemma_same_places(s.a.battlefield, t.a.battlefield, attacker);
    lemma_same_places(s.b.battlefield, t.b.battlefield, attacker);
    lemma_one(s, Event::Blocked(blocker, attacker));
    lemma_quiet(s, seq![Event::Blocked(blocker, attacker)]);
    lemma_check_one(s, blank(), Event::Blocked(blocker, attacker));
}

// Spec: LOG-1.1, assigning damage.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_assign(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Assign,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let blocker = m->Assign_0;
    let t = on_creature(s, blocker, assign_one());
    lemma_one(s, Event::Assigned(blocker));
    lemma_quiet(s, seq![Event::Assigned(blocker)]);
    assert(numbers(t.a.battlefield) =~= numbers(s.a.battlefield));
    assert(numbers(t.b.battlefield) =~= numbers(s.b.battlefield));
    assert(apart(t));
    if left_to_give(t) > 0 {
        assert(seq![Event::Assigned(blocker)] + Seq::<Event>::empty()
            =~= seq![Event::Assigned(blocker)]);
    } else {
        assert(apart(combat_damage(t)));
        lemma_strike(t, blank());
        lemma_then(s, seq![Event::Assigned(blocker)], strike_events(t), t);
        lemma_fair_then(s, seq![Event::Assigned(blocker)], strike_events(t), t);
    }
    let e = Event::Assigned(blocker);
    lemma_check_one(s, blank(), e);
    if left_to_give(t) == 0 {
        assert(settles(t, blank(), strike_events(t)));
        lemma_check_then(s, blank(), seq![e], strike_events(t), t);
    }
}

// Spec: LOG-1.1, a discard.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_discard(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Discard,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let card = m->Discard_0;
    let p = Player {
        hand: without(me.hand, card),
        graveyard: me.graveyard.push(card),
        ..me
    };
    let t = s.with(side, p);
    lemma_one(s, Event::Discarded(side, card));
    lemma_quiet(s, seq![Event::Discarded(side, card)]);
    if t.player(t.active).hand.len() > HAND_LIMIT {
        assert(seq![Event::Discarded(side, card)] + Seq::<Event>::empty()
            =~= seq![Event::Discarded(side, card)]);
    } else {
        lemma_turn_ends(t, blank());
        lemma_then(s, seq![Event::Discarded(side, card)], finish_turn_events(t), t);
        lemma_fair_then(
            s,
            seq![Event::Discarded(side, card)],
            finish_turn_events(t),
            t,
        );
    }
    let e = Event::Discarded(side, card);
    lemma_check_one(s, blank(), e);
    if t.player(t.active).hand.len() <= HAND_LIMIT {
        assert(settles(t, blank(), finish_turn_events(t)));
        lemma_check_then(s, blank(), seq![e], finish_turn_events(t), t);
    }
}

// Spec: LOG-1.1, keeping a legend.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_keep(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m is Keep,
    ensures
        shown(s, m),
{
    hide(check);
    hide(recall);
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    let number = m->Keep_0;
    let after = effect_of_move(s, m)->Next_0;
    let i = find(me.battlefield, number);
    lemma_find(me.battlefield, number);
    let card = me.battlefield[i].card;
    let goes = goes_with(card, number);
    let stays = stays_with(card, number);
    let said = |p: Permanent<nat>| Event::Died(side, p.number, p.card, Death::Legend);
    lemma_apart_on(s, side);
    assert(Seq::<Permanent<nat>>::empty() + me.battlefield =~= me.battlefield);
    lemma_leaving(s, side, Seq::empty(), me.battlefield, goes, stays, said);
    let u = s.with(side, keep(me, card, number));
    // The one kept is there throughout, so each of the others is one of two.
    let field = me.battlefield;
    assert(shares(s.cards, field, i));
    assert forall|v: State, p: Permanent<nat>|
        v.cards == s.cards && goes(p) && field.contains(p) && v.player(
            side,
        ).battlefield.contains(p) && (forall|q: Permanent<nat>|
            field.contains(q) && !goes(q) ==> #[trigger] v.player(side).battlefield.contains(
                q,
            )) implies #[trigger] justified(v, said(p)) by {
        let left = v.player(side).battlefield;
        let w = field[i];
        assert(field.contains(w));
        assert(!goes(w));
        assert(left.contains(w));
        let k = choose|k: int| 0 <= k < left.len() && left[k] == p;
        let j = choose|j: int| 0 <= j < left.len() && left[j] == w;
        assert(p.number != number);
        assert(j != k);
        assert(ground(v.cards, left, k, Death::Legend));
    }
    lemma_fair_leaving(s, s, side, Seq::empty(), field, goes, said);
    assert(Seq::<Permanent<nat>>::empty() + me.battlefield.filter(stays)
        =~= me.battlefield.filter(stays));
    assert(me.battlefield.filter(goes).map_values(its_card())
        =~= me.battlefield.filter(goes).map_values(|x: Permanent<nat>| x.card));
    let dying = me.battlefield.filter(goes).map_values(said);
    assert(dying.len() > 0) by {
        let j = choose|j: int|
            0 <= j < field.len() && j != i && (#[trigger] field[j]).card == card;
        assert(goes(field[j]));
        field.lemma_filter_contains(goes, j);
    }
    lemma_check_legends(s, blank(), dying);
    lemma_then_grant(s, dying, u, after, blank());

}

// Spec: LOG-1.1, a pass.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_pass(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        calm(s),
        m == Move::Pass,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    if !s.passed {
                let after = effect_of_move(s, m)->Next_0;
                lemma_all_stand(s);
                assert(buried(after) == (State { priority: after.priority, passed: true, ..s }));
                assert(chooser(s) is None);
                assert(chooser(buried(after)) == chooser(s));
                lemma_given(s, after, blank());
            } else if s.stack.len() > 0 {
                let t = resolve(s);
                let item = s.stack.last();
                let popped = give(State { stack: s.stack.drop_last(), ..s }, s.active);
                lemma_effects_whoever(popped, popped, item, effects_of_item(s.cards, item));
                assert(held_by(popped, popped) == popped);
                assert(t.priority is Some);
                lemma_resolves(s, blank());
            } else {
                lemma_steps(s, blank());
            }
}

// Spec: LOG-1.1, `done`.
// Why: the events of this move are the move.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_on_done(s: State, m: Move)
    requires
        playable(s),
        legal(s, m),
        m == Move::Done,
    ensures
        shown(s, m),
{
    let side = s.actor();
    let me = s.player(side);
    lemma_parts(s);
    lemma_keeps_formed(s, m);
    if let Step::Next(t) = effect_of_move(s, m) {
        lemma_parts(t);
    }
    if s.phase is EarlyDamage || s.phase is CombatDamage {
                let after = effect_of_move(s, m)->Next_0;
                assert(apart(combat_damage(s)));
                lemma_strike(s, blank());
            } else {
                let after = effect_of_move(s, m)->Next_0;
                lemma_given(s, after, blank());
            }
    // The step that wins the game still has events to check.
    assert(settles(s, blank(), events(s, m)));
}

// Spec: LOG-1.1, applying the events of a legal move gives exactly the state and
// the winner that applying the move gives.
// Why: this is it, move by move.
pub proof fn lemma_replays(s: State, m: Move)
    requires
        playable(s),
        calm(s),
        legal(s, m),
    ensures
        shown(s, m),
{
    match m {
        Move::PlayLand(..) => lemma_on_land(s, m),
        Move::Cast(..) => lemma_on_cast(s, m),
        Move::Activate(..) => lemma_on_activate(s, m),
        Move::Attack(..) => lemma_on_attack(s, m),
        Move::Block(..) => lemma_on_block(s, m),
        Move::Assign(..) => lemma_on_assign(s, m),
        Move::Discard(..) => lemma_on_discard(s, m),
        Move::Keep(..) => lemma_on_keep(s, m),
        Move::Pass => lemma_on_pass(s, m),
        Move::Done => lemma_on_done(s, m),
    }
}

// ---- What the events say is so. ----

// Spec: LOG-1, the rule on `die` and `lose`.
// Why: a fair list is fair at each place in it.
pub proof fn lemma_fair_prefix(s: State, events: Seq<Event>, k: int)
    requires
        fair(s, events),
        replay(s, events) is Some,
        0 <= k < events.len(),
    ensures
        replay(s, events.take(k)) matches Some(Step::Next(mid)) && justified(mid, events[k]),
    decreases k,
{
    if k == 0 {
        assert(events.take(0) =~= Seq::<Event>::empty());
    } else {
        let t = record(s, events[0])->Some_0->Next_0;
        let rest = events.drop_first();
        lemma_fair_prefix(t, rest, k - 1);
        assert(events.take(k)[0] == events[0]);
        assert(events.take(k).drop_first() =~= rest.take(k - 1));
        assert(rest[k - 1] == events[k]);
    }
}

/// `e`, if damage, is from `source`.
pub open spec fn comes_from(source: Source, e: Event) -> bool {
    e matches Event::Damaged(from, _, _, _) ==> from == source
}

// Spec: LOG-1, `damage`: its source.
// Why: every effect's damage is the resolving object's.
pub proof fn lemma_effects_source(s: State, item: StackItem<nat>, effects: Seq<Effect>)
    ensures
        forall|i: int|
            0 <= i < effect_events(s, item, effects).len() ==> comes_from(
                damage_source(item),
                #[trigger] effect_events(s, item, effects)[i],
            ),
    decreases effects.len(),
{
    if effects.len() > 0 {
        let less = effects.drop_last();
        lemma_effects_source(s, item, less);
        let first = effect_events(s, item, less);
        let second = act_events(run_effects(s, item, less), item, effects.last());
        let all = effect_events(s, item, effects);
        assert(all =~= first + second);
        assert forall|i: int| 0 <= i < all.len() implies comes_from(
            damage_source(item),
            #[trigger] all[i],
        ) by {
            if i < first.len() {
                assert(all[i] == first[i]);
            } else {
                assert(all[i] == second[i - first.len()]);
            }
        }
    }
}

pub open spec fn damage_source(item: StackItem<nat>) -> Source {
    if item.ability is None {
        Source::Spell(item.card)
    } else {
        Source::Permanent(item.source)
    }
}

// Spec: LOG-1, `damage`: its source.
// Why: priority reports no damage.
pub proof fn lemma_grant_no_damage(s: State, side: Side, passed: bool)
    ensures
        forall|i: int|
            0 <= i < grant_events(s, side, passed).len() ==> !((#[trigger] grant_events(
                s,
                side,
                passed,
            )[i]) is Damaged),
{
}

// Spec: LOG-1, `damage`: the source of resolving damage.
// Why: this is it.
pub proof fn lemma_resolving_source(s: State, i: int)
    requires
        s.stack.len() > 0,
        0 <= i < resolve_events(s).len(),
    ensures
        comes_from(damage_source(s.stack.last()), resolve_events(s)[i]),
{
    let item = s.stack.last();
    let popped = State { stack: s.stack.drop_last(), ..s };
    let effects = effects_of_item(s.cards, item);
    let last = grant_events(resolve(s), s.active, false);
    lemma_effects_source(popped, item, effects);
    lemma_grant_no_damage(resolve(s), s.active, false);
    let done = effect_events(popped, item, effects);
    let all = resolve_events(s);
    let head = all.len() - last.len();
    if i >= head {
        assert(all[i] == last[i - head]);
    } else if i > 0 && !creature_spell(s.cards, item) && (mana_only(effects) || has_legal_target(
        popped,
        item,
    )) && i - 1 < done.len() {
        assert(all[i] == done[i - 1]);
    }
}

// Spec: LOG-1, `damage`: the source of combat damage.
// Why: each hit is listed under the permanent that deals it.
pub proof fn lemma_combat_source(s: State, i: int) -> (p: Permanent<nat>)
    requires
        0 <= i < combat_events(s).len(),
        combat_events(s)[i] is Damaged,
    ensures
        s.a.battlefield.contains(p) || s.b.battlefield.contains(p),
        !(p.combat is Idle),
        dealt_by(s.cards, p, combat_events(s)[i]),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    let mine = attacker_lists(s);
    let theirs = blocker_lists(s);
    let before = seq![Event::CombatDealt] + gained(Side::A, gain(s, Side::A)) + gained(
        Side::B,
        gain(s, Side::B),
    );
    let all = combat_events(s);
    assert(all =~= before + mine.flatten() + theirs.flatten());
    let e = all[i];
    if i < before.len() {
        assert(all[i] == before[i]);
        assert(false);
    }
    let holder = |x: Event|
        exists|p: Permanent<nat>|
            (attackers.contains(p) || blocking.contains(p)) && !(p.combat is Idle)
                && #[trigger] dealt_by(s.cards, p, x);
    assert forall|k: int, j: int|
        0 <= k < mine.len() && 0 <= j < mine[k].len() implies holder(#[trigger] mine[k][j]) by {
        let p = attackers[k];
        lemma_attacker_own(s, p);
        assert(attackers.contains(p));
        assert(dealt_by(s.cards, p, mine[k][j]));
    }
    lemma_flat_all(mine, holder);
    assert forall|k: int, j: int|
        0 <= k < theirs.len() && 0 <= j < theirs[k].len() implies holder(
        #[trigger] theirs[k][j],
    ) by {
        let q = blocking[k];
        assert(blocking.contains(q));
        assert(dealt_by(s.cards, q, theirs[k][j]));
    }
    lemma_flat_all(theirs, holder);
    if i < before.len() + mine.flatten().len() {
        assert(e == mine.flatten()[i - before.len()]);
    } else {
        assert(e == theirs.flatten()[i - before.len() - mine.flatten().len()]);
    }
    assert(holder(e));
    let p = choose|p: Permanent<nat>|
        (attackers.contains(p) || blocking.contains(p)) && !(p.combat is Idle)
            && #[trigger] dealt_by(s.cards, p, e);
    p
}

// Spec: LOG-1, `damage`: the source of combat damage.
// Why: what an attacker deals is its own.
pub proof fn lemma_attacker_own(s: State, p: Permanent<nat>)
    ensures
        forall|j: int|
            0 <= j < attacker_events(s, p).len() ==> p.combat is Attacking && dealt_by(
                s.cards,
                p,
                #[trigger] attacker_events(s, p)[j],
            ),
{
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    if p.combat is Attacking {
        let one = |q: Permanent<nat>|
            dealt(
                Source::Permanent(p.number),
                Target::Creature(q.number),
                dealt_to(s.phase, s.cards, attackers, blocking, q),
                has_deathtouch(s.cards, p),
            );
        let lists = blockers(blocking, p.number).map_values(one);
        let last = dealt(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        );
        assert(attacker_events(s, p) =~= lists.flatten() + last);
        lemma_flat_all(lists, |e: Event| dealt_by(s.cards, p, e));
        let all = attacker_events(s, p);
        assert forall|j: int| 0 <= j < all.len() implies dealt_by(s.cards, p, #[trigger] all[j]) by {
            if j < lists.flatten().len() {
                assert(all[j] == lists.flatten()[j]);
            } else {
                assert(all[j] == last[j - lists.flatten().len()]);
            }
        }
    }
}

} // verus!
