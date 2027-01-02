//! The events the rules report (`spec/events.md`): what each is, what applying it
//! does, and which ones a move reports. Applying one is bookkeeping: it asks
//! nothing of the rules. The reporting functions follow `rules.rs` function for
//! function, and `proofs.rs` shows that their events replay each move.

use vstd::prelude::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use turn_game::spec::Step;
#[cfg(verus_only)]
use crate::game::target_in;
#[cfg(verus_only)]
use crate::load::widen;
use crate::cards::{Five, Grant};
use crate::rules::{Phase, StackItem, Target};
use turn_game::Side;

verus! {

/// What deals damage: a permanent, by its number, or an instant, by its card.
#[derive(Clone, Copy)]
pub enum Source<N = nat> {
    Permanent(N),
    Spell(N),
}

/// The state-based action by which a player has lost.
#[derive(Clone, Copy)]
pub enum Loss {
    NoLife,
    EmptyLibrary,
}

/// The state-based action by which a permanent is put into the graveyard.
#[derive(Clone, Copy)]
pub enum Death {
    /// Toughness 0 (704.5f).
    Toughness,
    /// Lethal damage (704.5g).
    Damage,
    /// The legend rule (704.5j).
    Legend,
}

/// A move awaited from a player without priority.
// The program reports events and never reads one back.
#[expect(dead_code)]
#[derive(Clone, Copy)]
pub enum Awaited {
    Attacks,
    Blocks,
    Division,
    Discard,
    /// With who receives priority after the choice.
    Keep(Side),
}

/// One event, over the numbers `N`: `nat` in what is proved, `usize` in what
/// the program reports.
// The program reports events and never reads one back.
#[expect(dead_code)]
#[derive(Clone, Copy)]
pub enum Event<N = nat> {
    GivenPriority(Side, bool),
    Await(Side, Awaited),
    StepBegun(Phase),
    TurnBegun(N, Side),
    Untapped(Side),
    PoolEmptied(Side),
    Drawn(Side, N),
    LandPlayed(Side, N, N),
    SpellCast(Side, N, Option<Target<N>>),
    ManaSpent(Side, Five<N>),
    BecameTapped(N),
    Sacrificed(Side, N, N),
    ManaAdded(Side, Five<N>),
    /// The player, the permanent and its card, the ability and its target.
    Activation(Side, N, N, N, Option<Target<N>>),
    Resolving,
    IllegalTarget,
    Entering(Side, N, N),
    /// The source, what is damaged, how much, and whether with deathtouch.
    Damaged(Source<N>, Target<N>, N, bool),
    LifeGained(Side, N),
    CombatDealt,
    Pumped(N, N, N),
    Granting(N, Grant),
    Destroyed(Side, N, N),
    PutInGraveyard(Side, N),
    Declared(N),
    Blocked(N, N),
    Assigned(N),
    CombatEnded,
    Died(Side, N, N, Death),
    Discarded(Side, N),
    CleanedUp,
    Lost(Side, Loss),
}

// ---- What the program reports. ----

pub open spec fn source_of(source: Source<usize>) -> Source<nat> {
    match source {
        Source::Permanent(n) => Source::Permanent(n as nat),
        Source::Spell(card) => Source::Spell(card as nat),
    }
}

/// The event a reported one stands for.
pub open spec fn event_of(e: Event<usize>) -> Event {
    match e {
        Event::GivenPriority(side, passed) => Event::GivenPriority(side, passed),
        Event::Await(side, what) => Event::Await(side, what),
        Event::StepBegun(phase) => Event::StepBegun(phase),
        Event::TurnBegun(turn, side) => Event::TurnBegun(turn as nat, side),
        Event::Untapped(side) => Event::Untapped(side),
        Event::PoolEmptied(side) => Event::PoolEmptied(side),
        Event::Drawn(side, card) => Event::Drawn(side, card as nat),
        Event::LandPlayed(side, card, n) => Event::LandPlayed(side, card as nat, n as nat),
        Event::SpellCast(side, card, target) => Event::SpellCast(
            side,
            card as nat,
            target_in(target),
        ),
        Event::ManaSpent(side, mana) => Event::ManaSpent(side, widen(mana)),
        Event::BecameTapped(n) => Event::BecameTapped(n as nat),
        Event::Sacrificed(side, n, card) => Event::Sacrificed(side, n as nat, card as nat),
        Event::ManaAdded(side, mana) => Event::ManaAdded(side, widen(mana)),
        Event::Activation(side, n, card, ability, target) => Event::Activation(
            side,
            n as nat,
            card as nat,
            ability as nat,
            target_in(target),
        ),
        Event::Resolving => Event::Resolving,
        Event::IllegalTarget => Event::IllegalTarget,
        Event::Entering(side, card, n) => Event::Entering(side, card as nat, n as nat),
        Event::Damaged(source, to, amount, deathtouch) => Event::Damaged(
            source_of(source),
            target_in(Some(to))->0,
            amount as nat,
            deathtouch,
        ),
        Event::LifeGained(side, amount) => Event::LifeGained(side, amount as nat),
        Event::CombatDealt => Event::CombatDealt,
        Event::Pumped(n, power, toughness) => Event::Pumped(
            n as nat,
            power as nat,
            toughness as nat,
        ),
        Event::Granting(n, g) => Event::Granting(n as nat, g),
        Event::Destroyed(side, n, card) => Event::Destroyed(side, n as nat, card as nat),
        Event::PutInGraveyard(side, card) => Event::PutInGraveyard(side, card as nat),
        Event::Declared(n) => Event::Declared(n as nat),
        Event::Blocked(blocker, attacker) => Event::Blocked(blocker as nat, attacker as nat),
        Event::Assigned(n) => Event::Assigned(n as nat),
        Event::CombatEnded => Event::CombatEnded,
        Event::Died(side, n, card, why) => Event::Died(side, n as nat, card as nat, why),
        Event::Discarded(side, card) => Event::Discarded(side, card as nat),
        Event::CleanedUp => Event::CleanedUp,
        Event::Lost(side, why) => Event::Lost(side, why),
    }
}

/// Where the program reports events.
pub trait Log {
    spec fn view(&self) -> Seq<Event>;

    fn say(&mut self, e: Event<usize>)
        ensures
            final(self)@ == old(self)@.push(event_of(e)),
    ;
}

/// A log that keeps them.
pub struct Kept(pub Vec<Event<usize>>);

impl Log for Kept {
    open spec fn view(&self) -> Seq<Event> {
        self.0@.map_values(|e: Event<usize>| event_of(e))
    }

    fn say(&mut self, e: Event<usize>) {
        let ghost before = self.0@;
        self.0.push(e);
        assert(before.push(e).map_values(|e: Event<usize>| event_of(e)) =~= before.map_values(
            |e: Event<usize>| event_of(e),
        ).push(event_of(e)));
    }
}

/// A log that keeps nothing, so play that does not ask for events pays nothing
/// for them.
pub struct Unkept(pub Ghost<Seq<Event>>);

impl Log for Unkept {
    open spec fn view(&self) -> Seq<Event> {
        self.0@
    }

    // Only the proof reads what is not kept.
    #[allow(unused_variables)]
    fn say(&mut self, e: Event<usize>) {
        self.0 = Ghost(self.0@.push(event_of(e)));
    }
}

impl View for Event<usize> {
    type V = Event;

    open spec fn view(&self) -> Event {
        event_of(*self)
    }
}


// ---- Applying an event. One fails where its player or card disagrees. ----

/// The permanent of this number becomes `change` of it, whoever controls it.
pub open spec fn alter(
    s: State,
    number: nat,
    change: spec_fn(Permanent<nat>) -> Permanent<nat>,
) -> Option<State> {
    if on_field(s.a.battlefield, number) || on_field(s.b.battlefield, number) {
        Some(on_creature(s, number, change))
    } else {
        None
    }
}

/// That player's permanent goes to their graveyard.
pub open spec fn leaves(s: State, side: Side, number: nat, card: nat) -> Option<State> {
    let field = s.player(side).battlefield;
    if on_field(field, number) && field[find(field, number)].card == card {
        Some(s.with(side, destroyed(s.player(side), number)))
    } else {
        None
    }
}

/// `p` once the card has left their hand.
pub open spec fn from_hand(p: Player, card: nat) -> Option<Player> {
    if copies_in(p.hand, card) > 0 {
        Some(Player { hand: without(p.hand, card), ..p })
    } else {
        None
    }
}

/// What a permanent notes as a damage step deals.
pub open spec fn noted(cards: Seq<Face>, phase: Phase) -> spec_fn(Permanent<nat>) -> Permanent<nat> {
    |p: Permanent<nat>|
        Permanent {
            struck_early: strike_note(phase, cards, p),
            touched: false,
            combat: unassigned(p.combat),
            ..p
        }
}

pub open spec fn next(s: Option<State>) -> Option<Step<State>> {
    match s {
        Some(s) => Some(Step::Next(s)),
        None => None,
    }
}

pub open spec fn record(s: State, e: Event) -> Option<Step<State>> {
    match e {
        Event::GivenPriority(side, passed) => next(
            Some(State { priority: Some(side), passed, ..s }),
        ),
        Event::Await(side, what) => next(
            Some(
                match what {
                    Awaited::Keep(_) => State { priority: Some(side), passed: false, ..s },
                    _ => State { priority: None, passed: false, ..s },
                },
            ),
        ),
        Event::StepBegun(phase) => next(
            Some(
                State {
                    phase,
                    attacked: !(phase is DeclareAttackers) && s.attacked,
                    ..s
                },
            ),
        ),
        Event::TurnBegun(turn, side) => next(Some(State { turn, active: side, ..s })),
        Event::Untapped(side) => {
            let p = all_permanents(s.player(side), |p: Permanent<nat>| untapped(p));
            next(Some(s.with(side, Player { lands_played: 0, ..p })))
        },
        Event::PoolEmptied(side) => next(
            Some(s.with(side, Player { pool: no_mana(), ..s.player(side) })),
        ),
        Event::Drawn(side, card) => {
            let p = s.player(side);
            next(
                if p.library.len() > 0 && p.library[0] == card {
                    Some(s.with(side, draw(p)))
                } else {
                    None
                },
            )
        },
        Event::LandPlayed(side, card, number) => next(
            match from_hand(s.player(side), card) {
                Some(p) if number == s.next => Some(
                    arrive(
                        s.with(side, Player { lands_played: p.lands_played + 1, ..p }),
                        side,
                        card,
                    ),
                ),
                _ => None,
            },
        ),
        Event::SpellCast(side, card, target) => next(
            match from_hand(s.player(side), card) {
                Some(p) => Some(
                    State {
                        stack: s.stack.push(
                            StackItem { controller: side, card, ability: None, source: 0, target },
                        ),
                        ..s.with(side, p)
                    },
                ),
                None => None,
            },
        ),
        Event::ManaSpent(side, mana) => next(Some(s.with(side, spend_mana(s.player(side), mana)))),
        Event::BecameTapped(number) => next(
            alter(s, number, |p: Permanent<nat>| Permanent { tapped: true, ..p }),
        ),
        Event::Sacrificed(side, number, card) => next(leaves(s, side, number, card)),
        Event::ManaAdded(side, mana) => next(Some(add_mana(s, side, mana))),
        Event::Activation(side, source, card, ability, target) => next(
            Some(
                State {
                    stack: s.stack.push(
                        StackItem { controller: side, card, ability: Some(ability), source, target },
                    ),
                    ..s
                },
            ),
        ),
        Event::Resolving => next(
            if s.stack.len() > 0 {
                Some(State { stack: s.stack.drop_last(), ..s })
            } else {
                None
            },
        ),
        Event::IllegalTarget => next(Some(s)),
        Event::Entering(side, card, number) => next(
            if number == s.next {
                Some(arrive(s, side, card))
            } else {
                None
            },
        ),
        Event::Damaged(_, Target::Player(side), amount, _) => {
            let p = s.player(side);
            next(Some(s.with(side, Player { life: less_by(p.life, amount), ..p })))
        },
        Event::Damaged(_, Target::Creature(number), amount, deathtouch) => next(
            alter(
                s,
                number,
                |p: Permanent<nat>|
                    Permanent {
                        damage: p.damage + amount,
                        touched: p.touched || (amount > 0 && deathtouch),
                        ..p
                    },
            ),
        ),
        Event::LifeGained(side, amount) => {
            let p = s.player(side);
            next(Some(s.with(side, Player { life: p.life + amount, ..p })))
        },
        Event::CombatDealt => next(
            Some(
                State {
                    a: all_permanents(s.a, noted(s.cards, s.phase)),
                    b: all_permanents(s.b, noted(s.cards, s.phase)),
                    ..s
                },
            ),
        ),
        Event::Pumped(number, power, toughness) => next(
            alter(
                s,
                number,
                |p: Permanent<nat>|
                    Permanent {
                        bonus_power: p.bonus_power + power,
                        bonus_toughness: p.bonus_toughness + toughness,
                        ..p
                    },
            ),
        ),
        Event::Granting(number, g) => next(
            alter(
                State { grants: s.grants.push((number, g)), ..s },
                number,
                |p: Permanent<nat>| Permanent { granted: granted(p.granted, g), ..p },
            ),
        ),
        Event::Destroyed(side, number, card) => next(leaves(s, side, number, card)),
        Event::PutInGraveyard(side, card) => {
            let p = s.player(side);
            next(Some(s.with(side, Player { graveyard: p.graveyard.push(card), ..p })))
        },
        Event::Declared(number) => next(
            alter(
                State { attacked: true, ..s },
                number,
                |p: Permanent<nat>|
                    Permanent { combat: Combat::Attacking { blocked: false }, ..p },
            ),
        ),
        Event::Blocked(blocker, attacker) => next(
            match alter(
                s,
                blocker,
                |p: Permanent<nat>|
                    Permanent { combat: Combat::Blocking { attacker, assigned: 0 }, ..p },
            ) {
                Some(t) => alter(
                    t,
                    attacker,
                    |p: Permanent<nat>|
                        Permanent { combat: Combat::Attacking { blocked: true }, ..p },
                ),
                None => None,
            },
        ),
        Event::Assigned(blocker) => next(alter(s, blocker, assign_one())),
        Event::CombatEnded => next(
            Some(
                State {
                    a: all_permanents(s.a, |p: Permanent<nat>| leave_combat(p)),
                    b: all_permanents(s.b, |p: Permanent<nat>| leave_combat(p)),
                    ..s
                },
            ),
        ),
        Event::Died(side, number, card, _) => next(leaves(s, side, number, card)),
        Event::Discarded(side, card) => next(
            match from_hand(s.player(side), card) {
                Some(p) => Some(
                    s.with(side, Player { graveyard: p.graveyard.push(card), ..p }),
                ),
                None => None,
            },
        ),
        Event::CleanedUp => next(
            Some(
                State {
                    a: all_permanents(s.a, |p: Permanent<nat>| mend(p)),
                    b: all_permanents(s.b, |p: Permanent<nat>| mend(p)),
                    grants: Seq::empty(),
                    ..s
                },
            ),
        ),
        Event::Lost(side, _) => Some(Step::Won(side.spec_other())),
    }
}

/// The events in order. None if one does not fit, or follows a winner.
pub open spec fn replay(s: State, events: Seq<Event>) -> Option<Step<State>>
    decreases events.len(),
{
    if events.len() == 0 {
        Some(Step::Next(s))
    } else {
        match record(s, events[0]) {
            Some(Step::Next(t)) => replay(t, events.drop_first()),
            Some(Step::Won(side)) => if events.len() == 1 {
                Some(Step::Won(side))
            } else {
                None
            },
            None => None,
        }
    }
}

// ---- Refusing what disagrees with the state. ----

/// What replay remembers of a move to check its later events against: a
/// permanent sacrificed to pay for an ability, the object resolving, and
/// whether a step has begun or a legend been kept.
// Only the proof builds one.
#[allow(dead_code)]
pub ghost struct Memory {
    pub sacrificed: Option<(Side, nat, nat)>,
    pub resolving: Option<StackItem<nat>>,
    pub begun: bool,
}

pub open spec fn blank() -> Memory {
    Memory { sacrificed: None, resolving: None, begun: false }
}

/// Who receives priority, other than by a pass: the player whose turn it is
/// after a step, a resolution, a legend kept or a move awaited without
/// priority, and otherwise the player who moved.
pub open spec fn holder(s: State, m: Memory) -> Side {
    match s.priority {
        Some(side) if !m.begun && m.resolving is None => side,
        _ => s.active,
    }
}

/// Whether a creature of that player with lifelink attacks or blocks.
pub open spec fn lifelinking(s: State, side: Side) -> bool {
    exists|i: int|
        0 <= i < s.player(side).battlefield.len() && linked_there(
            s.cards,
            #[trigger] s.player(side).battlefield[i],
        )
}

pub open spec fn linked_there(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    !(p.combat is Idle) && (cards[p.card as int].keywords.lifelink || p.granted.lifelink)
}

/// Whether the object resolving is this player's spell of this card.
pub open spec fn resolving_spell(m: Memory, side: Side, card: nat) -> bool {
    m.resolving matches Some(item) && item.ability is None && item.controller == side && item.card
        == card
}

/// Whether the event's player and card agree with the state.
pub open spec fn fits(s: State, m: Memory, e: Event) -> bool {
    match e {
        Event::GivenPriority(side, passed) => side == if passed {
            s.actor().spec_other()
        } else {
            holder(s, m)
        },
        Event::Await(side, what) => match what {
            Awaited::Keep(after) => chooser(s) == Some(side) && after == holder(s, m),
            Awaited::Blocks => side == s.active.spec_other(),
            _ => side == s.active,
        },
        Event::TurnBegun(_, side) => side == s.active.spec_other(),
        Event::PoolEmptied(side) => s.player(side).pool != no_mana(),
        Event::LifeGained(side, _) => match m.resolving {
            Some(item) => item.controller == side,
            None => lifelinking(s, side),
        },
        Event::Untapped(side) => side == s.active,
        Event::Drawn(side, _) => side == s.active,
        Event::Discarded(side, _) => side == s.actor(),
        Event::LandPlayed(side, _, _) => side == s.actor(),
        Event::SpellCast(side, _, _) => side == s.actor(),
        Event::ManaSpent(side, _) => side == s.actor(),
        Event::ManaAdded(side, _) => side == match m.resolving {
            Some(item) => item.controller,
            None => s.actor(),
        },
        Event::Activation(side, number, card, ability, _) => {
            let field = s.player(side).battlefield;
            &&& side == s.actor()
            &&& (on_field(field, number) && field[find(field, number)].card == card)
                || m.sacrificed == Some((side, number, card))
            &&& ability < s.cards[card as int].abilities.len()
        },
        Event::Entering(side, card, _) => resolving_spell(m, side, card),
        Event::PutInGraveyard(side, card) => resolving_spell(m, side, card),
        Event::Lost(side, Loss::NoLife) => s.player(side).life == 0,
        Event::Lost(side, Loss::EmptyLibrary) => side == s.active && s.player(side).library.len()
            == 0,
        _ => true,
    }
}

/// What is remembered after the event. Every move that goes on ends by saying
/// who moves, and what it remembered ends with it.
pub open spec fn note(m: Memory, s: State, e: Event) -> Memory {
    match e {
        Event::Sacrificed(side, number, card) => Memory {
            sacrificed: Some((side, number, card)),
            ..m
        },
        Event::Resolving => Memory {
            resolving: if s.stack.len() > 0 {
                Some(s.stack.last())
            } else {
                None
            },
            ..m
        },
        Event::StepBegun(_) | Event::Died(_, _, _, Death::Legend) => Memory { begun: true, ..m },
        Event::GivenPriority(..) => blank(),
        Event::Await(..) => blank(),
        _ => m,
    }
}

/// Whether every event fits the state the ones before it lead to.
pub open spec fn check(s: State, m: Memory, events: Seq<Event>) -> bool
    decreases events.len(),
{
    events.len() > 0 ==> fits(s, m, events[0]) && (record(s, events[0]) matches Some(
        Step::Next(t),
    ) ==> check(t, note(m, s, events[0]), events.drop_first()))
}

/// What the events lead to, if each fits.
pub open spec fn rebuild(s: State, events: Seq<Event>) -> Option<Step<State>> {
    if check(s, blank(), events) {
        replay(s, events)
    } else {
        None
    }
}

/// Whoever has a legend to choose is the one with priority, as state-based
/// actions leave it.
pub open spec fn calm(s: State) -> bool {
    s.priority is Some && chooser(s) is Some ==> s.priority == chooser(s)
}

// ---- What the rules report. ----

pub open spec fn died(cards: Seq<Face>, side: Side) -> spec_fn(Permanent<nat>) -> Event {
    |p: Permanent<nat>|
        Event::Died(
            side,
            p.number,
            p.card,
            if toughness(cards, p) == 0 {
                Death::Toughness
            } else {
                Death::Damage
            },
        )
}

pub open spec fn deaths(cards: Seq<Face>, p: Player, side: Side) -> Seq<Event> {
    p.battlefield.filter(|x: Permanent<nat>| dies(cards, x)).map_values(died(cards, side))
}

/// State-based actions, then priority or the choice of a legend.
pub open spec fn grant_events(s: State, side: Side, passed: bool) -> Seq<Event> {
    if s.a.life == 0 {
        seq![Event::Lost(Side::A, Loss::NoLife)]
    } else if s.b.life == 0 {
        seq![Event::Lost(Side::B, Loss::NoLife)]
    } else {
        let t = State { a: bury(s.cards, s.a), b: bury(s.cards, s.b), ..s };
        deaths(s.cards, s.a, Side::A) + deaths(s.cards, s.b, Side::B) + seq![
            match chooser(t) {
                Some(owner) => Event::Await(owner, Awaited::Keep(side)),
                None => Event::GivenPriority(side, passed),
            },
        ]
    }
}

/// The mana pools that are not empty do so, and the step changes.
pub open spec fn enter_events(s: State, phase: Phase) -> Seq<Event> {
    (if s.a.pool == no_mana() {
        Seq::empty()
    } else {
        seq![Event::PoolEmptied(Side::A)]
    }) + (if s.b.pool == no_mana() {
        Seq::empty()
    } else {
        seq![Event::PoolEmptied(Side::B)]
    }) + seq![Event::StepBegun(phase)]
}

pub open spec fn finish_turn_events(s: State) -> Seq<Event> {
    let other = s.active.spec_other();
    seq![Event::CleanedUp, Event::TurnBegun(s.turn + 1, other), Event::Untapped(other)]
        + enter_events(s, Phase::Upkeep) + grant_events(end_turn(s), other, false)
}

/// Damage of 0 is not dealt, so not reported.
pub open spec fn dealt(source: Source, to: Target<nat>, amount: nat, deathtouch: bool) -> Seq<
    Event,
> {
    if amount == 0 {
        Seq::empty()
    } else {
        seq![Event::Damaged(source, to, amount, deathtouch)]
    }
}

pub open spec fn gained(side: Side, amount: nat) -> Seq<Event> {
    if amount == 0 {
        Seq::empty()
    } else {
        seq![Event::LifeGained(side, amount)]
    }
}

pub open spec fn has_deathtouch(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    cards[p.card as int].keywords.deathtouch || p.granted.deathtouch
}

/// What one attacker deals: to its blockers, then what is over to the player.
pub open spec fn attacker_events(s: State, p: Permanent<nat>) -> Seq<Event> {
    let attackers = s.player(s.active).battlefield;
    let blocking = s.player(s.active.spec_other()).battlefield;
    if p.combat is Attacking {
        blockers(blocking, p.number).map_values(
            |q: Permanent<nat>|
                dealt(
                    Source::Permanent(p.number),
                    Target::Creature(q.number),
                    dealt_to(s.phase, s.cards, attackers, blocking, q),
                    has_deathtouch(s.cards, p),
                ),
        ).flatten() + dealt(
            Source::Permanent(p.number),
            Target::Player(s.active.spec_other()),
            player_damage(s, p),
            has_deathtouch(s.cards, p),
        )
    } else {
        Seq::empty()
    }
}

/// What one of the defending player's creatures deals to what it blocks.
pub open spec fn blocker_events(s: State, q: Permanent<nat>) -> Seq<Event> {
    let attackers = s.player(s.active).battlefield;
    match q.combat {
        Combat::Blocking { attacker, .. } => {
            let i = find(attackers, attacker);
            if i < attackers.len() && attackers[i].combat is Attacking {
                dealt(
                    Source::Permanent(q.number),
                    Target::Creature(attacker),
                    combat_power(s.cards, q, s.phase),
                    has_deathtouch(s.cards, q),
                )
            } else {
                Seq::empty()
            }
        },
        _ => Seq::empty(),
    }
}

/// A damage step: the gains, A's first, then each attacker's damage and each
/// blocker's.
pub open spec fn combat_events(s: State) -> Seq<Event> {
    seq![Event::CombatDealt] + gained(Side::A, gain(s, Side::A)) + gained(
        Side::B,
        gain(s, Side::B),
    ) + s.player(s.active).battlefield.map_values(
        |p: Permanent<nat>| attacker_events(s, p),
    ).flatten() + s.player(s.active.spec_other()).battlefield.map_values(
        |q: Permanent<nat>| blocker_events(s, q),
    ).flatten()
}

/// A damage step's deal, with the priority after it.
pub open spec fn strike_events(s: State) -> Seq<Event> {
    combat_events(s) + grant_events(combat_damage(s), s.active, false)
}

pub open spec fn advance_events(s: State) -> Seq<Event> {
    let begin = |phase: Phase|
        enter_events(s, phase) + grant_events(
            give(enter(s, phase), s.active),
            s.active,
            false,
        );
    match s.phase {
        Phase::Upkeep => {
            let t = give(enter(s, Phase::Draw), s.active);
            let p = t.player(t.active);
            if t.turn == 1 {
                begin(Phase::Draw)
            } else if p.library.len() == 0 {
                enter_events(s, Phase::Draw) + seq![Event::Lost(t.active, Loss::EmptyLibrary)]
            } else {
                enter_events(s, Phase::Draw) + seq![Event::Drawn(t.active, p.library[0])]
                    + grant_events(t.with(t.active, draw(p)), t.active, false)
            }
        },
        Phase::Draw => begin(Phase::FirstMain),
        Phase::FirstMain => begin(Phase::BeginCombat),
        Phase::BeginCombat => enter_events(s, Phase::DeclareAttackers) + seq![
            Event::Await(s.active, Awaited::Attacks),
        ],
        Phase::DeclareAttackers => if s.attacked {
            enter_events(s, Phase::DeclareBlockers) + seq![
                Event::Await(s.active.spec_other(), Awaited::Blocks),
            ]
        } else {
            begin(Phase::EndCombat)
        },
        Phase::DeclareBlockers | Phase::EarlyDamage => {
            let t = enter(s, next_damage(s));
            enter_events(s, next_damage(s)) + if left_to_give(t) > 0 {
                seq![Event::Await(s.active, Awaited::Division)]
            } else {
                strike_events(t)
            }
        },
        Phase::CombatDamage => begin(Phase::EndCombat),
        Phase::EndCombat => {
            let t = give(enter(s, Phase::SecondMain), s.active);
            enter_events(s, Phase::SecondMain) + seq![Event::CombatEnded] + grant_events(
                State {
                    a: all_permanents(t.a, |p: Permanent<nat>| leave_combat(p)),
                    b: all_permanents(t.b, |p: Permanent<nat>| leave_combat(p)),
                    ..t
                },
                s.active,
                false,
            )
        },
        Phase::SecondMain => begin(Phase::End),
        Phase::End => {
            let t = enter(s, Phase::Cleanup);
            enter_events(s, Phase::Cleanup) + if t.player(t.active).hand.len() > HAND_LIMIT {
                seq![Event::Await(t.active, Awaited::Discard)]
            } else {
                finish_turn_events(t)
            }
        },
        Phase::Untap | Phase::Cleanup => Seq::empty(),
    }
}

/// One effect that does something to its target.
pub open spec fn affect_events(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>) -> Seq<
    Event,
> {
    let traits = s.cards[item.card as int].keywords;
    match (effect, target) {
        (Effect::Damage(n), _) => {
            let source = if item.ability is None {
                Source::Spell(item.card)
            } else {
                Source::Permanent(item.source)
            };
            gained(
                item.controller,
                if traits.lifelink || source_has(s, item, Grant::Lifelink) {
                    n
                } else {
                    0
                },
            ) + dealt(
                source,
                target,
                n,
                traits.deathtouch || source_has(s, item, Grant::Deathtouch),
            )
        },
        (Effect::Grant(g), Target::Creature(c)) => seq![Event::Granting(c, g)],
        (Effect::Pump(p, t), Target::Creature(c)) => seq![Event::Pumped(c, p, t)],
        (Effect::Destroy(..), Target::Creature(c)) => {
            let side = if on_field(s.a.battlefield, c) {
                Side::A
            } else {
                Side::B
            };
            let field = s.player(side).battlefield;
            let p = field[find(field, c)];
            if s.cards[p.card as int].keywords.indestructible || p.granted.indestructible {
                Seq::empty()
            } else {
                seq![Event::Destroyed(side, c, p.card)]
            }
        },
        _ => Seq::empty(),
    }
}

pub open spec fn act_events(s: State, item: StackItem<nat>, effect: Effect) -> Seq<Event> {
    match effect {
        Effect::AddMana(mana) => seq![Event::ManaAdded(item.controller, mana)],
        _ => match item.target {
            Some(target) => if still_there(s, target) {
                affect_events(s, item, effect, target)
            } else {
                Seq::empty()
            },
            None => Seq::empty(),
        },
    }
}

/// The events of each effect, in the order written, from the state the ones
/// before it leave.
pub open spec fn effect_events(s: State, item: StackItem<nat>, effects: Seq<Effect>) -> Seq<Event>
    decreases effects.len(),
{
    if effects.len() == 0 {
        Seq::empty()
    } else {
        effect_events(s, item, effects.drop_last()) + act_events(
            run_effects(s, item, effects.drop_last()),
            item,
            effects.last(),
        )
    }
}

/// The resolution of the top of the stack, and the priority after it.
pub open spec fn resolve_events(s: State) -> Seq<Event> {
    let item = s.stack.last();
    let popped = State { stack: s.stack.drop_last(), ..s };
    let effects = effects_of_item(s.cards, item);
    seq![Event::Resolving] + (if creature_spell(s.cards, item) {
        seq![Event::Entering(item.controller, item.card, s.next)]
    } else {
        (if mana_only(effects) || has_legal_target(popped, item) {
            effect_events(popped, item, effects)
        } else {
            seq![Event::IllegalTarget]
        }) + (if item.ability is None {
            seq![Event::PutInGraveyard(item.controller, item.card)]
        } else {
            Seq::empty()
        })
    }) + grant_events(resolve(s), s.active, false)
}

/// Paying for an ability and what it then does.
pub open spec fn activate_events(s: State, m: Move) -> Seq<Event> {
    let side = s.actor();
    let me = s.player(side);
    match m {
        Move::Activate(number, ability, spend, target) => {
            let card = me.battlefield[find(me.battlefield, number)].card;
            let used = s.cards[card as int].abilities[ability as int];
            (if used.cost.filter(|part: Part| part is Mana).len() > 0 {
                seq![Event::ManaSpent(side, spend)]
            } else {
                Seq::empty()
            }) + (if taps_in(used.cost) > 0 {
                seq![Event::BecameTapped(number)]
            } else {
                Seq::empty()
            }) + (if sacrifices_in(used.cost) > 0 {
                seq![Event::Sacrificed(side, number, card)]
            } else {
                Seq::empty()
            }) + (if mana_only(used.effects) {
                used.effects.map_values(
                    |e: Effect|
                        match e {
                            Effect::AddMana(mana) => Event::ManaAdded(side, mana),
                            _ => Event::IllegalTarget,
                        },
                )
            } else {
                seq![Event::Activation(side, number, card, ability, target)]
            })
        },
        _ => Seq::empty(),
    }
}

/// What a legal move reports.
pub open spec fn events(s: State, m: Move) -> Seq<Event> {
    let side = s.actor();
    let me = s.player(side);
    let after = match effect_of_move(s, m) {
        Step::Next(t) => t,
        Step::Won(_) => s,
    };
    match m {
        Move::PlayLand(card) => seq![Event::LandPlayed(side, card, s.next)] + grant_events(
            after,
            side,
            false,
        ),
        Move::Cast(card, spend, target) => seq![
            Event::SpellCast(side, card, target),
            Event::ManaSpent(side, spend),
        ] + grant_events(after, side, false),
        Move::Activate(..) => activate_events(s, m) + grant_events(after, side, false),
        Move::Attack(number) => {
            let p = me.battlefield[find(me.battlefield, number)];
            (if s.cards[p.card as int].keywords.vigilance || p.granted.vigilance {
                Seq::empty()
            } else {
                seq![Event::BecameTapped(number)]
            }) + seq![Event::Declared(number)]
        },
        Move::Block(blocker, attacker) => seq![Event::Blocked(blocker, attacker)],
        Move::Assign(blocker) => {
            let t = on_creature(s, blocker, assign_one());
            seq![Event::Assigned(blocker)] + if left_to_give(t) > 0 {
                Seq::empty()
            } else {
                strike_events(t)
            }
        },
        Move::Discard(card) => {
            let t = s.with(
                side,
                Player { hand: without(me.hand, card), graveyard: me.graveyard.push(card), ..me },
            );
            seq![Event::Discarded(side, card)] + if t.player(t.active).hand.len() > HAND_LIMIT {
                Seq::empty()
            } else {
                finish_turn_events(t)
            }
        },
        Move::Keep(number) => {
            let card = me.battlefield[find(me.battlefield, number)].card;
            me.battlefield.filter(goes_with(card, number)).map_values(
                |p: Permanent<nat>| Event::Died(side, p.number, p.card, Death::Legend),
            ) + grant_events(after, s.active, false)
        },
        Move::Pass => if !s.passed {
            grant_events(after, side.spec_other(), true)
        } else if s.stack.len() > 0 {
            resolve_events(s)
        } else {
            advance_events(s)
        },
        Move::Done => if s.phase is EarlyDamage || s.phase is CombatDamage {
            strike_events(s)
        } else {
            grant_events(after, s.active, false)
        },
    }
}

} // verus!
