//! What the running code reports (`spec/events.md`). Each function here reads
//! the table just before a change and says the events that `events.rs` gives
//! for it; the ones that change the table are in `game.rs`.

use super::*;
#[cfg(verus_only)]
use crate::event_proofs::{held_by, lemma_effects_whoever};
#[cfg(verus_only)]
use crate::events::Awaited;
use crate::events::{Death, Event, Log, Source};

verus! {

pub open spec fn side_of(k: int) -> Side {
    if k == 0 {
        Side::A
    } else {
        Side::B
    }
}

/// State-based actions and the priority after them, where a player would
/// receive it.
pub open spec fn owed(s: State) -> Seq<crate::events::Event> {
    match s.priority {
        Some(side) => grant_events(s, side, s.passed),
        None => Seq::empty(),
    }
}

/// A turn's last cleanup and the next turn's start, before priority.
pub open spec fn turn_over(s: State) -> Seq<crate::events::Event> {
    let other = s.active.spec_other();
    seq![
        crate::events::Event::CleanedUp,
        crate::events::Event::TurnBegun(s.turn + 1, other),
        crate::events::Event::Untapped(other),
    ] + enter_events(s, Phase::Upkeep)
}

// Spec: LOG-1.3, cleanup and the turn that follows it.
// Why: the code reports the turn's end, and then what priority gives.
pub(super) proof fn lemma_turn_over(s: State)
    requires
        s.player(s.active).hand.len() <= HAND_LIMIT,
    ensures
        finish_turn_events(s) == turn_over(s) + owed(cleanup(s)),
{
    hide(grant_events);
    hide(enter_events);
    let other = s.active.spec_other();
    assert(cleanup(s) == end_turn(s));
    assert(end_turn(s).priority == Some(other));
    assert(!end_turn(s).passed);
    assert(finish_turn_events(s) =~= turn_over(s) + owed(cleanup(s)));
}

// Spec: LOG-1.3, each move reports the events of the order.
// Why: the order speaks of a state before priority is given, and the running
// code reads the same state after.
pub(super) proof fn lemma_priority_unseen(s: State, priority: Option<Side>, passed: bool)
    ensures
        ({
            let u = State { priority, passed, ..s };
            &&& combat_events(u) == combat_events(s)
            &&& left_to_give(u) == left_to_give(s)
            &&& combat_damage(u) == State { priority, passed, ..combat_damage(s) }
            &&& forall|side: Side, b: bool|
                #[trigger] grant_events(u, side, b) == grant_events(s, side, b)
        }),
{
    let u = State { priority, passed, ..s };
    assert forall|side: Side, b: bool| #[trigger] grant_events(u, side, b) == grant_events(
        s,
        side,
        b,
    ) by {}
    assert forall|side: Side| #[trigger] gain(u, side) == gain(s, side) by {
        assert(u.player(side).battlefield.map_values(
            |p: Permanent<nat>| linked_power(u, side, p),
        ) =~= s.player(side).battlefield.map_values(
            |p: Permanent<nat>| linked_power(s, side, p),
        ));
    }
    assert(u.player(u.active).battlefield.map_values(
        |p: Permanent<nat>| attacker_events(u, p),
    ) =~= s.player(s.active).battlefield.map_values(
        |p: Permanent<nat>| attacker_events(s, p),
    ));
    assert(u.player(u.active.spec_other()).battlefield.map_values(
        |q: Permanent<nat>| blocker_events(u, q),
    ) =~= s.player(s.active.spec_other()).battlefield.map_values(
        |q: Permanent<nat>| blocker_events(s, q),
    ));
    assert(Seq::new(
        u.player(u.active).battlefield.len(),
        |i: int| to_give(u, u.player(u.active).battlefield[i].number),
    ) =~= Seq::new(
        s.player(s.active).battlefield.len(),
        |i: int| to_give(s, s.player(s.active).battlefield[i].number),
    ));
    assert(u.player(u.active).battlefield.map_values(|p: Permanent<nat>| player_damage(u, p))
        =~= s.player(s.active).battlefield.map_values(|p: Permanent<nat>| player_damage(s, p)));
    assert(to_player(u) == to_player(s));
    let x = combat_damage(u);
    let y = State { priority, passed, ..combat_damage(s) };
    assert(x.a.battlefield =~= y.a.battlefield);
    assert(x.b.battlefield =~= y.b.battlefield);
    assert(x == y);
}

// Spec: LOG-1.3, each move reports the events of the order.
// Why: the order takes the effects from the stack popped, and the running code
// says them after priority has moved.
pub(super) proof fn lemma_effects_unseen(
    s: State,
    t: State,
    item: StackItem<nat>,
    effects: Seq<Effect>,
)
    ensures
        effect_events(held_by(s, t), item, effects) == effect_events(s, item, effects),
    decreases effects.len(),
{
    if effects.len() > 0 {
        let before = effects.drop_last();
        lemma_effects_unseen(s, t, item, before);
        lemma_effects_whoever(s, t, item, before);
        let x = run_effects(s, item, before);
        assert(act_events(held_by(x, t), item, effects.last()) == act_events(
            x,
            item,
            effects.last(),
        ));
    }
}

// Spec: LOG-1.3, second pass, stack not empty: `resolve`, then each effect's
// events or `illegal_target`, then for an instant `graveyard`.
// Why: this is that order, said of the state the running code reads.
pub(super) proof fn lemma_resolution_said(s: State, item: StackItem<nat>, runs: bool)
    requires
        s.stack.len() > 0,
        item == s.stack.last(),
        !creature_spell(s.cards, item),
        runs == (mana_only(effects_of_item(s.cards, item)) || has_legal_target(
            give(State { stack: s.stack.drop_last(), ..s }, s.active),
            item,
        )),
    ensures
        resolve(s).priority == Some(s.active),
        !resolve(s).passed,
        resolve_events(s) == seq![crate::events::Event::Resolving] + (if runs {
            effect_events(
                give(State { stack: s.stack.drop_last(), ..s }, s.active),
                item,
                effects_of_item(s.cards, item),
            )
        } else {
            seq![crate::events::Event::IllegalTarget]
        }) + (if item.ability is None {
            seq![crate::events::Event::PutInGraveyard(item.controller, item.card)]
        } else {
            Seq::empty()
        }) + grant_events(resolve(s), s.active, false),
{
    hide(grant_events);
    hide(effect_events);
    let popped = State { stack: s.stack.drop_last(), ..s };
    let u = give(popped, s.active);
    let effects = effects_of_item(s.cards, item);
    assert(u == held_by(popped, u));
    lemma_effects_unseen(popped, u, item, effects);
    lemma_effects_whoever(u, u, item, effects);
    assert(u == held_by(u, u));
    assert(has_legal_target(popped, item) == has_legal_target(u, item));
    let said = (if runs {
        effect_events(u, item, effects)
    } else {
        seq![crate::events::Event::IllegalTarget]
    }) + (if item.ability is None {
        seq![crate::events::Event::PutInGraveyard(item.controller, item.card)]
    } else {
        Seq::empty()
    });
    assert(resolve_events(s) =~= seq![crate::events::Event::Resolving] + said + grant_events(
        resolve(s),
        s.active,
        false,
    ));
}

/// The events a move starts with, read from the table before anything changes.
pub open spec fn move_opening(s: State, m: Move) -> Seq<crate::events::Event> {
    let side = s.actor();
    let field = s.player(side).battlefield;
    match m {
        Move::PlayLand(card) => seq![crate::events::Event::LandPlayed(side, card, s.next)],
        Move::Cast(card, spend, target) => seq![
            crate::events::Event::SpellCast(side, card, target),
            crate::events::Event::ManaSpent(side, spend),
        ],
        Move::Attack(number) => {
            let p = field[find(field, number)];
            (if s.cards[p.card as int].keywords.vigilance || p.granted.vigilance {
                Seq::empty()
            } else {
                seq![crate::events::Event::BecameTapped(number)]
            }) + seq![crate::events::Event::Declared(number)]
        },
        Move::Block(blocker, attacker) => seq![crate::events::Event::Blocked(blocker, attacker)],
        Move::Assign(blocker) => seq![crate::events::Event::Assigned(blocker)],
        Move::Discard(card) => seq![crate::events::Event::Discarded(side, card)],
        Move::Keep(number) => {
            let card = field[find(field, number)].card;
            field.filter(goes_with(card, number)).map_values(
                |p: Permanent<nat>|
                    crate::events::Event::Died(side, p.number, p.card, Death::Legend),
            )
        },
        _ => Seq::empty(),
    }
}

/// The events of a move after those it starts with, but for the priority that
/// [`owed`] gives.
pub open spec fn move_rest(s: State, m: Move) -> Seq<crate::events::Event> {
    let side = s.actor();
    let me = s.player(side);
    let after = match effect_of_move(s, m) {
        Step::Next(t) => t,
        Step::Won(_) => s,
    };
    match m {
        Move::PlayLand(..) | Move::Cast(..) => grant_events(after, side, false),
        Move::Activate(..) => activate_events(s, m) + grant_events(after, side, false),
        Move::Attack(..) | Move::Block(..) => Seq::empty(),
        Move::Assign(blocker) => {
            let t = on_creature(s, blocker, assign_one());
            if left_to_give(t) > 0 {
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
            if t.player(t.active).hand.len() > HAND_LIMIT {
                Seq::empty()
            } else {
                finish_turn_events(t)
            }
        },
        Move::Keep(..) => grant_events(after, s.active, false),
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

// Spec: LOG-1.3, each move reports the events of the order.
// Why: the running code says a move's first events and then the rest, so the
// order is taken in those two parts.
pub(super) proof fn lemma_move_events(s: State, m: Move)
    ensures
        events(s, m) == move_opening(s, m) + move_rest(s, m),
{
    hide(grant_events);
    hide(activate_events);
    hide(resolve_events);
    hide(advance_events);
    hide(strike_events);
    hide(finish_turn_events);
    assert(events(s, m) =~= move_opening(s, m) + move_rest(s, m));
}

// Spec: LOG-1.3, second pass, stack empty: the step ends, and what the next
// begins with.
// Why: each step's order said alone is all the code that takes it needs.
pub(super) proof fn lemma_step_events(s: State)
    ensures
        ({
            let begin = |phase: Phase|
                enter_events(s, phase) + grant_events(
                    give(enter(s, phase), s.active),
                    s.active,
                    false,
                );
            let t = enter(s, Phase::Cleanup);
            let second = give(enter(s, Phase::SecondMain), s.active);
            &&& s.phase is Draw ==> advance_events(s) == begin(Phase::FirstMain)
            &&& s.phase is FirstMain ==> advance_events(s) == begin(Phase::BeginCombat)
            &&& s.phase is BeginCombat ==> advance_events(s) == enter_events(
                s,
                Phase::DeclareAttackers,
            ) + seq![crate::events::Event::Await(s.active, Awaited::Attacks)]
            &&& s.phase is DeclareAttackers && s.attacked ==> advance_events(s) == enter_events(
                s,
                Phase::DeclareBlockers,
            ) + seq![crate::events::Event::Await(s.active.spec_other(), Awaited::Blocks)]
            &&& s.phase is DeclareAttackers && !s.attacked ==> advance_events(s) == begin(
                Phase::EndCombat,
            )
            &&& s.phase is CombatDamage ==> advance_events(s) == begin(Phase::EndCombat)
            &&& s.phase is EndCombat ==> advance_events(s) == enter_events(s, Phase::SecondMain)
                + seq![crate::events::Event::CombatEnded] + grant_events(
                State {
                    a: all_permanents(second.a, |p: Permanent<nat>| leave_combat(p)),
                    b: all_permanents(second.b, |p: Permanent<nat>| leave_combat(p)),
                    ..second
                },
                s.active,
                false,
            )
            &&& s.phase is SecondMain ==> advance_events(s) == begin(Phase::End)
            &&& s.phase is End ==> advance_events(s) == enter_events(s, Phase::Cleanup) + if t.player(
                t.active,
            ).hand.len() > HAND_LIMIT {
                seq![crate::events::Event::Await(t.active, Awaited::Discard)]
            } else {
                finish_turn_events(t)
            }
        }),
{
    hide(grant_events);
    hide(enter_events);
    hide(finish_turn_events);
}

/// The parts of an ability's cost, as `pay`, `tap` and `sacrifice`.
pub(super) fn report_cost(
    item: StackItem<usize>,
    spend: Five<usize>,
    mana: bool,
    taps: bool,
    sacrifices: bool,
    log: &mut dyn Log,
)
    ensures
        final(log)@ == old(log)@ + (if mana {
            seq![event_of(Event::ManaSpent(item.controller, spend))]
        } else {
            Seq::empty()
        }) + (if taps {
            seq![event_of(Event::BecameTapped(item.source))]
        } else {
            Seq::empty()
        }) + (if sacrifices {
            seq![event_of(Event::Sacrificed(item.controller, item.source, item.card))]
        } else {
            Seq::empty()
        }),
{
    if mana {
        log.say(Event::ManaSpent(item.controller, spend));
    }
    if taps {
        log.say(Event::BecameTapped(item.source));
    }
    if sacrifices {
        log.say(Event::Sacrificed(item.controller, item.source, item.card));
    }
    assert(final(log)@ =~= old(log)@ + (if mana {
        seq![event_of(Event::ManaSpent(item.controller, spend))]
    } else {
        Seq::empty()
    }) + (if taps {
        seq![event_of(Event::BecameTapped(item.source))]
    } else {
        Seq::empty()
    }) + (if sacrifices {
        seq![event_of(Event::Sacrificed(item.controller, item.source, item.card))]
    } else {
        Seq::empty()
    }));
}

impl Table {
    /// The events `m` starts with, `side` being the player who makes it.
    pub(super) fn report_opening(&self, side: Side, m: &Action, log: &mut dyn Log)
        requires
            fits(*self),
            side == state_of(*self).actor(),
            legal(state_of(*self), m@),
        ensures
            final(log)@ == old(log)@ + move_opening(state_of(*self), m@),
    {
        let ghost s = state_of(*self);
        let k = seat_of(side);
        let ghost field = s.player(side).battlefield;
        assert(field == field_of(self.seats@[k as int].battlefield@));
        proof {
            self.lemma_fit();
        }
        match *m {
            AnyMove::PlayLand(card) => log.say(Event::LandPlayed(side, card, self.next)),
            AnyMove::Cast(card, spend, target) => {
                log.say(Event::SpellCast(side, card, target));
                log.say(Event::ManaSpent(side, spend));
            },
            AnyMove::Attack(number) => {
                let i = find_on(self.seats[k].battlefield.as_slice(), number);
                let p = self.seats[k].battlefield[i];
                assert(field[i as int] == permanent(p));
                assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                if !(self.catalog.cards[p.card].keywords.vigilance || p.granted.vigilance) {
                    log.say(Event::BecameTapped(number));
                }
                log.say(Event::Declared(number));
            },
            AnyMove::Block(blocker, attacker) => log.say(Event::Blocked(blocker, attacker)),
            AnyMove::Assign(blocker) => log.say(Event::Assigned(blocker)),
            AnyMove::Discard(card) => log.say(Event::Discarded(side, card)),
            AnyMove::Keep(number) => {
                let i = find_on(self.seats[k].battlefield.as_slice(), number);
                self.report_legends(k, i, log);
            },
            _ => {},
        }
        assert(log@ =~= old(log)@ + move_opening(s, m@));
    }

    /// The creatures of that seat that die.
    pub(super) fn report_deaths(&self, k: usize, log: &mut dyn Log)
        requires
            shaped(*self),
            k < 2,
            self.fit(),
            cards_known(state_of(*self).cards.len(), state_of(*self).a),
            cards_known(state_of(*self).cards.len(), state_of(*self).b),
        ensures
            final(log)@ == old(log)@ + deaths(
                state_of(*self).cards,
                state_of(*self).player(side_of(k as int)),
                side_of(k as int),
            ),
    {
        let ghost s = state_of(*self);
        let ghost side = side_of(k as int);
        let ghost cards = s.cards;
        let ghost p = s.player(side);
        let ghost field = self.seats@[k as int].battlefield@;
        let ghost goes = |x: Permanent<nat>| dies(cards, x);
        let ghost said = died(cards, side);
        assert(p.battlefield == field_of(field));
        let who = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let mut i = 0;
        proof {
            reveal(Seq::filter);
            assert(p.battlefield.take(0) =~= Seq::empty());
            assert(old(log)@ + p.battlefield.take(0).filter(goes).map_values(said) =~= old(log)@);
        }
        while i < self.seats[k].battlefield.len()
            invariant
                shaped(*self),
                self.fit(),
                k < 2,
                who == side,
                s == state_of(*self),
                cards == s.cards,
                cards == faces_of(self.catalog.cards@),
                side == side_of(k as int),
                p == s.player(side),
                cards_known(cards.len(), p),
                p.battlefield == field_of(field),
                field == self.seats@[k as int].battlefield@,
                goes == (|x: Permanent<nat>| dies(cards, x)),
                said == died(cards, side),
                i <= field.len(),
                log@ == old(log)@ + p.battlefield.take(i as int).filter(goes).map_values(said),
            decreases field.len() - i,
        {
            let x = self.seats[k].battlefield[i];
            let ghost was = p.battlefield.take(i as int);
            let ghost now = p.battlefield.take(i + 1);
            assert(p.battlefield[i as int] == permanent(x));
            assert(now =~= was.push(permanent(x)));
            assert(x.card < cards.len());
            assert(fine(cards, self.seats@[k as int].battlefield@[i as int]));
            proof {
                reveal(Seq::filter);
                assert(now.drop_last() =~= was);
            }
            let card = &self.catalog.cards[x.card];
            assert(cards[x.card as int] == card@);
            let toughness = card.toughness + x.bonus_toughness;
            if matches!(card.kind, Kind::Creature) && (toughness == 0 || (!(
            card.keywords.indestructible || x.granted.indestructible) && (x.touched || x.damage
                >= toughness))) {
                let why = if toughness == 0 {
                    Death::Toughness
                } else {
                    Death::Damage
                };
                log.say(Event::Died(who, x.number, x.card, why));
                proof {
                    assert(now.filter(goes) =~= was.filter(goes).push(permanent(x)));
                    assert(now.filter(goes).map_values(said) =~= was.filter(goes).map_values(
                        said,
                    ).push(said(permanent(x))));
                }
            } else {
                assert(now.filter(goes) =~= was.filter(goes));
            }
            i += 1;
        }
        assert(p.battlefield.take(i as int) =~= p.battlefield);
    }

    /// What one effect does to its target, before it does it.
    pub(super) fn report_affect(
        &self,
        item: StackItem<usize>,
        effect: Deed,
        target: Target<usize>,
        log: &mut dyn Log,
    )
        requires
            shaped(*self),
            self.fit(),
            item.card < self.catalog.cards@.len(),
            targeted(effect@),
            still_there(state_of(*self), target_in(Some(target))->0),
        ensures
            final(log)@ == old(log)@ + affect_events(
                state_of(*self),
                item_in(item),
                effect@,
                target_in(Some(target))->0,
            ),
    {
        let ghost s = state_of(*self);
        let ghost said = affect_events(s, item_in(item), effect@, target_in(Some(target))->0);
        let traits = self.catalog.cards[item.card].keywords;
        assert(s.cards[item.card as int] == self.catalog.cards@[item.card as int]@);
        match (effect, target) {
            (Deed::Damage(n), _) => {
                if n > 0 && (traits.lifelink || self.source_has(item, Grant::Lifelink)) {
                    log.say(Event::LifeGained(item.controller, n));
                }
                if n > 0 {
                    let source = if item.ability.is_none() {
                        Source::Spell(item.card)
                    } else {
                        Source::Permanent(item.source)
                    };
                    let touches = traits.deathtouch || self.source_has(item, Grant::Deathtouch);
                    log.say(Event::Damaged(source, target, n, touches));
                }
            },
            (Deed::Grant(g), Target::Creature(c)) => log.say(Event::Granting(c, g)),
            (Deed::Pump(p, t), Target::Creature(c)) => log.say(Event::Pumped(c, p, t)),
            (Deed::Destroy(..), Target::Creature(c)) => {
                let mine = find_on(self.seats[0].battlefield.as_slice(), c);
                let (side, k) = if mine < self.seats[0].battlefield.len() {
                    (Side::A, 0)
                } else {
                    (Side::B, 1)
                };
                proof {
                    lemma_find(s.a.battlefield, c as nat);
                    lemma_find(s.b.battlefield, c as nat);
                }
                assert(s.player(side).battlefield == field_of(self.seats@[k as int].battlefield@));
                let i = find_on(self.seats[k].battlefield.as_slice(), c);
                let p = self.seats[k].battlefield[i];
                assert(s.player(side).battlefield[i as int] == permanent(p));
                assert(p.card < self.catalog.cards@.len());
                assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                if !(self.catalog.cards[p.card].keywords.indestructible || p.granted.indestructible) {
                    log.say(Event::Destroyed(side, c, p.card));
                }
            },
            _ => {},
        }
        assert(log@ =~= old(log)@ + said);
    }

    /// What one source does to one target; no damage is no event.
    fn report_hit(
        number: usize,
        to: Target<usize>,
        amount: usize,
        touches: bool,
        log: &mut dyn Log,
    )
        ensures
            final(log)@ == old(log)@ + dealt(
                crate::events::Source::Permanent(number as nat),
                target_in(Some(to))->0,
                amount as nat,
                touches,
            ),
    {
        if amount > 0 {
            log.say(Event::Damaged(Source::Permanent(number), to, amount, touches));
        }
        assert(log@ =~= old(log)@ + dealt(
            crate::events::Source::Permanent(number as nat),
            target_in(Some(to))->0,
            amount as nat,
            touches,
        ));
    }

    /// What the blocker takes from the creature it blocks.
    pub(super) fn taken_by(&self, mine: usize, theirs: usize, q: Permanent<usize>) -> (amount: usize)
        requires
            self.fit_to_add(),
            mine < 2,
            theirs == 1 - mine,
            assigned(permanent(q)) <= MOST_POWER,
        ensures
            amount == dealt_to(
                self.phase,
                faces_of(self.catalog.cards@),
                field_of(self.seats@[mine as int].battlefield@),
                field_of(self.seats@[theirs as int].battlefield@),
                permanent(q),
            ),
    {
        let ghost cards = faces_of(self.catalog.cards@);
        let ghost attackers = field_of(self.seats@[mine as int].battlefield@);
        if let Combat::Blocking { attacker, assigned } = q.combat {
            let j = find_on(self.seats[mine].battlefield.as_slice(), attacker);
            if j < self.seats[mine].battlefield.len() && matches!(
                self.seats[mine].battlefield[j].combat,
                Combat::Attacking { .. }
            ) {
                let p = self.seats[mine].battlefield[j];
                assert(attackers[j as int] == permanent(p));
                let (count, _) = self.blockers_of(theirs, attacker);
                assert(fine(cards, p));
                assert(cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                if count == 1 && !(self.catalog.cards[p.card].keywords.trample || p.granted.trample) {
                    self.power_of(p)
                } else {
                    assigned
                }
            } else {
                0
            }
        } else {
            0
        }
    }

    /// What one attacker deals: to its blockers, then what is over to the
    /// player.
    fn report_attacker(&self, mine: usize, theirs: usize, p: Permanent<usize>, log: &mut dyn Log)
        requires
            self.fit_to_add(),
            mine == place(self.active),
            theirs == 1 - mine,
            fine(faces_of(self.catalog.cards@), p),
        ensures
            final(log)@ == old(log)@ + attacker_events(state_of(*self), permanent(p)),
    {
        let ghost s = state_of(*self);
        let ghost cards = s.cards;
        let ghost attackers = s.player(s.active).battlefield;
        let ghost blocking = s.player(s.active.spec_other()).battlefield;
        assert(mine < 2);
        assert(attackers == field_of(self.seats@[mine as int].battlefield@));
        assert(blocking == field_of(self.seats@[theirs as int].battlefield@));
        if let Combat::Attacking { blocked } = p.combat {
            let ghost holds = |q: Permanent<nat>| blocks(q, p.number as nat);
            let ghost each = |q: Permanent<nat>|
                dealt(
                    crate::events::Source::Permanent(p.number as nat),
                    Target::Creature(q.number),
                    dealt_to(s.phase, s.cards, attackers, blocking, q),
                    has_deathtouch(s.cards, permanent(p)),
                );
            assert(cards[p.card as int] == self.catalog.cards@[p.card as int]@);
            let touches = self.catalog.cards[p.card].keywords.deathtouch || p.granted.deathtouch;
            let mut j = 0;
            proof {
                reveal(Seq::filter);
                assert(blocking.take(0) =~= Seq::empty());
                assert(blocking.take(0).filter(holds).map_values(each) =~= Seq::empty());
                assert(old(log)@ + blocking.take(0).filter(holds).map_values(each).flatten()
                    =~= old(log)@);
            }
            while j < self.seats[theirs].battlefield.len()
                invariant
                    self.fit_to_add(),
                    s == state_of(*self),
                    cards == s.cards,
                    cards == faces_of(self.catalog.cards@),
                    mine < 2,
                    theirs == 1 - mine,
                    attackers == field_of(self.seats@[mine as int].battlefield@),
                    blocking == field_of(self.seats@[theirs as int].battlefield@),
                    holds == (|q: Permanent<nat>| blocks(q, p.number as nat)),
                    each == (|q: Permanent<nat>|
                        dealt(
                            crate::events::Source::Permanent(p.number as nat),
                            Target::Creature(q.number),
                            dealt_to(s.phase, s.cards, attackers, blocking, q),
                            has_deathtouch(s.cards, permanent(p)),
                        )),
                    touches == has_deathtouch(s.cards, permanent(p)),
                    j <= blocking.len(),
                    log@ == old(log)@ + blocking.take(j as int).filter(holds).map_values(
                        each,
                    ).flatten(),
                decreases blocking.len() - j,
            {
                let q = self.seats[theirs].battlefield[j];
                let ghost was = blocking.take(j as int);
                let ghost now = blocking.take(j + 1);
                assert(blocking[j as int] == permanent(q));
                assert(fine(cards, self.seats@[theirs as int].battlefield@[j as int]));
                proof {
                    reveal(Seq::filter);
                    assert(now.drop_last() =~= was);
                }
                if matches!(q.combat, Combat::Blocking { attacker, .. } if attacker == p.number) {
                    let amount = self.taken_by(mine, theirs, q);
                    Self::report_hit(p.number, Target::Creature(q.number), amount, touches, log);
                    proof {
                        let before = was.filter(holds).map_values(each);
                        assert(now.filter(holds) =~= was.filter(holds).push(permanent(q)));
                        assert(now.filter(holds).map_values(each) =~= before.push(
                            each(permanent(q)),
                        ));
                        before.lemma_flatten_push(each(permanent(q)));
                        assert(log@ =~= old(log)@ + before.push(each(permanent(q))).flatten());
                    }
                } else {
                    assert(now.filter(holds) =~= was.filter(holds));
                }
                j += 1;
            }
            assert(blocking.take(j as int) =~= blocking);
            let power = self.power_of(p);
            let over = if !blocked {
                power
            } else if self.catalog.cards[p.card].keywords.trample || p.granted.trample {
                let (_, given) = self.blockers_of(theirs, p.number);
                proof {
                    let by = blockers(blocking, p.number as nat);
                    assert(by.map_values(|q: Permanent<nat>| assigned(q)) =~= by.map_values(
                        |p: Permanent<nat>| assigned(p),
                    ));
                }
                power.saturating_sub(given)
            } else {
                0
            };
            assert(over == player_damage(s, permanent(p)));
            Self::report_hit(p.number, Target::Player(self.active.other()), over, touches, log);
            proof {
                assert(blockers(blocking, p.number as nat) =~= blocking.filter(holds));
                assert(log@ =~= old(log)@ + attacker_events(s, permanent(p)));
            }
        } else {
            assert(old(log)@ + attacker_events(s, permanent(p)) =~= old(log)@);
        }
    }

    /// What one of the defending player's creatures deals to what it blocks.
    fn report_blocker(&self, mine: usize, q: Permanent<usize>, log: &mut dyn Log)
        requires
            self.fit_to_add(),
            mine == place(self.active),
            fine(faces_of(self.catalog.cards@), q),
        ensures
            final(log)@ == old(log)@ + blocker_events(state_of(*self), permanent(q)),
    {
        let ghost s = state_of(*self);
        let ghost attackers = s.player(s.active).battlefield;
        assert(mine < 2);
        assert(attackers == field_of(self.seats@[mine as int].battlefield@));
        if let Combat::Blocking { attacker, .. } = q.combat {
            let j = find_on(self.seats[mine].battlefield.as_slice(), attacker);
            if j < self.seats[mine].battlefield.len() && matches!(
                self.seats[mine].battlefield[j].combat,
                Combat::Attacking { .. }
            ) {
                assert(attackers[j as int] == permanent(
                    self.seats@[mine as int].battlefield@[j as int],
                ));
                assert(s.cards[q.card as int] == self.catalog.cards@[q.card as int]@);
                let touches = self.catalog.cards[q.card].keywords.deathtouch || q.granted.deathtouch;
                let amount = self.power_of(q);
                Self::report_hit(q.number, Target::Creature(attacker), amount, touches, log);
                return;
            }
        }
        assert(old(log)@ + blocker_events(s, permanent(q)) =~= old(log)@);
    }

    /// Each attacker's damage, in the order they entered.
    fn report_attackers(&self, mine: usize, theirs: usize, log: &mut dyn Log)
        requires
            self.fit_to_add(),
            mine == place(self.active),
            theirs == 1 - mine,
        ensures
            final(log)@ == old(log)@ + state_of(*self).player(
                state_of(*self).active,
            ).battlefield.map_values(
                |p: Permanent<nat>| attacker_events(state_of(*self), p),
            ).flatten(),
    {
        assert(mine < 2);
        let ghost s = state_of(*self);
        let ghost attackers = s.player(s.active).battlefield;
        let ghost each = |p: Permanent<nat>| attacker_events(s, p);
        let mut i = 0;
        proof {
            assert(attackers.take(0).map_values(each) =~= Seq::empty());
            assert(old(log)@ + attackers.take(0).map_values(each).flatten() =~= old(log)@);
        }
        while i < self.seats[mine].battlefield.len()
            invariant
                self.fit_to_add(),
                s == state_of(*self),
                mine == place(self.active),
                mine < 2,
                theirs == 1 - mine,
                attackers == field_of(self.seats@[mine as int].battlefield@),
                each == (|p: Permanent<nat>| attacker_events(s, p)),
                i <= attackers.len(),
                log@ == old(log)@ + attackers.take(i as int).map_values(each).flatten(),
            decreases attackers.len() - i,
        {
            let p = self.seats[mine].battlefield[i];
            assert(attackers[i as int] == permanent(p));
            assert(fine(faces_of(self.catalog.cards@), self.seats@[mine as int].battlefield@[i as int]));
            self.report_attacker(mine, theirs, p, log);
            proof {
                let before = attackers.take(i as int).map_values(each);
                assert(attackers.take(i + 1).map_values(each) =~= before.push(each(permanent(p))));
                before.lemma_flatten_push(each(permanent(p)));
                assert(log@ =~= old(log)@ + before.push(each(permanent(p))).flatten());
            }
            i += 1;
        }
        assert(attackers.take(i as int) =~= attackers);
    }

    /// Each blocker's damage, in the order they entered.
    fn report_blockers(&self, mine: usize, theirs: usize, log: &mut dyn Log)
        requires
            self.fit_to_add(),
            mine == place(self.active),
            theirs == 1 - mine,
        ensures
            final(log)@ == old(log)@ + state_of(*self).player(
                state_of(*self).active.spec_other(),
            ).battlefield.map_values(
                |q: Permanent<nat>| blocker_events(state_of(*self), q),
            ).flatten(),
    {
        assert(mine < 2);
        let ghost s = state_of(*self);
        let ghost blocking = s.player(s.active.spec_other()).battlefield;
        let ghost back = |q: Permanent<nat>| blocker_events(s, q);
        let mut i = 0;
        proof {
            assert(blocking.take(0).map_values(back) =~= Seq::empty());
            assert(old(log)@ + blocking.take(0).map_values(back).flatten() =~= old(log)@);
        }
        while i < self.seats[theirs].battlefield.len()
            invariant
                self.fit_to_add(),
                s == state_of(*self),
                mine == place(self.active),
                mine < 2,
                theirs == 1 - mine,
                blocking == field_of(self.seats@[theirs as int].battlefield@),
                back == (|q: Permanent<nat>| blocker_events(s, q)),
                i <= blocking.len(),
                log@ == old(log)@ + blocking.take(i as int).map_values(back).flatten(),
            decreases blocking.len() - i,
        {
            let q = self.seats[theirs].battlefield[i];
            assert(blocking[i as int] == permanent(q));
            assert(fine(faces_of(self.catalog.cards@), self.seats@[theirs as int].battlefield@[i as int]));
            self.report_blocker(mine, q, log);
            proof {
                let before = blocking.take(i as int).map_values(back);
                assert(blocking.take(i + 1).map_values(back) =~= before.push(back(permanent(q))));
                before.lemma_flatten_push(back(permanent(q)));
                assert(log@ =~= old(log)@ + before.push(back(permanent(q))).flatten());
            }
            i += 1;
        }
        assert(blocking.take(i as int) =~= blocking);
    }

    /// A damage step: the gains, A's first, then each attacker's damage and
    /// each blocker's.
    pub(super) fn report_combat(&self, log: &mut dyn Log)
        requires
            self.fit_to_add(),
        ensures
            final(log)@ == old(log)@ + combat_events(state_of(*self)),
    {
        hide(attacker_events);
        hide(blocker_events);
        hide(gain);
        let ghost s = state_of(*self);
        let mine = seat_of(self.active);
        let theirs = 1 - mine;
        log.say(Event::CombatDealt);
        self.report_gains(log);
        self.report_attackers(mine, theirs, log);
        self.report_blockers(mine, theirs, log);
        proof {
            let dealt = seq![crate::events::Event::CombatDealt];
            let a = gained(Side::A, gain(s, Side::A));
            let b = gained(Side::B, gain(s, Side::B));
            let attacking = s.player(s.active).battlefield.map_values(
                |p: Permanent<nat>| attacker_events(s, p),
            ).flatten();
            let blocking = s.player(s.active.spec_other()).battlefield.map_values(
                |q: Permanent<nat>| blocker_events(s, q),
            ).flatten();
            assert(log@ =~= old(log)@ + (dealt + a + b + attacking + blocking));
        }
    }

    /// What each side gains, A's first.
    fn report_gains(&self, log: &mut dyn Log)
        requires
            self.fit_to_add(),
        ensures
            final(log)@ == old(log)@ + gained(Side::A, gain(state_of(*self), Side::A)) + gained(
                Side::B,
                gain(state_of(*self), Side::B),
            ),
    {
        let ghost s = state_of(*self);
        let a = self.life_gain(Side::A);
        if a > 0 {
            log.say(Event::LifeGained(Side::A, a));
        }
        assert(log@ =~= old(log)@ + gained(Side::A, gain(s, Side::A)));
        let b = self.life_gain(Side::B);
        if b > 0 {
            log.say(Event::LifeGained(Side::B, b));
        }
        assert(log@ =~= old(log)@ + gained(Side::A, gain(s, Side::A)) + gained(
            Side::B,
            gain(s, Side::B),
        ));
    }

    /// The mana of each of a mana ability's effects.
    pub(super) fn report_mana(&self, item: StackItem<usize>, log: &mut dyn Log)
        requires
            shaped(*self),
            item.card < self.catalog.cards@.len(),
            item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
        ensures
            final(log)@ == old(log)@ + effects_of_item(
                state_of(*self).cards,
                item_in(item),
            ).map_values(
                |e: Effect|
                    match e {
                        Effect::AddMana(mana) => crate::events::Event::ManaAdded(
                            item.controller,
                            mana,
                        ),
                        _ => crate::events::Event::IllegalTarget,
                    },
            ),
    {
        let ghost effects = effects_of_item(state_of(*self).cards, item_in(item));
        let ghost said = |e: Effect|
            match e {
                Effect::AddMana(mana) => crate::events::Event::ManaAdded(item.controller, mana),
                _ => crate::events::Event::IllegalTarget,
            };
        let n = self.effect_count(item);
        let mut j = 0;
        proof {
            assert(effects.take(0).map_values(said) =~= Seq::empty());
            assert(old(log)@ + effects.take(0).map_values(said) =~= old(log)@);
        }
        while j < n
            invariant
                shaped(*self),
                item.card < self.catalog.cards@.len(),
                item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
                effects == effects_of_item(faces_of(self.catalog.cards@), item_in(item)),
                said == (|e: Effect|
                    match e {
                        Effect::AddMana(mana) => crate::events::Event::ManaAdded(
                            item.controller,
                            mana,
                        ),
                        _ => crate::events::Event::IllegalTarget,
                    }),
                j <= n == effects.len(),
                log@ == old(log)@ + effects.take(j as int).map_values(said),
            decreases n - j,
        {
            if let Deed::AddMana(mana) = self.effect_at(item, j) {
                log.say(Event::ManaAdded(item.controller, mana));
            } else {
                log.say(Event::IllegalTarget);
            }
            assert(effects.take(j + 1).map_values(said) =~= effects.take(j as int).map_values(
                said,
            ).push(said(effects[j as int])));
            j += 1;
        }
        assert(effects.take(j as int) =~= effects);
    }

    /// The others of the kept permanent's card go to the graveyard.
    pub(super) fn report_legends(&self, k: usize, i: usize, log: &mut dyn Log)
        requires
            shaped(*self),
            k < 2,
            i < self.seats@[k as int].battlefield@.len(),
        ensures
            ({
                let side = side_of(k as int);
                let field = state_of(*self).player(side).battlefield;
                let chosen = field[i as int];
                final(log)@ == old(log)@ + field.filter(
                    goes_with(chosen.card, chosen.number),
                ).map_values(
                    |p: Permanent<nat>|
                        crate::events::Event::Died(side, p.number, p.card, Death::Legend),
                )
            }),
    {
        let ghost side = side_of(k as int);
        let ghost field = state_of(*self).player(side).battlefield;
        assert(field == field_of(self.seats@[k as int].battlefield@));
        let chosen = self.seats[k].battlefield[i];
        let who = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let ghost goes = goes_with(chosen.card as nat, chosen.number as nat);
        let ghost said = |p: Permanent<nat>|
            crate::events::Event::Died(side, p.number, p.card, Death::Legend);
        assert(field[i as int] == permanent(chosen));
        let mut j = 0;
        proof {
            reveal(Seq::filter);
            assert(field.take(0) =~= Seq::empty());
            assert(old(log)@ + field.take(0).filter(goes).map_values(said) =~= old(log)@);
        }
        while j < self.seats[k].battlefield.len()
            invariant
                shaped(*self),
                k < 2,
                who == side,
                field == field_of(self.seats@[k as int].battlefield@),
                goes == goes_with(chosen.card as nat, chosen.number as nat),
                said == (|p: Permanent<nat>|
                    crate::events::Event::Died(side, p.number, p.card, Death::Legend)),
                j <= field.len(),
                log@ == old(log)@ + field.take(j as int).filter(goes).map_values(said),
            decreases field.len() - j,
        {
            let x = self.seats[k].battlefield[j];
            let ghost was = field.take(j as int);
            let ghost now = field.take(j + 1);
            assert(field[j as int] == permanent(x));
            proof {
                reveal(Seq::filter);
                assert(now.drop_last() =~= was);
            }
            if !(x.card != chosen.card || x.number == chosen.number) {
                log.say(Event::Died(who, x.number, x.card, Death::Legend));
                proof {
                    assert(now.filter(goes) =~= was.filter(goes).push(permanent(x)));
                    assert(now.filter(goes).map_values(said) =~= was.filter(goes).map_values(
                        said,
                    ).push(said(permanent(x))));
                }
            } else {
                assert(now.filter(goes) =~= was.filter(goes));
            }
            j += 1;
        }
        assert(field.take(j as int) =~= field);
    }
}

} // verus!
