//! The code that plays, held to [`crate::rules`] by what each function
//! `ensures`.

#[cfg(verus_only)]
use crate::bounds::*;
#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::{Five, Grant, Keywords, Kind, NO_KEYWORDS};
#[cfg(verus_only)]
use crate::cards::MOST_CARDS;
#[cfg(verus_only)]
use crate::catalog::viewed;
#[cfg(verus_only)]
use crate::counting::*;
#[cfg(verus_only)]
use crate::deck::*;
use crate::deck_list::Deck;
#[cfg(verus_only)]
use crate::deck_list::entries_of;
use crate::greedy::Catalog;
#[cfg(verus_only)]
use crate::greedy::{lemma_tame, MOST_POOL};
#[cfg(verus_only)]
use crate::invariants::{formed, lemma_run_formed};
#[cfg(verus_only)]
use crate::proofs::*;
#[cfg(verus_only)]
use crate::invariants::*;
use crate::load::{Card, Deed, Item, Node, read_catalog};
#[cfg(verus_only)]
use crate::load::{faces_of, tree, widen};
use crate::rules::*;
#[cfg(verus_only)]
use crate::sums::*;
use crate::strategy::{Greedy, Sight};
use crate::events::{Awaited, Event, Kept, Log, Loss, Unkept};
#[cfg(verus_only)]
use crate::events::*;
#[cfg(verus_only)]
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
use std::rc::Rc;
use turn_game::{Game, Side, Step, play_out};
use vstd::pervasive::unreached;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

// The program adds up the power of as many creatures as two decks hold.
#[cfg_attr(not(verus_only), allow(unused_braces))]
global size_of usize == 8;

/// A move, as the program makes it.
pub type Action = AnyMove<usize, Five<usize>>;

pub open spec fn target_in(target: Option<Target<usize>>) -> Option<Target<nat>> {
    match target {
        Some(Target::Player(side)) => Some(Target::Player(side)),
        Some(Target::Creature(n)) => Some(Target::Creature(n as nat)),
        None => None,
    }
}

impl View for AnyMove<usize, Five<usize>> {
    type V = Move;

    open spec fn view(&self) -> Move {
        match *self {
            AnyMove::PlayLand(card) => AnyMove::PlayLand(card as nat),
            AnyMove::Cast(card, spend, target) => AnyMove::Cast(
                card as nat,
                widen(spend),
                target_in(target),
            ),
            AnyMove::Activate(number, ability, spend, target) => AnyMove::Activate(
                number as nat,
                ability as nat,
                widen(spend),
                target_in(target),
            ),
            AnyMove::Attack(number) => AnyMove::Attack(number as nat),
            AnyMove::Block(blocker, attacker) => AnyMove::Block(blocker as nat, attacker as nat),
            AnyMove::Assign(blocker) => AnyMove::Assign(blocker as nat),
            AnyMove::Discard(card) => AnyMove::Discard(card as nat),
            AnyMove::Keep(number) => AnyMove::Keep(number as nat),
            AnyMove::Pass => AnyMove::Pass,
            AnyMove::Done => AnyMove::Done,
        }
    }
}

/// `keywords` with one more granted.
fn grant_to(keywords: Keywords, g: Grant) -> (all: Keywords)
    ensures
        all == granted(keywords, g),
{
    let mut all = keywords;
    match g {
        Grant::FirstStrike => all.first_strike = true,
        Grant::Trample => all.trample = true,
        Grant::Indestructible => all.indestructible = true,
        Grant::Hexproof => all.hexproof = true,
        Grant::Deathtouch => all.deathtouch = true,
        Grant::Lifelink => all.lifelink = true,
        Grant::Vigilance => all.vigilance = true,
    }
    all
}

/// What an effect does to a creature, as `affect` has it.
pub open spec fn struck(s: State, effect: Effect, c: nat, touched: bool) -> State {
    match effect {
        Effect::Damage(n) => on_creature(
            s,
            c,
            |x: Permanent<nat>| Permanent { damage: x.damage + n, touched: x.touched || touched, ..x },
        ),
        Effect::Grant(g) => on_creature(
            State { grants: s.grants.push((c, g)), ..s },
            c,
            |x: Permanent<nat>| Permanent { granted: granted(x.granted, g), ..x },
        ),
        Effect::Pump(p, t) => on_creature(
            s,
            c,
            |x: Permanent<nat>| Permanent {
                bonus_power: x.bonus_power + p,
                bonus_toughness: x.bonus_toughness + t,
                ..x
            },
        ),
        Effect::Destroy(..) => {
            let side = if on_field(s.a.battlefield, c) {
                Side::A
            } else {
                Side::B
            };
            let field = s.player(side).battlefield;
            if s.cards[field[find(field, c)].card as int].keywords.indestructible || field[find(
                field,
                c,
            )].granted.indestructible {
                s
            } else {
                s.with(side, destroyed(s.player(side), c))
            }
        },
        Effect::AddMana(_) => s,
    }
}

pub open spec fn card_in(card: HandCard<usize>) -> HandCard<nat> {
    match card {
        HandCard::Known(card) => HandCard::Known(card as nat),
        HandCard::Unknown => HandCard::Unknown,
    }
}

pub open spec fn combat_in(combat: Combat<usize>) -> Combat<nat> {
    match combat {
        Combat::Idle => Combat::Idle,
        Combat::Attacking { blocked } => Combat::Attacking { blocked },
        Combat::Blocking { attacker, assigned } => Combat::Blocking {
            attacker: attacker as nat,
            assigned: assigned as nat,
        },
    }
}

pub open spec fn permanent(p: Permanent<usize>) -> Permanent<nat> {
    Permanent {
        number: p.number as nat,
        card: p.card as nat,
        tapped: p.tapped,
        since_turn_began: p.since_turn_began,
        damage: p.damage as nat,
        touched: p.touched,
        granted: p.granted,
        struck_early: p.struck_early,
        bonus_power: p.bonus_power as nat,
        bonus_toughness: p.bonus_toughness as nat,
        combat: combat_in(p.combat),
    }
}

pub open spec fn item_in(x: StackItem<usize>) -> StackItem<nat> {
    StackItem {
        controller: x.controller,
        card: x.card as nat,
        source: x.source as nat,
        ability: match x.ability {
            Some(a) => Some(a as nat),
            None => None,
        },
        target: target_in(x.target),
    }
}

pub open spec fn hand_of(hand: Seq<HandCard<usize>>) -> Seq<HandCard<nat>> {
    hand.map_values(|card: HandCard<usize>| card_in(card))
}

pub open spec fn field_of(battlefield: Seq<Permanent<usize>>) -> Seq<Permanent<nat>> {
    battlefield.map_values(|p: Permanent<usize>| permanent(p))
}

pub open spec fn stack_of(stack: Seq<StackItem<usize>>) -> Seq<StackItem<nat>> {
    stack.map_values(|x: StackItem<usize>| item_in(x))
}

pub open spec fn cards_of(cards: Seq<usize>) -> Seq<nat> {
    cards.map_values(|card: usize| card as nat)
}

const NO_MANA: Five<usize> = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };

/// One player's side of the table.
pub struct Seat {
    pub life: usize,
    pub deck: Vec<usize>,
    pub hand: Vec<HandCard<usize>>,
    pub library: Vec<usize>,
    /// How many cards of `library` have been drawn.
    pub drawn: usize,
    pub battlefield: Vec<Permanent<usize>>,
    pub graveyard: Vec<usize>,
    pub pool: Five<usize>,
    pub land_allowance: usize,
    pub lands_played: usize,
}

impl View for Seat {
    type V = Player;

    open spec fn view(&self) -> Player {
        Player {
            life: self.life as nat,
            deck: cards_of(self.deck@),
            hand: hand_of(self.hand@),
            library: cards_of(self.library@.skip(self.drawn as int)),
            battlefield: field_of(self.battlefield@),
            graveyard: cards_of(self.graveyard@),
            pool: widen(self.pool),
            land_allowance: self.land_allowance as nat,
            lands_played: self.lands_played as nat,
        }
    }
}

/// The game between two moves. `seats` are A's and B's.
pub struct Table {
    pub catalog: Rc<Catalog>,
    pub turn: usize,
    pub phase: Phase,
    pub active: Side,
    pub priority: Option<Side>,
    pub passed: bool,
    pub attacked: bool,
    pub stack: Vec<StackItem<usize>>,
    pub grants: Vec<(usize, Grant)>,
    pub next: usize,
    pub seats: Vec<Seat>,
}

pub open spec fn state_of(table: Table) -> State {
    State {
        cards: faces_of(table.catalog.cards@),
        turn: table.turn as nat,
        phase: table.phase,
        active: table.active,
        priority: table.priority,
        passed: table.passed,
        attacked: table.attacked,
        stack: stack_of(table.stack@),
        grants: table.grants@.map_values(|x: (usize, Grant)| (x.0 as nat, x.1)),
        next: table.next as nat,
        a: table.seats@[0]@,
        b: table.seats@[1]@,
    }
}

/// The shape of a table: two seats of cards still to draw from, and a catalog
/// in order.
pub open spec fn shaped(table: Table) -> bool {
    &&& table.catalog.wf()
    &&& table.seats@.len() == 2
    &&& table.seats@[0].drawn <= table.seats@[0].library@.len()
    &&& table.seats@[1].drawn <= table.seats@[1].library@.len()
}

/// What the code needs of a table.
pub open spec fn fits(table: Table) -> bool {
    &&& shaped(table)
    &&& playable(state_of(table))
    &&& bounded(state_of(table))
    &&& tame(state_of(table).cards)
}

/// Where a side's seat is.
pub open spec fn place(side: Side) -> int {
    match side {
        Side::A => 0,
        Side::B => 1,
    }
}

fn seat_of(side: Side) -> (k: usize)
    ensures
        k == place(side),
        k < 2,
{
    match side {
        Side::A => 0,
        Side::B => 1,
    }
}

/// Where the first permanent of this number is; the length if there is none.
pub fn find_on(field: &[Permanent<usize>], number: usize) -> (i: usize)
    ensures
        i == find(field_of(field@), number as nat),
        i <= field@.len(),
        i < field@.len() ==> field@[i as int].number == number,
{
    let ghost all = field_of(field@);
    let mut i = 0;
    assert(all.skip(0) =~= all);
    while i < field.len() && field[i].number != number
        invariant
            i <= field@.len(),
            all == field_of(field@),
            find(all, number as nat) == i + find(all.skip(i as int), number as nat),
        decreases field@.len() - i,
    {
        assert(all.skip(i as int).drop_first() =~= all.skip(i + 1));
        assert(all.skip(i as int)[0] == permanent(field@[i as int]));
        i += 1;
    }
    proof {
        if i < field@.len() {
            assert(all.skip(i as int)[0] == permanent(field@[i as int]));
        }
    }
    i
}

/// Takes the first `card` from the hand.
fn discard_from(hand: &mut Vec<HandCard<usize>>, card: usize)
    requires
        copies_in(hand_of(old(hand)@), card as nat) > 0,
    ensures
        hand_of(final(hand)@) == without(hand_of(old(hand)@), card as nat),
{
    let ghost held = hand_of(hand@);
    proof {
        lemma_without(held, card as nat);
    }
    let mut i = 0;
    while i < hand.len() && !matches!(hand[i], HandCard::Known(c) if c == card)
        invariant
            i <= hand@.len(),
            *hand == *old(hand),
            held == hand_of(hand@),
            place_of(held, card as nat, 0) == place_of(held, card as nat, i as int),
            i <= place_of(held, card as nat, 0) < held.len(),
            held[place_of(held, card as nat, 0)] == HandCard::Known(card as nat),
        decreases hand@.len() - i,
    {
        assert(held[i as int] == card_in(hand@[i as int]));
        i += 1;
    }
    assert(held[i as int] == card_in(hand@[i as int]));
    hand.remove(i);
    assert(hand_of(hand@) =~= without(held, card as nat));
}

impl Table {
    // ---- Small changes. ----

    fn set_permanent(&mut self, k: usize, i: usize, p: Permanent<usize>)
        requires
            shaped(*old(self)),
            k < 2,
            i < old(self).seats@[k as int].battlefield@.len(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == ({
                let s = state_of(*old(self));
                let side = if k == 0 {
                    Side::A
                } else {
                    Side::B
                };
                let q = s.player(side);
                s.with(
                    side,
                    Player { battlefield: q.battlefield.update(i as int, permanent(p)), ..q },
                )
            }),
            final(self).seats@[k as int].battlefield@ == old(self).seats@[k as int].battlefield@.update(
                i as int,
                p,
            ),
            final(self).seats@[1 - k] == old(self).seats@[1 - k],
            // Nothing else is touched.
            final(self).seats@[k as int] == (Seat {
                battlefield: final(self).seats@[k as int].battlefield,
                ..old(self).seats@[k as int]
            }),
            *final(self) == (Table { seats: final(self).seats, ..*old(self) }),
    {
        let ghost before = self.seats@[k as int].battlefield@;
        self.seats[k].battlefield.set(i, p);
        assert(field_of(before.update(i as int, p)) =~= field_of(before).update(
            i as int,
            permanent(p),
        ));
    }

    /// Both pools empty, and the step or phase `phase` begins.
    fn enter(&mut self, phase: Phase, log: &mut dyn Log)
        requires
            shaped(*old(self)),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == enter(state_of(*old(self)), phase),
            final(log)@ == old(log)@ + enter_events(state_of(*old(self)), phase),
            final(self).catalog == old(self).catalog,
            forall|k: int|
                0 <= k < 2 ==> (#[trigger] final(self).seats@[k]).battlefield == old(
                    self,
                ).seats@[k].battlefield,
    {
        let ghost s = state_of(*self);
        let a = self.seats[0].pool;
        if !(a.w == 0 && a.u == 0 && a.b == 0 && a.r == 0 && a.g == 0) {
            log.say(Event::PoolEmptied(Side::A));
        }
        let b = self.seats[1].pool;
        if !(b.w == 0 && b.u == 0 && b.b == 0 && b.r == 0 && b.g == 0) {
            log.say(Event::PoolEmptied(Side::B));
        }
        log.say(Event::StepBegun(phase));
        proof {
            assert((a.w == 0 && a.u == 0 && a.b == 0 && a.r == 0 && a.g == 0) <==> s.a.pool
                == no_mana()) by {
                assert(s.a.pool.at(0) == a.w && s.a.pool.at(1) == a.u && s.a.pool.at(2) == a.b);
                assert(s.a.pool.at(3) == a.r && s.a.pool.at(4) == a.g);
                assert(s.a.pool == no_mana() <==> s.a.pool =~= no_mana());
            }
            assert((b.w == 0 && b.u == 0 && b.b == 0 && b.r == 0 && b.g == 0) <==> s.b.pool
                == no_mana()) by {
                assert(s.b.pool.at(0) == b.w && s.b.pool.at(1) == b.u && s.b.pool.at(2) == b.b);
                assert(s.b.pool.at(3) == b.r && s.b.pool.at(4) == b.g);
                assert(s.b.pool == no_mana() <==> s.b.pool =~= no_mana());
            }
            assert(log@ =~= old(log)@ + enter_events(s, phase));
        }
        self.phase = phase;
        self.seats[0].pool = NO_MANA;
        self.seats[1].pool = NO_MANA;
        assert(widen(NO_MANA) == no_mana());
    }

    fn give(&mut self, side: Side)
        requires
            shaped(*old(self)),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == give(state_of(*old(self)), side),
            final(self).catalog == old(self).catalog,
            forall|k: int|
                0 <= k < 2 ==> (#[trigger] final(self).seats@[k]).battlefield == old(
                    self,
                ).seats@[k].battlefield,
    {
        self.priority = Some(side);
        self.passed = false;
    }

    /// Removes combat from a side's permanents, or mends them, or untaps them.
    fn refresh(&mut self, k: usize, what: Refresh)
        requires
            shaped(*old(self)),
            k < 2,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == ({
                let s = state_of(*old(self));
                let side = if k == 0 {
                    Side::A
                } else {
                    Side::B
                };
                s.with(side, all_permanents(s.player(side), what.change()))
            }),
    {
        let ghost s = state_of(*self);
        let ghost before = self.seats@[k as int].battlefield@;
        let ghost side = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let ghost change = what.change();
        let mut i = 0;
        while i < self.seats[k].battlefield.len()
            invariant
                shaped(*self),
                k < 2,
                i <= before.len(),
                change == what.change(),
                self.seats@[k as int].battlefield@.len() == before.len(),
                forall|j: int|
                    0 <= j < i ==> permanent(#[trigger] self.seats@[k as int].battlefield@[j])
                        == change(permanent(before[j])),
                forall|j: int|
                    i <= j < before.len() ==> #[trigger] self.seats@[k as int].battlefield@[j]
                        == before[j],
                self.catalog == old(self).catalog,
                self.turn == old(self).turn,
                self.phase == old(self).phase,
                self.active == old(self).active,
                self.priority == old(self).priority,
                self.passed == old(self).passed,
                self.attacked == old(self).attacked,
                self.stack == old(self).stack,
                self.grants == old(self).grants,
                self.next == old(self).next,
                self.seats@[1 - k] == old(self).seats@[1 - k],
                self.seats@[k as int] == (Seat {
                    battlefield: self.seats@[k as int].battlefield,
                    ..old(self).seats@[k as int]
                }),
            decreases before.len() - i,
        {
            let p = self.seats[k].battlefield[i];
            let q = match what {
                Refresh::LeaveCombat => Permanent { combat: Combat::Idle, ..p },
                Refresh::Mend => Permanent {
                    damage: 0,
                    touched: false,
                    granted: NO_KEYWORDS,
                    struck_early: false,
                    bonus_power: 0,
                    bonus_toughness: 0,
                    ..p
                },
                Refresh::Untap => Permanent { tapped: false, since_turn_began: true, ..p },
            };
            assert(permanent(q) == change(permanent(p)));
            self.set_permanent(k, i, q);
            i += 1;
        }
        proof {
            assert(field_of(self.seats@[k as int].battlefield@) =~= field_of(before).map_values(
                change,
            ));
            assert(self.seats@[k as int]@ == all_permanents(s.player(side), change));
        }
    }

    // ---- Turns. ----

    fn end_turn(&mut self, log: &mut dyn Log)
        requires
            shaped(*old(self)),
            old(self).turn <= 2 * MOST_CARDS + 1,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == end_turn(state_of(*old(self))),
            final(log)@ == old(log)@ + turn_over(state_of(*old(self))),
    {
        let ghost s = state_of(*self);
        log.say(Event::CleanedUp);
        log.say(Event::TurnBegun(self.turn + 1, self.active.other()));
        log.say(Event::Untapped(self.active.other()));
        self.enter(Phase::Upkeep, log);
        assert(log@ =~= old(log)@ + turn_over(s));
        self.refresh(0, Refresh::Mend);
        self.refresh(1, Refresh::Mend);
        self.turn += 1;
        self.grants.clear();
        self.active = self.active.other();
        let k = seat_of(self.active);
        self.refresh(k, Refresh::Untap);
        self.seats[k].lands_played = 0;
        let active = self.active;
        self.give(active);
        proof {
            assert((|p: Permanent<nat>| mend(p)) =~= Refresh::Mend.change());
            assert((|p: Permanent<nat>| untapped(p)) =~= Refresh::Untap.change());
            assert(state_of(*self).grants =~= Seq::empty());
        }
    }

    fn cleanup(&mut self, log: &mut dyn Log)
        requires
            shaped(*old(self)),
            old(self).turn <= 2 * MOST_CARDS + 1,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == cleanup(state_of(*old(self))),
            final(log)@ == old(log)@ + if state_of(*old(self)).player(
                state_of(*old(self)).active,
            ).hand.len() > HAND_LIMIT {
                Seq::empty()
            } else {
                turn_over(state_of(*old(self)))
            },
    {
        let k = seat_of(self.active);
        if self.seats[k].hand.len() > HAND_LIMIT {
            self.priority = None;
            self.passed = false;
            assert(log@ =~= old(log)@ + Seq::<crate::events::Event>::empty());
        } else {
            self.end_turn(log);
        }
    }

    /// Only creatures still in combat can add an earlier damage step.
    fn has_early(&self, k: usize) -> (found: bool)
        requires
            self.fit(),
            k < 2,
        ensures
            found == has_early(faces_of(self.catalog.cards@), field_of(self.seats@[k as int].battlefield@)),
    {
        let ghost field = field_of(self.seats@[k as int].battlefield@);
        let ghost cards = faces_of(self.catalog.cards@);
        let mut i = 0;
        while i < self.seats[k].battlefield.len()
            invariant
                self.fit(),
                k < 2,
                i <= field.len(),
                field == field_of(self.seats@[k as int].battlefield@),
                cards == faces_of(self.catalog.cards@),
                forall|j: int| 0 <= j < i ==> {
                    let p = #[trigger] field[j];
                    let kw = cards[p.card as int].keywords;
                    p.combat is Idle || !(kw.first_strike || p.granted.first_strike || kw.double_strike)
                },
            decreases field.len() - i,
        {
            let p = self.seats[k].battlefield[i];
            assert(field[i as int] == permanent(p));
            assert(fine(cards, p));
            assert(cards[p.card as int] == self.catalog.cards@[p.card as int]@);
            let kw = self.catalog.cards[p.card].keywords;
            if !matches!(p.combat, Combat::Idle) && (kw.first_strike || p.granted.first_strike || kw.double_strike) {
                assert(has_early(cards, field));
                return true;
            }
            i += 1;
        }
        false
    }

    /// The power available in this damage step.
    fn power_of(&self, p: Permanent<usize>) -> (power: usize)
        requires
            shaped(*self),
            p.card < self.catalog.cards@.len(),
            faces_of(self.catalog.cards@)[p.card as int].power <= 20,
            p.bonus_power <= MOST_POWER,
        ensures
            power == combat_power(faces_of(self.catalog.cards@), permanent(p), self.phase),
            power <= MOST_POWER + 20,
    {
        assert(faces_of(self.catalog.cards@)[p.card as int] == self.catalog.cards@[p.card as int]@);
        let card = &self.catalog.cards[p.card];
        let strikes = if matches!(self.phase, Phase::EarlyDamage) {
            card.keywords.first_strike || p.granted.first_strike
        } else {
            !p.struck_early
        };
        if card.keywords.double_strike || strikes {
            card.power + p.bonus_power
        } else {
            0
        }
    }

    /// Whether what is added to a permanent's numbers is in range.
    pub open spec fn fit(&self) -> bool {
        &&& shaped(*self)
        &&& forall|k: int, i: int|
            0 <= k < 2 && 0 <= i < self.seats@[k].battlefield@.len() ==> fine(
                faces_of(self.catalog.cards@),
                #[trigger] self.seats@[k].battlefield@[i],
            )
        &&& self.seats@[0].battlefield@.len() <= MOST_CARDS
        &&& self.seats@[1].battlefield@.len() <= MOST_CARDS
    }

    /// Enough room for combat damage and simultaneous life gain.
    pub open spec fn fit_to_add(&self) -> bool {
        &&& self.fit()
        &&& self.seats@[0].life <= MOST_LIFE
        &&& self.seats@[1].life <= MOST_LIFE
        &&& forall|k: int, i: int|
            0 <= k < 2 && 0 <= i < self.seats@[k].battlefield@.len() ==> (
            #[trigger] self.seats@[k].battlefield@[i]).damage <= MOST_DAMAGE
    }

    // Spec: SAFE-1, no number overflows.
    // Why: a state within bounds has numbers the code can hold.
    proof fn lemma_fit(&self)
        requires
            shaped(*self),
            cards_known(state_of(*self).cards.len(), state_of(*self).a),
            cards_known(state_of(*self).cards.len(), state_of(*self).b),
            bounded(state_of(*self)),
            tame(state_of(*self).cards),
        ensures
            self.fit_to_add(),
    {
        self.lemma_fit_as(state_of(*self));
    }

    // Spec: SAFE-1, no number overflows.
    // Why: part way through a list, the bounds are those of the state with the
    // spell already in its graveyard, which has the same numbers.
    proof fn lemma_fit_as(&self, s: State)
        requires
            shaped(*self),
            cards_known(s.cards.len(), s.a),
            cards_known(s.cards.len(), s.b),
            bounded(s),
            tame(s.cards),
            s.cards == state_of(*self).cards,
            s.a.battlefield == state_of(*self).a.battlefield,
            s.b.battlefield == state_of(*self).b.battlefield,
            s.a.life == state_of(*self).a.life,
            s.b.life == state_of(*self).b.life,
        ensures
            self.fit_to_add(),
    {
        lemma_budget(s);
        assert forall|k: int, i: int|
            0 <= k < 2 && 0 <= i < self.seats@[k].battlefield@.len() implies {
            &&& fine(faces_of(self.catalog.cards@), #[trigger] self.seats@[k].battlefield@[i])
            &&& self.seats@[k].battlefield@[i].damage <= MOST_DAMAGE
        } by {
            let side = if k == 0 {
                Side::A
            } else {
                Side::B
            };
            let field = s.player(side).battlefield;
            let p = self.seats@[k].battlefield@[i];
            assert(field[i] == permanent(p));
            assert(permanent_bounded(s.cards, combat_limit(s), field[i], budget(s), s.stack.len()));
            assert(cards_known(s.cards.len(), s.player(side)));
            assert(p.card < s.cards.len());
            assert(s.cards[p.card as int].power <= 20);
            assert(field[i].damage <= combat_limit(s) + MOST_ADDED * budget(s));
        }
        assert(s.a.battlefield.len() <= zones(s, Side::A));
        assert(s.b.battlefield.len() <= zones(s, Side::B));
    }

    /// The power of the creatures blocking the permanent of this number.
    // Verus has no `let` chains.
    #[allow(clippy::collapsible_if)]
    fn blocking_power(&self, k: usize, number: usize) -> (result: (usize, bool))
        requires
            self.fit_to_add(),
            k < 2,
        ensures
            result.0 == total(
                blockers(field_of(self.seats@[k as int].battlefield@), number as nat).map_values(
                    |q: Permanent<nat>| combat_power(faces_of(self.catalog.cards@), q, self.phase),
                ),
            ),
            result.0 <= MOST_CARDS * (MOST_POWER + 20),
            result.1 == touched_by_blockers(self.phase, faces_of(self.catalog.cards@),
                field_of(self.seats@[k as int].battlefield@), number as nat,
                self.seats@[k as int].battlefield@.len() as int),
    {
        let ghost field = field_of(self.seats@[k as int].battlefield@);
        let ghost cards = faces_of(self.catalog.cards@);
        let ghost holds = |p: Permanent<nat>| blocks(p, number as nat);
        let ghost each = |q: Permanent<nat>| combat_power(cards, q, self.phase);
        let ghost shares = field.map_values(
            |p: Permanent<nat>|
                if holds(p) {
                    each(p)
                } else {
                    0
                },
        );
        let mut sum = 0;
        let mut touched = false;
        let mut i = 0;
        assert(shares.take(0) =~= Seq::empty());
        while i < self.seats[k].battlefield.len()
            invariant
                self.fit_to_add(),
                k < 2,
                i <= field.len(),
                field == field_of(self.seats@[k as int].battlefield@),
                cards == faces_of(self.catalog.cards@),
                holds == (|p: Permanent<nat>| blocks(p, number as nat)),
                each == (|q: Permanent<nat>| combat_power(cards, q, self.phase)),
                shares == field.map_values(
                    |p: Permanent<nat>|
                        if holds(p) {
                            each(p)
                        } else {
                            0
                        },
                ),
                sum == total(shares.take(i as int)),
                touched == touched_by_blockers(self.phase, cards, field, number as nat, i as int),
                sum <= i * (MOST_POWER + 20),
                i <= field.len() <= MOST_CARDS,
            decreases field.len() - i,
        {
            proof {
                lemma_room(i as int);
            }
            let q = self.seats[k].battlefield[i];
            assert(shares.take(i + 1).drop_last() =~= shares.take(i as int));
            assert(field[i as int] == permanent(q));
            if let Combat::Blocking { attacker, .. } = q.combat {
                if attacker == number {
                    let amount = self.power_of(q);
                    sum += amount;
                    assert(cards[q.card as int] == self.catalog.cards@[q.card as int]@);
                    if amount > 0 && (self.catalog.cards[q.card].keywords.deathtouch || q.granted.deathtouch) {
                        touched = true;
                    }
                }
            }
            assert(touched == touched_by_blockers(self.phase, cards, field, number as nat, i + 1));
            i += 1;
        }
        proof {
            assert(shares.take(i as int) =~= shares);
            lemma_sum_filtered(field, holds, each);
            assert(blockers(field, number as nat) =~= field.filter(holds)) by {
                assert(holds =~= (|p: Permanent<nat>| blocks(p, number as nat)));
            }
        }
        (sum, touched)
    }

    /// How many creatures block it, and the damage divided among them.
    // Verus has no `let` chains.
    #[allow(clippy::collapsible_if)]
    fn blockers_of(&self, k: usize, number: usize) -> (counted: (usize, usize))
        requires
            self.fit_to_add(),
            k < 2,
        ensures
            counted.0 == blockers(
                field_of(self.seats@[k as int].battlefield@),
                number as nat,
            ).len(),
            counted.1 == total(
                blockers(field_of(self.seats@[k as int].battlefield@), number as nat).map_values(
                    |p: Permanent<nat>| assigned(p),
                ),
            ),
    {
        let ghost field = field_of(self.seats@[k as int].battlefield@);
        let ghost holds = |p: Permanent<nat>| blocks(p, number as nat);
        let ghost each = |p: Permanent<nat>| assigned(p);
        let ghost one = |p: Permanent<nat>| 1nat;
        let ghost shares = field.map_values(
            |p: Permanent<nat>|
                if holds(p) {
                    each(p)
                } else {
                    0
                },
        );
        let ghost ones = field.map_values(
            |p: Permanent<nat>|
                if holds(p) {
                    one(p)
                } else {
                    0
                },
        );
        let mut count = 0;
        let mut sum = 0;
        let mut i = 0;
        assert(shares.take(0) =~= Seq::empty());
        assert(ones.take(0) =~= Seq::empty());
        while i < self.seats[k].battlefield.len()
            invariant
                self.fit_to_add(),
                k < 2,
                i <= field.len(),
                field == field_of(self.seats@[k as int].battlefield@),
                holds == (|p: Permanent<nat>| blocks(p, number as nat)),
                each == (|p: Permanent<nat>| assigned(p)),
                one == (|p: Permanent<nat>| 1nat),
                shares == field.map_values(
                    |p: Permanent<nat>|
                        if holds(p) {
                            each(p)
                        } else {
                            0
                        },
                ),
                ones == field.map_values(
                    |p: Permanent<nat>|
                        if holds(p) {
                            one(p)
                        } else {
                            0
                        },
                ),
                count == total(ones.take(i as int)),
                sum == total(shares.take(i as int)),
                count <= i,
                sum <= i * MOST_POWER,
                i <= MOST_CARDS,
            decreases field.len() - i,
        {
            let q = self.seats[k].battlefield[i];
            assert(shares.take(i + 1).drop_last() =~= shares.take(i as int));
            assert(ones.take(i + 1).drop_last() =~= ones.take(i as int));
            assert(field[i as int] == permanent(q));
            assert(assigned(permanent(self.seats@[k as int].battlefield@[i as int])) <= MOST_POWER);
            if let Combat::Blocking { attacker, assigned } = q.combat {
                if attacker == number {
                    count += 1;
                    sum += assigned;
                }
            }
            i += 1;
        }
        proof {
            assert(shares.take(i as int) =~= shares);
            assert(ones.take(i as int) =~= ones);
            lemma_sum_filtered(field, holds, each);
            lemma_sum_filtered(field, holds, one);
            assert(blockers(field, number as nat) =~= field.filter(holds)) by {
                assert(holds =~= (|p: Permanent<nat>| blocks(p, number as nat)));
            }
            lemma_count_ones(field.filter(holds));
        }
        (count, sum)
    }

    /// The damage of this attacker still to be divided.
    pub fn to_give(&self, number: usize) -> (left: usize)
        requires
            self.fit_to_add(),
        ensures
            left == to_give(state_of(*self), number as nat),
            left <= MOST_POWER + 20,
    {
        let mine = seat_of(self.active);
        let theirs = 1 - mine;
        let i = find_on(self.seats[mine].battlefield.as_slice(), number);
        let ghost s = state_of(*self);
        assert(s.player(self.active).battlefield == field_of(
            self.seats@[mine as int].battlefield@,
        ));
        assert(s.player(self.active.spec_other()).battlefield == field_of(
            self.seats@[theirs as int].battlefield@,
        ));
        if i == self.seats[mine].battlefield.len() {
            return 0;
        }
        let p = self.seats[mine].battlefield[i];
        assert(s.player(self.active).battlefield[i as int] == permanent(p));
        let (count, given) = self.blockers_of(theirs, number);
        assert(fine(s.cards, p));
        assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
        if matches!(p.combat, Combat::Attacking { .. }) && count > 0
            && (count >= 2 || (self.catalog.cards[p.card].keywords.trample || p.granted.trample)) {
            let power = self.power_of(p);
            power.saturating_sub(given)
        } else {
            0
        }
    }

    /// A trampler may stop assigning to this blocker when it has lethal damage.
    pub fn needs_point(&self, q: Permanent<usize>) -> (needed: bool)
        requires
            self.fit_to_add(),
            fine(state_of(*self).cards, q),
            q.damage <= MOST_DAMAGE,
        ensures
            needed == needs_point(state_of(*self), permanent(q)),
    {
        if let Combat::Blocking { attacker, assigned } = q.combat {
            if self.to_give(attacker) == 0 {
                return false;
            }
            let ghost s = state_of(*self);
            let k = seat_of(self.active);
            let field = &self.seats[k].battlefield;
            assert(s.player(self.active).battlefield == field_of(field@));
            let i = find_on(field.as_slice(), attacker);
            let p = field[i];
            assert(fine(s.cards, p));
            assert(s.player(self.active).battlefield[i as int] == permanent(p));
            assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
            assert(s.cards[q.card as int] == self.catalog.cards@[q.card as int]@);
            let kw = self.catalog.cards[p.card].keywords;
            let toughness = self.catalog.cards[q.card].toughness + q.bonus_toughness;
            return !(kw.trample || p.granted.trample) || (q.damage + assigned < toughness && !((kw.deathtouch || p.granted.deathtouch) && assigned > 0));
        }
        false
    }

    /// Whether any attacker's damage is still to be divided.
    fn some_left(&self) -> (some: bool)
        requires
            self.fit_to_add(),
        ensures
            some == (left_to_give(state_of(*self)) > 0),
    {
        let ghost s = state_of(*self);
        let k = seat_of(self.active);
        let ghost field = s.player(self.active).battlefield;
        assert(field == field_of(self.seats@[k as int].battlefield@));
        let ghost sums = Seq::new(field.len(), |i: int| to_give(s, field[i].number));
        let mut i = 0;
        while i < self.seats[k].battlefield.len()
            invariant
                self.fit_to_add(),
                s == state_of(*self),
                k < 2,
                field == field_of(self.seats@[k as int].battlefield@),
                field == s.player(s.active).battlefield,
                sums == Seq::new(field.len(), |i: int| to_give(s, field[i].number)),
                i <= field.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] sums[j] == 0,
            decreases field.len() - i,
        {
            let number = self.seats[k].battlefield[i].number;
            assert(field[i as int].number == number);
            if self.to_give(number) > 0 {
                proof {
                    lemma_total_has(sums, i as int);
                }
                return true;
            }
            i += 1;
        }
        proof {
            lemma_total_zero(sums);
        }
        false
    }

    /// Sum only lifelink sources that still have a damage recipient.
    fn life_gain(&self, side: Side) -> (result: usize)
        requires self.fit_to_add(),
        ensures
            result == gain(state_of(*self), side),
            result <= MOST_CARDS * (MOST_POWER + 20),
    {
        let k = seat_of(side);
        let other = 1 - k;
        let ghost s = state_of(*self);
        let ghost own = s.player(side).battlefield;
        let ghost linked = own.map_values(|p: Permanent<nat>| linked_power(s, side, p));
        let mut amount = 0;
        let mut i = 0;
        assert(linked.take(0) =~= Seq::empty());
        while i < self.seats[k].battlefield.len()
            invariant
                self.fit_to_add(),
                s == state_of(*self),
                k == place(side),
                k < 2,
                other == 1 - k,
                own == s.player(side).battlefield,
                own == field_of(self.seats@[k as int].battlefield@),
                s.player(side.spec_other()).battlefield == field_of(self.seats@[other as int].battlefield@),
                linked == own.map_values(|p: Permanent<nat>| linked_power(s, side, p)),
                i <= own.len() <= MOST_CARDS,
                amount == total(linked.take(i as int)),
                amount <= i * (MOST_POWER + 20),
            decreases own.len() - i,
        {
            proof { lemma_room(i as int); }
            let p = self.seats[k].battlefield[i];
            assert(own[i as int] == permanent(p));
            assert(fine(s.cards, p));
            assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
            assert(linked.take(i + 1).drop_last() =~= linked.take(i as int));
            if self.catalog.cards[p.card].keywords.lifelink || p.granted.lifelink {
                let deals = match p.combat {
                    Combat::Idle => false,
                    Combat::Attacking { blocked } => !blocked || (self.catalog.cards[p.card].keywords.trample || p.granted.trample)
                        || self.blockers_of(other, p.number).0 > 0,
                    Combat::Blocking { attacker, .. } => {
                        let field = &self.seats[other].battlefield;
                        let j = find_on(field.as_slice(), attacker);
                        j < field.len() && matches!(field[j].combat, Combat::Attacking { .. })
                    },
                };
                if deals {
                    amount += self.power_of(p);
                }
            }
            i += 1;
        }
        assert(linked.take(i as int) =~= linked);
        amount
    }

    /// What the permanent notes about first strike as this damage step deals.
    fn strike_noted(&self, p: Permanent<usize>) -> (note: bool)
        requires
            p.card < self.catalog.cards@.len(),
        ensures
            note == strike_note(self.phase, faces_of(self.catalog.cards@), permanent(p)),
    {
        assert(faces_of(self.catalog.cards@)[p.card as int] == self.catalog.cards@[p.card as int]@);
        if let Phase::EarlyDamage = self.phase {
            self.catalog.cards[p.card].keywords.first_strike
                || self.catalog.cards[p.card].keywords.double_strike || p.granted.first_strike
        } else {
            p.struck_early
        }
    }
    /// The damage is dealt, so no division is left.
    fn without_division(combat: Combat<usize>) -> (cleared: Combat<usize>)
        ensures
            combat_in(cleared) == unassigned(combat_in(combat)),
    {
        match combat {
            Combat::Blocking { attacker, .. } => Combat::Blocking { attacker, assigned: 0 },
            _ => combat,
        }
    }

    /// Every attacking and blocking creature deals its damage at once.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(90)]
    fn combat_damage(&mut self)
        requires
            old(self).fit_to_add(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == combat_damage(state_of(*old(self))),
    {
        let ghost s = state_of(*self);
        let ghost cards = faces_of(self.catalog.cards@);
        let mine = seat_of(self.active);
        let theirs = 1 - mine;
        let ghost attackers = s.player(self.active).battlefield;
        let ghost blocking = s.player(self.active.spec_other()).battlefield;
        assert(attackers == field_of(self.seats@[mine as int].battlefield@));
        assert(blocking == field_of(self.seats@[theirs as int].battlefield@));
        let ghost open_power = attackers.map_values(|p: Permanent<nat>| player_damage(s, p));
        // What each creature takes, worked out before any of it is dealt.
        let mut to_attackers: Vec<Permanent<usize>> = Vec::new();
        let mut unblocked = 0;
        let mut i = 0;
        assert(open_power.take(0) =~= Seq::empty());
        while i < self.seats[mine].battlefield.len()
            invariant
                *self == *old(self),
                self.fit_to_add(),
                mine < 2,
                theirs == 1 - mine,
                cards == faces_of(self.catalog.cards@),
                attackers == field_of(self.seats@[mine as int].battlefield@),
                blocking == field_of(self.seats@[theirs as int].battlefield@),
                s == state_of(*self),
                blocking == s.player(s.active.spec_other()).battlefield,
                open_power == attackers.map_values(|p: Permanent<nat>| player_damage(s, p)),
                i <= attackers.len() <= MOST_CARDS,
                to_attackers@.len() == i,
                forall|j: int|
                    0 <= j < i ==> permanent(#[trigger] to_attackers@[j]) == struck_attacker(self.phase, cards, blocking, attackers[j]),
                unblocked == total(open_power.take(i as int)),
                unblocked <= i * (MOST_POWER + 20),
            decreases attackers.len() - i,
        {
            proof {
                lemma_room(i as int);
            }
            let p = self.seats[mine].battlefield[i];
            assert(attackers[i as int] == permanent(p));
            assert(open_power.take(i + 1).drop_last() =~= open_power.take(i as int));
            let mut struck = p;
            assert(fine(cards, p));
            assert(cards[p.card as int] == self.catalog.cards@[p.card as int]@);
            struck.struck_early = self.strike_noted(p);
            struck.touched = false;
            struck.combat = Self::without_division(p.combat);
            if let Combat::Attacking { blocked } = p.combat {
                let (taken, touched) = self.blocking_power(theirs, p.number);
                struck.touched = touched;
                struck.damage = p.damage + taken;
                if !blocked {
                    unblocked += self.power_of(p);
                } else if self.catalog.cards[p.card].keywords.trample || p.granted.trample {
                    let (_, given) = self.blockers_of(theirs, p.number);
                    unblocked += self.power_of(p).saturating_sub(given);
                }
            }
            to_attackers.push(struck);
            i += 1;
        }
        assert(open_power.take(i as int) =~= open_power);
        let mut to_blockers: Vec<Permanent<usize>> = Vec::new();
        let mut i = 0;
        while i < self.seats[theirs].battlefield.len()
            invariant
                *self == *old(self),
                self.fit_to_add(),
                mine < 2,
                theirs == 1 - mine,
                cards == faces_of(self.catalog.cards@),
                attackers == field_of(self.seats@[mine as int].battlefield@),
                blocking == field_of(self.seats@[theirs as int].battlefield@),
                i <= blocking.len(),
                to_blockers@.len() == i,
                forall|j: int|
                    0 <= j < i ==> permanent(#[trigger] to_blockers@[j]) == struck_blocker(self.phase, cards, attackers, blocking, blocking[j]),
            decreases blocking.len() - i,
        {
            let q = self.seats[theirs].battlefield[i];
            assert(blocking[i as int] == permanent(q));
            assert(assigned(permanent(q)) <= MOST_POWER);
            let mut struck = q;
            assert(fine(cards, q));
            assert(cards[q.card as int] == self.catalog.cards@[q.card as int]@);
            struck.struck_early = self.strike_noted(q);
            struck.touched = false;
            if let Combat::Blocking { attacker, assigned } = q.combat {
                struck.combat = Combat::Blocking { attacker, assigned: 0 };
                let j = find_on(self.seats[mine].battlefield.as_slice(), attacker);
                // Its attacker may have left the battlefield.
                if j < self.seats[mine].battlefield.len() && matches!(
                    self.seats[mine].battlefield[j].combat,
                    Combat::Attacking { .. }
                ) {
                    let p = self.seats[mine].battlefield[j];
                    assert(attackers[j as int] == permanent(p));
                    let (count, _) = self.blockers_of(theirs, attacker);
                    assert(fine(cards, p));
                    assert(cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                    let dealt = if count == 1 && !(self.catalog.cards[p.card].keywords.trample || p.granted.trample) {
                        self.power_of(p)
                    } else {
                        assigned
                    };
                    struck.damage = q.damage + dealt;
                    struck.touched = dealt > 0 && (self.catalog.cards[p.card].keywords.deathtouch || p.granted.deathtouch);
                }
            }
            to_blockers.push(struck);
            i += 1;
        }
        let attacking_gain = self.life_gain(self.active);
        let defending_gain = self.life_gain(self.active.other());
        self.seats[mine].life += attacking_gain;
        let life = self.seats[theirs].life + defending_gain;
        self.seats[theirs].life = life.saturating_sub(unblocked);
        self.seats[mine].battlefield = to_attackers;
        self.seats[theirs].battlefield = to_blockers;
        proof {
            let t = combat_damage(s);
            assert(field_of(self.seats@[mine as int].battlefield@) =~= t.player(
                s.active,
            ).battlefield);
            assert(field_of(self.seats@[theirs as int].battlefield@) =~= t.player(
                s.active.spec_other(),
            ).battlefield);
        }
    }

    /// Combat damage is dealt once all of it is divided.
    fn damage_step(&mut self, log: &mut dyn Log)
        requires
            old(self).fit_to_add(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == damage_step(state_of(*old(self))),
            final(log)@ == old(log)@ + if left_to_give(state_of(*old(self))) > 0 {
                Seq::empty()
            } else {
                combat_events(state_of(*old(self)))
            },
    {
        if self.some_left() {
            self.priority = None;
            self.passed = false;
            assert(log@ =~= old(log)@ + Seq::<crate::events::Event>::empty());
        } else {
            self.report_combat(log);
            self.combat_damage();
            let active = self.active;
            self.give(active);
        }
    }

    /// The upkeep ends: the draw step begins, with its draw but on the first
    /// turn.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn begin_draw(self, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(self),
            self.priority is Some,
            self.phase is Upkeep,
        ensures
            match step {
                Step::Next(table) => shaped(table) && advance(state_of(self)) == Step::Next(
                    state_of(table),
                ) && final(log)@ + owed(state_of(table)) == old(log)@ + advance_events(
                    state_of(self),
                ),
                Step::Won(side) => advance(state_of(self)) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + advance_events(state_of(self)),
            },
    {
        hide(grant_events);
        hide(enter_events);
        let ghost s = state_of(self);
        let mut table = self;
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
                table.enter(Phase::Draw, log);
                let active = table.active;
                table.give(active);
                if table.turn != 1 {
                    let k = seat_of(active);
                    let ghost p = state_of(table).player(active);
                    assert(p.library == cards_of(
                        table.seats@[k as int].library@.skip(
                            table.seats@[k as int].drawn as int,
                        ),
                    ));
                    if table.seats[k].drawn == table.seats[k].library.len() {
                        log.say(Event::Lost(active, Loss::EmptyLibrary));
                        assert(log@ =~= old(log)@ + advance_events(s));
                        return Step::Won(active.other());
                    }
                    let card = table.seats[k].library[table.seats[k].drawn];
                    let ghost hand = table.seats@[k as int].hand@;
                    let ghost rest = table.seats@[k as int].library@.skip(
                        table.seats@[k as int].drawn as int,
                    );
                    assert(p.hand.len() <= MOST_CARDS) by {
                        assert(s.player(active).hand.len() <= zones(s, active));
                    }
                    table.seats[k].hand.push(HandCard::Known(card));
                    table.seats[k].drawn += 1;
                    log.say(Event::Drawn(active, card));
                    proof {
                        assert(hand_of(hand.push(HandCard::Known(card))) =~= p.hand.push(
                            HandCard::Known(p.library[0]),
                        ));
                        assert(cards_of(
                            table.seats@[k as int].library@.skip(
                                table.seats@[k as int].drawn as int,
                            ),
                        ) =~= p.library.drop_first());
                    }
                }
        assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
        Step::Next(table)
    }

    /// Combat ends, and the second main phase begins.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn end_combat(&mut self, log: &mut dyn Log)
        requires
            fits(*old(self)),
            old(self).priority is Some,
            old(self).phase is EndCombat,
        ensures
            shaped(*final(self)),
            advance(state_of(*old(self))) == Step::Next(state_of(*final(self))),
            final(log)@ + owed(state_of(*final(self))) == old(log)@ + advance_events(
                state_of(*old(self)),
            ),
    {
        hide(grant_events);
        hide(enter_events);
        hide(finish_turn_events);
        hide(advance_events);
        let ghost s = state_of(*self);
        proof {
            self.lemma_fit();
            lemma_step_events(s);
        }
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        self.enter(Phase::SecondMain, log);
        log.say(Event::CombatEnded);
        let active = self.active;
        self.give(active);
        self.refresh(0, Refresh::LeaveCombat);
        self.refresh(1, Refresh::LeaveCombat);
        assert((|p: Permanent<nat>| leave_combat(p)) =~= Refresh::LeaveCombat.change());
        assert(log@ + owed(state_of(*self)) =~= old(log)@ + advance_events(s));
    }

    /// The end step is over: cleanup, and the next turn if the hand is small enough.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn begin_cleanup(&mut self, log: &mut dyn Log)
        requires
            fits(*old(self)),
            old(self).priority is Some,
            old(self).phase is End,
        ensures
            shaped(*final(self)),
            advance(state_of(*old(self))) == Step::Next(state_of(*final(self))),
            final(log)@ + owed(state_of(*final(self))) == old(log)@ + advance_events(
                state_of(*old(self)),
            ),
    {
        hide(grant_events);
        hide(enter_events);
        hide(finish_turn_events);
        hide(advance_events);
        let ghost s = state_of(*self);
        proof {
            self.lemma_fit();
            lemma_step_events(s);
        }
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        self.enter(Phase::Cleanup, log);
        if self.seats[seat_of(self.active)].hand.len() > HAND_LIMIT {
            log.say(Event::Await(self.active, Awaited::Discard));
        }
        proof {
            let t = enter(s, Phase::Cleanup);
            if t.player(t.active).hand.len() <= HAND_LIMIT {
                lemma_turn_over(t);
            }
        }
        self.cleanup(log);
        assert(log@ + owed(state_of(*self)) =~= old(log)@ + advance_events(s));
    }

    /// Blocks or the first damage step end: the next damage step begins.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn begin_damage(&mut self, log: &mut dyn Log)
        requires
            fits(*old(self)),
            old(self).priority is Some,
            old(self).phase is DeclareBlockers || old(self).phase is EarlyDamage,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == damage_step(enter_damage(state_of(*old(self)))),
            final(log)@ + owed(state_of(*final(self))) == old(log)@ + advance_events(
                state_of(*old(self)),
            ),
    {
        hide(grant_events);
        hide(combat_events);
        let ghost s = state_of(*self);
        proof {
            self.lemma_fit();
        }
        let early = matches!(self.phase, Phase::DeclareBlockers) &&
            (self.has_early(0) || self.has_early(1));
        self.enter(if early { Phase::EarlyDamage } else { Phase::CombatDamage }, log);
        self.priority = None;
        let ghost dealt = state_of(*self);
        proof {
            let t = enter(s, next_damage(s));
            assert(dealt == State { priority: None, passed: dealt.passed, ..t });
            lemma_priority_unseen(t, None, dealt.passed);
            lemma_priority_unseen(combat_damage(t), Some(t.active), false);
        }
        self.damage_step(log);
        if self.priority.is_none() {
            log.say(Event::Await(self.active, Awaited::Division));
        }
        assert(log@ + owed(state_of(*self)) =~= old(log)@ + advance_events(s));
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(200)]
    /// Both players have passed with the stack empty.
    fn advance(self, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(self),
            self.priority is Some,
        ensures
            match step {
                Step::Next(table) => shaped(table) && advance(state_of(self)) == Step::Next(
                    state_of(table),
                ) && final(log)@ + owed(state_of(table)) == old(log)@ + advance_events(
                    state_of(self),
                ),
                Step::Won(side) => advance(state_of(self)) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + advance_events(state_of(self)),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(enter_events);
        hide(advance_events);
        hide(finish_turn_events);
        let ghost s = state_of(self);
        let mut table = self;
        proof {
            lemma_step_events(s);
        }
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        match table.phase {
            Phase::Upkeep => return table.begin_draw(log),
            Phase::Draw => {
                table.enter(Phase::FirstMain, log);
                let active = table.active;
                table.give(active);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::FirstMain => {
                table.enter(Phase::BeginCombat, log);
                let active = table.active;
                table.give(active);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::BeginCombat => {
                table.enter(Phase::DeclareAttackers, log);
                log.say(Event::Await(table.active, Awaited::Attacks));
                table.attacked = false;
                table.priority = None;
                table.passed = false;
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::DeclareAttackers => {
                if table.attacked {
                    table.enter(Phase::DeclareBlockers, log);
                    log.say(Event::Await(table.active.other(), Awaited::Blocks));
                    table.priority = None;
                    table.passed = false;
                } else {
                    table.enter(Phase::EndCombat, log);
                    let active = table.active;
                    table.give(active);
                }
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::DeclareBlockers | Phase::EarlyDamage => {
                table.begin_damage(log);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::CombatDamage => {
                table.enter(Phase::EndCombat, log);
                let active = table.active;
                table.give(active);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::EndCombat => {
                table.end_combat(log);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            Phase::SecondMain => {
                table.enter(Phase::End, log);
                let active = table.active;
                table.give(active);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
            // No one holds priority in an untap or cleanup step.
            Phase::End | Phase::Untap | Phase::Cleanup => {
                assert(s.phase is End);
                table.begin_cleanup(log);
                assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
            },
        }
        assert(advance(s) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + advance_events(s));
        Step::Next(table)
    }

    // ---- The stack. ----

    /// Does this seat already control the legend?
    pub fn duplicate_legend_of(&self, k: usize, card: usize) -> (duplicate: bool)
        requires
            shaped(*self),
            k < 2,
            card < self.catalog.cards@.len(),
            state_of(*self).cards[card as int].supertypes.legendary,
        ensures
            duplicate == duplicate_legend(state_of(*self).cards,
                field_of(self.seats@[k as int].battlefield@), card as nat),
    {
        let field = &self.seats[k].battlefield;
        let ghost ps = field_of(field@);
        let mut i = 0;
        while i < field.len()
            invariant
                i <= field@.len(),
                shaped(*self),
                k < 2,
                field@ == self.seats@[k as int].battlefield@,
                state_of(*self).cards[card as int].supertypes.legendary,
                ps == field_of(field@),
                forall|j: int| 0 <= j < i ==> (#[trigger] ps[j]).card != card,
            decreases field@.len() - i,
        {
            assert(ps[i as int] == permanent(field@[i as int]));
            if field[i].card == card {
                assert(exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).card == card);
                return true;
            }
            i += 1;
        }
        false
    }

    fn arrive(&mut self, k: usize, card: usize)
        requires
            card < old(self).catalog.cards@.len(),
            shaped(*old(self)),
            k < 2,
            old(self).next <= 4 * MOST_CARDS,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == arrive(
                state_of(*old(self)),
                if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
                card as nat,
            ),
    {
        let ghost field = self.seats@[k as int].battlefield@;
        let p = Permanent {
            number: self.next,
            card,
            tapped: false,
            since_turn_began: false,
            damage: 0,
            touched: false,
            granted: NO_KEYWORDS,
            struck_early: false,
            bonus_power: 0,
            bonus_toughness: 0,
            combat: Combat::Idle,
        };
        self.seats[k].battlefield.push(p);
        assert(field_of(field.push(p)) =~= field_of(field).push(
            arriving(self.next as nat, card as nat),
        ));
        self.next += 1;
    }

    /// The seat and place of the creature of this number.
    fn locate(&self, number: usize) -> (found: (usize, usize))
        requires
            shaped(*self),
        ensures
            found.0 < 2,
            ({
                let s = state_of(*self);
                if on_field(s.a.battlefield, number as nat) {
                    found.0 == 0 && found.1 == find(s.a.battlefield, number as nat)
                } else {
                    found.0 == 1 && found.1 == find(s.b.battlefield, number as nat)
                }
            }),
            found.1 <= self.seats@[found.0 as int].battlefield@.len(),
    {
        let i = find_on(self.seats[0].battlefield.as_slice(), number);
        if i < self.seats[0].battlefield.len() {
            (0, i)
        } else {
            (1, find_on(self.seats[1].battlefield.as_slice(), number))
        }
    }

    /// The permanent in this place goes to its owner's graveyard.
    fn bury_one(&mut self, k: usize, i: usize)
        requires
            shaped(*old(self)),
            k < 2,
            i < old(self).seats@[k as int].battlefield@.len(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == ({
                let s = state_of(*old(self));
                let side = if k == 0 {
                    Side::A
                } else {
                    Side::B
                };
                let p = s.player(side);
                s.with(
                    side,
                    Player {
                        battlefield: p.battlefield.remove(i as int),
                        graveyard: p.graveyard.push(p.battlefield[i as int].card),
                        ..p
                    },
                )
            }),
    {
        let ghost field = self.seats@[k as int].battlefield@;
        let ghost yard = self.seats@[k as int].graveyard@;
        let p = self.seats[k].battlefield.remove(i);
        self.seats[k].graveyard.push(p.card);
        assert(field_of(field.remove(i as int)) =~= field_of(field).remove(i as int));
        assert(cards_of(yard.push(p.card)) =~= cards_of(yard).push(p.card as nat));
    }

    /// Whether the permanent in place `i` is a legend with another of its name.
    pub fn shared_at(&self, k: usize, i: usize) -> (shared: bool)
        requires
            shaped(*self),
            k < 2,
            i < self.seats@[k as int].battlefield@.len(),
            forall|x: int|
                0 <= x < self.seats@[k as int].battlefield@.len() ==> (
                #[trigger] self.seats@[k as int].battlefield@[x]).card < self.catalog.cards@.len(),
        ensures
            shared == shares(
                state_of(*self).cards,
                field_of(self.seats@[k as int].battlefield@),
                i as int,
            ),
    {
        let ghost cards = state_of(*self).cards;
        let field = &self.seats[k].battlefield;
        let ghost ps = field_of(field@);
        let card = field[i].card;
        assert(ps[i as int] == permanent(field@[i as int]));
        assert(cards == faces_of(self.catalog.cards@));
        assert(self.seats@[k as int].battlefield@[i as int].card < self.catalog.cards@.len());
        assert(card < cards.len());
        assert(cards[card as int] == self.catalog.cards@[card as int]@);
        assert(ps[i as int].card == card);
        if !self.catalog.cards[card].supertypes.legendary {
            assert(!cards[card as int].supertypes.legendary);
            assert(!shares(cards, ps, i as int));
            return false;
        }
        let mut j = 0;
        while j < field.len()
            invariant
                j <= field@.len(),
                i < field@.len(),
                ps == field_of(field@),
                card == field@[i as int].card,
                cards == state_of(*self).cards,
                k < 2,
                field@ == self.seats@[k as int].battlefield@,
                cards[card as int].supertypes.legendary,
                forall|x: int| 0 <= x < j && x != i ==> (#[trigger] ps[x]).card != card,
            decreases field@.len() - j,
        {
            assert(ps[j as int] == permanent(field@[j as int]));
            if j != i && field[j].card == card {
                assert(ps[i as int] == permanent(field@[i as int]));
                assert(ps[j as int].card == ps[i as int].card);
                assert(shares(cards, ps, i as int));
                return true;
            }
            j += 1;
        }
        assert(ps[i as int] == permanent(field@[i as int]));
        assert(!shares(cards, ps, i as int)) by {
            if shares(cards, ps, i as int) {
                let x = choose|x: int|
                    0 <= x < ps.len() && x != i && (#[trigger] ps[x]).card == ps[i as int].card;
                assert(ps[x].card != card);
            }
        }
        false
    }

    /// Whether the seat has a legend to choose.
    pub fn shares_a_legend(&self, k: usize) -> (some: bool)
        requires
            shaped(*self),
            k < 2,
            forall|x: int|
                0 <= x < self.seats@[k as int].battlefield@.len() ==> (
                #[trigger] self.seats@[k as int].battlefield@[x]).card < self.catalog.cards@.len(),
        ensures
            some == conflicted(
                state_of(*self).cards,
                field_of(self.seats@[k as int].battlefield@),
            ),
    {
        let ghost cards = state_of(*self).cards;
        let ghost ps = field_of(self.seats@[k as int].battlefield@);
        let mut i = 0;
        while i < self.seats[k].battlefield.len()
            invariant
                i <= ps.len(),
                shaped(*self),
                k < 2,
                cards == state_of(*self).cards,
                ps == field_of(self.seats@[k as int].battlefield@),
                forall|x: int|
                    0 <= x < self.seats@[k as int].battlefield@.len() ==> (
                    #[trigger] self.seats@[k as int].battlefield@[x]).card < self.catalog.cards@.len(),
                forall|x: int| 0 <= x < i ==> !#[trigger] shares(cards, ps, x),
            decreases ps.len() - i,
        {
            if self.shared_at(k, i) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The permanent in place `i` stays; the others of its card go to the
    /// graveyard.
    fn keep(&mut self, k: usize, i: usize)
        requires
            shaped(*old(self)),
            k < 2,
            i < old(self).seats@[k as int].battlefield@.len(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == ({
                let s = state_of(*old(self));
                let side = if k == 0 {
                    Side::A
                } else {
                    Side::B
                };
                let chosen = s.player(side).battlefield[i as int];
                s.with(side, keep(s.player(side), chosen.card, chosen.number))
            }),
    {
        let ghost s = state_of(*self);
        let ghost side = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let ghost p = s.player(side);
        let ghost field = self.seats@[k as int].battlefield@;
        let chosen = self.seats[k].battlefield[i];
        let ghost card = chosen.card as nat;
        let ghost number = chosen.number as nat;
        let ghost stays = stays_with(card, number);
        let ghost goes = goes_with(card, number);
        assert(p.battlefield == field_of(field));
        let mut kept: Vec<Permanent<usize>> = Vec::new();
        let mut j = 0;
        proof {
            reveal(Seq::filter);
            assert(p.battlefield.take(0) =~= Seq::empty());
            assert(field_of(kept@) =~= p.battlefield.take(0).filter(stays));
            assert(cards_of(self.seats@[k as int].graveyard@) =~= p.graveyard
                + p.battlefield.take(0).filter(goes).map_values(|x: Permanent<nat>| x.card));
        }
        while j < self.seats[k].battlefield.len()
            invariant
                shaped(*self),
                k < 2,
                s == state_of(*old(self)),
                p == s.player(side),
                side == if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
                card == chosen.card as nat,
                number == chosen.number as nat,
                p.battlefield == field_of(field),
                stays == stays_with(card, number),
                goes == goes_with(card, number),
                self.seats@[k as int].battlefield@ == field,
                self.seats@[1 - k] == old(self).seats@[1 - k],
                self.seats@[k as int] == (Seat {
                    graveyard: self.seats@[k as int].graveyard,
                    ..old(self).seats@[k as int]
                }),
                self.catalog == old(self).catalog,
                self.turn == old(self).turn,
                self.phase == old(self).phase,
                self.active == old(self).active,
                self.priority == old(self).priority,
                self.passed == old(self).passed,
                self.attacked == old(self).attacked,
                self.stack == old(self).stack,
                self.grants == old(self).grants,
                self.next == old(self).next,
                j <= field.len(),
                field_of(kept@) == p.battlefield.take(j as int).filter(stays),
                cards_of(self.seats@[k as int].graveyard@) == p.graveyard + p.battlefield.take(
                    j as int,
                ).filter(goes).map_values(|x: Permanent<nat>| x.card),
            decreases field.len() - j,
        {
            let x = self.seats[k].battlefield[j];
            let ghost was = p.battlefield.take(j as int);
            let ghost now = p.battlefield.take(j + 1);
            assert(p.battlefield[j as int] == permanent(x));
            assert(now =~= was.push(permanent(x)));
            proof {
                reveal(Seq::filter);
                assert(now.drop_last() =~= was);
            }
            if x.card != chosen.card || x.number == chosen.number {
                let ghost held = kept@;
                kept.push(x);
                proof {
                    assert(now.filter(stays) =~= was.filter(stays).push(permanent(x)));
                    assert(now.filter(goes) =~= was.filter(goes));
                    assert(field_of(held.push(x)) =~= field_of(held).push(permanent(x)));
                }
            } else {
                let ghost held = self.seats@[k as int].graveyard@;
                self.seats[k].graveyard.push(x.card);
                proof {
                    assert(now.filter(stays) =~= was.filter(stays));
                    assert(now.filter(goes) =~= was.filter(goes).push(permanent(x)));
                    assert(cards_of(held.push(x.card)) =~= cards_of(held).push(x.card as nat));
                    assert(now.filter(goes).map_values(|x: Permanent<nat>| x.card) =~= was.filter(
                        goes,
                    ).map_values(|x: Permanent<nat>| x.card).push(x.card as nat));
                }
            }
            j += 1;
        }
        assert(p.battlefield.take(j as int) =~= p.battlefield);
        self.seats[k].battlefield = kept;
    }

    /// Look up the source by permanent number, never by the printed card.
    fn source_has(&self, item: StackItem<usize>, g: Grant) -> (found: bool)
        ensures
            found == source_has(state_of(*self), item_in(item), g),
    {
        if item.ability.is_none() {
            return false;
        }
        let ghost gifts = state_of(*self).grants;
        let mut i = 0;
        while i < self.grants.len()
            invariant
                i <= gifts.len(),
                gifts == state_of(*self).grants,
                item.ability is Some,
                forall|j: int| 0 <= j < i ==> #[trigger] gifts[j] != (item.source as nat, g),
            decreases gifts.len() - i,
        {
            let (n, grant) = self.grants[i];
            assert(gifts[i as int] == (n as nat, grant));
            if n == item.source && grant == g {
                assert(gifts.contains((item.source as nat, g)));
                return true;
            }
            i += 1;
        }
        false
    }

    /// What an effect does to its target.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn affect(&mut self, item: StackItem<usize>, effect: Deed, target: Target<usize>)
        requires
            shaped(*old(self)),
            item.card < old(self).catalog.cards@.len(),
            small(effect@),
            targeted(effect@),
            still_there(state_of(*old(self)), target_in(Some(target))->0),
            old(self).fit_to_add(),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == affect(
                state_of(*old(self)),
                item_in(item),
                effect@,
                target_in(Some(target))->0,
            ),
    {
        let ghost s = state_of(*self);
        let traits = self.catalog.cards[item.card].keywords;
        assert(s.cards[item.card as int] == self.catalog.cards@[item.card as int]@);
        if let (Deed::Damage(n), true) = (effect, traits.lifelink || self.source_has(item, Grant::Lifelink)) {
            let k = seat_of(item.controller);
            self.seats[k].life += n;
        }
        match target {
            Target::Player(side) => {
                // Only damage does anything to a player.
                let n = if let Deed::Damage(n) = effect { n } else { 0 };
                let k = seat_of(side);
                let life = self.seats[k].life;
                self.seats[k].life = life.saturating_sub(n);
            },
            Target::Creature(number) => {
                assert(state_of(*self).a.battlefield == s.a.battlefield);
                let touched = matches!(effect, Deed::Damage(n) if n > 0) && (traits.deathtouch
                    || self.source_has(item, Grant::Deathtouch));
                self.affect_creature(effect, number, touched);
            },
        }
    }

    /// What an effect does to a creature, `touched` saying whether its damage
    /// is from a source with deathtouch.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn affect_creature(&mut self, effect: Deed, number: usize, touched: bool)
        requires
            shaped(*old(self)),
            old(self).fit(),
            small(effect@),
            targeted(effect@),
            still_there(state_of(*old(self)), Target::Creature(number as nat)),
            forall|k: int, i: int|
                0 <= k < 2 && 0 <= i < old(self).seats@[k].battlefield@.len() ==> (
                #[trigger] old(self).seats@[k].battlefield@[i]).damage <= MOST_DAMAGE,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == struck(
                state_of(*old(self)),
                effect@,
                number as nat,
                touched,
            ),
    {
        let ghost s = state_of(*self);
        let (k, i) = self.locate(number);
        proof {
            lemma_find(s.a.battlefield, number as nat);
            lemma_find(s.b.battlefield, number as nat);
        }
        let p = self.seats[k].battlefield[i];
        let ghost side = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        assert(s.player(side).battlefield[i as int] == permanent(p));
        assert(fine(faces_of(self.catalog.cards@), p));
        match effect {
            Deed::Damage(n) => {
                self.set_permanent(k, i, Permanent { damage: p.damage + n, touched: p.touched || touched, ..p });
                assert(state_of(*self) == struck(s, effect@, number as nat, touched));
            },
            Deed::Grant(g) => {
                let granted = grant_to(p.granted, g);
                self.grants.push((number, g));
                assert(state_of(*self).grants =~= s.grants.push((number as nat, g)));
                assert(state_of(*self) == (State { grants: s.grants.push((number as nat, g)), ..s }));
                self.set_permanent(k, i, Permanent { granted, ..p });
            },
            Deed::Pump(power, toughness) => {
                self.set_permanent(
                    k,
                    i,
                    Permanent {
                        bonus_power: p.bonus_power + power,
                        bonus_toughness: p.bonus_toughness + toughness,
                        ..p
                    },
                );
            },
            // Mana has no target, so this destroys.
            Deed::Destroy(..) | Deed::AddMana(_) => {
                assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                if !(self.catalog.cards[p.card].keywords.indestructible || p.granted.indestructible) {
                    self.bury_one(k, i);
                }
            },
        }
    }

    /// The object put on the stack last resolves.
    // Verus has no `let` chains.
    #[allow(clippy::unnecessary_unwrap)]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    fn resolve(&mut self, log: &mut dyn Log)
        requires
            fits(*old(self)),
            old(self).priority is Some,
            old(self).stack@.len() > 0,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == resolve(state_of(*old(self))),
            final(log)@ + owed(state_of(*final(self))) == old(log)@ + resolve_events(
                state_of(*old(self)),
            ),
    {
        hide(grant_events);
        hide(effect_events);
        let ghost s = state_of(*self);
        proof {
            self.lemma_fit();
        }
        assert(s.next <= s.a.battlefield.len() + s.a.graveyard.len() + s.b.battlefield.len()
            + s.b.graveyard.len());
        assert(s.stack.len() == self.stack@.len());
        let item = self.stack.pop().unwrap();
        assert(stack_of(self.stack@) =~= s.stack.drop_last());
        assert(s.stack.last() == item_in(item));
        assert(item_ok(s.cards, s.stack[s.stack.len() - 1]));
        let active = self.active;
        self.give(active);
        let ghost u = state_of(*self);
        assert(u == give(State { stack: s.stack.drop_last(), ..s }, s.active));
        let card = &self.catalog.cards[item.card];
        assert(s.cards[item.card as int] == card@);
        log.say(Event::Resolving);
        if item.ability.is_none() && matches!(card.kind, Kind::Creature) {
            let k = seat_of(item.controller);
            log.say(Event::Entering(item.controller, item.card, self.next));
            self.arrive(k, item.card);
            assert(log@ + owed(state_of(*self)) =~= old(log)@ + resolve_events(s));
            return;
        }
        proof {
            lemma_ready_to_run(s);
            lemma_run_formed(u, item_in(item), effects_of_item(s.cards, item_in(item)));
        }
        let runs = self.adds_only(item) || (item.target.is_some() && self.aim_legal(
            item,
            item.target.unwrap(),
        ));
        if runs {
            self.run_list(item, log);
        } else {
            log.say(Event::IllegalTarget);
        }
        if item.ability.is_none() {
            let k = seat_of(item.controller);
            let ghost yard = self.seats@[k as int].graveyard@;
            log.say(Event::PutInGraveyard(item.controller, item.card));
            self.seats[k].graveyard.push(item.card);
            assert(cards_of(yard.push(item.card)) =~= cards_of(yard).push(item.card as nat));
        }
        assert(state_of(*self) == resolve(s));
        proof {
            lemma_resolution_said(s, item_in(item), runs);
        }
        assert(log@ + owed(state_of(*self)) =~= old(log)@ + resolve_events(s));
    }

    /// How many effects the card's spell, or the ability in use, has.
    fn effect_count(&self, item: StackItem<usize>) -> (n: usize)
        requires
            item.card < self.catalog.cards@.len(),
            item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
        ensures
            n == effects_of_item(faces_of(self.catalog.cards@), item_in(item)).len(),
    {
        let card = &self.catalog.cards[item.card];
        assert(faces_of(self.catalog.cards@)[item.card as int] == card@);
        match item.ability {
            Some(a) => {
                assert(card@.abilities[a as int] == card.abilities@[a as int]@);
                card.abilities[a].effects.len()
            },
            None => card.effects.len(),
        }
    }

    /// The effect in place `j` of that list.
    fn effect_at(&self, item: StackItem<usize>, j: usize) -> (effect: Deed)
        requires
            item.card < self.catalog.cards@.len(),
            item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
            j < effects_of_item(faces_of(self.catalog.cards@), item_in(item)).len(),
        ensures
            effect@ == effects_of_item(faces_of(self.catalog.cards@), item_in(item))[j as int],
    {
        let card = &self.catalog.cards[item.card];
        assert(faces_of(self.catalog.cards@)[item.card as int] == card@);
        match item.ability {
            Some(a) => {
                assert(card@.abilities[a as int] == card.abilities@[a as int]@);
                card.abilities[a].effects[j]
            },
            None => card.effects[j],
        }
    }

    /// Whether the list only adds mana.
    fn adds_only(&self, item: StackItem<usize>) -> (only: bool)
        requires
            item.card < self.catalog.cards@.len(),
            item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
        ensures
            only == mana_only(effects_of_item(faces_of(self.catalog.cards@), item_in(item))),
    {
        let ghost effects = effects_of_item(faces_of(self.catalog.cards@), item_in(item));
        let n = self.effect_count(item);
        let mut j = 0;
        while j < n
            invariant
                j <= n == effects.len(),
                effects == effects_of_item(faces_of(self.catalog.cards@), item_in(item)),
                item.card < self.catalog.cards@.len(),
                item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
                forall|i: int| 0 <= i < j ==> !targeted(#[trigger] effects[i]),
            decreases n - j,
        {
            if !matches!(self.effect_at(item, j), Deed::AddMana(_)) {
                assert(targeted(effects[j as int]));
                return false;
            }
            j += 1;
        }
        true
    }

    /// Whether the target is legal for every effect of the list that takes one.
    fn aim_legal(&self, item: StackItem<usize>, target: Target<usize>) -> (legal: bool)
        requires
            shaped(*self),
            cards_known(self.catalog.cards@.len(), state_of(*self).a),
            cards_known(self.catalog.cards@.len(), state_of(*self).b),
            item.card < self.catalog.cards@.len(),
            item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
        ensures
            legal == legal_aim(
                state_of(*self),
                item.controller,
                effects_of_item(state_of(*self).cards, item_in(item)),
                target_in(Some(target))->0,
            ),
    {
        let ghost s = state_of(*self);
        let ghost effects = effects_of_item(s.cards, item_in(item));
        let ghost aim = target_in(Some(target))->0;
        let n = self.effect_count(item);
        let mut j = 0;
        while j < n
            invariant
                j <= n == effects.len(),
                s == state_of(*self),
                effects == effects_of_item(s.cards, item_in(item)),
                aim == target_in(Some(target))->0,
                shaped(*self),
                cards_known(self.catalog.cards@.len(), s.a),
                cards_known(self.catalog.cards@.len(), s.b),
                item.card < self.catalog.cards@.len(),
                item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
                forall|i: int|
                    0 <= i < j && targeted(#[trigger] effects[i]) ==> targetable(
                        s,
                        item.controller,
                        effects[i],
                        aim,
                    ),
            decreases n - j,
        {
            let effect = self.effect_at(item, j);
            if !matches!(effect, Deed::AddMana(_)) && !self.still_legal(item.controller, effect, target) {
                assert(targeted(effects[j as int]));
                return false;
            }
            j += 1;
        }
        true
    }

    /// Whether a target is still there to be affected.
    fn is_there(&self, target: Target<usize>) -> (there: bool)
        requires
            shaped(*self),
        ensures
            there == still_there(state_of(*self), target_in(Some(target))->0),
    {
        match target {
            Target::Player(_) => true,
            Target::Creature(number) => find_on(self.seats[0].battlefield.as_slice(), number)
                < self.seats[0].battlefield.len() || find_on(
                self.seats[1].battlefield.as_slice(),
                number,
            ) < self.seats[1].battlefield.len(),
        }
    }

    /// The effects of the object resolving, in written order.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn run_list(&mut self, item: StackItem<usize>, log: &mut dyn Log)
        requires
            shaped(*old(self)),
            item.card < old(self).catalog.cards@.len(),
            item.ability matches Some(a) ==> a < old(self).catalog.cards@[item.card as int]@.abilities.len(),
            tame(state_of(*old(self)).cards),
            formed(state_of(*old(self))),
            small_list(effects_of_item(state_of(*old(self)).cards, item_in(item))),
            spare(spent(state_of(*old(self)), item_in(item)), MOST_PARTS as nat),
            forall|j: int|
                0 <= j < effects_of_item(state_of(*old(self)).cards, item_in(item)).len()
                    && targeted(
                    #[trigger] effects_of_item(state_of(*old(self)).cards, item_in(item))[j],
                ) && item_in(item).target is Some ==> names_creature(
                    state_of(*old(self)),
                    item_in(item).target->0,
                ),
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == run_effects(
                state_of(*old(self)),
                item_in(item),
                effects_of_item(state_of(*old(self)).cards, item_in(item)),
            ),
            final(log)@ == old(log)@ + effect_events(
                state_of(*old(self)),
                item_in(item),
                effects_of_item(state_of(*old(self)).cards, item_in(item)),
            ),
    {
        hide(affect_events);
        let ghost u = state_of(*self);
        let ghost entry = item_in(item);
        let ghost effects = effects_of_item(u.cards, entry);
        let n = self.effect_count(item);
        let mut j = 0;
        proof {
            assert(effects.take(0) =~= Seq::empty());
            assert(old(log)@ + effect_events(u, entry, effects.take(0)) =~= old(log)@);
        }
        while j < n
            invariant
                j <= n == effects.len() <= MOST_PARTS,
                entry == item_in(item),
                effects == effects_of_item(u.cards, entry),
                shaped(*self),
                self.catalog.cards@.len() == u.cards.len(),
                faces_of(self.catalog.cards@) == u.cards,
                item.card < self.catalog.cards@.len(),
                item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
                tame(u.cards),
                formed(u),
                small_list(effects),
                spare(spent(u, entry), MOST_PARTS as nat),
                forall|i: int|
                    0 <= i < effects.len() && targeted(#[trigger] effects[i]) && entry.target is Some
                        ==> names_creature(u, entry.target->0),
                state_of(*self) == run_effects(u, entry, effects.take(j as int)),
                log@ == old(log)@ + effect_events(u, entry, effects.take(j as int)),
            decreases n - j,
        {
            let ghost done = effects.take(j as int);
            let ghost x = state_of(*self);
            proof {
                assert forall|i: int| 0 <= i < done.len() implies #[trigger] done[i] == effects[i] by {}
                lemma_run_formed(u, entry, done);
                lemma_run_bounded(u, entry, done, MOST_PARTS as nat);
                let y = spent(x, entry);
                lemma_budget(y);
                self.lemma_fit_as(y);
                assert(mana_total(y.a.pool) <= MOST_POOL && mana_total(y.b.pool) <= MOST_POOL);
                assert(small(effects[j as int]));
            }
            let effect = self.effect_at(item, j);
            match (effect, item.target) {
                (Deed::AddMana(mana), _) => {
                    log.say(Event::ManaAdded(item.controller, mana));
                    self.add_mana(seat_of(item.controller), mana);
                },
                (_, Some(target)) if self.is_there(target) => {
                    self.report_affect(item, effect, target, log);
                    self.affect(item, effect, target);
                },
                _ => {},
            }
            proof {
                assert(effects.take(j + 1).drop_last() =~= done);
                assert(effects.take(j + 1).last() == effect@);
                assert(log@ =~= old(log)@ + effect_events(u, entry, effects.take(j + 1)));
            }
            j += 1;
        }
        assert(effects.take(j as int) =~= effects);
    }

    /// The mana all the effects of a mana ability add, into the player's pool.
    fn add_all(&mut self, k: usize, item: StackItem<usize>)
        requires
            shaped(*old(self)),
            k < 2,
            item.card < old(self).catalog.cards@.len(),
            item.ability matches Some(a) ==> a < old(self).catalog.cards@[item.card as int]@.abilities.len(),
            small_list(effects_of_item(state_of(*old(self)).cards, item_in(item))),
            mana_total(widen(old(self).seats@[k as int].pool)) <= MOST_POOL,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == add_mana(
                state_of(*old(self)),
                if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
                added(effects_of_item(state_of(*old(self)).cards, item_in(item))),
            ),
    {
        let ghost s = state_of(*self);
        let ghost side = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let ghost effects = effects_of_item(s.cards, item_in(item));
        let n = self.effect_count(item);
        let mut j = 0;
        proof {
            assert(effects.take(0) =~= Seq::empty());
            assert(add_mana(s, side, added(effects.take(0))).player(side).pool =~= s.player(side).pool);
        }
        while j < n
            invariant
                j <= n == effects.len() <= MOST_PARTS,
                k < 2,
                side == (if k == 0 {
                    Side::A
                } else {
                    Side::B
                }),
                effects == effects_of_item(s.cards, item_in(item)),
                small_list(effects),
                shaped(*self),
                faces_of(self.catalog.cards@) == s.cards,
                item.card < self.catalog.cards@.len(),
                item.ability matches Some(a) ==> a < self.catalog.cards@[item.card as int]@.abilities.len(),
                mana_total(s.player(side).pool) <= MOST_POOL,
                mana_total(state_of(*self).player(side).pool) <= mana_total(s.player(side).pool) + 20 * j,
                state_of(*self) == add_mana(s, side, added(effects.take(j as int))),
            decreases n - j,
        {
            let effect = self.effect_at(item, j);
            proof {
                assert(effects.take(j + 1).drop_last() =~= effects.take(j as int));
                assert(effects.take(j + 1).last() == effect@);
                assert(small(effects[j as int]));
            }
            // The list only adds mana.
            if let Deed::AddMana(mana) = effect { self.add_mana(k, mana); }
            proof {
                assert(state_of(*self).player(side).pool =~= add_mana(
                    s,
                    side,
                    added(effects.take(j + 1)),
                ).player(side).pool);
            }
            j += 1;
        }
        assert(effects.take(j as int) =~= effects);
    }

    /// `mana` goes into the player's pool.
    fn add_mana(&mut self, k: usize, mana: Five<usize>)
        requires
            shaped(*old(self)),
            k < 2,
            mana_total(widen(mana)) <= 20,
            mana_total(widen(old(self).seats@[k as int].pool)) <= MOST_POOL + MOST_ADDED,
        ensures
            shaped(*final(self)),
            state_of(*final(self)) == add_mana(
                state_of(*old(self)),
                if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
                widen(mana),
            ),
    {
        let pool = self.seats[k].pool;
        self.seats[k].pool = Five {
            w: pool.w + mana.w,
            u: pool.u + mana.u,
            b: pool.b + mana.b,
            r: pool.r + mana.r,
            g: pool.g + mana.g,
        };
        assert(widen(self.seats@[k as int].pool) =~= five(
            |c: int| widen(pool).at(c) + widen(mana).at(c),
        ));
    }

    /// Whether `target` is legal for `effect`.
    pub fn still_legal(&self, controller: Side, effect: Deed, target: Target<usize>) -> (still: bool)
        requires
            shaped(*self),
            cards_known(self.catalog.cards@.len(), state_of(*self).a),
            cards_known(self.catalog.cards@.len(), state_of(*self).b),
        ensures
            still == targetable(state_of(*self), controller, effect@, target_in(Some(target))->0),
    {
        match target {
            Target::Player(_) => matches!(effect, Deed::Damage(_)),
            Target::Creature(number) => {
                let ghost s = state_of(*self);
                let mut legal = false;
                let i = find_on(self.seats[0].battlefield.as_slice(), number);
                if i < self.seats[0].battlefield.len() {
                    let p = self.seats[0].battlefield[i];
                    assert(s.a.battlefield[i as int] == permanent(p));
                    assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                    if matches!(controller, Side::B) && (self.catalog.cards[p.card].keywords.hexproof || p.granted.hexproof) {
                        return false;
                    }
                    legal = self.targets(effect, p);
                }
                let j = find_on(self.seats[1].battlefield.as_slice(), number);
                if j < self.seats[1].battlefield.len() {
                    let p = self.seats[1].battlefield[j];
                    assert(s.b.battlefield[j as int] == permanent(p));
                    assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
                    if matches!(controller, Side::A) && (self.catalog.cards[p.card].keywords.hexproof || p.granted.hexproof) {
                        return false;
                    }
                    legal = legal || self.targets(effect, p);
                }
                legal
            },
        }
    }

    /// Whether a permanent may be the target of an effect.
    pub(crate) fn targets(&self, effect: Deed, p: Permanent<usize>) -> (may: bool)
        requires
            shaped(*self),
            p.card < self.catalog.cards@.len(),
        ensures
            may == can_target(faces_of(self.catalog.cards@), effect@, permanent(p)),
    {
        let card = &self.catalog.cards[p.card];
        assert(faces_of(self.catalog.cards@)[p.card as int] == card@);
        matches!(card.kind, Kind::Creature) && match effect {
            Deed::Destroy(nonblack, nonartifact, limit) =>
                !(nonblack && card.colors.b) && !(nonartifact && card.artifact) && match limit {
                    None => true,
                    Some(n) => card.toughness <= n && p.bonus_toughness <= n - card.toughness,
                },
            _ => !matches!(effect, Deed::AddMana(_)),
        }
    }

    // ---- State-based actions. ----

    /// The creatures that die go to their owner's graveyard.
    fn bury(&mut self, k: usize)
        requires
            shaped(*old(self)),
            k < 2,
            old(self).fit(),
            tame(state_of(*old(self)).cards),
            cards_known(state_of(*old(self)).cards.len(), state_of(*old(self)).a),
            cards_known(state_of(*old(self)).cards.len(), state_of(*old(self)).b),
        ensures
            final(self).fit(),
            state_of(*final(self)) == ({
                let s = state_of(*old(self));
                let side = if k == 0 {
                    Side::A
                } else {
                    Side::B
                };
                s.with(side, bury(s.cards, s.player(side)))
            }),
    {
        let ghost s = state_of(*self);
        let ghost side = if k == 0 {
            Side::A
        } else {
            Side::B
        };
        let ghost p = s.player(side);
        let ghost cards = s.cards;
        let ghost lives = |x: Permanent<nat>| !dies(cards, x);
        let ghost died = |x: Permanent<nat>| dies(cards, x);
        let ghost field = self.seats@[k as int].battlefield@;
        let ghost yard = self.seats@[k as int].graveyard@;
        assert(p.battlefield == field_of(field));
        let mut kept: Vec<Permanent<usize>> = Vec::new();
        let mut i = 0;
        proof {
            reveal(Seq::filter);
            assert(p.battlefield.take(0) =~= Seq::empty());
            assert(field_of(kept@) =~= p.battlefield.take(0).filter(lives));
            assert(cards_of(self.seats@[k as int].graveyard@) =~= p.graveyard
                + p.battlefield.take(0).filter(died).map_values(|x: Permanent<nat>| x.card));
        }
        while i < self.seats[k].battlefield.len()
            invariant
                shaped(*self),
                k < 2,
                s == state_of(*old(self)),
                tame(s.cards),
                old(self).fit(),
                kept@.len() <= i,
                forall|j: int| 0 <= j < kept@.len() ==> fine(cards, #[trigger] kept@[j]),
                cards == s.cards,
                cards == faces_of(self.catalog.cards@),
                p == s.player(side),
                side == if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
                cards_known(cards.len(), p),
                p.battlefield == field_of(field),
                lives == (|x: Permanent<nat>| !dies(cards, x)),
                died == (|x: Permanent<nat>| dies(cards, x)),
                self.seats@[k as int].battlefield@ == field,
                self.seats@[1 - k] == old(self).seats@[1 - k],
                self.seats@[k as int] == (Seat {
                    graveyard: self.seats@[k as int].graveyard,
                    ..old(self).seats@[k as int]
                }),
                self.catalog == old(self).catalog,
                self.turn == old(self).turn,
                self.phase == old(self).phase,
                self.active == old(self).active,
                self.priority == old(self).priority,
                self.passed == old(self).passed,
                self.stack == old(self).stack,
                self.grants == old(self).grants,
                self.next == old(self).next,
                i <= field.len(),
                field_of(kept@) == p.battlefield.take(i as int).filter(lives),
                cards_of(self.seats@[k as int].graveyard@) == p.graveyard + p.battlefield.take(
                    i as int,
                ).filter(died).map_values(|x: Permanent<nat>| x.card),
            decreases field.len() - i,
        {
            let x = self.seats[k].battlefield[i];
            let ghost was = p.battlefield.take(i as int);
            let ghost now = p.battlefield.take(i + 1);
            assert(p.battlefield[i as int] == permanent(x));
            assert(now =~= was.push(permanent(x)));
            assert(x.card < cards.len());
            assert(fine(cards, old(self).seats@[k as int].battlefield@[i as int]));
            proof {
                reveal(Seq::filter);
                assert(now.drop_last() =~= was);
            }
            let card = &self.catalog.cards[x.card];
            assert(cards[x.card as int] == card@);
            let toughness = card.toughness + x.bonus_toughness;
            if matches!(card.kind, Kind::Creature) &&
                (toughness == 0 || (!(card.keywords.indestructible || x.granted.indestructible) && (x.touched || x.damage >= toughness))) {
                let ghost held = self.seats@[k as int].graveyard@;
                self.seats[k].graveyard.push(x.card);
                proof {
                    assert(now.filter(lives) =~= was.filter(lives));
                    assert(now.filter(died) =~= was.filter(died).push(permanent(x)));
                    assert(cards_of(held.push(x.card)) =~= cards_of(held).push(x.card as nat));
                    assert(now.filter(died).map_values(|x: Permanent<nat>| x.card) =~= was.filter(
                        died,
                    ).map_values(|x: Permanent<nat>| x.card).push(x.card as nat));
                }
            } else {
                let ghost held = kept@;
                kept.push(x);
                proof {
                    assert(now.filter(lives) =~= was.filter(lives).push(permanent(x)));
                    assert(now.filter(died) =~= was.filter(died));
                    assert(field_of(held.push(x)) =~= field_of(held).push(permanent(x)));
                }
            }
            i += 1;
        }
        assert(p.battlefield.take(i as int) =~= p.battlefield);
        self.seats[k].battlefield = kept;
    }

    /// State-based actions: a player with no life loses; creatures that die
    /// leave.
    fn settle(self, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            self.priority is Some,
            self.fit(),
            tame(state_of(self).cards),
            cards_known(state_of(self).cards.len(), state_of(self).a),
            cards_known(state_of(self).cards.len(), state_of(self).b),
        ensures
            match step {
                Step::Next(table) => shaped(table) && settle(state_of(self)) == Step::Next(
                    state_of(table),
                ),
                Step::Won(side) => settle(state_of(self)) == Step::<State>::Won(side),
            },
            final(log)@ == old(log)@ + grant_events(
                state_of(self),
                self.priority->0,
                self.passed,
            ),
    {
        let ghost s = state_of(self);
        let mut table = self;
        let side = table.priority.unwrap();
        if table.seats[0].life == 0 {
            log.say(Event::Lost(Side::A, Loss::NoLife));
            assert(log@ =~= old(log)@ + grant_events(s, side, s.passed));
            return Step::Won(Side::B);
        }
        if table.seats[1].life == 0 {
            log.say(Event::Lost(Side::B, Loss::NoLife));
            assert(log@ =~= old(log)@ + grant_events(s, side, s.passed));
            return Step::Won(Side::A);
        }
        table.report_deaths(0, log);
        table.report_deaths(1, log);
        table.bury(0);
        proof {
            lemma_bury(s.cards, s.a);
        }
        table.bury(1);
        let active = table.active;
        if table.shares_a_legend(seat_of(active)) {
            table.priority = Some(active);
            log.say(Event::Await(active, Awaited::Keep(side)));
        } else if table.shares_a_legend(seat_of(active.other())) {
            table.priority = Some(active.other());
            log.say(Event::Await(active.other(), Awaited::Keep(side)));
        } else {
            log.say(Event::GivenPriority(side, table.passed));
        }
        assert(log@ =~= old(log)@ + grant_events(s, side, s.passed));
        Step::Next(table)
    }

    // ---- Moves. ----

    /// The events of an activation, as its cost is paid, and what the rest of
    /// it turns on.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn report_activation(
        &self,
        k: usize,
        i: usize,
        ability: usize,
        spend: Five<usize>,
        target: Option<Target<usize>>,
        log: &mut dyn Log,
    ) -> (what: (bool, StackItem<usize>, bool))
        requires
            fits(*self),
            k < 2,
            self.priority == Some(
                if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
            ),
            i < self.seats@[k as int].battlefield@.len(),
            legal(
                state_of(*self),
                Move::Activate(
                    self.seats@[k as int].battlefield@[i as int].number as nat,
                    ability as nat,
                    widen(spend),
                    target_in(target),
                ),
            ),
            find(
                field_of(self.seats@[k as int].battlefield@),
                self.seats@[k as int].battlefield@[i as int].number as nat,
            ) == i,
        ensures
            ({
                let p = self.seats@[k as int].battlefield@[i as int];
                let used = faces_of(self.catalog.cards@)[p.card as int].abilities[ability as int];
                let (sacrifices, item, quiet) = what;
                &&& sacrifices == (sacrifices_in(used.cost) > 0)
                &&& item == (StackItem {
                    controller: if k == 0 {
                        Side::A
                    } else {
                        Side::B
                    },
                    card: p.card,
                    ability: Some(ability),
                    source: p.number,
                    target,
                })
                &&& quiet == mana_only(used.effects)
            }),
            final(log)@ == old(log)@ + activate_events(
                state_of(*self),
                Move::Activate(
                    self.seats@[k as int].battlefield@[i as int].number as nat,
                    ability as nat,
                    widen(spend),
                    target_in(target),
                ),
            ),
    {
        let ghost s = state_of(*self);
        let ghost side = s.actor();
        let ghost me = s.player(side);
        let p = self.seats[k].battlefield[i];
        assert(me.battlefield[i as int] == permanent(p));
        assert(cards_known(s.cards.len(), me));
        let ghost used = s.cards[p.card as int].abilities[ability as int];
        let skill = &self.catalog.cards[p.card].abilities[ability];
        assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
        assert(skill@ == used);
        let mut sacrifices = false;
        let mut taps = false;
        let mut mana = false;
        let ghost is_mana = |part: Part| part is Mana;
        let mut j = 0;
        proof {
            reveal(Seq::filter);
            assert(used.cost.take(0) =~= Seq::empty());
        }
        while j < skill.cost.len()
            invariant
                j <= skill.cost@.len(),
                skill@ == used,
                sacrifices == (sacrifices_in(used.cost.take(j as int)) > 0),
                taps == (taps_in(used.cost.take(j as int)) > 0),
                is_mana == (|part: Part| part is Mana),
                mana == (used.cost.take(j as int).filter(is_mana).len() > 0),
            decreases skill.cost@.len() - j,
        {
            assert(used.cost.take(j + 1).drop_last() =~= used.cost.take(j as int));
            assert(used.cost[j as int] == skill.cost@[j as int]@);
            proof {
                reveal(Seq::filter);
            }
            match skill.cost[j] {
                Item::Sacrifice => sacrifices = true,
                Item::Tap => taps = true,
                Item::Mana(..) => mana = true,
            }
            j += 1;
        }
        assert(used.cost.take(j as int) =~= used.cost);
        let item = StackItem {
            controller: if k == 0 {
                Side::A
            } else {
                Side::B
            },
            card: p.card,
            ability: Some(ability),
            source: p.number,
            target,
        };
        assert(effects_of_item(s.cards, item_in(item)) == used.effects);
        assert(small_list(used.effects));
        let quiet = self.adds_only(item);
        report::report_cost(item, spend, mana, taps, sacrifices, log);
        if quiet {
            self.report_mana(item, log);
        } else {
            log.say(Event::Activation(item.controller, p.number, p.card, ability, target));
        }
        assert(log@ =~= old(log)@ + activate_events(
            s,
            Move::Activate(p.number as nat, ability as nat, widen(spend), target_in(target)),
        ));
        (sacrifices, item, quiet)
    }

    /// Uses an ability of the permanent in place `i` of seat `k`.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]
    fn activate(
        &mut self,
        k: usize,
        i: usize,
        ability: usize,
        spend: Five<usize>,
        target: Option<Target<usize>>,
        log: &mut dyn Log,
    )
        requires
            fits(*old(self)),
            k < 2,
            old(self).priority == Some(
                if k == 0 {
                    Side::A
                } else {
                    Side::B
                },
            ),
            i < old(self).seats@[k as int].battlefield@.len(),
            legal(
                state_of(*old(self)),
                Move::Activate(
                    old(self).seats@[k as int].battlefield@[i as int].number as nat,
                    ability as nat,
                    widen(spend),
                    target_in(target),
                ),
            ),
            find(
                field_of(old(self).seats@[k as int].battlefield@),
                old(self).seats@[k as int].battlefield@[i as int].number as nat,
            ) == i,
        ensures
            shaped(*final(self)),
            effect_of_move(
                state_of(*old(self)),
                Move::Activate(
                    old(self).seats@[k as int].battlefield@[i as int].number as nat,
                    ability as nat,
                    widen(spend),
                    target_in(target),
                ),
            ) == Step::Next(state_of(*final(self))),
            final(log)@ == old(log)@ + activate_events(
                state_of(*old(self)),
                Move::Activate(
                    old(self).seats@[k as int].battlefield@[i as int].number as nat,
                    ability as nat,
                    widen(spend),
                    target_in(target),
                ),
            ),
    {
        let ghost s = state_of(*self);
        let ghost side = s.actor();
        let ghost me = s.player(side);
        let p = self.seats[k].battlefield[i];
        assert(me.battlefield[i as int] == permanent(p));
        assert(cards_known(s.cards.len(), me));
        let ghost used = s.cards[p.card as int].abilities[ability as int];
        assert(s.cards[p.card as int] == self.catalog.cards@[p.card as int]@);
        let (sacrifices, item, quiet) = self.report_activation(k, i, ability, spend, target, log);
        assert(effects_of_item(s.cards, item_in(item)) == used.effects);
        assert(small_list(used.effects));
        self.passed = false;
        let ghost held = state_of(*self);
        let pool = self.seats[k].pool;
        assert(spend.w <= pool.w && spend.u <= pool.u && spend.b <= pool.b && spend.r <= pool.r
            && spend.g <= pool.g) by {
            assert(widen(spend).at(0) <= me.pool.at(0) && widen(spend).at(1) <= me.pool.at(1));
            assert(widen(spend).at(2) <= me.pool.at(2) && widen(spend).at(3) <= me.pool.at(3));
            assert(widen(spend).at(4) <= me.pool.at(4));
        }
        self.seats[k].pool = Five {
            w: pool.w - spend.w,
            u: pool.u - spend.u,
            b: pool.b - spend.b,
            r: pool.r - spend.r,
            g: pool.g - spend.g,
        };
        assert(widen(self.seats@[k as int].pool) =~= spend_mana(me, widen(spend)).pool);
        assert(state_of(*self) == held.with(side, spend_mana(me, widen(spend))));
        if sacrifices {
            self.bury_one(k, i);
        } else {
            // A cost that does not sacrifice taps.
            self.set_permanent(k, i, Permanent { tapped: true, ..p });
        }
        let ghost paid = pay(me, used.cost, i as int, widen(spend));
        assert(state_of(*self) == held.with(side, paid));
        if quiet {
            proof {
                lemma_budget(s);
                assert(mana_total(paid.pool) <= mana_total(me.pool));
            }
            self.add_all(k, item);
        } else {
            let ghost stacked = self.stack@;
            self.stack.push(item);
            assert(stack_of(stacked.push(item)) =~= stack_of(stacked).push(item_in(item)));
        }
    }
}

/// A permanent whose card is known and whose added numbers are in range.
pub open spec fn fine(cards: Seq<Face>, p: Permanent<usize>) -> bool {
    &&& p.card < cards.len()
    &&& cards[p.card as int].power <= 20 && cards[p.card as int].toughness <= 20
    &&& p.bonus_power <= MOST_POWER && p.bonus_toughness <= MOST_POWER
    &&& assigned(permanent(p)) <= MOST_POWER
}

// Spec: SAFE-1, no number overflows.
// Why: a sum over some permanents has room for one more power.
proof fn lemma_room(i: int)
    requires
        0 <= i < MOST_CARDS,
    ensures
        (i + 1) * (MOST_POWER + 20) == i * (MOST_POWER + 20) + (MOST_POWER + 20),
        i * (MOST_POWER + 20) + (MOST_POWER + 20) <= MOST_CARDS * (MOST_POWER + 20),
{
    assert((i + 1) * (MOST_POWER + 20) == i * (MOST_POWER + 20) + (MOST_POWER + 20))
        by (nonlinear_arith);
    assert((i + 1) * (MOST_POWER + 20) <= MOST_CARDS * (MOST_POWER + 20)) by (nonlinear_arith)
        requires
            0 <= i < MOST_CARDS,
    ;
}

/// What is done to every permanent of a side.
#[derive(Clone, Copy)]
pub enum Refresh {
    LeaveCombat,
    Mend,
    Untap,
}

impl Refresh {
    pub open spec fn change(self) -> spec_fn(Permanent<nat>) -> Permanent<nat> {
        match self {
            Refresh::LeaveCombat => |p: Permanent<nat>| leave_combat(p),
            Refresh::Mend => |p: Permanent<nat>| mend(p),
            Refresh::Untap => |p: Permanent<nat>| untapped(p),
        }
    }
}

// Spec: SAFE-1, no count goes wrong.
// Why: as many ones as there are things.
proof fn lemma_count_ones(v: Seq<Permanent<nat>>)
    ensures
        total(v.map_values(|p: Permanent<nat>| 1nat)) == v.len(),
    decreases v.len(),
{
    let one = |p: Permanent<nat>| 1nat;
    if v.len() > 0 {
        lemma_count_ones(v.drop_last());
        assert(v.map_values(one).drop_last() =~= v.drop_last().map_values(one));
    }
}

impl Game for Magic {
    type State = Table;

    type Model = State;

    type Seen = Seen;

    type Sight = Sight;

    type Move = Action;

    type Event = Event<usize>;

    open spec fn model(table: Table) -> State {
        state_of(table)
    }

    open spec fn sight(seen: Seen) -> Sight {
        Sight { me: seen.me, game: state_of(seen.game) }
    }

    /// What the strategy's code needs of what it sees.
    open spec fn sound(seen: Seen) -> bool {
        &&& shaped(seen.game)
        &&& seen.game.priority == Some(seen.me) || (seen.game.priority is None && seen.me
            == state_of(seen.game).actor())
        &&& exists|s: State|
            #![trigger view(s)]
            playable(s) && bounded(s) && tame(s.cards) && view(s) == (Sight {
                me: seen.me,
                game: state_of(seen.game),
            })
    }

    open spec fn wf(table: Table) -> bool {
        fits(table)
    }

    open spec fn inv(s: State) -> bool {
        playable(s)
    }

    open spec fn mover(s: State) -> Side {
        s.actor()
    }

    open spec fn legal(s: State, m: Move) -> bool {
        legal(s, m)
    }

    open spec fn after(s: State, m: Move) -> Step<State> {
        apply(s, m)
    }

    open spec fn view(s: State) -> Sight {
        view(s)
    }

    open spec fn events(s: State, m: Move) -> Seq<crate::events::Event> {
        crate::events::events(s, m)
    }

    open spec fn count(s: State) -> (nat, nat) {
        count(s)
    }

    // Spec: PLAY-2, every game ends.
    // Why: the game meets what the layer asks of rules.
    proof fn lemma_rules(s: State, m: Move) {
        lemma_keeps_playable(s, m);
        lemma_move_counts(s, m);
    }

    // Spec: PLAY-2, every game ends.
    // Why: every table the program makes is a state the game can be in.
    proof fn lemma_wf(table: Table) {
    }

    fn whose(table: &Table) -> (side: Side) {
        match table.priority {
            Some(side) => side,
            None => match table.phase {
                Phase::DeclareBlockers => table.active.other(),
                _ => table.active,
            },
        }
    }

    fn see(table: &Table) -> (seen: Seen) {
        let me = Self::whose(table);
        let k = seat_of(me);
        let ghost s = state_of(*table);
        let mine = face_down(&table.seats[k], false);
        let theirs = face_down(&table.seats[1 - k], true);
        let mut seats = Vec::new();
        if k == 0 {
            seats.push(mine);
            seats.push(theirs);
        } else {
            seats.push(theirs);
            seats.push(mine);
        }
        let game = Table {
            catalog: Rc::clone(&table.catalog),
            turn: table.turn,
            phase: table.phase,
            active: table.active,
            priority: table.priority,
            passed: table.passed,
            attacked: table.attacked,
            stack: vstd::slice::slice_to_vec(table.stack.as_slice()),
            grants: vstd::slice::slice_to_vec(table.grants.as_slice()),
            next: table.next,
            seats,
        };
        assert(game.stack@ =~= table.stack@);
        assert(game.grants@ =~= table.grants@);
        assert(state_of(game) == view(s).game);
        Seen { me, game }
    }

    fn make(table: Table, m: Action) -> (made: (Step<Table>, Vec<Event<usize>>)) {
        let mut log = Kept(Vec::new());
        let ghost s = state_of(table);
        let ghost act = m@;
        assert(log@ =~= Seq::empty());
        let step = Self::play_move(table, m, &mut log);
        assert(log@ =~= events(s, act));
        assert(log.0@.map_values(|e: Event<usize>| e@) =~= log@);
        (step, log.0)
    }

    fn apply(table: Table, m: Action) -> (step: Step<Table>) {
        Self::play_move(table, m, &mut Unkept(Ghost(Seq::empty())))
    }
}

impl Magic {
    /// Makes a legal move, reporting its events.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    fn play_move(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
        ensures
            match step {
                Step::Next(next) => fits(next) && apply(state_of(table), m@) == Step::Next(
                    state_of(next),
                ),
                Step::Won(side) => apply(state_of(table), m@) == Step::<State>::Won(side),
            },
            final(log)@ == old(log)@ + events(state_of(table), m@),
    {
        hide(events);
        hide(apply);
        hide(move_rest);
        hide(grant_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_move_events(s, act);
        }
        let side = Self::whose(&table);
        table.report_opening(side, &m, log);
        match Self::perform(table, m, log) {
            Step::Won(side) => {
                proof {
                    reveal(apply);
                }
                Step::Won(side)
            },
            Step::Next(table) => {
                let step = Self::after_move(table, Ghost(s), Ghost(act), log);
                assert(log@ =~= old(log)@ + events(s, act));
                step
            },
        }
    }

    /// What the move itself does, before state-based actions.
    fn perform(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        match &m {
            AnyMove::PlayLand(..) => Self::make_play_land(table, m, log),
            AnyMove::Cast(..) => Self::make_cast(table, m, log),
            AnyMove::Activate(..) => Self::make_activation(table, m, log),
            AnyMove::Attack(..) => Self::make_attack(table, m, log),
            AnyMove::Block(..) => Self::make_block(table, m, log),
            AnyMove::Assign(..) => Self::make_assign(table, m, log),
            AnyMove::Discard(..) => Self::make_discard(table, m, log),
            AnyMove::Keep(..) => Self::make_keep_one(table, m, log),
            AnyMove::Pass => Self::make_pass(table, m, log),
            AnyMove::Done => Self::make_done(table, m, log),
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_play_land(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is PlayLand,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::PlayLand(card) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        table.passed = false;
        let ghost hand = table.seats@[k as int].hand@;
        discard_from(&mut table.seats[k].hand, card);
        table.seats[k].lands_played += 1;
        let ghost u = state_of(table);
        assert(u == State { passed: false, ..s }.with(
            side,
            Player {
                hand: without(me.hand, card as nat),
                lands_played: me.lands_played + 1,
                ..me
            },
        ));
        table.arrive(k, card);
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_cast(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Cast,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Cast(card, spend, target) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        table.passed = false;
        let pool = table.seats[k].pool;
        assert(spend.w <= pool.w && spend.u <= pool.u && spend.b <= pool.b && spend.r
            <= pool.r && spend.g <= pool.g) by {
            assert(widen(spend).at(0) <= me.pool.at(0));
            assert(widen(spend).at(1) <= me.pool.at(1));
            assert(widen(spend).at(2) <= me.pool.at(2));
            assert(widen(spend).at(3) <= me.pool.at(3));
            assert(widen(spend).at(4) <= me.pool.at(4));
        }
        discard_from(&mut table.seats[k].hand, card);
        table.seats[k].pool = Five {
            w: pool.w - spend.w,
            u: pool.u - spend.u,
            b: pool.b - spend.b,
            r: pool.r - spend.r,
            g: pool.g - spend.g,
        };
        assert(widen(table.seats@[k as int].pool) =~= spend_mana(me, widen(spend)).pool);
        let item = StackItem { controller: side, card, ability: None, source: 0, target };
        let ghost stacked = table.stack@;
        table.stack.push(item);
        assert(stack_of(stacked.push(item)) =~= stack_of(stacked).push(item_in(item)));
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_activation(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Activate,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Activate(number, ability, spend, target) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let i = find_on(table.seats[k].battlefield.as_slice(), number);
        assert(me.battlefield == field_of(table.seats@[k as int].battlefield@));
        table.activate(k, i, ability, spend, target, log);
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_attack(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Attack,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Attack(number) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let i = find_on(table.seats[k].battlefield.as_slice(), number);
        assert(me.battlefield == field_of(table.seats@[k as int].battlefield@));
        let p = table.seats[k].battlefield[i];
        assert(me.battlefield[i as int] == permanent(p));
        assert(s.cards[p.card as int] == table.catalog.cards@[p.card as int]@);
        let tapped = !(table.catalog.cards[p.card].keywords.vigilance || p.granted.vigilance);
        table.set_permanent(
            k,
            i,
            Permanent { tapped, combat: Combat::Attacking { blocked: false }, ..p },
        );
        table.attacked = true;
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_block(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Block,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Block(blocker, attacker) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let i = find_on(table.seats[k].battlefield.as_slice(), blocker);
        assert(me.battlefield == field_of(table.seats@[k as int].battlefield@));
        let p = table.seats[k].battlefield[i];
        assert(me.battlefield[i as int] == permanent(p));
        table.set_permanent(
            k,
            i,
            Permanent { combat: Combat::Blocking { attacker, assigned: 0 }, ..p },
        );
        let ghost u = state_of(table);
        let (j, x) = table.locate(attacker);
        proof {
            lemma_find(u.a.battlefield, attacker as nat);
            lemma_find(u.b.battlefield, attacker as nat);
        }
        let q = table.seats[j].battlefield[x];
        table.set_permanent(
            j,
            x,
            Permanent { combat: Combat::Attacking { blocked: true }, ..q },
        );
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    // Verus spells out the fields of a `let`-`else` pattern.
    #[allow(non_shorthand_field_patterns)]
    fn make_assign(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Assign,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Assign(blocker) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let (j, x) = table.locate(blocker);
        proof {
            lemma_find(s.a.battlefield, blocker as nat);
            lemma_find(s.b.battlefield, blocker as nat);
        }
        let q = table.seats[j].battlefield[x];
        let ghost before = table.seats@[j as int].battlefield@;
        assert(fine(s.cards, before[x as int]));
        let ghost theirs = s.player(side.spec_other()).battlefield;
        // A number names one permanent, so `q` is the defender's.
        proof {
            lemma_parts(s);
            lemma_on_one_side(s, blocker as nat, side.spec_other());
        }
        assert(theirs[find(theirs, blocker as nat)] == permanent(q));
        let Combat::Blocking { attacker, assigned } = q.combat else { return unreached() };
        table.set_permanent(
            j,
            x,
            Permanent {
                combat: Combat::Blocking { attacker, assigned: assigned + 1 },
                ..q
            },
        );
        proof {
            let u = state_of(table);
            let v = on_creature(s, blocker as nat, assign_one());
            assert(u.a.battlefield =~= v.a.battlefield);
            assert(u.b.battlefield =~= v.b.battlefield);
            assert(u == v);
            lemma_assign_bounded(s, blocker as nat, u);
            table.lemma_fit();
        }
        let ghost dealt = state_of(table);
        table.damage_step(log);
        proof {
            let t = combat_damage(dealt);
            lemma_priority_unseen(t, Some(t.active), false);
        }
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_discard(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Discard,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Discard(card) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let ghost yard = table.seats@[k as int].graveyard@;
        discard_from(&mut table.seats[k].hand, card);
        table.seats[k].graveyard.push(card);
        assert(cards_of(yard.push(card)) =~= cards_of(yard).push(card as nat));
        proof {
            let t = state_of(table);
            if t.player(t.active).hand.len() <= HAND_LIMIT {
                lemma_turn_over(t);
            }
        }
        table.cleanup(log);
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_keep_one(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Keep,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let AnyMove::Keep(number) = m else { return unreached() };
        let mut table = table;
        let side = Self::whose(&table);
        let k = seat_of(side);
        let ghost me = s.player(side);
        assert(me == table.seats@[k as int]@);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        let i = find_on(table.seats[k].battlefield.as_slice(), number);
        assert(me.battlefield == field_of(table.seats@[k as int].battlefield@));
        table.passed = false;
        table.priority = Some(table.active);
        table.keep(k, i);
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_pass(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Pass,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let mut table = table;
        let side = Self::whose(&table);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        if !table.passed {
            table.priority = Some(side.other());
            table.passed = true;
        } else if !table.stack.is_empty() {
            table.resolve(log);
        } else {
            return table.advance(log);
        }
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(100)]
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn make_done(table: Table, m: Action, log: &mut dyn Log) -> (step: Step<Table>)
        requires
            fits(table),
            legal(state_of(table), m@),
            m is Done,
        ensures
            match step {
                Step::Next(next) => shaped(next) && effect_of_move(state_of(table), m@)
                    == Step::Next(state_of(next)) && final(log)@ + owed(state_of(next))
                    == old(log)@ + move_rest(state_of(table), m@),
                Step::Won(side) => effect_of_move(state_of(table), m@) == Step::<State>::Won(side)
                    && final(log)@ == old(log)@ + move_rest(state_of(table), m@),
            },
    {
        hide(grant_events);
        hide(combat_events);
        hide(advance_events);
        hide(resolve_events);
        hide(activate_events);
        hide(finish_turn_events);
        let ghost s = state_of(table);
        let ghost act = m@;
        proof {
            table.lemma_fit();
            lemma_budget(s);
            lemma_keeps_formed(s, act);
            lemma_keeps_bounded(s, act);
            lemma_keeps_playable(s, act);
        }
        let mut table = table;
        let side = Self::whose(&table);
        assert(s.next <= 4 * MOST_CARDS);
        assert(s.turn + s.a.library.len() + s.b.library.len() <= 1 + 2 * MOST_CARDS + 1);
        if matches!(table.phase, Phase::EarlyDamage | Phase::CombatDamage) {
            table.report_combat(log);
            table.combat_damage();
            proof {
                let t = state_of(table);
                lemma_priority_unseen(t, Some(t.active), false);
            }
        }
        let active = table.active;
        table.give(active);
        assert(effect_of_move(s, act) == Step::Next(state_of(table)));
        assert(log@ + owed(state_of(table)) =~= old(log)@ + move_rest(s, act));
        Step::Next(table)
    }

    /// State-based actions, if a player would receive priority.
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn after_move(table: Table, s: Ghost<State>, m: Ghost<Move>, log: &mut dyn Log) -> (step: Step<
        Table,
    >)
        requires
            shaped(table),
            effect_of_move(s@, m@) == Step::Next(state_of(table)),
            playable(s@),
            bounded(s@),
            tame(s@.cards),
            legal(s@, m@),
        ensures
            match step {
                Step::Next(next) => fits(next) && apply(s@, m@) == Step::Next(state_of(next)),
                Step::Won(side) => apply(s@, m@) == Step::<State>::Won(side),
            },
            final(log)@ == old(log)@ + owed(state_of(table)),
    {
        proof {
            lemma_keeps_formed(s@, m@);
            lemma_keeps_playable(s@, m@);
            lemma_keeps_bounded(s@, m@);
        }
        if table.priority.is_some() {
            proof {
                table.lemma_fit();
            }
            table.settle(log)
        } else {
            assert(old(log)@ + owed(state_of(table)) =~= old(log)@);
            Step::Next(table)
        }
    }
}

/// What the player to move can see: the table, with what they do not know
/// blanked.
pub struct Seen {
    pub me: Side,
    pub game: Table,
}

/// The rules of the game, for the `turn-game` layer.
pub struct Magic;

/// A copy of a seat with the library face down, and for the opponent's also the
/// deck and the hand blanked.
fn face_down(seat: &Seat, opponent: bool) -> (copy: Seat)
    requires
        seat.drawn <= seat.library@.len(),
    ensures
        copy.drawn <= copy.library@.len(),
        copy@ == ({
            let p = seat@;
            let library = crate::strategy::face_down(p.library);
            if opponent {
                Player { deck: Seq::empty(), hand: unknown(p.hand), library, ..p }
            } else {
                Player { library, ..p }
            }
        }),
{
    let mut library: Vec<usize> = Vec::new();
    while library.len() < seat.library.len() - seat.drawn
        invariant
            seat.drawn <= seat.library@.len(),
            library@.len() <= seat.library@.len() - seat.drawn,
            forall|i: int| 0 <= i < library@.len() ==> #[trigger] library@[i] == 0,
        decreases seat.library@.len() - seat.drawn - library@.len(),
    {
        library.push(0);
    }
    let deck;
    let hand;
    if opponent {
        deck = Vec::new();
        let mut blank = Vec::new();
        while blank.len() < seat.hand.len()
            invariant
                blank@.len() <= seat.hand@.len(),
                forall|i: int|
                    0 <= i < blank@.len() ==> #[trigger] blank@[i] == HandCard::<usize>::Unknown,
            decreases seat.hand@.len() - blank@.len(),
        {
            blank.push(HandCard::Unknown);
        }
        hand = blank;
    } else {
        deck = vstd::slice::slice_to_vec(seat.deck.as_slice());
        hand = vstd::slice::slice_to_vec(seat.hand.as_slice());
    }
    let copy = Seat {
        life: seat.life,
        deck,
        hand,
        library,
        drawn: 0,
        battlefield: vstd::slice::slice_to_vec(seat.battlefield.as_slice()),
        graveyard: vstd::slice::slice_to_vec(seat.graveyard.as_slice()),
        pool: seat.pool,
        land_allowance: seat.land_allowance,
        lands_played: seat.lands_played,
    };
    proof {
        assert(copy.battlefield@ =~= seat.battlefield@);
        assert(copy.graveyard@ =~= seat.graveyard@);
        assert(copy.library@.skip(0) =~= copy.library@);
        assert(copy@.library =~= crate::strategy::face_down(seat@.library));
        if opponent {
            assert(copy@.deck =~= Seq::empty());
            assert(copy@.hand =~= unknown(seat@.hand));
        } else {
            assert(copy.deck@ =~= seat.deck@);
            assert(copy.hand@ =~= seat.hand@);
        }
    }
    copy
}

/// A seat as the game is dealt.
fn deal_seat(deck: Vec<usize>, library: Vec<usize>) -> (seat: Seat)
    requires
        library@.len() <= MOST_CARDS,
    ensures
        seat.drawn <= seat.library@.len(),
        seat@ == deal(cards_of(deck@), cards_of(library@)),
{
    let ghost order = cards_of(library@);
    let held = if library.len() < OPENING_HAND {
        library.len()
    } else {
        OPENING_HAND
    };
    let mut hand: Vec<HandCard<usize>> = Vec::new();
    while hand.len() < held
        invariant
            hand@.len() <= held <= library@.len(),
            forall|i: int|
                0 <= i < hand@.len() ==> #[trigger] hand@[i] == HandCard::Known(library@[i]),
        decreases held - hand@.len(),
    {
        let card = library[hand.len()];
        hand.push(HandCard::Known(card));
    }
    let seat = Seat {
        life: STARTING_LIFE,
        deck,
        hand,
        library,
        drawn: held,
        battlefield: Vec::new(),
        graveyard: Vec::new(),
        pool: NO_MANA,
        land_allowance: LAND_ALLOWANCE,
        lands_played: 0,
    };
    proof {
        assert(widen(NO_MANA) == no_mana());
        assert(seat@.hand =~= order.take(held as int).map_values(
            |card: nat| HandCard::Known(card),
        ));
        assert(seat@.library =~= order.skip(held as int));
        assert(seat@.battlefield =~= Seq::empty());
        assert(seat@.graveyard =~= Seq::empty());
    }
    seat
}

/// Game `g`'s library for a deck listed as `cards`.
#[cfg_attr(not(verus_only), allow(unused_variables))]
fn library(cards: &[usize], seed: u64, stream: u64, n: Ghost<nat>) -> (library: Vec<usize>)
    requires
        cards@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < cards@.len() ==> #[trigger] cards@[i] < n@,
    ensures
        cards_of(library@) == shuffled(cards_of(cards@), seed, stream),
        library@.len() == cards@.len(),
        forall|i: int| 0 <= i < library@.len() ==> #[trigger] library@[i] < n@,
{
    let mut library = vstd::slice::slice_to_vec(cards);
    seeded_shuffle::shuffle(library.as_mut_slice(), seed, stream);
    proof {
        let below = n@;
        lemma_shuffled_map(cards@, |card: usize| card as nat, seed, stream);
        lemma_shuffled_all(cards@, |card: usize| card < below, seed, stream);
    }
    library
}

/// Why a run of games is refused.
pub enum Refusal {
    Cards,
    DeckA,
    DeckB,
}

/// What the program prints: the winners of games 0 to `games - 1` between the
/// decks that `a` and `b`, each names with counts, make of the card file, read
/// as the tree `document`.
pub fn play_files(
    document: &Node,
    a: &[(Vec<char>, usize)],
    b: &[(Vec<char>, usize)],
    seed: u64,
    games: u32,
) -> (result: Result<Vec<Side>, Refusal>)
    ensures
        ({
            let file = catalog(tree(*document));
            match result {
                Ok(winners) => {
                    &&& file is Some
                    &&& valid(file->0, entries_of(a@))
                    &&& valid(file->0, entries_of(b@))
                    &&& winners@ == run(
                        file->0,
                        deck_of(file->0, entries_of(a@)),
                        deck_of(file->0, entries_of(b@)),
                        seed,
                        games as nat,
                    )
                },
                Err(Refusal::Cards) => file is None,
                Err(Refusal::DeckA) => file is Some && !valid(file->0, entries_of(a@)),
                Err(Refusal::DeckB) => file is Some && !valid(file->0, entries_of(b@)),
            }
        }),
{
    let cards = match read_catalog(document) {
        Some(cards) => cards,
        None => return Err(Refusal::Cards),
    };
    proof {
        lemma_names_distinct(tree(*document));
        lemma_cards_sound(tree(*document));
    }
    let a = match Deck::new(cards.as_slice(), a) {
        Some(deck) => deck,
        None => return Err(Refusal::DeckA),
    };
    let b = match Deck::new(cards.as_slice(), b) {
        Some(deck) => deck,
        None => return Err(Refusal::DeckB),
    };
    Ok(play(cards, &a, &b, seed, games))
}

/// The winner of game `g`, from each player's deck as counts and in card order.
// Verus has no specification of `is_multiple_of`.
#[allow(clippy::manual_is_multiple_of)]
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
fn one_game(
    catalog: &Rc<Catalog>,
    a: (&[usize], &[usize]),
    b: (&[usize], &[usize]),
    seed: u64,
    g: u32,
) -> (winner: Side)
    requires
        catalog.wf(),
        tame(faces_of(catalog.cards@)),
        cards_sound(faces_of(catalog.cards@)),
        a.0@.len() == catalog.cards@.len(),
        b.0@.len() == catalog.cards@.len(),
        cards_of(a.1@) == card_order(cards_of(a.0@)),
        cards_of(b.1@) == card_order(cards_of(b.0@)),
        a.1@.len() <= MOST_CARDS,
        b.1@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < a.1@.len() ==> #[trigger] a.1@[i] < catalog.cards@.len(),
        forall|i: int| 0 <= i < b.1@.len() ==> #[trigger] b.1@[i] < catalog.cards@.len(),
    ensures
        winner == game(faces_of(catalog.cards@), cards_of(a.0@), cards_of(b.0@), seed, g as nat),
{
    let ghost faces = faces_of(catalog.cards@);
    let ghost counts = (cards_of(a.0@), cards_of(b.0@));
    let ghost n = catalog.cards@.len();
    let stream = 2 * g as u64;
    let deck_a = vstd::slice::slice_to_vec(a.0);
    let deck_b = vstd::slice::slice_to_vec(b.0);
    assert(deck_a@ =~= a.0@);
    assert(deck_b@ =~= b.0@);
    let first = library(a.1, seed, stream, Ghost(n));
    let second = library(b.1, seed, stream + 1, Ghost(n));
    let seats = vec![deal_seat(deck_a, first), deal_seat(deck_b, second)];
    let opens = if g % 2 == 0 {
        Side::A
    } else {
        Side::B
    };
    let table = Table {
        catalog: Rc::clone(catalog),
        turn: 1,
        phase: Phase::Upkeep,
        active: opens,
        priority: Some(opens),
        passed: false,
        attacked: false,
        stack: Vec::new(),
        grants: Vec::new(),
        next: 0,
        seats,
    };
    proof {
        assert(stack_of(table.stack@) =~= Seq::empty());
        assert(state_of(table).grants =~= Seq::empty());
        assert(state_of(table) == opening(faces, counts.0, counts.1, seed, g as nat));
        lemma_opening(faces, counts.0, counts.1, seed, g as nat);
    }
    let player = Greedy { generic: 0, pips: Five { w: 0u32, u: 0u32, b: 0u32, r: 0u32, g: 0u32 } };
    assert(player == Greedy::holding_nothing());
    play_out::<Magic, _, _>(table, &player, &player)
}

/// The winners of games 0 to `games - 1`.
#[cfg_attr(not(verus_only), allow(unused_variables))]
fn play(cards: Vec<Card>, a: &Deck, b: &Deck, seed: u64, games: u32) -> (winners: Vec<Side>)
    requires
        forall|j: int| 0 <= j < cards@.len() ==> crate::load::card_limited(#[trigger] cards@[j]),
        a@.len() == cards@.len(),
        b@.len() == cards@.len(),
        cards_sound(faces_of(cards@)),
    ensures
        winners@ == run(faces_of(cards@), a@, b@, seed, games as nat),
{
    // A game's winner is what `one_game` gives, whatever it is.
    hide(crate::strategy::game);
    let ghost faces = faces_of(cards@);
    let n = cards.len();
    proof {
        lemma_tame(cards@);
    }
    let catalog = Rc::new(Catalog::new(cards));
    let order_a = a.cards();
    let order_b = b.cards();
    let counts_a = a.counts();
    let counts_b = b.counts();
    let mut winners = Vec::new();
    let mut g: u32 = 0;
    while g < games
        invariant
            g <= games,
            catalog.wf(),
            faces_of(catalog.cards@) == faces,
            cards_sound(faces),
            catalog.cards@.len() == n,
            tame(faces),
            cards_of(counts_a@) == a@,
            cards_of(counts_b@) == b@,
            a@.len() == n,
            b@.len() == n,
            cards_of(order_a@) == card_order(a@),
            cards_of(order_b@) == card_order(b@),
            order_a@.len() <= MOST_CARDS,
            order_b@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < order_a@.len() ==> #[trigger] order_a@[i] < n,
            forall|i: int| 0 <= i < order_b@.len() ==> #[trigger] order_b@[i] < n,
            winners@ == run(faces, a@, b@, seed, g as nat),
        decreases games - g,
    {
        winners.push(
            one_game(
                &catalog,
                (counts_a, order_a.as_slice()),
                (counts_b, order_b.as_slice()),
                seed,
                g,
            ),
        );
        g += 1;
    }
    winners
}

} // verus!

mod report;
#[cfg(verus_only)]
use report::*;

#[cfg(test)]
mod tests;
