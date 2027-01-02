//! The rules of the game: what is in it, what may be done and what that does.
//! Which move is chosen is `strategy.rs`.
//!
//! A card is its place in the card file's card order.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
#[cfg(verus_only)]
use turn_game::spec::Step;
// Kept in the compiled program, unlike the specifications.
use crate::cards::{Face, Five, Grant, Keywords};
use turn_game::Side;

verus! {

pub const STARTING_LIFE: usize = 20;

pub const OPENING_HAND: usize = 7;

pub const LAND_ALLOWANCE: usize = 1;

/// A player discards down to this many in cleanup.
pub const HAND_LIMIT: usize = 7;

// ---- Things in the game. ----
// The program holds numbers as `usize`, and these rules speak of them as `nat`.

/// What a creature is doing in combat.
#[derive(Clone, Copy)]
pub enum Combat<N> {
    Idle,
    /// Once blocked it stays blocked, though its blockers leave.
    Attacking { blocked: bool },
    /// Blocking the permanent of this number, which has given it so many points
    /// of damage to take.
    Blocking { attacker: N, assigned: N },
}

/// One thing on a battlefield.
#[derive(Clone, Copy)]
pub struct Permanent<N> {
    /// Never used before in the game.
    pub number: N,
    pub card: N,
    pub tapped: bool,
    /// Whether its controller has had it since their turn began.
    pub since_turn_began: bool,
    pub damage: N,
    pub touched: bool,
    pub granted: Keywords,
    pub struck_early: bool,
    /// Until end of turn, added to power and toughness.
    pub bonus_power: N,
    pub bonus_toughness: N,
    pub combat: Combat<N>,
}

/// A card in a hand, as someone knows it.
#[derive(Clone, Copy)]
pub enum HandCard<N> {
    Known(N),
    Unknown,
}

#[derive(Clone, Copy)]
pub enum Phase {
    Untap,
    Upkeep,
    Draw,
    FirstMain,
    BeginCombat,
    DeclareAttackers,
    DeclareBlockers,
    EarlyDamage,
    CombatDamage,
    EndCombat,
    SecondMain,
    End,
    Cleanup,
}

#[derive(Clone, Copy)]
pub enum Target<N> {
    Player(Side),
    /// The permanent of this number.
    Creature(N),
}

/// Something on the stack: a spell, or an ability of a card.
#[derive(Clone, Copy)]
pub struct StackItem<N> {
    pub controller: Side,
    pub card: N,
    /// Which of the card's abilities; a spell has none.
    pub ability: Option<N>,
    /// The source permanent number, ignored for spells.
    pub source: N,
    pub target: Option<Target<N>>,
}

pub struct Player {
    pub life: nat,
    /// How many copies the deck holds of each card.
    pub deck: Seq<nat>,
    pub hand: Seq<HandCard<nat>>,
    /// Front first.
    pub library: Seq<nat>,
    /// In the order they arrived.
    pub battlefield: Seq<Permanent<nat>>,
    /// In the order the cards arrived.
    pub graveyard: Seq<nat>,
    /// Unspent mana, by colour.
    pub pool: Five<nat>,
    /// How many lands this player may play in a turn, and has this turn.
    pub land_allowance: nat,
    pub lands_played: nat,
}

/// A game between two moves.
pub struct State {
    pub cards: Seq<Face>,
    pub turn: nat,
    pub phase: Phase,
    /// Whose turn it is.
    pub active: Side,
    /// Who has priority. Nobody does while attackers or blockers are declared,
    /// damage is divided or cards are discarded.
    pub priority: Option<Side>,
    /// Whether the last move was a pass, by the other player.
    pub passed: bool,
    /// Whether a creature was declared as an attacker in this combat: declare
    /// blockers and combat damage happen even if it has since left (508.8).
    pub attacked: bool,
    /// The last is the top.
    pub stack: Seq<StackItem<nat>>,
    pub grants: Seq<(nat, Grant)>,
    /// The number the next permanent gets.
    pub next: nat,
    pub a: Player,
    pub b: Player,
}

impl State {
    pub open spec fn player(self, side: Side) -> Player {
        match side {
            Side::A => self.a,
            Side::B => self.b,
        }
    }

    pub open spec fn with(self, side: Side, p: Player) -> State {
        match side {
            Side::A => State { a: p, ..self },
            Side::B => State { b: p, ..self },
        }
    }

    /// Who makes the next move.
    pub open spec fn actor(self) -> Side {
        match self.priority {
            Some(side) => side,
            None => if self.phase is DeclareBlockers {
                self.active.spec_other()
            } else {
                self.active
            },
        }
    }
}

pub enum AnyMove<N, M> {
    PlayLand(N),
    /// Cast this card, spending this mana from the pool.
    Cast(N, M, Option<Target<N>>),
    /// Use this ability of the permanent of this number.
    Activate(N, N, M, Option<Target<N>>),
    /// Declare the permanent of this number an attacker.
    Attack(N),
    /// Make the first creature block the second.
    Block(N, N),
    /// Give one point of its attacker's damage to this blocker.
    Assign(N),
    Discard(N),
    /// Keep the legend of this number over the others of its name.
    Keep(N),
    Pass,
    /// End a declaration of attackers or blockers.
    Done,
}

pub type Move = AnyMove<nat, Five<nat>>;

pub open spec fn no_mana() -> Five<nat> {
    five(|k: int| 0nat)
}

pub open spec fn mana_total(m: Five<nat>) -> nat {
    m.w + m.u + m.b + m.r + m.g
}

/// How many there are in all.
pub open spec fn total(v: Seq<nat>) -> nat
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        total(v.drop_last()) + v.last()
    }
}

/// `a - b`, but no less than nothing.
pub open spec fn less_by(a: nat, b: nat) -> nat {
    if a > b {
        (a - b) as nat
    } else {
        0
    }
}

// ---- Permanents. ----

/// Where the first permanent of this number is; the length if there is none.
pub open spec fn find(field: Seq<Permanent<nat>>, number: nat) -> int
    decreases field.len(),
{
    if field.len() == 0 || field[0].number == number {
        0
    } else {
        1 + find(field.drop_first(), number)
    }
}

pub open spec fn on_field(field: Seq<Permanent<nat>>, number: nat) -> bool {
    find(field, number) < field.len()
}

pub open spec fn is_land(cards: Seq<Face>, card: nat) -> bool {
    card < cards.len() && cards[card as int].kind is Land
}

pub open spec fn is_creature(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    p.card < cards.len() && cards[p.card as int].kind is Creature
}

pub open spec fn power(cards: Seq<Face>, p: Permanent<nat>) -> nat {
    cards[p.card as int].power + p.bonus_power
}

/// Only participating creatures with either strike keyword add an earlier step.
pub open spec fn has_early(cards: Seq<Face>, field: Seq<Permanent<nat>>) -> bool {
    exists|i: int| 0 <= i < field.len() && {
        let p = #[trigger] field[i];
        let kw = cards[p.card as int].keywords;
        !(p.combat is Idle) && (kw.first_strike || p.granted.first_strike || kw.double_strike)
    }
}

pub open spec fn next_damage(s: State) -> Phase {
    if s.phase is DeclareBlockers && (has_early(s.cards, s.a.battlefield)
        || has_early(s.cards, s.b.battlefield)) {
        Phase::EarlyDamage
    } else {
        Phase::CombatDamage
    }
}

pub open spec fn combat_power(cards: Seq<Face>, p: Permanent<nat>, phase: Phase) -> nat {
    let kw = cards[p.card as int].keywords;
    let strikes = if phase is EarlyDamage { kw.first_strike || p.granted.first_strike } else { !p.struck_early };
    if kw.double_strike || strikes {
        power(cards, p)
    } else {
        0
    }
}

pub open spec fn toughness(cards: Seq<Face>, p: Permanent<nat>) -> nat {
    cards[p.card as int].toughness + p.bonus_toughness
}

/// A creature with damage at least its toughness, which includes toughness 0.
pub open spec fn dies(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    is_creature(cards, p) && (toughness(cards, p) == 0 ||
        (!(cards[p.card as int].keywords.indestructible || p.granted.indestructible) && (p.touched || p.damage >= toughness(cards, p))))
}

/// Whether `p` may be declared an attacker.
pub open spec fn may_attack(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    is_creature(cards, p) && !cards[p.card as int].keywords.defender
        && !p.tapped && p.since_turn_began && p.combat is Idle
}

/// Whether `p` may be declared a blocker.
pub open spec fn may_block(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    is_creature(cards, p) && !p.tapped && p.combat is Idle
}

/// A blocker with flying or reach can intercept a flying creature.
pub open spec fn intercepts(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    p.card < cards.len() && (cards[p.card as int].keywords.flying || cards[p.card as int].keywords.reach)
}

/// A legal target for a second blocker may already be blocked.
pub open spec fn can_intercept(cards: Seq<Face>, p: Permanent<nat>, target: Permanent<nat>) -> bool {
    target.combat is Attacking && (!cards[target.card as int].keywords.flying || intercepts(cards, p))
}

pub open spec fn can_join(s: State, p: Permanent<nat>) -> bool {
    let field = s.player(s.active).battlefield;
    if s.phase is DeclareAttackers {
        may_attack(s.cards, p)
    } else {
        may_block(s.cards, p) && exists|i: int| 0 <= i < field.len()
            && can_intercept(s.cards, p, #[trigger] field[i])
    }
}

pub open spec fn in_combat(field: Seq<Permanent<nat>>, except: int) -> bool {
    exists|i: int| 0 <= i < field.len() && i != except && !((#[trigger] field[i]).combat is Idle)
}

pub open spec fn partner_available(s: State, field: Seq<Permanent<nat>>, except: int) -> bool {
    exists|i: int| 0 <= i < field.len() && i != except && can_join(s, #[trigger] field[i])
}

/// Do not begin a declaration with a creature that would be stranded.
pub open spec fn supported(s: State, field: Seq<Permanent<nat>>, i: int) -> bool {
    !s.cards[field[i].card as int].keywords.needs_companion
        || in_combat(field, i) || partner_available(s, field, i)
}

pub open spec fn solo(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int) -> bool {
    !(field[i].combat is Idle) && cards[field[i].card as int].keywords.needs_companion
        && !in_combat(field, i)
}

pub open spec fn declaration_complete(s: State, field: Seq<Permanent<nat>>) -> bool {
    forall|i: int| 0 <= i < field.len() && #[trigger] solo(s.cards, field, i)
        ==> !partner_available(s, field, i)
}

pub open spec fn blocks(p: Permanent<nat>, attacker: nat) -> bool {
    p.combat matches Combat::Blocking { attacker: a, .. } && a == attacker
}

/// The creatures among `field` blocking the permanent of this number.
pub open spec fn blockers(field: Seq<Permanent<nat>>, attacker: nat) -> Seq<Permanent<nat>> {
    field.filter(|p: Permanent<nat>| blocks(p, attacker))
}

pub open spec fn assigned(p: Permanent<nat>) -> nat {
    match p.combat {
        Combat::Blocking { assigned, .. } => assigned,
        _ => 0,
    }
}

// ---- Costs. ----

/// Whether spending `spend` from `pool` pays `cost`: the total exactly, each
/// colour letter with its own mana of that colour.
pub open spec fn pays_mana(pool: Five<nat>, spend: Five<nat>, cost: ManaCost) -> bool {
    &&& mana_total(spend) == cost.total()
    &&& forall|k: int|
        #![trigger spend.at(k)]
        0 <= k < 5 ==> cost.pips.at(k) <= spend.at(k) <= pool.at(k)
}

/// The mana a cost asks for, in all its parts.
pub open spec fn mana_in(cost: Seq<Part>) -> ManaCost
    decreases cost.len(),
{
    if cost.len() == 0 {
        ManaCost::zero()
    } else {
        match cost.last() {
            Part::Mana(mana) => mana_in(cost.drop_last()).add(mana),
            _ => mana_in(cost.drop_last()),
        }
    }
}

/// How many times a cost asks for its permanent to be tapped.
pub open spec fn taps_in(cost: Seq<Part>) -> nat
    decreases cost.len(),
{
    if cost.len() == 0 {
        0
    } else {
        taps_in(cost.drop_last()) + if cost.last() is Tap {
            1nat
        } else {
            0nat
        }
    }
}

/// How many times a cost asks for its permanent to be sacrificed.
pub open spec fn sacrifices_in(cost: Seq<Part>) -> nat
    decreases cost.len(),
{
    if cost.len() == 0 {
        0
    } else {
        sacrifices_in(cost.drop_last()) + if cost.last() is Sacrifice {
            1nat
        } else {
            0nat
        }
    }
}

/// Whether the permanent at `i` can give what a cost asks of it: it is tapped
/// and sacrificed at most once, and tapped only if untapped and, for a creature,
/// had since the turn began (302.6).
pub open spec fn gives(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int, cost: Seq<Part>) -> bool {
    &&& taps_in(cost) <= 1 && sacrifices_in(cost) <= 1
    &&& (taps_in(cost) == 1 || sacrifices_in(cost) == 1) ==> 0 <= i < field.len()
    &&& taps_in(cost) == 1 ==> !field[i].tapped && (is_creature(cards, field[i])
        ==> field[i].since_turn_began)
}

/// `p` less the mana spent.
pub open spec fn spend_mana(p: Player, spend: Five<nat>) -> Player {
    Player { pool: five(|k: int| (p.pool.at(k) - spend.at(k)) as nat), ..p }
}

/// `p` after paying every part of a cost of its permanent at `i`.
pub open spec fn pay(p: Player, cost: Seq<Part>, i: int, spend: Five<nat>) -> Player {
    let p = spend_mana(p, spend);
    if sacrifices_in(cost) > 0 {
        Player {
            battlefield: p.battlefield.remove(i),
            graveyard: p.graveyard.push(p.battlefield[i].card),
            ..p
        }
    } else if taps_in(cost) > 0 {
        Player {
            battlefield: p.battlefield.update(i, Permanent { tapped: true, ..p.battlefield[i] }),
            ..p
        }
    } else {
        p
    }
}

// ---- Targets. ----

/// Whether a creature may be the target of an effect.
pub open spec fn can_target(cards: Seq<Face>, effect: Effect, p: Permanent<nat>) -> bool {
    &&& is_creature(cards, p)
    &&& !(effect is AddMana)
    &&& match effect {
        Effect::Destroy(nonblack, nonartifact, limit) =>
            !(nonblack && cards[p.card as int].colors.b)
            && !(nonartifact && cards[p.card as int].artifact)
            && (limit is Some ==> toughness(cards, p) <= limit->0),
        _ => true,
    }
}

pub open spec fn legal_target(s: State, effect: Effect, target: Target<nat>) -> bool {
    match target {
        Target::Player(_) => effect is Damage,
        Target::Creature(n) => (on_field(s.a.battlefield, n) && can_target(
            s.cards,
            effect,
            s.a.battlefield[find(s.a.battlefield, n)],
        )) || (on_field(s.b.battlefield, n) && can_target(
            s.cards,
            effect,
            s.b.battlefield[find(s.b.battlefield, n)],
        )),
    }
}

/// Hexproof is relative to the controller of the spell or ability, even at resolution.
pub open spec fn targetable(s: State, controller: Side, effect: Effect, target: Target<nat>) -> bool {
    let other = s.player(controller.spec_other()).battlefield;
    &&& legal_target(s, effect, target)
    &&& target matches Target::Creature(n) ==> on_field(other, n) ==>
        !(s.cards[other[find(other, n)].card as int].keywords.hexproof || other[find(other, n)].granted.hexproof)
}

/// Whether the target is legal for every effect that takes one.
pub open spec fn legal_aim(s: State, controller: Side, effects: Seq<Effect>, target: Target<nat>) -> bool {
    forall|j: int|
        0 <= j < effects.len() && targeted(#[trigger] effects[j]) ==> targetable(
            s,
            controller,
            effects[j],
            target,
        )
}

/// A list that only adds mana takes no target; every other takes one, legal for
/// all of its effects that take one.
pub open spec fn target_fits(s: State, effects: Seq<Effect>, target: Option<Target<nat>>) -> bool {
    match target {
        None => mana_only(effects),
        Some(target) => !mana_only(effects) && legal_aim(s, s.actor(), effects, target),
    }
}

// ---- Which moves are legal. ----

/// How many cards of `hand` are known to be `card`.
pub open spec fn copies_in(hand: Seq<HandCard<nat>>, card: nat) -> nat {
    hand.to_multiset().count(HandCard::Known(card))
}

pub open spec fn main_phase(phase: Phase) -> bool {
    phase is FirstMain || phase is SecondMain
}

/// A main phase of `side`'s own turn with the stack empty, `side` having
/// priority.
pub open spec fn own_main(s: State, side: Side) -> bool {
    main_phase(s.phase) && side == s.active && s.stack.len() == 0
}

/// The damage of the attacker of this number not yet divided among its
/// blockers. A trampler may split damage even with just one blocker.
pub open spec fn to_give(s: State, attacker: nat) -> nat {
    let field = s.player(s.active).battlefield;
    let i = find(field, attacker);
    let by = blockers(s.player(s.active.spec_other()).battlefield, attacker);
    if i < field.len() && field[i].combat is Attacking && by.len() > 0
        && (by.len() >= 2 || (s.cards[field[i].card as int].keywords.trample || field[i].granted.trample)) {
        less_by(combat_power(s.cards, field[i], s.phase), total(by.map_values(|p: Permanent<nat>| assigned(p))))
    } else {
        0
    }
}

/// A lethal assignment considers damage already marked and deathtouch.
pub open spec fn lethal(cards: Seq<Face>, p: Permanent<nat>, q: Permanent<nat>) -> bool {
    q.damage + assigned(q) >= toughness(cards, q)
        || ((cards[p.card as int].keywords.deathtouch || p.granted.deathtouch) && assigned(q) > 0)
}

/// A required assignment prevents sending the balance to the player.
pub open spec fn needs_point(s: State, q: Permanent<nat>) -> bool {
    q.combat matches Combat::Blocking { attacker, .. } && {
        let field = s.player(s.active).battlefield;
        let p = field[find(field, attacker)];
        to_give(s, attacker) > 0 && (!(s.cards[p.card as int].keywords.trample || p.granted.trample) || !lethal(s.cards, p, q))
    }
}

pub open spec fn can_finish(s: State) -> bool {
    let field = s.player(s.active.spec_other()).battlefield;
    forall|i: int| 0 <= i < field.len() ==> !needs_point(s, #[trigger] field[i])
}

pub open spec fn tapped_on(field: Seq<Permanent<nat>>, number: nat) -> bool {
    on_field(field, number) && field[find(field, number)].tapped
}

/// Discounts are applied at casting time, never to colored mana.
pub open spec fn cast_price(s: State, card: int, target: Option<Target<nat>>) -> ManaCost {
    let info = s.cards[card];
    match target {
        Some(Target::Creature(n)) if tapped_on(s.a.battlefield, n) || tapped_on(s.b.battlefield, n) =>
            ManaCost { generic: less_by(info.cost.generic, info.discount), ..info.cost },
        _ => info.cost,
    }
}

/// Whether the permanent at `i` is a legend with another of its name beside it
/// (704.5j). The catalog gives each name one index.
pub open spec fn shares(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int) -> bool {
    &&& 0 <= i < field.len()
    &&& cards[field[i].card as int].supertypes.legendary
    &&& exists|j: int| 0 <= j < field.len() && j != i && (#[trigger] field[j]).card == field[i].card
}

pub open spec fn conflicted(cards: Seq<Face>, field: Seq<Permanent<nat>>) -> bool {
    exists|i: int| #[trigger] shares(cards, field, i)
}

/// The player with priority has a legend to choose before anything else.
pub open spec fn choosing(s: State) -> bool {
    s.priority is Some && conflicted(s.cards, s.player(s.actor()).battlefield)
}

pub open spec fn legal(s: State, m: Move) -> bool {
    let side = s.actor();
    let me = s.player(side);
    &&& (choosing(s) ==> m is Keep)
    &&& match m {
        Move::Keep(number) => {
            &&& s.priority is Some
            &&& on_field(me.battlefield, number)
            &&& shares(s.cards, me.battlefield, find(me.battlefield, number))
        },
        Move::PlayLand(card) => {
            &&& s.priority is Some
            &&& own_main(s, side)
            &&& is_land(s.cards, card) && copies_in(me.hand, card) > 0
            &&& me.lands_played < me.land_allowance
        },
        Move::Cast(card, spend, target) => {
            &&& s.priority is Some
            &&& card < s.cards.len() && copies_in(me.hand, card) > 0
            &&& pays_mana(me.pool, spend, cast_price(s, card as int, target))
            &&& match s.cards[card as int].kind {
                Kind::Land => false,
                Kind::Creature => own_main(s, side) && target is None,
                Kind::Instant => target_fits(s, s.cards[card as int].effects, target),
            }
        },
        Move::Activate(number, ability, spend, target) => {
            let i = find(me.battlefield, number);
            &&& s.priority is Some
            &&& i < me.battlefield.len() && me.battlefield[i].card < s.cards.len()
            &&& ability < s.cards[me.battlefield[i].card as int].abilities.len()
            &&& {
                let used = s.cards[me.battlefield[i].card as int].abilities[ability as int];
                &&& pays_mana(me.pool, spend, mana_in(used.cost))
                &&& gives(s.cards, me.battlefield, i, used.cost)
                &&& target_fits(s, used.effects, target)
            }
        },
        Move::Attack(number) => {
            &&& s.priority is None && s.phase is DeclareAttackers
            &&& on_field(me.battlefield, number)
            &&& may_attack(s.cards, me.battlefield[find(me.battlefield, number)])
            &&& supported(s, me.battlefield, find(me.battlefield, number))
        },
        Move::Block(blocker, attacker) => {
            let theirs = s.player(s.active).battlefield;
            &&& s.priority is None && s.phase is DeclareBlockers
            &&& on_field(me.battlefield, blocker)
            &&& may_block(s.cards, me.battlefield[find(me.battlefield, blocker)])
            &&& supported(s, me.battlefield, find(me.battlefield, blocker))
            &&& on_field(theirs, attacker)
            &&& can_intercept(s.cards, me.battlefield[find(me.battlefield, blocker)],
                theirs[find(theirs, attacker)])
        },
        Move::Assign(blocker) => {
            let theirs = s.player(side.spec_other()).battlefield;
            &&& s.priority is None && (s.phase is EarlyDamage || s.phase is CombatDamage)
            &&& on_field(theirs, blocker)
            &&& theirs[find(theirs, blocker)].combat matches Combat::Blocking { attacker, .. }
                && to_give(s, attacker) > 0
        },
        Move::Discard(card) => {
            &&& s.priority is None && s.phase is Cleanup
            &&& me.hand.len() > HAND_LIMIT && copies_in(me.hand, card) > 0
        },
        Move::Pass => s.priority is Some,
        Move::Done => s.priority is None && (((s.phase is DeclareAttackers
            || s.phase is DeclareBlockers) && declaration_complete(s, me.battlefield))
            || ((s.phase is EarlyDamage || s.phase is CombatDamage) && can_finish(s))),
    }
}

// ---- Changes. ----

/// One more point of its attacker's damage is given to a blocker.
pub open spec fn assign_one() -> spec_fn(Permanent<nat>) -> Permanent<nat> {
    |q: Permanent<nat>|
        match q.combat {
            Combat::Blocking { attacker, assigned } => Permanent {
                combat: Combat::Blocking { attacker, assigned: assigned + 1 },
                ..q
            },
            _ => q,
        }
}

/// Where the first `card` of `hand` is, from `from` on.
pub open spec fn place_of(hand: Seq<HandCard<nat>>, card: nat, from: int) -> int
    decreases hand.len() - from,
{
    if from >= hand.len() || hand[from] == HandCard::Known(card) {
        from
    } else {
        place_of(hand, card, from + 1)
    }
}

/// `hand` less one `card`.
pub open spec fn without(hand: Seq<HandCard<nat>>, card: nat) -> Seq<HandCard<nat>> {
    hand.remove(place_of(hand, card, 0))
}

/// A card comes onto the battlefield, untapped.
pub open spec fn arriving(number: nat, card: nat) -> Permanent<nat> {
    Permanent {
        number,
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
    }
}

/// Whether the field has a legend of this card's name.
pub open spec fn duplicate_legend(cards: Seq<Face>, field: Seq<Permanent<nat>>, card: nat) -> bool {
    cards[card as int].supertypes.legendary &&
        exists|i: int| 0 <= i < field.len() && (#[trigger] field[i]).card == card
}

pub open spec fn arrive(s: State, side: Side, card: nat) -> State {
    let p = s.player(side);
    State { next: s.next + 1, ..s }.with(
        side,
        Player { battlefield: p.battlefield.push(arriving(s.next, card)), ..p },
    )
}

/// The permanent of this number stays; the others of its card go to the
/// graveyard.
pub open spec fn keep(p: Player, card: nat, number: nat) -> Player {
    Player {
        battlefield: p.battlefield.filter(stays_with(card, number)),
        graveyard: p.graveyard + p.battlefield.filter(goes_with(card, number)).map_values(
            |x: Permanent<nat>| x.card,
        ),
        ..p
    }
}

pub open spec fn stays_with(card: nat, number: nat) -> spec_fn(Permanent<nat>) -> bool {
    |x: Permanent<nat>| x.card != card || x.number == number
}

pub open spec fn goes_with(card: nat, number: nat) -> spec_fn(Permanent<nat>) -> bool {
    |x: Permanent<nat>| !(x.card != card || x.number == number)
}

/// Moves the front card of a player's library to their hand.
pub open spec fn draw(p: Player) -> Player {
    Player {
        hand: p.hand.push(HandCard::Known(p.library[0])),
        library: p.library.drop_first(),
        ..p
    }
}

/// `side` receives priority.
pub open spec fn give(s: State, side: Side) -> State {
    State { priority: Some(side), passed: false, ..s }
}

/// The creatures that die go to their owner's graveyard.
pub open spec fn bury(cards: Seq<Face>, p: Player) -> Player {
    Player {
        battlefield: p.battlefield.filter(|x: Permanent<nat>| !dies(cards, x)),
        graveyard: p.graveyard + p.battlefield.filter(|x: Permanent<nat>| dies(cards, x)).map_values(
            |x: Permanent<nat>| x.card,
        ),
        ..p
    }
}

/// Who has a legend to choose, the player whose turn it is first.
pub open spec fn chooser(s: State) -> Option<Side> {
    if conflicted(s.cards, s.player(s.active).battlefield) {
        Some(s.active)
    } else if conflicted(s.cards, s.player(s.active.spec_other()).battlefield) {
        Some(s.active.spec_other())
    } else {
        None
    }
}

/// State-based actions: a player with no life loses; creatures that die leave;
/// one with two legends of a name is given priority to choose between them.
pub open spec fn settle(s: State) -> Step<State> {
    if s.a.life == 0 {
        Step::Won(Side::B)
    } else if s.b.life == 0 {
        Step::Won(Side::A)
    } else {
        let t = State { a: bury(s.cards, s.a), b: bury(s.cards, s.b), ..s };
        Step::Next(
            match chooser(t) {
                Some(side) => State { priority: Some(side), ..t },
                None => t,
            },
        )
    }
}

// ---- Resolving. ----

/// The permanent of this number, wherever it is, becomes `change` of it.
pub open spec fn on_creature(
    s: State,
    number: nat,
    change: spec_fn(Permanent<nat>) -> Permanent<nat>,
) -> State {
    if on_field(s.a.battlefield, number) {
        let i = find(s.a.battlefield, number);
        State {
            a: Player { battlefield: s.a.battlefield.update(i, change(s.a.battlefield[i])), ..s.a },
            ..s
        }
    } else {
        let i = find(s.b.battlefield, number);
        State {
            b: Player { battlefield: s.b.battlefield.update(i, change(s.b.battlefield[i])), ..s.b },
            ..s
        }
    }
}

/// A permanent goes to its owner's graveyard.
pub open spec fn destroyed(p: Player, number: nat) -> Player {
    let i = find(p.battlefield, number);
    Player {
        battlefield: p.battlefield.remove(i),
        graveyard: p.graveyard.push(p.battlefield[i].card),
        ..p
    }
}

/// A pending ability uses grants made to its source even if that permanent has left play.
pub open spec fn source_has(s: State, item: StackItem<nat>, g: Grant) -> bool {
    item.ability is Some && s.grants.contains((item.source, g))
}

/// What an effect does to its target.
pub open spec fn affect(s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>) -> State {
    let traits = s.cards[item.card as int].keywords;
    let s = match effect {
        Effect::Damage(n) if traits.lifelink || source_has(s, item, Grant::Lifelink) => {
            let own = s.player(item.controller);
            s.with(item.controller, Player { life: own.life + n, ..own })
        },
        _ => s,
    };
    match (effect, target) {
        (Effect::Damage(n), Target::Player(side)) => {
            let p = s.player(side);
            s.with(side, Player { life: less_by(p.life, n), ..p })
        },
        (Effect::Damage(n), Target::Creature(c)) => on_creature(
            s,
            c,
            |x: Permanent<nat>| Permanent { damage: x.damage + n, touched: x.touched || (n > 0 && (traits.deathtouch || source_has(s, item, Grant::Deathtouch))), ..x },
        ),
        (Effect::Grant(g), Target::Creature(c)) => on_creature(
            State { grants: s.grants.push((c, g)), ..s }, c, |x: Permanent<nat>| Permanent { granted: granted(x.granted, g), ..x },
        ),
        (Effect::Pump(p, t), Target::Creature(c)) => on_creature(
            s,
            c,
            |x: Permanent<nat>| Permanent {
                bonus_power: x.bonus_power + p,
                bonus_toughness: x.bonus_toughness + t,
                ..x
            },
        ),
        (Effect::Destroy(..), Target::Creature(c)) => {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let field = s.player(side).battlefield;
            if (s.cards[field[find(field, c)].card as int].keywords.indestructible || field[find(field, c)].granted.indestructible) {
                s
            } else {
                s.with(side, destroyed(s.player(side), c))
            }
        },
        _ => s,
    }
}

/// What an object on the stack does: a spell's or an ability's effects.
pub open spec fn effects_of_item(cards: Seq<Face>, item: StackItem<nat>) -> Seq<Effect> {
    match item.ability {
        Some(a) => cards[item.card as int].abilities[a as int].effects,
        None => cards[item.card as int].effects,
    }
}

pub open spec fn creature_spell(cards: Seq<Face>, item: StackItem<nat>) -> bool {
    item.ability is None && cards[item.card as int].kind is Creature
}

/// Whether an object on the stack still has a legal target.
pub open spec fn has_legal_target(s: State, item: StackItem<nat>) -> bool {
    item.target matches Some(target) && legal_aim(
        s,
        item.controller,
        effects_of_item(s.cards, item),
        target,
    )
}

/// A spell that has resolved goes to its owner's graveyard; an ability ceases to
/// exist.
pub open spec fn spent(s: State, item: StackItem<nat>) -> State {
    if item.ability is None {
        let p = s.player(item.controller);
        s.with(item.controller, Player { graveyard: p.graveyard.push(item.card), ..p })
    } else {
        s
    }
}

/// `mana` goes into the player's pool.
pub open spec fn add_mana(s: State, side: Side, mana: Five<nat>) -> State {
    let p = s.player(side);
    s.with(side, Player { pool: five(|k: int| p.pool.at(k) + mana.at(k)), ..p })
}

/// Whether a target is still there to be affected: a creature destroyed earlier
/// in the same resolution is not.
pub open spec fn still_there(s: State, target: Target<nat>) -> bool {
    match target {
        Target::Player(_) => true,
        Target::Creature(n) => on_field(s.a.battlefield, n) || on_field(s.b.battlefield, n),
    }
}

/// One effect of a list, on the target its aimed effects share.
pub open spec fn act(s: State, item: StackItem<nat>, effect: Effect) -> State {
    match effect {
        Effect::AddMana(mana) => add_mana(s, item.controller, mana),
        _ => match item.target {
            Some(target) => if still_there(s, target) {
                affect(s, item, effect, target)
            } else {
                s
            },
            None => s,
        },
    }
}

/// The effects in written order.
pub open spec fn run_effects(s: State, item: StackItem<nat>, effects: Seq<Effect>) -> State
    decreases effects.len(),
{
    if effects.len() == 0 {
        s
    } else {
        act(run_effects(s, item, effects.drop_last()), item, effects.last())
    }
}

/// The object put on the stack last resolves, and the player whose turn it is
/// receives priority.
pub open spec fn resolve(s: State) -> State {
    let item = s.stack.last();
    let s = give(State { stack: s.stack.drop_last(), ..s }, s.active);
    if creature_spell(s.cards, item) {
        arrive(s, item.controller, item.card)
    } else {
        // The target is checked once: if it is no longer legal, nothing happens.
        let after = if mana_only(effects_of_item(s.cards, item)) || has_legal_target(s, item) {
            run_effects(s, item, effects_of_item(s.cards, item))
        } else {
            s
        };
        spent(after, item)
    }
}

// ---- Combat damage. ----

/// The damage the attacker `a` deals to the blocker `q`: all of it to a lone
/// blocker, else what was divided to it.
pub open spec fn dealt_to(
    phase: Phase,
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    blocking: Seq<Permanent<nat>>,
    q: Permanent<nat>,
) -> nat {
    match q.combat {
        Combat::Blocking { attacker, assigned } => {
            let i = find(attackers, attacker);
            if i < attackers.len() && attackers[i].combat is Attacking {
                if blockers(blocking, attacker).len() == 1 && !(cards[attackers[i].card as int].keywords.trample || attackers[i].granted.trample) {
                    combat_power(cards, attackers[i], phase)
                } else {
                    assigned
                }
            } else {
                0
            }
        },
        _ => 0,
    }
}

/// A blocked trampler sends the unassigned balance to the defending player.
pub open spec fn player_damage(s: State, p: Permanent<nat>) -> nat {
    match p.combat {
        Combat::Attacking { blocked } => {
            let power = combat_power(s.cards, p, s.phase);
            if !blocked {
                power
            } else if (s.cards[p.card as int].keywords.trample || p.granted.trample) {
                let by = blockers(s.player(s.active.spec_other()).battlefield, p.number);
                less_by(power, total(by.map_values(|q: Permanent<nat>| assigned(q))))
            } else {
                0
            }
        },
        _ => 0,
    }
}

pub open spec fn to_player(s: State) -> nat {
    total(s.player(s.active).battlefield.map_values(|p: Permanent<nat>| player_damage(s, p)))
}

/// The power of the creatures blocking `p`, if it is attacking.
pub open spec fn blocking_power(
    phase: Phase,
    cards: Seq<Face>,
    blocking: Seq<Permanent<nat>>,
    p: Permanent<nat>,
) -> nat {
    if p.combat is Attacking {
        total(blockers(blocking, p.number).map_values(|q: Permanent<nat>| combat_power(cards, q, phase)))
    } else {
        0
    }
}

/// Whether one of the first blockers dealt positive deathtouch damage.
pub open spec fn touched_by_blockers(
    phase: Phase,
    cards: Seq<Face>, field: Seq<Permanent<nat>>, number: nat, end: int,
) -> bool {
    exists|j: int| 0 <= j < end && blocks(#[trigger] field[j], number)
        && combat_power(cards, field[j], phase) > 0 && (cards[field[j].card as int].keywords.deathtouch || field[j].granted.deathtouch)
}

/// What a permanent notes about first strike as a damage step deals: whether it
/// has it or double strike, in the first such step; the note lasts until cleanup.
pub open spec fn strike_note(phase: Phase, cards: Seq<Face>, p: Permanent<nat>) -> bool {
    if phase is EarlyDamage {
        cards[p.card as int].keywords.first_strike || cards[p.card as int].keywords.double_strike
            || p.granted.first_strike
    } else {
        p.struck_early
    }
}

/// Once a step's damage is dealt no division is left. The block itself lasts
/// through combat.
pub open spec fn unassigned(combat: Combat<nat>) -> Combat<nat> {
    match combat {
        Combat::Blocking { attacker, .. } => Combat::Blocking { attacker, assigned: 0 },
        _ => combat,
    }
}

pub open spec fn struck_attacker(
    phase: Phase,
    cards: Seq<Face>, field: Seq<Permanent<nat>>, p: Permanent<nat>,
) -> Permanent<nat> {
    Permanent {
        struck_early: strike_note(phase, cards, p),
        damage: p.damage + blocking_power(phase, cards, field, p),
        touched: p.combat is Attacking && touched_by_blockers(phase, cards, field, p.number, field.len() as int),
        combat: unassigned(p.combat),
        ..p
    }
}

pub open spec fn struck_blocker(
    phase: Phase,
    cards: Seq<Face>, attackers: Seq<Permanent<nat>>, field: Seq<Permanent<nat>>, q: Permanent<nat>,
) -> Permanent<nat> {
    let amount = dealt_to(phase, cards, attackers, field, q);
    let touched = q.combat matches Combat::Blocking { attacker, .. } && amount > 0
        && (cards[attackers[find(attackers, attacker)].card as int].keywords.deathtouch || attackers[find(attackers, attacker)].granted.deathtouch);
    Permanent { damage: q.damage + amount, touched, combat: unassigned(q.combat),
        struck_early: strike_note(phase, cards, q), ..q }
}

/// A blocked attacker has no recipient if all its blockers have left.
pub open spec fn linked_power(s: State, side: Side, p: Permanent<nat>) -> nat {
    let other = s.player(side.spec_other()).battlefield;
    let deals = match p.combat {
        Combat::Idle => false,
        Combat::Attacking { blocked } => !blocked || (s.cards[p.card as int].keywords.trample || p.granted.trample) || blockers(other, p.number).len() > 0,
        Combat::Blocking { attacker, .. } => {
            let j = find(other, attacker);
            j < other.len() && other[j].combat is Attacking
        },
    };
    if deals && (s.cards[p.card as int].keywords.lifelink || p.granted.lifelink) {
        combat_power(s.cards, p, s.phase)
    } else {
        0
    }
}

pub open spec fn gain(s: State, side: Side) -> nat {
    total(s.player(side).battlefield.map_values(|p: Permanent<nat>| linked_power(s, side, p)))
}

/// Every attacking and blocking creature deals its damage at once.
pub open spec fn combat_damage(s: State) -> State {
    let mine = s.player(s.active);
    let theirs = s.player(s.active.spec_other());
    let attackers = mine.battlefield;
    let blocking = theirs.battlefield;
    let hurt = attackers.map_values(
        |p: Permanent<nat>|
            struck_attacker(s.phase, s.cards, blocking, p),
    );
    let struck = blocking.map_values(
        |q: Permanent<nat>|
            struck_blocker(s.phase, s.cards, attackers, blocking, q),
    );
    let life = less_by(theirs.life + gain(s, s.active.spec_other()),
        to_player(s));
    s.with(s.active, Player { life: mine.life + gain(s, s.active), battlefield: hurt, ..mine }).with(
        s.active.spec_other(),
        Player { life, battlefield: struck, ..theirs },
    )
}

/// The damage still to be divided, over all attackers.
pub open spec fn left_to_give(s: State) -> nat {
    let field = s.player(s.active).battlefield;
    total(Seq::new(field.len(), |i: int| to_give(s, field[i].number)))
}

/// Priority resumes only after assignment and simultaneous damage.
pub open spec fn enter_damage(s: State) -> State {
    State { priority: None, ..enter(s, next_damage(s)) }
}

/// Combat damage is dealt once all of it is divided.
pub open spec fn damage_step(s: State) -> State {
    if left_to_give(s) > 0 {
        State { priority: None, passed: false, ..s }
    } else {
        give(combat_damage(s), s.active)
    }
}

// ---- Turns. ----

/// Both mana pools empty.
pub open spec fn drained(s: State) -> State {
    State { a: Player { pool: no_mana(), ..s.a }, b: Player { pool: no_mana(), ..s.b }, ..s }
}

/// The step or phase ends and another begins.
pub open spec fn enter(s: State, phase: Phase) -> State {
    State { phase, ..drained(s) }
}

/// Every permanent becomes `change` of it.
pub open spec fn all_permanents(
    p: Player,
    change: spec_fn(Permanent<nat>) -> Permanent<nat>,
) -> Player {
    Player { battlefield: p.battlefield.map_values(change), ..p }
}

/// No creature is attacking or blocking.
pub open spec fn leave_combat(p: Permanent<nat>) -> Permanent<nat> {
    Permanent { combat: Combat::Idle, ..p }
}

/// Damage is removed and bonuses end.
pub open spec fn mend(p: Permanent<nat>) -> Permanent<nat> {
    Permanent { damage: 0, touched: false, granted: NO_KEYWORDS, struck_early: false, bonus_power: 0, bonus_toughness: 0, ..p }
}

pub open spec fn untapped(p: Permanent<nat>) -> Permanent<nat> {
    Permanent { tapped: false, since_turn_began: true, ..p }
}

/// The end of cleanup and, at once, the other player's untap: their upkeep
/// begins.
pub open spec fn end_turn(s: State) -> State {
    let s = enter(s, Phase::Upkeep);
    let s = State {
        a: all_permanents(s.a, |p: Permanent<nat>| mend(p)),
        b: all_permanents(s.b, |p: Permanent<nat>| mend(p)),
        turn: s.turn + 1,
        grants: Seq::empty(),
        active: s.active.spec_other(),
        ..s
    };
    let p = all_permanents(s.player(s.active), |p: Permanent<nat>| untapped(p));
    give(s.with(s.active, Player { lands_played: 0, ..p }), s.active)
}

/// Cleanup goes on until the hand is small enough.
pub open spec fn cleanup(s: State) -> State {
    if s.player(s.active).hand.len() > HAND_LIMIT {
        State { priority: None, passed: false, ..s }
    } else {
        end_turn(s)
    }
}

pub open spec fn attacking(field: Seq<Permanent<nat>>) -> bool {
    exists|i: int| 0 <= i < field.len() && (#[trigger] field[i]).combat is Attacking
}

/// Both players have passed with the stack empty: the step or phase ends.
pub open spec fn advance(s: State) -> Step<State> {
    let next = |phase: Phase| give(enter(s, phase), s.active);
    let declare = |phase: Phase| State { priority: None, passed: false, ..enter(s, phase) };
    match s.phase {
        Phase::Upkeep => {
            let t = next(Phase::Draw);
            let p = t.player(t.active);
            // The game's first turn has no draw.
            if t.turn == 1 {
                Step::Next(t)
            } else if p.library.len() == 0 {
                Step::Won(t.active.spec_other())
            } else {
                Step::Next(t.with(t.active, draw(p)))
            }
        },
        Phase::Draw => Step::Next(next(Phase::FirstMain)),
        Phase::FirstMain => Step::Next(next(Phase::BeginCombat)),
        Phase::BeginCombat => Step::Next(
            State { attacked: false, ..declare(Phase::DeclareAttackers) },
        ),
        Phase::DeclareAttackers => if s.attacked {
            Step::Next(declare(Phase::DeclareBlockers))
        } else {
            Step::Next(next(Phase::EndCombat))
        },
        Phase::DeclareBlockers | Phase::EarlyDamage => Step::Next(damage_step(enter_damage(s))),
        Phase::CombatDamage => Step::Next(next(Phase::EndCombat)),
        Phase::EndCombat => {
            let t = next(Phase::SecondMain);
            Step::Next(
                State {
                    a: all_permanents(t.a, |p: Permanent<nat>| leave_combat(p)),
                    b: all_permanents(t.b, |p: Permanent<nat>| leave_combat(p)),
                    ..t
                },
            )
        },
        Phase::SecondMain => Step::Next(next(Phase::End)),
        Phase::End => Step::Next(cleanup(enter(s, Phase::Cleanup))),
        // Nobody has priority in these, so nobody passes.
        Phase::Untap | Phase::Cleanup => Step::Next(s),
    }
}

/// A vigilant attacker joins combat without tapping.
pub open spec fn declared_attacker(cards: Seq<Face>, p: Permanent<nat>) -> Permanent<nat> {
    Permanent {
        tapped: !(cards[p.card as int].keywords.vigilance || p.granted.vigilance),
        combat: Combat::Attacking { blocked: false },
        ..p
    }
}

/// What a move does, before state-based actions.
pub open spec fn effect_of_move(s: State, m: Move) -> Step<State> {
    let side = s.actor();
    let me = s.player(side);
    // A player who casts, activates or plays a land keeps priority.
    let kept = State { passed: false, ..s };
    match m {
        Move::PlayLand(card) => Step::Next(
            arrive(
                kept.with(
                    side,
                    Player {
                        hand: without(me.hand, card),
                        lands_played: me.lands_played + 1,
                        ..me
                    },
                ),
                side,
                card,
            ),
        ),
        Move::Cast(card, spend, target) => {
            let p = Player { hand: without(me.hand, card), ..spend_mana(me, spend) };
            let item = StackItem { controller: side, card, ability: None, source: 0, target };
            Step::Next(State { stack: kept.stack.push(item), ..kept.with(side, p) })
        },
        Move::Activate(number, ability, spend, target) => {
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            let used = s.cards[card as int].abilities[ability as int];
            let p = pay(me, used.cost, i, spend);
            // A mana ability does not use the stack.
            if mana_only(used.effects) {
                Step::Next(add_mana(kept.with(side, p), side, added(used.effects)))
            } else {
                let item = StackItem { controller: side, card, ability: Some(ability), source: number, target };
                Step::Next(State { stack: kept.stack.push(item), ..kept.with(side, p) })
            }
        },
        Move::Attack(number) => {
            let i = find(me.battlefield, number);
            let p = declared_attacker(s.cards, me.battlefield[i]);
            Step::Next(
                State { attacked: true, ..s }.with(
                    side,
                    Player { battlefield: me.battlefield.update(i, p), ..me },
                ),
            )
        },
        Move::Block(blocker, attacker) => {
            let i = find(me.battlefield, blocker);
            let q = Permanent {
                combat: Combat::Blocking { attacker, assigned: 0 },
                ..me.battlefield[i]
            };
            let t = s.with(side, Player { battlefield: me.battlefield.update(i, q), ..me });
            Step::Next(
                on_creature(
                    t,
                    attacker,
                    |p: Permanent<nat>|
                        Permanent { combat: Combat::Attacking { blocked: true }, ..p },
                ),
            )
        },
        Move::Assign(blocker) => {
            let t = on_creature(s, blocker, assign_one());
            Step::Next(damage_step(t))
        },
        Move::Discard(card) => {
            let p = Player {
                hand: without(me.hand, card),
                graveyard: me.graveyard.push(card),
                ..me
            };
            Step::Next(cleanup(s.with(side, p)))
        },
        Move::Keep(number) => {
            let card = me.battlefield[find(me.battlefield, number)].card;
            let t = State { priority: Some(s.active), ..kept };
            Step::Next(t.with(side, keep(me, card, number)))
        },
        Move::Pass => if !s.passed {
            Step::Next(State { priority: Some(side.spec_other()), passed: true, ..s })
        } else if s.stack.len() > 0 {
            Step::Next(resolve(s))
        } else {
            advance(s)
        },
        Move::Done => Step::Next(if s.phase is EarlyDamage || s.phase is CombatDamage {
            give(combat_damage(s), s.active)
        } else {
            give(s, s.active)
        }),
    }
}

/// What a move leads to. Each time a player would receive priority, state-based
/// actions happen first.
pub open spec fn apply(s: State, m: Move) -> Step<State> {
    match effect_of_move(s, m) {
        Step::Next(t) => if t.priority is Some {
            settle(t)
        } else {
            Step::Next(t)
        },
        Step::Won(side) => Step::Won(side),
    }
}

// ---- The states play can come to. ----

/// What a card file guarantees: every ability taps or sacrifices, so that a
/// turn ends; no list of effects names two targets, or both boosts and destroys.
pub open spec fn cards_sound(cards: Seq<Face>) -> bool {
    &&& forall|c: int, a: int|
        0 <= c < cards.len() && 0 <= a < cards[c].abilities.len() ==> {
            let ability = #[trigger] cards[c].abilities[a];
            &&& taps_in(ability.cost) > 0 || sacrifices_in(ability.cost) > 0
            &&& !two_targets(ability.effects)
            &&& !boosts_and_destroys(ability.effects)
        }
    &&& forall|c: int| 0 <= c < cards.len() ==> !two_targets((#[trigger] cards[c]).effects)
    &&& forall|c: int| 0 <= c < cards.len() ==> !boosts_and_destroys((#[trigger] cards[c]).effects)
}

/// Every card of a player is a card of the file, and they know their own hand.
pub open spec fn cards_known(n: nat, p: Player) -> bool {
    &&& forall|i: int|
        0 <= i < p.hand.len() ==> (#[trigger] p.hand[i] matches HandCard::Known(c) && c < n)
    &&& forall|i: int| 0 <= i < p.library.len() ==> #[trigger] p.library[i] < n
    &&& forall|i: int| 0 <= i < p.battlefield.len() ==> (#[trigger] p.battlefield[i]).card < n
}

pub open spec fn numbers(field: Seq<Permanent<nat>>) -> Seq<nat> {
    field.map_values(|p: Permanent<nat>| p.number)
}

/// No two permanents share a number, and none has one not yet given.
pub open spec fn numbered(s: State) -> bool {
    let all = numbers(s.a.battlefield) + numbers(s.b.battlefield);
    all.no_duplicates() && forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] < s.next
}

/// No creature is due to die.
pub open spec fn all_alive(cards: Seq<Face>, field: Seq<Permanent<nat>>) -> bool {
    forall|i: int| 0 <= i < field.len() ==> !dies(cards, #[trigger] field[i])
}

/// Who may move: in every state a player has priority, or a declaration,
/// division or discard is under way.
pub open spec fn standing(s: State) -> bool {
    // A player with no life has lost before anything more is done.
    &&& s.a.life > 0 && s.b.life > 0
    &&& match s.priority {
        Some(_) => {
            &&& !(s.phase is Cleanup)
            &&& all_alive(s.cards, s.a.battlefield) && all_alive(s.cards, s.b.battlefield)
        },
        None => {
            &&& !s.passed && s.stack.len() == 0
            &&& s.phase is DeclareAttackers || s.phase is DeclareBlockers || ((s.phase is EarlyDamage || s.phase is CombatDamage)
                && left_to_give(s) > 0) || (s.phase is Cleanup && s.player(s.active).hand.len()
                > HAND_LIMIT)
        },
    }
}

/// What holds of every state that play with a card file's cards can come to.
pub open spec fn playable(s: State) -> bool {
    &&& cards_sound(s.cards)
    &&& !(s.phase is Untap) && s.turn >= 1
    &&& cards_known(s.cards.len(), s.a) && cards_known(s.cards.len(), s.b)
    &&& forall|i: int| 0 <= i < s.stack.len() ==> (#[trigger] s.stack[i]).card < s.cards.len()
    &&& numbered(s)
    &&& standing(s)
}

// ---- What lowers with every move. ----

/// How far a turn has to go.
pub open spec fn phases_left(phase: Phase) -> nat {
    match phase {
        Phase::Untap => 12,
        Phase::Upkeep => 11,
        Phase::Draw => 10,
        Phase::FirstMain => 9,
        Phase::BeginCombat => 8,
        Phase::DeclareAttackers => 7,
        Phase::DeclareBlockers => 6,
        Phase::EarlyDamage => 5,
        Phase::CombatDamage => 4,
        Phase::EndCombat => 3,
        Phase::SecondMain => 2,
        Phase::End => 1,
        Phase::Cleanup => 0,
    }
}

/// What a permanent may still give up: itself, being untapped, being free to
/// declare an attack or block.
pub open spec fn weight(p: Permanent<nat>) -> nat {
    2 + (if p.tapped {
        0nat
    } else {
        2
    }) + (if p.combat is Idle { 1nat } else { 0 })
}

/// A spell outweighs the permanent it may become; an ability does not.
pub open spec fn stack_weight(item: StackItem<nat>) -> nat {
    if item.ability is None {
        6
    } else {
        1
    }
}

/// What moves within a step use up.
pub open spec fn resources(s: State) -> nat {
    7 * (s.a.hand.len() + s.b.hand.len()) + total(s.stack.map_values(|x: StackItem<nat>| stack_weight(x)))
        + total(s.a.battlefield.map_values(|p: Permanent<nat>| weight(p))) + total(
        s.b.battlefield.map_values(|p: Permanent<nat>| weight(p)),
    ) + if (s.phase is EarlyDamage || s.phase is CombatDamage) && s.priority is None {
        left_to_give(s)
    } else {
        0
    }
}

/// Lowered by every legal move, the first part before the second. First: the
/// cards still to be drawn once this turn has had its draw, the steps left, and
/// whether a declaration, division or discard is under way. Then what moves
/// within a step use up, and whether the next pass moves nothing on.
pub open spec fn count(s: State) -> (nat, nat) {
    let coming: nat = if s.phase is Upkeep && s.turn > 1 {
        1
    } else {
        0
    };
    let draws = (s.a.library.len() + s.b.library.len() + 1 - coming) as nat;
    let waiting: nat = if s.priority is None {
        1
    } else {
        0
    };
    let fresh: nat = if s.passed {
        0
    } else {
        1
    };
    (((draws * 13 + phases_left(s.phase)) * 2 + waiting) as nat, 2 * resources(s) + fresh)
}

// ---- Paying from sources, as the strategy plans it. ----

pub open spec fn smaller(a: nat, b: nat) -> nat {
    if a < b {
        a
    } else {
        b
    }
}

/// What is left of `cost` once the mana in `pool` is counted against it.
pub open spec fn rest(cost: ManaCost, pool: Five<nat>) -> ManaCost {
    let used = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let spare = (mana_total(pool) - mana_total(used)) as nat;
    ManaCost {
        generic: (cost.generic - smaller(cost.generic, spare)) as nat,
        pips: five(|k: int| (cost.pips.at(k) - used.at(k)) as nat),
    }
}

/// Whether `cost` is paid by one ability of each of some sources; `sources`
/// lists what each ability of each source would add.
pub open spec fn payable(sources: Seq<Seq<Five<nat>>>, cost: ManaCost) -> bool
    decreases sources.len(),
{
    if sources.len() == 0 {
        cost.total() == 0
    } else {
        ||| payable(sources.drop_first(), cost)
        ||| exists|a: int|
            0 <= a < sources[0].len() && payable(
                sources.drop_first(),
                rest(cost, #[trigger] sources[0][a]),
            )
    }
}

// ---- The deal. ----

/// A player as the game is dealt: `order`, their deck shuffled, into hand and
/// library.
pub open spec fn deal(deck: Seq<nat>, order: Seq<nat>) -> Player {
    let held = if order.len() < OPENING_HAND {
        order.len()
    } else {
        OPENING_HAND as nat
    };
    Player {
        life: STARTING_LIFE as nat,
        deck,
        hand: order.take(held as int).map_values(|card: nat| HandCard::Known(card)),
        library: order.skip(held as int),
        battlefield: Seq::empty(),
        graveyard: Seq::empty(),
        pool: no_mana(),
        land_allowance: LAND_ALLOWANCE as nat,
        lands_played: 0,
    }
}

/// Game `g` as it starts, in the first turn's upkeep: A is shuffled with stream
/// `2g` and B with `2g + 1`; A opens the even games.
pub open spec fn opening(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> State {
    let first = if g % 2 == 0 {
        Side::A
    } else {
        Side::B
    };
    State {
        cards,
        turn: 1,
        phase: Phase::Upkeep,
        active: first,
        priority: Some(first),
        passed: false,
        attacked: false,
        stack: Seq::empty(),
        grants: Seq::empty(),
        next: 0,
        a: deal(a, shuffled(card_order(a), seed, (2 * g) as u64)),
        b: deal(b, shuffled(card_order(b), seed, (2 * g + 1) as u64)),
    }
}

} // verus!
