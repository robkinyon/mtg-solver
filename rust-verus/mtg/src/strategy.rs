//! What the player to move knows, and the program's choice from it.

#![cfg_attr(not(verus_only), allow(dead_code))]

use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;
#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use turn_game::spec::winner;
use crate::cards::Five;
#[cfg(verus_only)]
use crate::cards::Face;
use crate::rules::*;
use turn_game::Side;

verus! {

// ---- What a player knows. ----

/// The game as the player to move knows it: the opponent's deck, which cards
/// they hold and the order of either library are blanked.
pub struct Sight {
    pub me: Side,
    pub game: State,
}

/// A library of which only the size is known.
pub open spec fn face_down(library: Seq<nat>) -> Seq<nat> {
    Seq::new(library.len(), |i: int| 0nat)
}

/// Nothing is known of the opponent's cards yet.
pub open spec fn unknown(hand: Seq<HandCard<nat>>) -> Seq<HandCard<nat>> {
    Seq::new(hand.len(), |i: int| HandCard::Unknown)
}

pub open spec fn view(s: State) -> Sight {
    let me = s.actor();
    let mine = s.player(me);
    let theirs = s.player(me.spec_other());
    Sight {
        me,
        game: s.with(me, Player { library: face_down(mine.library), ..mine }).with(
            me.spec_other(),
            Player {
                deck: Seq::empty(),
                hand: unknown(theirs.hand),
                library: face_down(theirs.library),
                ..theirs
            },
        ),
    }
}

pub open spec fn mine(v: Sight) -> Player {
    v.game.player(v.me)
}

pub open spec fn theirs(v: Sight) -> Player {
    v.game.player(v.me.spec_other())
}

// ---- Choosing the first of something. ----

/// The first position with the smallest key; positions without one are not
/// chosen.
pub open spec fn least(keys: Seq<Option<Seq<int>>>) -> Option<int>
    decreases keys.len(),
{
    if keys.len() == 0 {
        None
    } else {
        let best = least(keys.drop_last());
        match keys.last() {
            Some(key) => if best is None || !lex_le(keys[best->0]->0, key) {
                Some(keys.len() - 1)
            } else {
                best
            },
            None => best,
        }
    }
}

/// The first position below `n` that `holds`.
pub open spec fn first(n: nat, holds: spec_fn(int) -> bool) -> Option<int> {
    least(Seq::new(n, |i: int| if holds(i) { Some(Seq::<int>::empty()) } else { None }))
}

/// The number of the permanent among `field` that `holds` with the least key.
pub open spec fn pick(
    field: Seq<Permanent<nat>>,
    holds: spec_fn(Permanent<nat>) -> bool,
    key: spec_fn(Permanent<nat>) -> Seq<int>,
) -> Option<int> {
    least(
        Seq::new(field.len(), |i: int| if holds(field[i]) { Some(key(field[i])) } else { None }),
    )
}

/// Card order, then lowest number.
pub open spec fn by_card() -> spec_fn(Permanent<nat>) -> Seq<int> {
    |p: Permanent<nat>| seq![p.card as int, p.number as int]
}

/// Strongest first: highest power, then card order, then lowest number.
pub open spec fn strongest_first(cards: Seq<Face>) -> spec_fn(Permanent<nat>) -> Seq<int> {
    |p: Permanent<nat>| seq![-(power(cards, p) as int), p.card as int, p.number as int]
}

// ---- Lands. ----

/// The ability of a card that the program uses to make mana of colour `k`: the
/// first whose one cost is tapping and which adds some.
pub open spec fn mana_ability(c: Face, k: int) -> Option<int> {
    first(
        c.abilities.len(),
        |a: int|
            c.abilities[a].cost == seq![Part::Tap] && (c.abilities[a].effect matches Effect::AddMana(
                m,
            ) && m.at(k) > 0),
    )
}

/// The colours a card makes by tapping and nothing else.
pub open spec fn makes(c: Face) -> Five<bool> {
    five(|k: int| mana_ability(c, k) is Some)
}

pub open spec fn colours_of(cards: Seq<Face>) -> Seq<Five<bool>> {
    cards.map_values(|c: Face| makes(c))
}

pub open spec fn any_colour() -> Five<bool> {
    five(|k: int| true)
}

pub open spec fn meets(a: Five<bool>, b: Five<bool>) -> bool {
    a.w && b.w || a.u && b.u || a.b && b.b || a.r && b.r || a.g && b.g
}

/// Whether a permanent is an untapped `card`.
pub open spec fn untapped_card(card: int) -> spec_fn(Permanent<nat>) -> bool {
    |p: Permanent<nat>| !p.tapped && p.card == card
}

/// The untapped lands that make some mana, so many of each card.
pub open spec fn untapped_lands(cards: Seq<Face>, field: Seq<Permanent<nat>>) -> Seq<nat> {
    Seq::new(
        cards.len(),
        |c: int|
            if cards[c].kind is Land && meets(makes(cards[c]), any_colour()) {
                field.filter(untapped_card(c)).len()
            } else {
                0
            },
    )
}

// ---- Which creatures. ----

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

/// The combined cost of the creatures in `list`.
pub open spec fn together(cards: Seq<Face>, list: Seq<nat>) -> ManaCost
    decreases list.len(),
{
    if list.len() == 0 {
        ManaCost::zero()
    } else {
        cards[list[0] as int].cost.add(together(cards, list.drop_first()))
    }
}

/// What lands must still pay for `list`, the pool's mana being for the first.
pub open spec fn needed(cards: Seq<Face>, pool: Five<nat>, list: Seq<nat>) -> ManaCost {
    if list.len() == 0 {
        ManaCost::zero()
    } else {
        rest(cards[list[0] as int].cost, pool).add(together(cards, list.drop_first()))
    }
}

/// What creatures are chosen by: highest power first, then lowest total cost,
/// then card order.
pub open spec fn rank(cards: Seq<Face>, c: nat) -> Seq<int> {
    seq![-(cards[c as int].power as int), cards[c as int].cost.total() as int, c as int]
}

pub open spec fn by_rank(cards: Seq<Face>) -> spec_fn(nat, nat) -> bool {
    |a: nat, b: nat| lex_le(rank(cards, a), rank(cards, b))
}

/// The creature cards held, in the order they are considered.
pub open spec fn candidates(cards: Seq<Face>, hand: Seq<HandCard<nat>>) -> Seq<nat> {
    listing(
        Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards)).map_values(
            |c: nat|
                (
                    c,
                    if cards[c as int].kind is Creature {
                        copies_in(hand, c)
                    } else {
                        0
                    },
                ),
        ),
    )
}

/// Goes through `queue`, choosing each one whose cost, combined with those
/// already `chosen` and the cost held back, can be paid.
pub open spec fn walk(
    cards: Seq<Face>,
    lands: Seq<nat>,
    pool: Five<nat>,
    held: ManaCost,
    queue: Seq<nat>,
    chosen: Seq<nat>,
) -> Seq<nat>
    decreases queue.len(),
{
    if queue.len() == 0 {
        chosen
    } else if payable(
        colours_of(cards),
        lands,
        needed(cards, pool, chosen.push(queue[0])).add(held),
    ) {
        walk(cards, lands, pool, held, queue.drop_first(), chosen.push(queue[0]))
    } else {
        walk(cards, lands, pool, held, queue.drop_first(), chosen)
    }
}

/// The creatures still to cast, in order.
pub open spec fn plan(held: ManaCost, v: Sight) -> Seq<nat> {
    walk(
        v.game.cards,
        untapped_lands(v.game.cards, mine(v).battlefield),
        mine(v).pool,
        held,
        candidates(v.game.cards, mine(v).hand),
        Seq::empty(),
    )
}

// ---- Making mana, and using it. ----

/// The first colour, from `k` on, that `cost` has a letter of.
pub open spec fn wanted_colour(cost: ManaCost, k: int) -> Option<int>
    decreases 5 - k,
{
    if k >= 5 {
        None
    } else if cost.pips.at(k) > 0 {
        Some(k)
    } else {
        wanted_colour(cost, k + 1)
    }
}

/// `cost` less one mana: a letter of colour `k`, or generic.
pub open spec fn less(cost: ManaCost, k: Option<int>) -> ManaCost {
    match k {
        Some(k) => ManaCost {
            pips: five(|i: int| (cost.pips.at(i) - if i == k { 1int } else { 0 }) as nat),
            ..cost
        },
        None => ManaCost { generic: (cost.generic - 1) as nat, ..cost },
    }
}

/// `v` with one fewer of `card`.
pub open spec fn one_fewer(v: Seq<nat>, card: int) -> Seq<nat> {
    v.update(card, (v[card] - 1) as nat)
}

/// Whether tapping a land of card `c` for the colour `k`, or for generic mana if
/// `None`, leaves `after` payable.
pub open spec fn serves(
    colours: Seq<Five<bool>>,
    lands: Seq<nat>,
    k: Option<int>,
    after: ManaCost,
    c: int,
) -> bool {
    &&& lands[c] > 0
    &&& k matches Some(k) ==> colours[c].at(k)
    &&& payable(colours, one_fewer(lands, c), after)
}

/// The first colour, from `k` on, that a card makes.
pub open spec fn first_made(makes: Five<bool>, k: int) -> int
    decreases 5 - k,
{
    if k >= 4 || makes.at(k) {
        k
    } else {
        first_made(makes, k + 1)
    }
}

/// What is taken from `pool` to pay `cost`: each letter's colour, then the rest
/// of the total from what is left, colour by colour.
pub open spec fn spending(pool: Five<nat>, cost: ManaCost) -> Five<nat> {
    let w = smaller((pool.w - cost.pips.w) as nat, cost.generic);
    let u = smaller((pool.u - cost.pips.u) as nat, (cost.generic - w) as nat);
    let b = smaller((pool.b - cost.pips.b) as nat, (cost.generic - w - u) as nat);
    let r = smaller((pool.r - cost.pips.r) as nat, (cost.generic - w - u - b) as nat);
    let g = smaller((pool.g - cost.pips.g) as nat, (cost.generic - w - u - b - r) as nat);
    Five {
        w: cost.pips.w + w,
        u: cost.pips.u + u,
        b: cost.pips.b + b,
        r: cost.pips.r + r,
        g: cost.pips.g + g,
    }
}

/// The lands to pay with: all but the permanent at `source`, which is using its
/// own ability.
pub open spec fn lands_for(v: Sight, source: Option<int>) -> Seq<nat> {
    let field = mine(v).battlefield;
    untapped_lands(
        v.game.cards,
        match source {
            Some(i) => field.update(i, Permanent { tapped: true, ..field[i] }),
            None => field,
        },
    )
}

/// Whether `cost` can be paid now, leaving what is held payable.
pub open spec fn can_pay(held: ManaCost, v: Sight, cost: ManaCost, source: Option<int>) -> bool {
    payable(colours_of(v.game.cards), lands_for(v, source), rest(cost, mine(v).pool).add(held))
}

/// What the mana is for.
pub enum Use {
    Cast(nat, Option<Target<nat>>),
    Activate(nat, nat, Option<Target<nat>>),
}

/// The next move towards a use that costs `cost`, `later` being what further
/// uses will cost: make one more mana, or make the move.
pub open spec fn toward(
    held: ManaCost,
    v: Sight,
    cost: ManaCost,
    later: ManaCost,
    source: Option<int>,
    deed: Use,
) -> Move {
    let cards = v.game.cards;
    let pool = mine(v).pool;
    let field = mine(v).battlefield;
    let left = rest(cost, pool);
    if left.total() == 0 {
        match deed {
            Use::Cast(card, target) => Move::Cast(card, spending(pool, cost), target),
            Use::Activate(number, ability, target) => Move::Activate(
                number,
                ability,
                spending(pool, cost),
                target,
            ),
        }
    } else {
        let k = wanted_colour(left, 0);
        let lands = lands_for(v, source);
        let after = less(left.add(later).add(held), k);
        // The first land in card order that serves, and of it the earliest on
        // the battlefield.
        match first(cards.len(), |c: int| serves(colours_of(cards), lands, k, after, c)) {
            None => Move::Pass,
            Some(c) => {
                let colour = match k {
                    Some(k) => k,
                    None => first_made(makes(cards[c]), 0),
                };
                let i = first(
                    field.len(),
                    |i: int| !field[i].tapped && field[i].card == c && source != Some(i),
                )->0;
                Move::Activate(
                    field[i].number,
                    mana_ability(cards[c], colour)->0 as nat,
                    no_mana(),
                    None,
                )
            },
        }
    }
}

// ---- Which instant, which ability. ----

/// An instant held, with an effect that `suits` and a cost that can be paid: the
/// first in card order.
pub open spec fn instant(held: ManaCost, v: Sight, suits: spec_fn(Effect) -> bool) -> Option<int> {
    let cards = v.game.cards;
    first(
        cards.len(),
        |c: int|
            cards[c].kind is Instant && copies_in(mine(v).hand, c as nat) > 0 && (
            cards[c].effect matches Some(e) && suits(e)) && can_pay(held, v, cards[c].cost, None),
    )
}

/// The first ability, of my permanent at `i`, that `suits` and can be used now.
pub open spec fn usable(
    held: ManaCost,
    v: Sight,
    i: int,
    suits: spec_fn(Ability) -> bool,
) -> Option<int> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let abilities = cards[field[i].card as int].abilities;
    first(
        abilities.len(),
        |a: int|
            suits(abilities[a]) && gives(cards, field, i, abilities[a].cost) && can_pay(
                held,
                v,
                mana_in(abilities[a].cost),
                Some(i),
            ),
    )
}

/// The first of my permanents, in card order, with an ability that `suits` and
/// can be used now.
pub open spec fn source(held: ManaCost, v: Sight, suits: spec_fn(Ability) -> bool) -> Option<int> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    least(
        Seq::new(
            field.len(),
            |i: int|
                if field[i].card < cards.len() && usable(held, v, i, suits) is Some {
                    Some(by_card()(field[i]))
                } else {
                    None
                },
        ),
    )
}

/// The move towards using `ability` of my permanent at `i`.
pub open spec fn using(
    held: ManaCost,
    v: Sight,
    i: int,
    ability: int,
    target: Target<nat>,
) -> Move {
    let p = mine(v).battlefield[i];
    let cost = mana_in(v.game.cards[p.card as int].abilities[ability].cost);
    toward(
        held,
        v,
        cost,
        ManaCost::zero(),
        Some(i),
        Use::Activate(p.number, ability as nat, Some(target)),
    )
}

/// The move towards casting the instant `c`.
pub open spec fn casting(held: ManaCost, v: Sight, c: int, target: Option<Target<nat>>) -> Move {
    toward(
        held,
        v,
        v.game.cards[c].cost,
        ManaCost::zero(),
        None,
        Use::Cast(c as nat, target),
    )
}

// ---- The steps with priority. ----

/// Whether an effect destroys or can kill the creature.
pub open spec fn hits(cards: Seq<Face>, effect: Effect, p: Permanent<nat>) -> bool {
    can_target(cards, effect, p) && match effect {
        Effect::Damage(n) => p.damage + n >= toughness(cards, p),
        Effect::Destroy(_) => true,
        _ => false,
    }
}

/// The place of the strongest creature of the opponent that the effect hits.
pub open spec fn victim(v: Sight, effect: Effect) -> Option<int> {
    let cards = v.game.cards;
    pick(
        theirs(v).battlefield,
        |p: Permanent<nat>| hits(cards, effect, p),
        strongest_first(cards),
    )
}

pub open spec fn creature_at(field: Seq<Permanent<nat>>, i: int) -> Target<nat> {
    Target::Creature(field[i].number)
}

/// Damage the opponent to death, with an instant or else an ability.
pub open spec fn finish(held: ManaCost, v: Sight) -> Option<Move> {
    let life = theirs(v).life;
    let kills = |e: Effect| e matches Effect::Damage(n) && n >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    match instant(held, v, kills) {
        Some(c) => Some(casting(held, v, c, Some(face))),
        None => {
            let suits = |a: Ability| kills(a.effect);
            match source(held, v, suits) {
                Some(i) => Some(using(held, v, i, usable(held, v, i, suits)->0, face)),
                None => None,
            }
        },
    }
}

/// Destroy or kill the strongest creature that can be: with an instant, or else
/// by sacrificing a creature.
pub open spec fn remove(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    match instant(held, v, |e: Effect| victim(v, e) is Some) {
        Some(c) => Some(
            casting(
                held,
                v,
                c,
                Some(creature_at(theirs(v).battlefield, victim(v, cards[c].effect->0)->0)),
            ),
        ),
        None => {
            let suits = |a: Ability|
                a.cost.contains(Part::Sacrifice) && a.effect is Damage && victim(v, a.effect)
                    is Some;
            let field = mine(v).battlefield;
            let creature = least(
                Seq::new(
                    field.len(),
                    |i: int|
                        if is_creature(cards, field[i]) && usable(held, v, i, suits) is Some {
                            Some(by_card()(field[i]))
                        } else {
                            None
                        },
                ),
            );
            match creature {
                Some(i) => {
                    let a = usable(held, v, i, suits)->0;
                    let effect = cards[field[i].card as int].abilities[a].effect;
                    Some(
                        using(
                            held,
                            v,
                            i,
                            a,
                            creature_at(theirs(v).battlefield, victim(v, effect)->0),
                        ),
                    )
                },
                None => None,
            }
        },
    }
}

/// Answer what is on the stack, or attacking.
pub open spec fn answer(held: ManaCost, v: Sight) -> Option<Move> {
    if v.game.stack.len() > 0 || attacking(theirs(v).battlefield) {
        remove(held, v)
    } else {
        None
    }
}

/// Clear a blocker before attacking.
pub open spec fn clear(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let other = theirs(v).battlefield;
    if v.game.active == v.me && v.game.phase is FirstMain && v.game.stack.len() == 0 && (exists|
        i: int,
    |
        0 <= i < field.len() && may_attack(cards, #[trigger] field[i])) && (exists|i: int|
        0 <= i < other.len() && is_creature(cards, #[trigger] other[i]) && !other[i].tapped) {
        remove(held, v)
    } else {
        None
    }
}

// ---- Which land. ----

/// Some creature of the player's deck, or the creatures held together, could not
/// be paid for with the untapped lands.
pub open spec fn land_wanted(v: Sight) -> bool {
    let cards = v.game.cards;
    let lands = untapped_lands(cards, mine(v).battlefield);
    ||| exists|c: int|
        0 <= c < cards.len() && (#[trigger] cards[c]).kind is Creature && c < mine(v).deck.len() && mine(v).deck[c] > 0
            && !payable(colours_of(cards), lands, cards[c].cost)
    ||| !payable(colours_of(cards), lands, together(cards, candidates(cards, mine(v).hand)))
}

/// The number of `lands` that make a colour of `wanted`.
pub open spec fn supply(colours: Seq<Five<bool>>, lands: Seq<nat>, wanted: Five<bool>) -> nat {
    total(
        Seq::new(
            colours.len(),
            |c: int|
                if meets(colours[c], wanted) {
                    lands[c]
                } else {
                    0
                },
        ),
    )
}

pub open spec fn only(k: int) -> Five<bool> {
    five(|i: int| i == k)
}

/// `a * (d + 1) + m`, with a land of card `land` counted as on the battlefield.
pub open spec fn worth(v: Sight, land: nat) -> nat {
    let cards = v.game.cards;
    let lands = untapped_lands(cards, mine(v).battlefield.push(arriving(0, land)));
    let held = together(cards, candidates(cards, mine(v).hand));
    let a = total(
        Seq::new(
            cards.len(),
            |c: int|
                if cards[c].kind is Creature && payable(colours_of(cards), lands, cards[c].cost) {
                    copies_in(mine(v).hand, c as nat)
                } else {
                    0
                },
        ),
    );
    let d = mana_total(held.pips);
    let m = smaller(supply(colours_of(cards), lands, only(0)), held.pips.w) + smaller(
        supply(colours_of(cards), lands, only(1)),
        held.pips.u,
    ) + smaller(supply(colours_of(cards), lands, only(2)), held.pips.b) + smaller(
        supply(colours_of(cards), lands, only(3)),
        held.pips.r,
    ) + smaller(supply(colours_of(cards), lands, only(4)), held.pips.g);
    a * (d + 1) + m
}

pub open spec fn has_mana_ability(c: Face) -> bool {
    exists|k: int| 0 <= k < 5 && #[trigger] can_make(c, k)
}

/// The best land with a mana ability held among the first `upto` cards; ties go
/// to the earlier.
pub open spec fn best_land(v: Sight, upto: nat) -> Option<nat>
    decreases upto,
{
    if upto == 0 {
        None
    } else {
        let c = (upto - 1) as nat;
        let best = best_land(v, c);
        if is_land(v.game.cards, c) && has_mana_ability(v.game.cards[c as int]) && copies_in(
            mine(v).hand,
            c,
        ) > 0 && (best is None || worth(v, c) > worth(v, best->0)) {
            Some(c)
        } else {
            best
        }
    }
}

/// Play a land if one is wanted; this is asked anew at every choice, but not
/// while the pool holds mana: a cast or activation and the mana made for it are
/// one action (601.2).
pub open spec fn land(v: Sight) -> Option<Move> {
    if own_main(v.game, v.me) && mana_total(mine(v).pool) == 0 && mine(v).lands_played < mine(
        v,
    ).land_allowance && land_wanted(v) {
        match best_land(v, v.game.cards.len()) {
            Some(card) => Some(Move::PlayLand(card)),
            None => None,
        }
    } else {
        None
    }
}

/// Pump my first attacker, or on the opponent's turn my first blocker.
pub open spec fn pump(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let fighting = pick(
        field,
        |p: Permanent<nat>|
            is_creature(cards, p) && if v.game.active == v.me {
                p.combat is Attacking
            } else {
                p.combat is Blocking
            },
        by_card(),
    );
    if v.game.phase is DeclareBlockers && v.game.stack.len() == 0 {
        match (fighting, instant(held, v, |e: Effect| e is Pump)) {
            (Some(i), Some(c)) => Some(casting(held, v, c, Some(creature_at(field, i)))),
            _ => None,
        }
    } else {
        None
    }
}

/// Cast the next of the creatures chosen.
pub open spec fn creatures(held: ManaCost, v: Sight) -> Option<Move> {
    let plan = plan(held, v);
    if own_main(v.game, v.me) && v.game.phase is SecondMain && plan.len() > 0 {
        Some(
            toward(
                held,
                v,
                v.game.cards[plan[0] as int].cost,
                together(v.game.cards, plan.drop_first()),
                None,
                Use::Cast(plan[0], None),
            ),
        )
    } else {
        None
    }
}

/// In either player's second main, cast a damage spell.
pub open spec fn burn(held: ManaCost, v: Sight) -> Option<Move> {
    if v.game.phase is SecondMain && v.game.stack.len() == 0 {
        match instant(held, v, |e: Effect| e is Damage) {
            Some(c) => {
                let target = match victim(v, v.game.cards[c].effect->0) {
                    Some(i) => creature_at(theirs(v).battlefield, i),
                    None => Target::Player(v.me.spec_other()),
                };
                Some(casting(held, v, c, Some(target)))
            },
            None => None,
        }
    } else {
        None
    }
}

pub open spec fn or(a: Option<Move>, b: Option<Move>) -> Option<Move> {
    if a is Some {
        a
    } else {
        b
    }
}

/// With priority: the first of these that applies, else pass.
pub open spec fn with_priority(held: ManaCost, v: Sight) -> Move {
    // Its own spell or ability resolves first.
    if v.game.stack.len() > 0 && v.game.stack.last().controller == v.me {
        Move::Pass
    } else {
        match or(
            finish(held, v),
            or(
                answer(held, v),
                or(
                    clear(held, v),
                    or(
                        land(v),
                        or(pump(held, v), or(creatures(held, v), burn(held, v))),
                    ),
                ),
            ),
        ) {
            Some(m) => m,
            None => Move::Pass,
        }
    }
}

// ---- Declarations, division and discards. ----

/// Every creature that may attack does.
pub open spec fn attack(v: Sight) -> Move {
    let field = mine(v).battlefield;
    match first(field.len(), |i: int| may_attack(v.game.cards, field[i])) {
        Some(i) => Move::Attack(field[i].number),
        None => Move::Done,
    }
}

/// Attackers in card order are blocked by blockers in card order, one each.
pub open spec fn block(v: Sight) -> Move {
    let cards = v.game.cards;
    let attackers = v.game.player(v.game.active).battlefield;
    let field = mine(v).battlefield;
    match (
        pick(
            attackers,
            |p: Permanent<nat>|
                is_creature(cards, p) && p.combat == (Combat::<nat>::Attacking { blocked: false }),
            by_card(),
        ),
        pick(field, |p: Permanent<nat>| may_block(cards, p), by_card()),
    ) {
        (Some(a), Some(b)) => Move::Block(field[b].number, attackers[a].number),
        _ => Move::Done,
    }
}

/// Its own blocks leave nothing to divide, but a division must be finished.
pub open spec fn assign(v: Sight) -> Move {
    let field = theirs(v).battlefield;
    match first(
        field.len(),
        |i: int|
            field[i].combat matches Combat::Blocking { attacker, .. } && to_give(v.game, attacker)
                > 0,
    ) {
        Some(i) => Move::Assign(field[i].number),
        None => Move::Pass,
    }
}

/// The last card in card order.
pub open spec fn discard(v: Sight) -> Move {
    let hand = mine(v).hand;
    match least(
        Seq::new(
            hand.len(),
            |i: int|
                match hand[i] {
                    HandCard::Known(c) => Some(seq![-(c as int)]),
                    HandCard::Unknown => None,
                },
        ),
    ) {
        Some(i) => Move::Discard(hand[i]->0),
        None => Move::Pass,
    }
}

/// The program's strategy, holding back the cost `held`.
pub open spec fn choice(held: ManaCost, v: Sight) -> Move {
    match v.game.priority {
        Some(_) => with_priority(held, v),
        None => match v.game.phase {
            Phase::DeclareAttackers => attack(v),
            Phase::DeclareBlockers => block(v),
            Phase::CombatDamage => assign(v),
            Phase::Cleanup => discard(v),
            _ => Move::Pass,
        },
    }
}

/// The program's strategy, and the cost it holds back.
pub struct Greedy {
    pub generic: u32,
    pub pips: Five<u32>,
}

impl Greedy {
    pub open spec fn held(self) -> ManaCost {
        ManaCost { generic: self.generic as nat, pips: five(|k: int| self.pips.at(k) as nat) }
    }

    /// The default strategy holds nothing.
    pub open spec fn holding_nothing() -> Greedy {
        Greedy { generic: 0, pips: Five { w: 0, u: 0, b: 0, r: 0, g: 0 } }
    }
}

// ---- A game and a run. ----

pub open spec fn game(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat) -> Side {
    let player = Greedy::holding_nothing();
    winner::<Magic, Greedy, Greedy>(opening(cards, a, b, seed, g), player, player)
}

/// The winners of games 0 to `games - 1`.
pub open spec fn run(cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat) -> Seq<Side>
    decreases games,
{
    if games == 0 {
        Seq::empty()
    } else {
        run(cards, a, b, seed, (games - 1) as nat).push(
            game(cards, a, b, seed, (games - 1) as nat),
        )
    }
}

} // verus!
