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
#[cfg(verus_only)]
use crate::sums::*;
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

// ---- Sources of mana. ----

/// A mana ability the program uses: its one cost is tapping.
pub open spec fn taps_mana(a: Ability) -> bool {
    a.cost == seq![Part::Tap] && mana_only(a.effects)
}

/// What each of those abilities of a card adds, in the card's order.
pub open spec fn yields(c: Face) -> Seq<Five<nat>> {
    c.abilities.filter(|a: Ability| taps_mana(a)).map_values(|a: Ability| added(a.effects))
}

/// What the permanent at each place could add now; one that cannot tap, and the
/// one at `without`, which is using its own ability, add nothing.
pub open spec fn sources(v: Sight, without: Option<int>) -> Seq<Seq<Five<nat>>> {
    let field = mine(v).battlefield;
    Seq::new(
        field.len(),
        |i: int|
            if without != Some(i) && gives(v.game.cards, field, i, seq![Part::Tap]) {
                yields(v.game.cards[field[i].card as int])
            } else {
                Seq::empty()
            },
    )
}

/// What the cards would add once on the battlefield.
pub open spec fn land_yields(cards: Seq<Face>, lands: Seq<nat>) -> Seq<Seq<Five<nat>>> {
    lands.map_values(|c: nat| yields(cards[c as int]))
}

// ---- Playable lands. ----

pub open spec fn is_spell(c: Face) -> bool {
    !(c.kind is Land)
}

/// How many copies can stay on the battlefield together.
pub open spec fn available(v: Sight, c: nat) -> nat {
    let held = copies_in(mine(v).hand, c);
    if duplicate_legend(v.game.cards, mine(v).battlefield, c) {
        0
    } else if v.game.cards[c as int].supertypes.legendary && held > 0 &&
        (!(v.game.cards[c as int].kind is Creature) || v.game.cards[c as int].toughness > 0) {
        1
    } else {
        held
    }
}

pub open spec fn land_copies(v: Sight, c: nat) -> nat {
    let card = v.game.cards[c as int];
    if card.kind is Land && yields(card).len() > 0 { available(v, c) } else { 0 }
}

pub open spec fn land_runs(v: Sight) -> Seq<(nat, nat)> {
    Seq::new(v.game.cards.len(), |i: int| (i as nat, land_copies(v, i as nat)))
}

/// Every usable land held in card order, at most one of a legendary name.
pub open spec fn playable_lands(v: Sight) -> Seq<nat> {
    if own_main(v.game, v.me) && v.game.priority is Some {
        listing(land_runs(v))
    } else {
        Seq::empty()
    }
}

pub open spec fn plays_left(p: Player) -> nat {
    if p.lands_played < p.land_allowance {
        (p.land_allowance - p.lands_played) as nat
    } else {
        0
    }
}

/// The ways of taking `n` of `list`, keeping its order, earliest first.
pub open spec fn takings(list: Seq<nat>, n: nat) -> Seq<Seq<nat>>
    decreases list.len(),
{
    if n == 0 {
        seq![Seq::empty()]
    } else if list.len() == 0 {
        Seq::empty()
    } else {
        takings(list.drop_first(), (n - 1) as nat).map_values(
            |taken: Seq<nat>| seq![list[0]] + taken,
        ) + takings(list.drop_first(), n)
    }
}

/// Whether the sources and these lands pay what is `due` from them.
pub open spec fn pays(cards: Seq<Face>, from: Seq<Seq<Five<nat>>>, lands: Seq<nat>, due: ManaCost) -> bool {
    payable(from + land_yields(cards, lands), due)
}

/// Whether one of the available combinations of lands pays the demand.
pub open spec fn funded_by(cards: Seq<Face>, from: Seq<Seq<Five<nat>>>, rows: Seq<Seq<nat>>, due: ManaCost) -> bool {
    exists|j: int| 0 <= j < rows.len() && pays(cards, from, #[trigger] rows[j], due)
}

/// How few lands must be played for the sources to pay `due`; `None` if the
/// lands that can be played are not enough.
pub open spec fn fewest(v: Sight, from: Seq<Seq<Five<nat>>>, due: ManaCost) -> Option<int> {
    let held = playable_lands(v);
    first(
        smaller(plays_left(mine(v)), held.len()) + 1,
        |n: int| funded_by(v.game.cards, from, takings(held, n as nat), due),
    )
}

/// What the sources must pay for `cost` and what is held back: what the pool
/// does not.
pub open spec fn due(held: ManaCost, v: Sight, cost: ManaCost) -> ManaCost {
    rest(cost.add(held), mine(v).pool)
}

/// Whether a cost counts: payable with the sources and the lands that can be
/// played.
pub open spec fn counts(held: ManaCost, v: Sight, cost: ManaCost, source: Option<int>) -> bool {
    fewest(v, sources(v, source), due(held, v, cost)) is Some
}

/// How many spells held, other than those `used`, are payable with these lands,
/// each taken alone.
pub open spec fn others(
    held: ManaCost,
    v: Sight,
    from: Seq<Seq<Five<nat>>>,
    used: Seq<nat>,
    lands: Seq<nat>,
) -> nat {
    let cards = v.game.cards;
    total(
        Seq::new(
            cards.len(),
            |c: int|
                if is_spell(cards[c]) && pays(cards, from, lands, due(held, v, cards[c].cost)) {
                    let copies = copies_in(mine(v).hand, c as nat);
                    let gone = used.to_multiset().count(c as nat);
                    if gone < copies {
                        (copies - gone) as nat
                    } else {
                        0
                    }
                } else {
                    0
                },
        ),
    )
}

/// The lands to play before paying `cost`: as few as will pay, then those that
/// leave the most other spells payable, then the earliest.
pub open spec fn lands_needed(
    held: ManaCost,
    v: Sight,
    from: Seq<Seq<Five<nat>>>,
    cost: ManaCost,
    used: Seq<nat>,
) -> Option<Seq<nat>> {
    let due = due(held, v, cost);
    match fewest(v, from, due) {
        Some(n) => {
            let all = takings(playable_lands(v), n as nat);
            let best = least(
                Seq::new(
                    all.len(),
                    |j: int|
                        if pays(v.game.cards, from, all[j], due) {
                            Some(seq![-(others(held, v, from, used, all[j]) as int)])
                        } else {
                            None
                        },
                ),
            );
            Some(all[best->0])
        },
        None => None,
    }
}

/// Play the first of the lands needed, if any are.
pub open spec fn land_first(
    held: ManaCost,
    v: Sight,
    from: Seq<Seq<Five<nat>>>,
    cost: ManaCost,
    used: Seq<nat>,
) -> Option<Move> {
    match lands_needed(held, v, from, cost, used) {
        Some(lands) => if lands.len() > 0 {
            Some(Move::PlayLand(lands[0]))
        } else {
            None
        },
        None => None,
    }
}

// ---- Which creatures. ----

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

/// What creatures are chosen by: highest power first, then lowest total cost,
/// then card order.
pub open spec fn rank(cards: Seq<Face>, c: nat) -> Seq<int> {
    seq![-(cards[c as int].power as int), cards[c as int].cost.total() as int, c as int]
}

pub open spec fn by_rank(cards: Seq<Face>) -> spec_fn(nat, nat) -> bool {
    |a: nat, b: nat| lex_le(rank(cards, a), rank(cards, b))
}

/// A zero-toughness creature leaves immediately, freeing the name again.
pub open spec fn creature_runs(v: Sight, order: Seq<nat>) -> Seq<(nat, nat)> {
    order.map_values(|c: nat| (c,
        if v.game.cards[c as int].kind is Creature { available(v, c) } else { 0 }))
}

/// The creatures the strategy considers, in casting order.
pub open spec fn candidates(v: Sight) -> Seq<nat> {
    let cards = v.game.cards;
    listing(creature_runs(v, Seq::new(cards.len(), |c: int| c as nat).sort_by(by_rank(cards))))
}

/// Goes through `queue`, choosing each one whose cost, combined with those
/// already `chosen`, counts.
pub open spec fn walk(held: ManaCost, v: Sight, queue: Seq<nat>, chosen: Seq<nat>) -> Seq<nat>
    decreases queue.len(),
{
    if queue.len() == 0 {
        chosen
    } else if counts(held, v, together(v.game.cards, chosen.push(queue[0])), None) {
        walk(held, v, queue.drop_first(), chosen.push(queue[0]))
    } else {
        walk(held, v, queue.drop_first(), chosen)
    }
}

/// The creatures still to cast, in order.
pub open spec fn plan(held: ManaCost, v: Sight) -> Seq<nat> {
    walk(held, v, candidates(v), Seq::empty())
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

/// One mana of colour `k`.
pub open spec fn one(k: int) -> Five<nat> {
    five(|i: int| if i == k { 1nat } else { 0 })
}

pub open spec fn generic(n: nat) -> ManaCost {
    ManaCost { generic: n, ..ManaCost::zero() }
}

/// The `n` mana taken from `free` for generic mana: each the first colour that
/// leaves the rest, and what else is to be paid, payable; none once no colour
/// does.
pub open spec fn spend_generic(
    from: Seq<Seq<Five<nat>>>,
    free: Five<nat>,
    n: nat,
    later: ManaCost,
) -> Five<nat>
    decreases n,
{
    let left = |k: int| five(|i: int| (free.at(i) - one(k).at(i)) as nat);
    let keeps = first(
        5,
        |k: int|
            free.at(k) > 0 && payable(from, rest(generic((n - 1) as nat).add(later), left(k))),
    );
    match keeps {
        Some(k) => if n > 0 {
            let more = spend_generic(from, left(k), (n - 1) as nat, later);
            five(|i: int| one(k).at(i) + more.at(i))
        } else {
            no_mana()
        },
        None => no_mana(),
    }
}

/// The mana in the pool set aside for `cost`: what fits each colour letter, and
/// then what can be spared for the generic mana.
pub open spec fn set_aside(
    from: Seq<Seq<Five<nat>>>,
    pool: Five<nat>,
    cost: ManaCost,
    later: ManaCost,
) -> Five<nat> {
    let letters = five(|k: int| smaller(cost.pips.at(k), pool.at(k)));
    let free = five(|k: int| (pool.at(k) - letters.at(k)) as nat);
    let short = ManaCost { generic: 0, pips: rest(cost, letters).pips };
    let extra = spend_generic(from, free, cost.generic, later.add(short));
    five(|k: int| letters.at(k) + extra.at(k))
}

/// Whether activating the source at `i` for `output` adds a fitting mana and
/// leaves all that is still to be paid payable: what is not set aside for
/// `cost`, and what of `later` the mana not set aside cannot pay.
pub open spec fn fits_payment(
    from: Seq<Seq<Five<nat>>>,
    pool: Five<nat>,
    cost: ManaCost,
    later: ManaCost,
    colour: Option<int>,
    i: int,
    output: Five<nat>,
) -> bool {
    let others = from.update(i, Seq::empty());
    let filled = five(|k: int| pool.at(k) + output.at(k));
    let aside = set_aside(others, filled, cost, later);
    let surplus = five(|k: int| (filled.at(k) - aside.at(k)) as nat);
    &&& colour matches Some(k) ==> output.at(k) > 0
    &&& payable(others, rest(cost, aside).add(rest(later, surplus)))
}

/// The first such ability of the permanent at `i`.
pub open spec fn mana_ability(
    v: Sight,
    from: Seq<Seq<Five<nat>>>,
    cost: ManaCost,
    later: ManaCost,
    colour: Option<int>,
    i: int,
) -> Option<int> {
    let abilities = v.game.cards[mine(v).battlefield[i].card as int].abilities;
    first(
        abilities.len(),
        |a: int|
            from[i].len() > 0 && taps_mana(abilities[a]) && fits_payment(
                from,
                mine(v).pool,
                cost,
                later,
                colour,
                i,
                added(abilities[a].effects),
            ),
    )
}

/// The usable sources, keyed by card and arrival order.
pub open spec fn mana_keys(v: Sight, from: Seq<Seq<Five<nat>>>, cost: ManaCost, other: ManaCost,
    colour: Option<int>) -> Seq<Option<Seq<int>>> {
    let field = mine(v).battlefield;
    Seq::new(field.len(), |i: int|
        if mana_ability(v, from, cost, other, colour, i) is Some {
            Some(by_card()(field[i]))
        } else { None })
}

/// What the mana is for.
pub enum Use {
    Cast(nat, Option<Target<nat>>),
    Activate(nat, nat, Option<Target<nat>>),
}

/// The next move towards a use that costs `cost`, `later` being what the others
/// chosen will cost and `used` the spells being cast: play a land needed, or
/// make more mana, or make the move.
pub open spec fn toward(
    held: ManaCost,
    v: Sight,
    cost: ManaCost,
    later: ManaCost,
    used: Seq<nat>,
    source: Option<int>,
    deed: Use,
) -> Move {
    let pool = mine(v).pool;
    let field = mine(v).battlefield;
    let from = sources(v, source);
    // What else must stay payable.
    let other = later.add(held);
    let aside = set_aside(from, pool, cost, other);
    let short = rest(cost, aside);
    match land_first(held, v, from, cost.add(later), used) {
        Some(play) => play,
        None => if short.total() == 0 {
            match deed {
                Use::Cast(card, target) => Move::Cast(card, aside, target),
                Use::Activate(number, ability, target) => Move::Activate(
                    number,
                    ability,
                    aside,
                    target,
                ),
            }
        } else {
            let k = wanted_colour(short, 0);
            // Sources in card order, then the one that entered first.
            let found = least(mana_keys(v, from, cost, other, k));
            match found {
                Some(i) => Move::Activate(
                    field[i].number,
                    mana_ability(v, from, cost, other, k, i)->0 as nat,
                    no_mana(),
                    None,
                ),
                None => Move::Pass,
            }
        },
    }
}

// ---- Which instant, which ability. ----

/// The purpose determines both the desired effect and its intended target.
#[derive(Clone, Copy)]
pub enum Wish {
    Kills,
    Removes,
    Prepare,
    Pumps,
    Damages,
}

pub open spec fn fighter(v: Sight) -> Option<int> {
    pick(mine(v).battlefield, |p: Permanent<nat>|
        is_creature(v.game.cards, p) && if v.game.active == v.me {
            p.combat is Attacking
        } else {
            p.combat is Blocking
        }, by_card())
}

/// Whether the list pumps a creature or grants it something.
pub open spec fn boosts(effects: Seq<Effect>) -> bool {
    exists|j: int|
        0 <= j < effects.len() && (#[trigger] effects[j] is Pump || effects[j] is Grant)
}

/// What a pump list is aimed at: my fighter.
pub open spec fn pumped(v: Sight) -> Option<Target<nat>> {
    match fighter(v) {
        Some(i) => Some(creature_at(mine(v).battlefield, i)),
        None => None,
    }
}

/// The strongest creature of the opponent that the card's effects get rid of,
/// among those against which the card counts.
pub open spec fn prey(held: ManaCost, v: Sight, c: int) -> Option<int> {
    let cards = v.game.cards;
    pick(
        theirs(v).battlefield,
        |p: Permanent<nat>| hits(cards, cards[c].effects, p, false)
            && counts(held, v, cast_price(v.game, c, Some(Target::Creature(p.number))), None),
        strongest_first(cards),
    )
}

pub open spec fn wished(held: ManaCost, v: Sight, wish: Wish, c: int) -> bool {
    let effects = v.game.cards[c].effects;
    match wish {
        Wish::Kills => damage_total(effects) > 0 && damage_total(effects) >= theirs(v).life,
        Wish::Removes => prey(held, v, c) is Some,
        Wish::Prepare => boosts(effects),
        Wish::Pumps => boosts(effects) && pumped(v) is Some,
        Wish::Damages => damage_total(effects) > 0,
    }
}

/// Only a creature target can alter the price. No target is chosen while preparing.
pub open spec fn price_target(held: ManaCost, v: Sight, wish: Wish, c: int) -> Option<Target<nat>> {
    match wish {
        Wish::Pumps => pumped(v),
        Wish::Removes | Wish::Damages => match prey(held, v, c) {
            Some(i) => Some(creature_at(theirs(v).battlefield, i)),
            None => None,
        },
        _ => None,
    }
}

pub open spec fn wanted_instant(held: ManaCost, v: Sight, wish: Wish, c: int) -> bool {
    let card = v.game.cards[c];
    &&& card.kind is Instant
    &&& copies_in(mine(v).hand, c as nat) > 0
    &&& wished(held, v, wish, c)
    &&& counts(held, v, cast_price(v.game, c, price_target(held, v, wish, c)), None)
}

/// First suitable, affordable instant in card order.
pub open spec fn instant(held: ManaCost, v: Sight, wish: Wish) -> Option<int> {
    first(v.game.cards.len(), |c: int| wanted_instant(held, v, wish, c))
}

/// The permanent that makes no mana for its own ability: one that has to tap, or
/// that may be gone while something is still held.
pub open spec fn own_source(held: ManaCost, cost: Seq<Part>, i: int) -> Option<int> {
    if cost.contains(Part::Tap) || held.total() > 0 {
        Some(i)
    } else {
        None
    }
}

/// The first ability, of my permanent at `i`, that `suits` and can be used now.
pub open spec fn usable(
    held: ManaCost,
    v: Sight,
    i: int,
    suits: spec_fn(int, Ability) -> bool,
) -> Option<int> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let abilities = cards[field[i].card as int].abilities;
    first(
        abilities.len(),
        |a: int|
            suits(i, abilities[a]) && gives(cards, field, i, abilities[a].cost) && counts(
                held,
                v,
                mana_in(abilities[a].cost),
                own_source(held, abilities[a].cost, i),
            ),
    )
}

/// The first of my permanents, in card order, with an ability that `suits` and
/// can be used now.
pub open spec fn source(held: ManaCost, v: Sight, suits: spec_fn(int, Ability) -> bool) -> Option<int> {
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
    let parts = v.game.cards[p.card as int].abilities[ability].cost;
    let cost = mana_in(parts);
    toward(
        held,
        v,
        cost,
        ManaCost::zero(),
        Seq::empty(),
        own_source(held, parts, i),
        Use::Activate(p.number, ability as nat, Some(target)),
    )
}

/// The move towards casting the instant `c`.
pub open spec fn casting(held: ManaCost, v: Sight, c: int, target: Option<Target<nat>>) -> Move {
    toward(
        held,
        v,
        cast_price(v.game, c, target),
        ManaCost::zero(),
        seq![c as nat],
        None,
        Use::Cast(c as nat, target),
    )
}

// ---- The steps with priority. ----

/// Whether every effect of the list with a target may affect the creature of
/// the opponent.
pub open spec fn exposed(cards: Seq<Face>, effects: Seq<Effect>, p: Permanent<nat>) -> bool {
    &&& !(cards[p.card as int].keywords.hexproof || p.granted.hexproof)
    &&& is_creature(cards, p)
    &&& forall|j: int|
        0 <= j < effects.len() && #[trigger] effects[j] is Destroy ==> can_target(cards, effects[j], p)
}

/// Whether the list destroys or can kill the creature.
pub open spec fn hits(cards: Seq<Face>, effects: Seq<Effect>, p: Permanent<nat>, touch: bool) -> bool {
    &&& exposed(cards, effects, p)
    &&& !(cards[p.card as int].keywords.indestructible || p.granted.indestructible)
    &&& destroys(effects) || damage_total(effects) > 0
    &&& destroys(effects) || touch || p.damage + damage_total(effects) >= toughness(cards, p)
}

/// The place of the strongest creature of the opponent that the list hits.
pub open spec fn victim(v: Sight, effects: Seq<Effect>, touch: bool) -> Option<int> {
    let cards = v.game.cards;
    pick(
        theirs(v).battlefield,
        |p: Permanent<nat>| hits(cards, effects, p, touch),
        strongest_first(cards),
    )
}

pub open spec fn creature_at(field: Seq<Permanent<nat>>, i: int) -> Target<nat> {
    Target::Creature(field[i].number)
}

/// Damage the opponent to death, with an instant or else an ability.
pub open spec fn finish(held: ManaCost, v: Sight) -> Option<Move> {
    let life = theirs(v).life;
    let kills = |es: Seq<Effect>| damage_total(es) > 0 && damage_total(es) >= life;
    let face = Target::<nat>::Player(v.me.spec_other());
    match instant(held, v, Wish::Kills) {
        Some(c) => Some(casting(held, v, c, Some(face))),
        None => {
            let suits = |_: int, a: Ability| kills(a.effects);
            match source(held, v, suits) {
                Some(i) => Some(using(held, v, i, usable(held, v, i, suits)->0, face)),
                None => None,
            }
        },
    }
}

pub open spec fn deadly(v: Sight, i: int) -> bool {
    (v.game.cards[mine(v).battlefield[i].card as int].keywords.deathtouch || mine(v).battlefield[i].granted.deathtouch)
}

/// Sacrifice only if this particular source can kill a legal target.
pub open spec fn throws(v: Sight) -> spec_fn(int, Ability) -> bool {
    |i: int, a: Ability| a.cost.contains(Part::Sacrifice) && damage_total(a.effects) > 0
        && victim(v, a.effects, deadly(v, i)) is Some
}

/// Destroy or kill the strongest creature that can be: with an instant, or else
/// by sacrificing a creature.
pub open spec fn remove(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    match instant(held, v, Wish::Removes) {
        Some(c) => Some(
            casting(
                held,
                v,
                c,
                Some(creature_at(theirs(v).battlefield, prey(held, v, c)->0)),
            ),
        ),
        None => {
            let suits = throws(v);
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
                    let effects = cards[field[i].card as int].abilities[a].effects;
                    Some(
                        using(
                            held,
                            v,
                            i,
                            a,
                            creature_at(theirs(v).battlefield, victim(v, effects, deadly(v, i))->0),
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

/// Continue the first main's removal when the creature that could attack
/// has been tapped to produce mana still in the pool.
pub open spec fn preparing(cards: Seq<Face>, pool: Five<nat>, p: Permanent<nat>) -> bool {
    may_attack(cards, p) || (mana_total(pool) > 0 && is_creature(cards, p)
        && !cards[p.card as int].keywords.defender && p.since_turn_began
        && yields(cards[p.card as int]).len() > 0)
}

/// Whether an attack is in prospect: a creature that needs a companion
/// attacks only beside another.
pub open spec fn prepares(v: Sight) -> bool {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    exists|i: int|
        0 <= i < field.len() && preparing(cards, mine(v).pool, #[trigger] field[i]) && (
        !cards[field[i].card as int].keywords.needs_companion || exists|j: int|
            0 <= j < field.len() && j != i && preparing(cards, mine(v).pool, #[trigger] field[j]))
}

/// Clear a blocker before attacking.
pub open spec fn clear(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    let field = mine(v).battlefield;
    let other = theirs(v).battlefield;
    if v.game.active == v.me && v.game.phase is FirstMain && v.game.stack.len() == 0 && prepares(v)
        && (exists|i: int|
        0 <= i < other.len() && is_creature(cards, #[trigger] other[i]) && !other[i].tapped) {
        remove(held, v)
    } else {
        None
    }
}

// ---- Which land. ----

/// Every spell held, each copy, in card order.
pub open spec fn spells_held(cards: Seq<Face>, hand: Seq<HandCard<nat>>) -> Seq<nat> {
    listing(
        Seq::new(
            cards.len(),
            |c: int|
                (
                    c as nat,
                    if is_spell(cards[c]) {
                        copies_in(hand, c as nat)
                    } else {
                        0
                    },
                ),
        ),
    )
}

/// Some spell of the player's deck, or the spells held together, could not be
/// paid for from the sources.
pub open spec fn land_wanted(v: Sight) -> bool {
    let cards = v.game.cards;
    let from = sources(v, None);
    ||| exists|c: int|
        0 <= c < cards.len() && is_spell(#[trigger] cards[c]) && c < mine(v).deck.len() && mine(
            v,
        ).deck[c] > 0 && !payable(from, cards[c].cost)
    ||| !payable(from, together(cards, spells_held(cards, mine(v).hand)))
}

/// How many sources can add the colour `k`.
pub open spec fn supply(from: Seq<Seq<Five<nat>>>, k: int) -> nat {
    from.filter(
        |source: Seq<Five<nat>>|
            exists|a: int| 0 <= a < source.len() && (#[trigger] source[a]).at(k) > 0,
    ).len()
}

/// `a * (d + 1) + m`, with a land of card `land` counted as on the battlefield.
pub open spec fn worth(v: Sight, land: nat) -> nat {
    let cards = v.game.cards;
    let from = sources(v, None).push(yields(cards[land as int]));
    let held = together(cards, spells_held(cards, mine(v).hand));
    let a = total(
        Seq::new(
            cards.len(),
            |c: int|
                if is_spell(cards[c]) && payable(from, cards[c].cost) {
                    copies_in(mine(v).hand, c as nat)
                } else {
                    0
                },
        ),
    );
    let d = mana_total(held.pips);
    let m = smaller(supply(from, 0), held.pips.w) + smaller(supply(from, 1), held.pips.u) + smaller(
        supply(from, 2),
        held.pips.b,
    ) + smaller(supply(from, 3), held.pips.r) + smaller(supply(from, 4), held.pips.g);
    a * (d + 1) + m
}

/// Whether an untapped copy of this legend is controlled.
pub open spec fn untapped_legend(v: Sight, c: nat) -> bool {
    v.game.cards[c as int].supertypes.legendary && exists|i: int|
        0 <= i < mine(v).battlefield.len() && (#[trigger] mine(v).battlefield[i]).card == c
            && !mine(v).battlefield[i].tapped
}

/// Whether step 9 may play this card: a second copy of a legend only where the
/// one controlled is tapped, since the new one is kept.
pub open spec fn end_land(v: Sight, c: nat) -> bool {
    let card = v.game.cards[c as int];
    card.kind is Land && yields(card).len() > 0 && copies_in(mine(v).hand, c) > 0
        && !untapped_legend(v, c)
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
        if end_land(v, c) && (best is None || worth(v, c) > worth(v, best->0)) {
            Some(c)
        } else {
            best
        }
    }
}

/// At the end of the player's own turn, play a land if one is still wanted.
pub open spec fn land(v: Sight) -> Option<Move> {
    if own_main(v.game, v.me) && v.game.phase is SecondMain && plays_left(mine(v)) > 0
        && land_wanted(v) {
        match best_land(v, v.game.cards.len()) {
            Some(card) => Some(Move::PlayLand(card)),
            None => None,
        }
    } else {
        None
    }
}

/// Before attacking, play the lands the first pump spell that counts needs.
pub open spec fn ready_pump(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    if own_main(v.game, v.me) && v.game.phase is FirstMain && prepares(v) {
        match instant(held, v, Wish::Prepare) {
            Some(c) => land_first(held, v, sources(v, None), cards[c].cost, seq![c as nat]),
            None => None,
        }
    } else {
        None
    }
}

/// Whether the creature at `i`, among those held in the order they are cast,
/// does not count now but would after adding `mana` for `cost`.
pub open spec fn unlocks(held: ManaCost, v: Sight, cost: ManaCost, mana: Five<nat>, i: int) -> bool {
    let card = v.game.cards[candidates(v)[i] as int];
    !counts(held, v, card.cost, None) && counts(held, v, cost.add(rest(card.cost, mana)), None)
}

/// The first such creature.
pub open spec fn unlocked(held: ManaCost, v: Sight, cost: ManaCost, mana: Five<nat>) -> Option<int> {
    first(
        candidates(v).len(),
        |i: int| unlocks(held, v, cost, mana, i),
    )
}

/// Whether casting the mana spell at the target brings a creature within reach.
pub open spec fn works(held: ManaCost, v: Sight, c: int, target: Option<Target<nat>>) -> bool {
    let price = cast_price(v.game, c, target);
    &&& unlocked(held, v, price, added(v.game.cards[c].effects)) is Some
    &&& counts(held, v, price, None)
}

/// What the mana spell is cast at, if it serves: a list that does more than add
/// mana never aims where the rest would help the opponent.
pub open spec fn ritual_target(held: ManaCost, v: Sight, c: int) -> Option<Option<Target<nat>>> {
    let cards = v.game.cards;
    let effects = cards[c].effects;
    if mana_only(effects) {
        if works(held, v, c, None) {
            Some(None)
        } else {
            None
        }
    } else if destroys(effects) || damage_total(effects) > 0 {
        match pick(
            theirs(v).battlefield,
            |p: Permanent<nat>| hits(cards, effects, p, false)
                && works(held, v, c, Some(Target::Creature(p.number))),
            strongest_first(cards),
        ) {
            Some(i) => Some(Some(creature_at(theirs(v).battlefield, i))),
            None => {
                let face = Some(Target::<nat>::Player(v.me.spec_other()));
                if !destroys(effects) && works(held, v, c, face) {
                    Some(face)
                } else if !boosts(effects) {
                    match pick(
                        theirs(v).battlefield,
                        |p: Permanent<nat>| exposed(cards, effects, p)
                            && works(held, v, c, Some(Target::Creature(p.number))),
                        strongest_first(cards),
                    ) {
                        Some(i) => Some(Some(creature_at(theirs(v).battlefield, i))),
                        None => None,
                    }
                } else {
                    None
                }
            },
        }
    } else {
        match pick(mine(v).battlefield, |p: Permanent<nat>| is_creature(cards, p), by_card()) {
            Some(i) => {
                let target = Some(creature_at(mine(v).battlefield, i));
                if works(held, v, c, target) {
                    Some(target)
                } else {
                    None
                }
            },
            None => None,
        }
    }
}

pub open spec fn adds_mana(effects: Seq<Effect>) -> bool {
    exists|j: int| 0 <= j < effects.len() && #[trigger] effects[j] is AddMana
}

pub open spec fn brings(held: ManaCost, v: Sight, c: int) -> bool {
    &&& v.game.cards[c].kind is Instant
    &&& copies_in(mine(v).hand, c as nat) > 0
    &&& adds_mana(v.game.cards[c].effects)
    &&& ritual_target(held, v, c) is Some
}

/// In a second main, cast a mana spell that brings a creature within reach,
/// paying so that what its mana leaves of that creature stays payable.
pub open spec fn ritual(held: ManaCost, v: Sight) -> Option<Move> {
    let cards = v.game.cards;
    if v.game.phase is SecondMain && own_main(v.game, v.me) {
        match first(cards.len(), |c: int| brings(held, v, c)) {
            Some(c) => {
                let mana = added(cards[c].effects);
                let target = ritual_target(held, v, c)->0;
                let price = cast_price(v.game, c, target);
                let creature = candidates(v)[unlocked(held, v, price, mana)->0];
                Some(
                    toward(
                        held,
                        v,
                        price,
                        rest(cards[creature as int].cost, mana),
                        seq![c as nat],
                        None,
                        Use::Cast(c as nat, target),
                    ),
                )
            },
            None => None,
        }
    } else {
        None
    }
}

/// Pump my first attacker, or on the opponent's turn my first blocker.
pub open spec fn pump(held: ManaCost, v: Sight) -> Option<Move> {
    if v.game.phase is DeclareBlockers && v.game.stack.len() == 0 {
        match instant(held, v, Wish::Pumps) {
            Some(c) => Some(casting(held, v, c, pumped(v))),
            None => None,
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
                plan,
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
        match instant(held, v, Wish::Damages) {
            Some(c) => {
                let target = match price_target(held, v, Wish::Damages, c) {
                    Some(target) => target,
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
                        ready_pump(held, v),
                        or(
                            pump(held, v),
                            or(
                                ritual(held, v),
                                or(creatures(held, v), or(burn(held, v), land(v))),
                            ),
                        ),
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

/// Attackers, the most hurtful first: power, twice with double strike, then
/// card order.
pub open spec fn by_hurt(cards: Seq<Face>) -> spec_fn(Permanent<nat>) -> Seq<int> {
    |p: Permanent<nat>| {
        let strikes: int = if cards[p.card as int].keywords.double_strike { 2 } else { 1 };
        seq![-(strikes * power(cards, p)), p.card as int, p.number as int]
    }
}

/// Blockers that cannot block a flyer before those that can, then card order.
pub open spec fn by_reach(cards: Seq<Face>) -> spec_fn(Permanent<nat>) -> Seq<int> {
    |p: Permanent<nat>| seq![
        if intercepts(cards, p) { 1int } else { 0int },
        p.card as int,
        p.number as int,
    ]
}

pub open spec fn needs_company(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    p.card < cards.len() && cards[p.card as int].keywords.needs_companion
}

/// Whether the untapped creature can block the attacker and is not yet planned.
pub open spec fn open_blocker(
    cards: Seq<Face>,
    attacker: Permanent<nat>,
    used: Seq<(Permanent<nat>, Permanent<nat>)>,
    alone_ok: bool,
) -> spec_fn(Permanent<nat>) -> bool {
    |p: Permanent<nat>| is_creature(cards, p) && !p.tapped
        && (alone_ok || !needs_company(cards, p))
        && (!cards[attacker.card as int].keywords.flying || intercepts(cards, p))
        && !exists|k: int| 0 <= k < used.len() && (#[trigger] used[k]).0.number == p.number
}

pub open spec fn awaiting(cards: Seq<Face>, seen: Seq<nat>) -> spec_fn(Permanent<nat>) -> bool {
    |p: Permanent<nat>| is_creature(cards, p) && p.combat is Attacking && !seen.contains(p.number)
}

/// Each of the `n` most hurtful attackers in turn gets the first open blocker:
/// the attackers gone through, and the blockers with what they block.
pub open spec fn pairing(
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    field: Seq<Permanent<nat>>,
    alone_ok: bool,
    n: nat,
) -> (Seq<nat>, Seq<(Permanent<nat>, Permanent<nat>)>)
    decreases n,
{
    if n == 0 {
        (Seq::empty(), Seq::empty())
    } else {
        let (seen, pairs) = pairing(cards, attackers, field, alone_ok, (n - 1) as nat);
        match pick(attackers, awaiting(cards, seen), by_hurt(cards)) {
            Some(a) => {
                let attacker = attackers[a];
                match pick(field, open_blocker(cards, attacker, pairs, alone_ok), by_reach(cards)) {
                    Some(b) => (seen.push(attacker.number), pairs.push((field[b], attacker))),
                    None => (seen.push(attacker.number), pairs),
                }
            },
            None => (seen, pairs),
        }
    }
}

/// The first two open blockers of the attacker.
pub open spec fn two_on(
    cards: Seq<Face>,
    attacker: Permanent<nat>,
    field: Seq<Permanent<nat>>,
) -> Seq<(Permanent<nat>, Permanent<nat>)> {
    match pick(field, open_blocker(cards, attacker, Seq::empty(), true), by_reach(cards)) {
        Some(b) => {
            let one = seq![(field[b], attacker)];
            match pick(field, open_blocker(cards, attacker, one, true), by_reach(cards)) {
                Some(c) => one.push((field[c], attacker)),
                None => Seq::empty(),
            }
        },
        None => Seq::empty(),
    }
}

/// The most hurtful attacker that two creatures can block.
pub open spec fn doubled(
    cards: Seq<Face>,
    attackers: Seq<Permanent<nat>>,
    field: Seq<Permanent<nat>>,
) -> Seq<(Permanent<nat>, Permanent<nat>)> {
    match pick(
        attackers,
        |p: Permanent<nat>| is_creature(cards, p) && p.combat is Attacking
            && two_on(cards, p, field).len() > 0,
        by_hurt(cards),
    ) {
        Some(a) => two_on(cards, attackers[a], field),
        None => Seq::empty(),
    }
}

/// The blocks to declare: one blocker each. A lone creature that needs a
/// companion cannot block, so they are then planned without such creatures, or
/// two of them block one attacker.
pub open spec fn block_plan(v: Sight) -> Seq<(Permanent<nat>, Permanent<nat>)> {
    let cards = v.game.cards;
    let attackers = theirs(v).battlefield;
    let field = mine(v).battlefield;
    let all = pairing(cards, attackers, field, true, attackers.len()).1;
    if all.len() == 1 && needs_company(cards, all[0].0) {
        let without = pairing(cards, attackers, field, false, attackers.len()).1;
        if without.len() > 0 {
            without
        } else {
            doubled(cards, attackers, field)
        }
    } else {
        all
    }
}

/// The first planned block not yet declared.
pub open spec fn block(v: Sight) -> Move {
    let plan = block_plan(v);
    match first(plan.len(), |i: int| plan[i].0.combat is Idle) {
        Some(i) => Move::Block(plan[i].0.number, plan[i].1.number),
        None => Move::Done,
    }
}

/// Complete a declaration with a second participant if a lone creature needs one.
pub open spec fn paired(v: Sight, proposed: Move) -> Move {
    let field = mine(v).battlefield;
    let attackers = v.game.player(v.game.active).battlefield;
    let n = match proposed {
        Move::Attack(n) | Move::Block(n, _) => Some(n),
        _ => None,
    };
    if let Some(number) = n {
        let i = find(field, number);
        if i < field.len() && supported(v.game, field, i) { proposed } else { Move::Done }
    } else if let Some(i) = first(field.len(), |i: int| !(field[i].combat is Idle)) {
        if solo(v.game.cards, field, i) {
            match first(field.len(), |j: int| j != i && can_join(v.game, field[j])) {
                Some(j) => if v.game.phase is DeclareAttackers {
                    Move::Attack(field[j].number)
                } else {
                    let holds = |k: int| can_intercept(v.game.cards, field[j], attackers[k]);
                    match first(attackers.len(), holds) {
                        Some(k) => Move::Block(field[j].number, attackers[k].number),
                        None => Move::Done,
                    }
                },
                None => Move::Done,
            }
        } else {
            Move::Done
        }
    } else {
        Move::Done
    }
}

/// Prefer lethal assignments, then send any excess to the player.
pub open spec fn assign(v: Sight) -> Move {
    let field = theirs(v).battlefield;
    match first(field.len(), |i: int| needs_point(v.game, field[i])) {
        Some(i) => Move::Assign(field[i].number),
        None => Move::Done,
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

/// An untapped copy of the shared legend, and among those the one that entered
/// last.
pub open spec fn kept_legend(v: Sight) -> Move {
    let field = mine(v).battlefield;
    match least(
        Seq::new(
            field.len(),
            |i: int|
                if shares(v.game.cards, field, i) {
                    Some(seq![if field[i].tapped { 1int } else { 0 }, -(field[i].number as int)])
                } else {
                    None
                },
        ),
    ) {
        Some(i) => Move::Keep(field[i].number),
        None => Move::Pass,
    }
}

/// The program's strategy, holding back the cost `held`.
pub open spec fn choice(held: ManaCost, v: Sight) -> Move {
    match v.game.priority {
        Some(_) => if choosing(v.game) {
            kept_legend(v)
        } else {
            with_priority(held, v)
        },
        None => match v.game.phase {
            Phase::DeclareAttackers => paired(v, attack(v)),
            Phase::DeclareBlockers => paired(v, block(v)),
            Phase::EarlyDamage | Phase::CombatDamage => assign(v),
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
