//! What is claimed, apart from why it holds (`proofs.rs`). Each statement is
//! named for its guarantee or clause.

#![allow(non_snake_case)]

#[cfg(verus_only)]
use crate::cards::*;
#[cfg(verus_only)]
use crate::deck::*;
#[cfg(verus_only)]
use crate::events::*;
#[cfg(verus_only)]
use crate::game::Magic;
#[cfg(verus_only)]
use crate::rules::*;
#[cfg(verus_only)]
use crate::strategy::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::*;
#[cfg(verus_only)]
use turn_game::Side;
#[cfg(verus_only)]
use turn_game::spec::*;
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::set_lib::*;

verus! {

// ---- Shuffles. ----
// A list in memory has at most `u64::MAX` cards, which the shuffle's statements
// therefore suppose.

/// SHUFFLE-1: a shuffle lists exactly the cards it was given, each as often.
pub open spec fn SHUFFLE_1<C>() -> bool {
    forall|cards: Seq<C>, seed: u64, stream: u64|
        cards.len() <= u64::MAX ==> (#[trigger] shuffled(cards, seed, stream)).to_multiset()
            == cards.to_multiset()
}

/// Draws for a whole shuffle of `n` positions, the `i`th under `n - i`.
pub open spec fn whole(d: Seq<nat>, n: nat) -> bool {
    d.len() == n && draws_fit(d, n)
}

/// SHUFFLE-3: given uniform draws, every ordering of positions is equally
/// likely. First: each of the `n!` orderings comes from exactly one sequence of
/// draws.
pub open spec fn SHUFFLE_3_DRAWS() -> bool {
    &&& forall|n: nat, d: Seq<nat>, e: Seq<nat>|
        whole(d, n) && whole(e, n) && #[trigger] swapped(positions(n), d) == #[trigger] swapped(
            positions(n),
            e,
        ) ==> d == e
    &&& forall|n: nat, order: Seq<int>|
        #![trigger positions(n), order.to_multiset()]
        order.to_multiset() == positions(n).to_multiset() ==> exists|d: Seq<nat>|
            #![trigger swapped(positions(n), d)]
            whole(d, n) && swapped(positions(n), d) == order
}

/// SHUFFLE-3, second: `below` is unbiased. The words it accepts divide evenly
/// among the numbers under the bound.
pub open spec fn SHUFFLE_3_BELOW() -> bool {
    forall|bound: u64, r: int|
        #![trigger accepted(bound, r)]
        0 <= r < bound ==> accepted(bound, r).len() == words() / (bound as int)
}

/// The words `below(bound)` accepts and turns into `r`.
pub open spec fn accepted(bound: u64, r: int) -> Set<int> {
    set_int_range(rejected(bound) as int, words()).filter(|w: int| w % (bound as int) == r)
}

/// SHUFFLE-4: which positions move depends only on the seed, the stream and the
/// number of cards. Card `k` of the result is the card that was at the position
/// that lands at `k` when the positions themselves are shuffled.
pub open spec fn SHUFFLE_4<C>() -> bool {
    forall|cards: Seq<C>, seed: u64, stream: u64, k: int|
        0 <= k < cards.len() <= u64::MAX ==> {
            let from = #[trigger] shuffled(positions(cards.len()), seed, stream)[k];
            &&& 0 <= from < cards.len()
            &&& shuffled(cards, seed, stream).len() == cards.len()
            &&& shuffled(cards, seed, stream)[k] == cards[from]
        }
}

// ---- The card file. ----

/// Whether `y` holds `x`'s items in some order, each related to its own.
pub open spec fn shuffled_items<A>(x: Seq<A>, y: Seq<A>, alike: spec_fn(A, A) -> bool) -> bool {
    exists|place: Seq<int>| #[trigger] pairs(place, x, y, alike)
}

/// `place` pairs each item of `x` with one of `y`, each once.
pub open spec fn pairs<A>(
    place: Seq<int>,
    x: Seq<A>,
    y: Seq<A>,
    alike: spec_fn(A, A) -> bool,
) -> bool {
    &&& place.len() == x.len() == y.len()
    &&& place.no_duplicates()
    &&& forall|i: int|
        0 <= i < x.len() ==> 0 <= #[trigger] place[i] < y.len() && alike(x[i], y[place[i]])
}

/// Entries of one key with related values.
pub open spec fn by_key(alike: spec_fn(Seq<char>, Toml, Toml) -> bool) -> spec_fn(
    (Seq<char>, Toml),
    (Seq<char>, Toml),
) -> bool {
    |a: (Seq<char>, Toml), b: (Seq<char>, Toml)| a.0 == b.0 && alike(a.0, a.1, b.1)
}

/// Two tables with the same keys in any order, the value of each key related by
/// `alike`, given the key.
pub open spec fn same_table(
    x: Toml,
    y: Toml,
    alike: spec_fn(Seq<char>, Toml, Toml) -> bool,
) -> bool {
    match (x, y) {
        (Toml::Table(x), Toml::Table(y)) => shuffled_items(x, y, by_key(alike)),
        _ => x == y,
    }
}

/// Two lists with related items in any order.
pub open spec fn any_order(x: Toml, y: Toml, alike: spec_fn(Toml, Toml) -> bool) -> bool {
    match (x, y) {
        (Toml::List(x), Toml::List(y)) => shuffled_items(x, y, alike),
        _ => x == y,
    }
}

/// Two lists with related items in the same order.
pub open spec fn in_step(x: Toml, y: Toml, alike: spec_fn(Toml, Toml) -> bool) -> bool {
    match (x, y) {
        (Toml::List(x), Toml::List(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> alike(#[trigger] x[i], y[i]),
        _ => x == y,
    }
}

pub open spec fn equal_values() -> spec_fn(Seq<char>, Toml, Toml) -> bool {
    |key: Seq<char>, a: Toml, b: Toml| a == b
}

/// A cost item, or an effect, with its keys in any order.
pub open spec fn keys_moved() -> spec_fn(Toml, Toml) -> bool {
    |x: Toml, y: Toml| same_table(x, y, equal_values())
}

/// How the values of an ability's keys may differ.
pub open spec fn in_ability() -> spec_fn(Seq<char>, Toml, Toml) -> bool {
    |key: Seq<char>, a: Toml, b: Toml|
        if key == "cost"@ {
            any_order(a, b, keys_moved())
        } else if key == "effect"@ {
            in_step(a, b, keys_moved())
        } else {
            a == b
        }
}

/// An ability with its keys and its cost's items in any order.
pub open spec fn ability_moved() -> spec_fn(Toml, Toml) -> bool {
    |x: Toml, y: Toml| same_table(x, y, in_ability())
}

/// How the values of a card's keys may differ.
pub open spec fn in_card() -> spec_fn(Seq<char>, Toml, Toml) -> bool {
    |key: Seq<char>, a: Toml, b: Toml|
        if key == "ability"@ {
            any_order(a, b, ability_moved())
        } else if key == "effect"@ {
            in_step(a, b, keys_moved())
        } else {
            a == b
        }
}

/// A card with its keys and its abilities in any order.
pub open spec fn card_moved() -> spec_fn(Toml, Toml) -> bool {
    |x: Toml, y: Toml| same_table(x, y, in_card())
}

/// How the value of a file's key may differ.
pub open spec fn in_file() -> spec_fn(Seq<char>, Toml, Toml) -> bool {
    |key: Seq<char>, a: Toml, b: Toml|
        if key == "card"@ {
            any_order(a, b, card_moved())
        } else {
            a == b
        }
}

/// A card file with its keys and its cards in any order.
pub open spec fn file_moved(x: Toml, y: Toml) -> bool {
    same_table(x, y, in_file())
}

/// CARDS-1.1: a card file that is accepted gives cards with non-empty names, no
/// two alike.
pub open spec fn CARDS_1_1() -> bool {
    forall|doc: Toml|
        #[trigger] catalog(doc) matches Some(cards) ==> {
            &&& forall|c: int| 0 <= c < cards.len() ==> (#[trigger] cards[c]).name.len() > 0
            &&& forall|c: int, d: int|
                0 <= c < d < cards.len() ==> (#[trigger] cards[c]).name != (#[trigger] cards[d]).name
        }
}

/// CARDS-2.1: reordering a card file's cards, a card's abilities, a cost's items
/// or any keys changes nothing: the same cards in the same order, or a refusal.
pub open spec fn CARDS_2_1() -> bool {
    forall|x: Toml, y: Toml| #[trigger] file_moved(x, y) ==> catalog(x) == catalog(y)
}

/// CARDS-3.1: reordering colour letters changes nothing read from them: a cost,
/// after its number, the mana an effect adds, or a card's colors.
pub open spec fn CARDS_3_1() -> bool {
    forall|number: Seq<char>, x: Seq<char>, y: Seq<char>|
        #![trigger number + x, number + y]
        number.all(|c: char| is_digit(c)) && x.all(|c: char| is_letter(c))
            && x.to_multiset() == y.to_multiset() ==> {
            &&& cost_of(number + x) == cost_of(number + y)
            &&& colours(x) == colours(y)
            &&& counted(x) == counted(y)
            &&& x.len() == y.len()
        }
}

// ---- Decks and draws. ----

/// DECK-1.1: a draw takes one copy of the card drawn from the drawer's library;
/// every other card keeps its count.
pub open spec fn DECK_1_1() -> bool {
    forall|p: Player, card: nat|
        p.library.len() > 0 ==> #[trigger] draw(p).library.to_multiset().count(card) + if card
            == p.library[0] {
            1nat
        } else {
            0
        } == p.library.to_multiset().count(card)
}

/// DECK-1.2: the card drawn joins the drawer's hand, and the draw changes
/// nothing else.
pub open spec fn DECK_1_2() -> bool {
    forall|p: Player|
        p.library.len() > 0 ==> {
            let after = #[trigger] draw(p);
            &&& after.hand == p.hand.push(HandCard::Known(p.library[0]))
            &&& after == Player { hand: after.hand, library: after.library, ..p }
        }
}

/// Whether `p` holds, in hand and library together, each card as often as its
/// deck says.
pub open spec fn whole_deck(p: Player) -> bool {
    forall|card: nat|
        card < p.deck.len() ==> #[trigger] copies_in(p.hand, card) + p.library.to_multiset().count(
            card,
        ) == p.deck[card as int]
}

/// The first seven cards (or the whole shorter deck) are known and the rest
/// stay in the order given by this player's stream.
pub open spec fn exact_deal(p: Player, seed: u64, stream: u64) -> bool {
    let order = shuffled(card_order(p.deck), seed, stream);
    let count = if order.len() < 7 { order.len() } else { 7 };
    &&& p.hand == order.take(count as int).map_values(|card: nat| HandCard::Known(card))
    &&& p.library == order.skip(count as int)
}

/// DECK-2.1: at the deal, each player's hand and library together hold each card
/// as often as their deck.
pub open spec fn DECK_2_1() -> bool {
    forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        total(a) <= MOST_CARDS && total(b) <= MOST_CARDS ==> {
            let s = #[trigger] opening(cards, a, b, seed, g);
            &&& s.turn == 1 && s.active == if g % 2 == 0 { Side::A } else { Side::B }
            &&& exact_deal(s.a, seed, (2 * g) as u64)
            &&& exact_deal(s.b, seed, (2 * g + 1) as u64)
            &&& whole_deck(s.a) && whole_deck(s.b)
            &&& s.a.deck == a && s.b.deck == b
        }
}

/// Whether an object on the stack is a spell of this card and player.
pub open spec fn spell_by(side: Side, card: nat) -> spec_fn(StackItem<nat>) -> bool {
    |x: StackItem<nat>| x.ability is None && x.controller == side && x.card == card
}

/// The spells of `side` on the stack that are of this card.
pub open spec fn spells(stack: Seq<StackItem<nat>>, side: Side, card: nat) -> nat {
    stack.filter(spell_by(side, card)).len()
}

/// How many of a card `side` has: in the library, the hand, on the stack as
/// spells, on the battlefield and in the graveyard.
pub open spec fn owned(s: State, side: Side, card: nat) -> nat {
    let p = s.player(side);
    copies_in(p.hand, card) + p.library.to_multiset().count(card) + spells(s.stack, side, card)
        + p.battlefield.map_values(|x: Permanent<nat>| x.card).to_multiset().count(card)
        + p.graveyard.to_multiset().count(card)
}

/// Each player has each card as often as their deck says.
pub open spec fn all_owned(s: State) -> bool {
    forall|side: Side, card: nat|
        card < s.player(side).deck.len() ==> #[trigger] owned(s, side, card) == s.player(
            side,
        ).deck[card as int]
}

/// DECK-3.1: in every state reached from the deal, each player's library, hand,
/// spells on the stack, permanents and graveyard together hold each card as often
/// as their deck: at the deal, and after every move from a state where they do.
pub open spec fn DECK_3_1() -> bool {
    &&& forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        total(a) <= MOST_CARDS && total(b) <= MOST_CARDS ==> all_owned(
            #[trigger] opening(cards, a, b, seed, g),
        )
    &&& forall|s: State, m: Move|
        playable(s) && all_owned(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t)
            ==> all_owned(t) && t.a.deck == s.a.deck && t.b.deck == s.b.deck)
}

// ---- Turns. ----

/// Whether the move ends a turn's cleanup: the second pass of the end step, or
/// the last discard, with the hand then small enough.
pub open spec fn ends_turn(s: State, m: Move) -> bool {
    ||| m is Pass && s.passed && s.stack.len() == 0 && s.phase is End && s.player(
        s.active,
    ).hand.len() <= HAND_LIMIT
    ||| m is Discard && s.player(s.active).hand.len() <= HAND_LIMIT + 1
}

/// GAME-1.1: after a turn that does not end the game, the other player is the
/// one whose turn it is; within a turn that stays.
pub open spec fn GAME_1_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.active
            == if ends_turn(s, m) {
            s.active.spec_other()
        } else {
            s.active
        })
}

/// Both players have passed once with the stack empty: the next pass ends the
/// step.
pub open spec fn last_pass(s: State) -> bool {
    s.priority is Some && s.passed && s.stack.len() == 0
}

/// GAME-1.2: no turn after the first is a first turn: each that begins has a
/// number above one, and its upkeep is followed by a draw or a loss.
pub open spec fn GAME_1_2() -> bool {
    &&& forall|s: State, m: Move|
        playable(s) && legal(s, m) && ends_turn(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(
            t,
        ) && t.turn > 1 && t.phase is Upkeep)
    &&& forall|s: State|
        playable(s) && s.turn > 1 && s.phase is Upkeep && last_pass(s) ==> (#[trigger] apply(
            s,
            Move::Pass,
        ) matches Step::Next(t) ==> t.player(s.active).library.len() + 1 == s.player(
            s.active,
        ).library.len())
}

/// GAME-1.3: the first turn takes no card from a library: a game starts in the
/// first turn with each library as dealt, and no move of that turn takes a card.
pub open spec fn GAME_1_3() -> bool {
    &&& forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        {
            let s = #[trigger] opening(cards, a, b, seed, g);
            &&& s.turn == 1 && s.phase is Upkeep
            &&& s.a == deal(a, shuffled(card_order(a), seed, (2 * g) as u64))
            &&& s.b == deal(b, shuffled(card_order(b), seed, (2 * g + 1) as u64))
        }
    &&& forall|s: State, m: Move|
        playable(s) && s.turn == 1 && legal(s, m) && !ends_turn(s, m) ==> (#[trigger] apply(
            s,
            m,
        ) matches Step::Next(t) ==> t.a.library == s.a.library && t.b.library == s.b.library)
}

/// GAME-1.4: every later turn takes the front card of its player's library.
pub open spec fn GAME_1_4() -> bool {
    forall|s: State|
        playable(s) && s.turn > 1 && s.phase is Upkeep && last_pass(s) && s.player(
            s.active,
        ).library.len() > 0 ==> (#[trigger] apply(s, Move::Pass) matches Step::Next(t) && {
            let before = s.player(s.active);
            let after = t.player(s.active);
            &&& after.hand == before.hand.push(HandCard::Known(before.library[0]))
            &&& after.library == before.library.drop_first()
            &&& t.player(s.active.spec_other()).library == s.player(s.active.spec_other()).library
        })
}

/// GAME-2.1: a turn after the first, with an empty library, is won by the
/// opponent.
pub open spec fn GAME_2_1() -> bool {
    forall|s: State|
        s.turn > 1 && s.phase is Upkeep && last_pass(s) && s.player(s.active).library.len() == 0
            ==> #[trigger] apply(s, Move::Pass) == Step::<State>::Won(s.active.spec_other())
}

/// The winner the program reports for a game at `s`.
pub open spec fn reported(s: State) -> Side {
    let player = Greedy::holding_nothing();
    winner::<Magic, Greedy, Greedy>(s, player, player)
}

/// GAME-3.1: playing on from any state play can come to reaches a winner, the one
/// the program reports; a card file's games start in such a state.
pub open spec fn GAME_3_1() -> bool {
    &&& forall|s: State|
        playable(s) ==> reaches::<Magic, Greedy, Greedy>(
            s,
            Greedy::holding_nothing(),
            Greedy::holding_nothing(),
            #[trigger] reported(s),
        )
    &&& forall|doc: Toml, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        catalog(doc) matches Some(cards) && a.len() == cards.len() && b.len() == cards.len()
            && total(a) <= MOST_CARDS && total(b) <= MOST_CARDS ==> playable(
            #[trigger] opening(catalog(doc)->0, a, b, seed, g),
        )
}

/// GAME-3.2: no state and libraries lead to two different winners, whatever the
/// strategies, which are fixed.
pub open spec fn GAME_3_2<A: Strategy<Magic>, B: Strategy<Magic>>() -> bool {
    forall|s: State, a: A, b: B, x: Side, y: Side|
        playable(s) && #[trigger] reaches::<Magic, A, B>(s, a, b, x) && #[trigger] reaches::<
            Magic,
            A,
            B,
        >(s, a, b, y) ==> x == y
}

// ---- Turn games, and this one. ----

/// The first move of the game played out from `s` applies a legal move of it.
pub open spec fn steps_legally<G: Game, A: Strategy<G>, B: Strategy<G>>(
    s: G::Model,
    a: A,
    b: B,
) -> bool {
    exists|m: <G::Move as View>::V|
        G::legal(s, m) && played::<G, A, B>(Step::Next(s), a, b, 1) == #[trigger] G::after(s, m)
}

/// PLAY-1.1: each step of a game applies a legal move of its state.
pub open spec fn PLAY_1_1<G: Game, A: Strategy<G>, B: Strategy<G>>() -> bool {
    forall|s: G::Model, a: A, b: B| G::inv(s) ==> #[trigger] steps_legally::<G, A, B>(s, a, b)
}

/// PLAY-2.1: in this game, every legal move that does not end it lowers the
/// count, and leaves a state play can come to.
pub open spec fn PLAY_2_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> lower(
            count(t),
            count(s),
        ) && playable(t))
}

/// PLAY-2.2: making the chosen moves reaches a winner, the one reported.
pub open spec fn PLAY_2_2<A: Strategy<Magic>, B: Strategy<Magic>>() -> bool {
    forall|s: State, a: A, b: B|
        playable(s) ==> reaches::<Magic, A, B>(s, a, b, #[trigger] winner::<Magic, A, B>(s, a, b))
}

/// `s` with the mover's library `mine`, and the opponent with the library
/// `theirs`, holding `hand`.
pub open spec fn unseen(
    s: State,
    mine: Seq<nat>,
    theirs: Seq<nat>,
    hand: Seq<HandCard<nat>>,
) -> State {
    let me = s.actor();
    s.with(me, Player { library: mine, ..s.player(me) }).with(
        me.spec_other(),
        Player { library: theirs, hand, ..s.player(me.spec_other()) },
    )
}

/// PLAY-3.1: what a player sees, and may do, does not change when either library
/// is reordered or the opponent holds as many other cards.
pub open spec fn PLAY_3_1() -> bool {
    forall|s: State, mine: Seq<nat>, theirs: Seq<nat>, hand: Seq<HandCard<nat>>|
        mine.to_multiset() == s.player(s.actor()).library.to_multiset() && theirs.to_multiset()
            == s.player(s.actor().spec_other()).library.to_multiset() && hand.len() == s.player(
            s.actor().spec_other(),
        ).hand.len() ==> {
            let t = #[trigger] unseen(s, mine, theirs, hand);
            &&& view(t) == view(s)
            &&& forall|m: Move| #[trigger] legal(t, m) == legal(s, m)
        }
}

/// Whether two states agree on what the player to move knows: everything but the
/// opponent's deck, which cards they hold, and the order of either library.
pub open spec fn agree(s: State, t: State) -> bool {
    let me = s.actor();
    let (mine, theirs) = (s.player(me), s.player(me.spec_other()));
    let (other_mine, other_theirs) = (t.player(me), t.player(me.spec_other()));
    &&& s == State { a: s.a, b: s.b, ..t }
    &&& mine == Player { library: mine.library, ..other_mine }
    &&& mine.library.len() == other_mine.library.len()
    &&& theirs == Player {
        deck: theirs.deck,
        hand: theirs.hand,
        library: theirs.library,
        ..other_theirs
    }
    &&& theirs.hand.len() == other_theirs.hand.len()
    &&& theirs.library.len() == other_theirs.library.len()
}

/// PLAY-3.2: two games that agree on what a player knows give the same choice.
pub open spec fn PLAY_3_2() -> bool {
    forall|held: ManaCost, s: State, t: State| #[trigger]
        agree(s, t) ==> #[trigger] choice(held, view(s)) == choice(held, view(t))
}

// ---- Mana. ----

/// MANA-1.1: a legal cast spends from the pool as much mana as the cost's total.
pub open spec fn MANA_1_1() -> bool {
    forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) ==> (#[trigger] effect_of_move(
            s,
            Move::Cast(card, spend, target),
        ) matches Step::Next(t) && mana_total(t.player(s.actor()).pool)
            + cast_price(s, card as int, target).total() == mana_total(s.player(s.actor()).pool))
}

/// MANA-1.2: each colour letter of the cost is paid with its own mana of that
/// colour from the pool.
pub open spec fn MANA_1_2() -> bool {
    forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) ==> (#[trigger] effect_of_move(
            s,
            Move::Cast(card, spend, target),
        ) matches Step::Next(t) && forall|k: int|
            0 <= k < 5 ==> s.cards[card as int].cost.pips.at(k) + #[trigger] t.player(
                s.actor(),
            ).pool.at(k) <= s.player(s.actor()).pool.at(k))
}

/// MANA-2.1: the mana a cast does not spend stays in the pool, and a cast taps
/// nothing.
pub open spec fn MANA_2_1() -> bool {
    forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        legal(s, Move::Cast(card, spend, target)) ==> (#[trigger] effect_of_move(
            s,
            Move::Cast(card, spend, target),
        ) matches Step::Next(t) && (forall|k: int|
            0 <= k < 5 ==> #[trigger] t.player(s.actor()).pool.at(k) + spend.at(k) == s.player(
                s.actor(),
            ).pool.at(k)) && t.a.battlefield == s.a.battlefield && t.b.battlefield
            == s.b.battlefield)
}

/// MANA-3.1: the pool is empty after a step or phase ends.
pub open spec fn MANA_3_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> (t.phase != s.phase
            ==> t.a.pool == no_mana() && t.b.pool == no_mana()))
}

/// A player after using an ability: the mana spent, any mana added, and the
/// source at `i` tapped or sacrificed as the cost says.
pub open spec fn after_using(
    p: Player,
    used: Ability,
    i: int,
    spend: Five<nat>,
) -> Player {
    let gone = used.cost.contains(Part::Sacrifice);
    Player {
        pool: five(
            |k: int|
                (p.pool.at(k) - spend.at(k) + if mana_only(used.effects) {
                    added(used.effects).at(k) as int
                } else {
                    0
                }) as nat,
        ),
        battlefield: if gone {
            p.battlefield.remove(i)
        } else if used.cost.contains(Part::Tap) {
            p.battlefield.update(i, Permanent { tapped: true, ..p.battlefield[i] })
        } else {
            p.battlefield
        },
        graveyard: if gone {
            p.graveyard.push(p.battlefield[i].card)
        } else {
            p.graveyard
        },
        ..p
    }
}

/// MANA-4.1: an ability is legal only when every part of its cost can be paid;
/// activating it pays exactly those parts and, for a mana ability, adds its
/// mana, changing nothing else; another goes on the stack. No other move adds
/// mana, but for the pass that resolves a spell or ability that adds some, which
/// adds it to its controller's pool unless its target has become illegal.
pub open spec fn MANA_4_1() -> bool {
    &&& forall|s: State, number: nat, ability: nat, spend: Five<nat>, target: Option<Target<nat>>|
        playable(s) && chooser(s) is None && #[trigger] legal(
            s,
            Move::Activate(number, ability, spend, target),
        ) ==> {
            let side = s.actor();
            let me = s.player(side);
            let i = find(me.battlefield, number);
            let card = me.battlefield[i].card;
            let used = s.cards[card as int].abilities[ability as int];
            &&& on_field(me.battlefield, number)
            &&& pays_mana(me.pool, spend, mana_in(used.cost))
            &&& used.cost.contains(Part::Tap) ==> !me.battlefield[i].tapped
            &&& apply(s, Move::Activate(number, ability, spend, target)) matches Step::Next(t)
            &&& t == State {
                passed: false,
                stack: if mana_only(used.effects) {
                    s.stack
                } else {
                    s.stack.push(
                        StackItem { controller: side, card, ability: Some(ability), source: number, target },
                    )
                },
                ..s
            }.with(side, after_using(me, used, i, spend))
        }
    &&& forall|s: State, m: Move, side: Side, k: int|
        #![trigger apply(s, m), s.player(side).pool.at(k)]
        playable(s) && legal(s, m) && !(m is Activate) && !resolves_mana(s, m) && 0 <= k < 5 ==> (
        apply(s, m) matches Step::Next(t) ==> t.player(side).pool.at(k) <= s.player(side).pool.at(
            k,
        ))
    &&& forall|s: State, side: Side, k: int|
        #![trigger apply(s, Move::Pass), s.player(side).pool.at(k)]
        playable(s) && legal(s, Move::Pass) && resolves_mana(s, Move::Pass) && 0 <= k < 5
            // Always true. It shows the verifier the pool it has to speak of even
            // when the step moves on and empties it.
            && s.player(side).pool.at(k) >= 0 ==> (apply(
            s,
            Move::Pass,
        ) matches Step::Next(t) ==> t.player(side).pool.at(k) == if t.phase != s.phase {
            0
        } else if side == s.stack.last().controller && (mana_only(
            effects_of_item(s.cards, s.stack.last()),
        ) || has_legal_target(s, s.stack.last())) {
            s.player(side).pool.at(k) + added(effects_of_item(s.cards, s.stack.last())).at(k)
        } else {
            s.player(side).pool.at(k)
        })
}

/// Whether the move is the pass on which something that adds mana resolves.
pub open spec fn resolves_mana(s: State, m: Move) -> bool {
    &&& m is Pass
    &&& s.passed
    &&& s.stack.len() > 0
    &&& !creature_spell(s.cards, s.stack.last())
    &&& exists|j: int|
        0 <= j < effects_of_item(s.cards, s.stack.last()).len() && #[trigger] effects_of_item(
            s.cards,
            s.stack.last(),
        )[j] is AddMana
}

/// What the move towards the first creature of a plan leaves, once a creature
/// spell it casts has resolved: the opponent passes, and the caster after.
pub open spec fn resolved(s: State, m: Move) -> Step<State> {
    match apply(s, m) {
        Step::Next(t) => if m is Cast {
            match apply(t, Move::Pass) {
                Step::Next(u) => apply(u, Move::Pass),
                Step::Won(side) => Step::Won(side),
            }
        } else {
            Step::Next(t)
        },
        Step::Won(side) => Step::Won(side),
    }
}

/// The creatures cast by following the strategy's creature step from `s` until it
/// has no move, each creature spell resolving before the next.
pub open spec fn cast_by(held: ManaCost, s: State) -> Seq<nat>
    decreases count(s).0, count(s).1,
{
    match creatures(held, view(s)) {
        None => Seq::empty(),
        Some(m) => match resolved(s, m) {
            Step::Next(t) => if lower(count(t), count(s)) {
                let now = match m {
                    Move::Cast(card, _, _) => seq![card],
                    _ => Seq::empty(),
                };
                now + cast_by(held, t)
            } else {
                Seq::empty()
            },
            Step::Won(_) => Seq::empty(),
        },
    }
}

/// MANA-1.3: from an empty pool, every creature the strategy chooses is cast, in
/// the order chosen. (It chooses them in the second main phase with the stack
/// empty.)
pub open spec fn MANA_1_3() -> bool {
    forall|held: ManaCost, s: State|
        playable(s) && chooser(s) is None && s.priority == Some(s.active) && s.phase is SecondMain
            && s.stack.len() == 0 && s.player(s.active).pool == no_mana() ==> #[trigger] cast_by(
            held,
            s,
        ) == walk(held, view(s), candidates(view(s)), Seq::empty())
}

// ---- What a turn may do. ----

/// TURN-1.1: the end of a cleanup, when the game goes on, raises the turn number
/// by one; no move that does not end it changes it.
pub open spec fn TURN_1_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.turn
            == s.turn + if ends_turn(s, m) {
            1nat
        } else {
            0
        })
}

/// TURN-3.1: playing a card adds no card to a hand. Nor does anything but a
/// pass.
pub open spec fn TURN_3_1() -> bool {
    forall|s: State, m: Move, side: Side|
        #![trigger apply(s, m), s.player(side)]
        legal(s, m) && !(m is Pass) ==> (apply(s, m) matches Step::Next(t) ==> t.player(
            side,
        ).hand.to_multiset().subset_of(s.player(side).hand.to_multiset()))
}

/// TURN-4.1: a land play is legal only while fewer lands have been played this
/// turn than the player's allowance, and each counts.
pub open spec fn TURN_4_1() -> bool {
    forall|s: State, card: nat|
        #[trigger] legal(s, Move::PlayLand(card)) ==> s.player(s.actor()).lands_played < s.player(
            s.actor(),
        ).land_allowance && (effect_of_move(s, Move::PlayLand(card)) matches Step::Next(t)
            && t.player(s.actor()).lands_played == s.player(s.actor()).lands_played + 1
            && t.player(s.actor()).land_allowance == s.player(s.actor()).land_allowance)
}

/// The mover has fewer cards in hand.
pub open spec fn played_a_card(s: State, t: State) -> bool {
    t.player(s.actor()).hand.len() + 1 == s.player(s.actor()).hand.len()
}

/// An untapped permanent of the mover is tapped, or one is sacrificed.
pub open spec fn used_a_permanent(s: State, t: State) -> bool {
    let before = s.player(s.actor()).battlefield;
    let after = t.player(s.actor()).battlefield;
    ||| exists|i: int|
        0 <= i < before.len() && !(#[trigger] before[i]).tapped && i < after.len()
            && after[i].tapped
    ||| after.len() + 1 == before.len()
}

/// Count the point before simultaneous damage clears first-strike assignments.
pub open spec fn gave_a_point(s: State, m: Move, t: State) -> bool {
    m matches Move::Assign(blocker) && {
        let side = s.actor().spec_other();
        let divided = on_creature(s, blocker, assign_one());
        let count = |p: Permanent<nat>| assigned(p);
        &&& total(divided.player(side).battlefield.map_values(count)) ==
            total(s.player(side).battlefield.map_values(count)) + 1
        &&& t == damage_step(divided)
    }
}

/// A creature of the mover that blocked nothing now blocks.
pub open spec fn made_a_block(s: State, t: State) -> bool {
    let before = s.player(s.actor()).battlefield;
    let after = t.player(s.actor()).battlefield;
    exists|i: int|
        0 <= i < before.len() && !((#[trigger] before[i]).combat is Blocking) && i < after.len()
            && after[i].combat is Blocking
}

/// A previously idle creature has been declared as an attacker.
pub open spec fn made_an_attack(s: State, t: State) -> bool {
    let before = s.player(s.actor()).battlefield;
    let after = t.player(s.actor()).battlefield;
    exists|i: int|
        0 <= i < before.len() && (#[trigger] before[i]).combat is Idle && i < after.len()
            && after[i].combat is Attacking
}

/// TURN-5.1: with cards from a card file, every move but a pass, done or the
/// choice of a legend takes a card from a hand, taps or sacrifices a permanent,
/// gives a point of damage or declares an attacker or blocker.
pub open spec fn TURN_5_1() -> bool {
    &&& forall|doc: Toml, s: State, m: Move|
        #![trigger catalog(doc), legal(s, m)]
        catalog(doc) == Some(s.cards) && playable(s) && legal(s, m) && !(m is Pass) && !(m is Done)
            && !(m is Keep) ==> (effect_of_move(s, m) matches Step::Next(t) && (played_a_card(s, t)
            || used_a_permanent(s, t) || gave_a_point(s, m, t) || made_a_block(s, t) || made_an_attack(s, t)))
    // Keeping a legend removes another.
    &&& forall|s: State, n: nat|
        #![trigger legal(s, Move::Keep(n))]
        numbered(s) && legal(s, Move::Keep(n)) ==> (effect_of_move(s, Move::Keep(n)) matches Step::Next(t)
            && t.player(s.actor()).battlefield.len() < s.player(s.actor()).battlefield.len())
}

/// TURN-6.1: a legal play is of a card the mover holds.
pub open spec fn TURN_6_1() -> bool {
    &&& forall|s: State, card: nat|
        #[trigger] legal(s, Move::PlayLand(card)) ==> copies_in(s.player(s.actor()).hand, card) > 0
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        #[trigger] legal(s, Move::Cast(card, spend, target)) ==> copies_in(
            s.player(s.actor()).hand,
            card,
        ) > 0
}

/// TURN-6.2: in a main phase of their own turn, with the stack empty, a player
/// with priority may cast a creature held exactly when the pool can pay its cost,
/// with each way of paying it.
pub open spec fn TURN_6_2() -> bool {
    forall|s: State, card: nat|
        #![trigger copies_in(s.player(s.actor()).hand, card)]
        s.priority is Some && !choosing(s) && own_main(s, s.actor()) && card < s.cards.len()
            && s.cards[card as int].kind is Creature && copies_in(s.player(s.actor()).hand, card)
            > 0 ==> {
            let cost = s.cards[card as int].cost;
            let pool = s.player(s.actor()).pool;
            &&& forall|spend: Five<nat>|
                #[trigger] legal(s, Move::Cast(card, spend, None)) <==> pays_mana(pool, spend, cost)
            &&& (exists|spend: Five<nat>| #[trigger] legal(s, Move::Cast(card, spend, None))) <==> {
                &&& cost.total() <= mana_total(pool)
                &&& forall|k: int| 0 <= k < 5 ==> #[trigger] cost.pips.at(k) <= pool.at(k)
            }
        }
}

/// Whether `next` is the step or phase after that of `s`.
pub open spec fn follows(s: State, next: Phase) -> bool {
    match s.phase {
        // Nobody moves in untap, which the end of a cleanup passes through.
        Phase::Untap => false,
        Phase::Upkeep => next is Draw,
        Phase::Draw => next is FirstMain,
        Phase::FirstMain => next is BeginCombat,
        Phase::BeginCombat => next is DeclareAttackers,
        Phase::DeclareAttackers => if s.attacked {
            next is DeclareBlockers
        } else {
            next is EndCombat
        },
        Phase::DeclareBlockers => next == next_damage(s),
        Phase::EarlyDamage => next is CombatDamage,
        Phase::CombatDamage => next is EndCombat,
        Phase::EndCombat => next is SecondMain,
        Phase::SecondMain => next is End,
        Phase::End => next is Cleanup || next is Upkeep,
        Phase::Cleanup => next is Upkeep,
    }
}

/// TURN-7.1: a turn goes through its steps and phases in order, skipping declare
/// blockers and combat damage only when nothing attacks, and no player has
/// priority in untap or cleanup. The end of a turn untaps the next player's
/// permanents. "Nothing attacks" is that no attacker was declared (508.8): a
/// declaration is remembered until the attackers step ends.
pub open spec fn TURN_7_1() -> bool {
    &&& forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> (m is Attack
            ==> t.attacked) && (s.phase is DeclareAttackers && t.phase is DeclareAttackers
            && s.attacked ==> t.attacked))
    &&& forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.phase == s.phase
            || follows(s, t.phase))
    &&& forall|s: State|
        #[trigger] playable(s) ==> !(s.phase is Untap) && (s.phase is Cleanup ==> s.priority is None)
    &&& forall|s: State, m: Move|
        playable(s) && legal(s, m) && ends_turn(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(
            t,
        ) && t.player(t.active).lands_played == 0 && forall|i: int|
            0 <= i < t.player(t.active).battlefield.len() ==> !(
            #[trigger] t.player(t.active).battlefield[i]).tapped && t.player(
                t.active,
            ).battlefield[i].since_turn_began)
    // A declaration alone decides, whatever is left on the battlefield.
    &&& forall|s: State|
        s.phase is DeclareAttackers && s.attacked ==> #[trigger] follows(s, Phase::DeclareBlockers)
            && !follows(s, Phase::EndCombat)
}

/// TURN-7.2: lands are played and creatures cast only in a main phase of their
/// player's turn with the stack empty.
pub open spec fn TURN_7_2() -> bool {
    &&& forall|s: State, card: nat|
        #[trigger] legal(s, Move::PlayLand(card)) ==> own_main(s, s.actor())
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        #[trigger] legal(s, Move::Cast(card, spend, target)) && s.cards[card as int].kind is Creature
            ==> own_main(s, s.actor())
}

/// TURN-7.3: a creature attacks only if it is untapped and its player has had it
/// since the turn began, and each such creature may be declared.
pub open spec fn TURN_7_3() -> bool {
    &&& forall|s: State, number: nat|
        #[trigger] legal(s, Move::Attack(number)) ==> {
            let field = s.player(s.actor()).battlefield;
            let p = field[find(field, number)];
            &&& on_field(field, number)
            &&& is_creature(s.cards, p) && !p.tapped && p.since_turn_began
        }
    &&& forall|s: State, number: nat| {
        let field = s.player(s.actor()).battlefield;
        let p = field[find(field, number)];
        &&& s.priority is None && s.phase is DeclareAttackers && on_field(field, number)
        &&& is_creature(s.cards, p) && !s.cards[p.card as int].keywords.defender
        &&& !p.tapped && p.since_turn_began && p.combat is Idle
        &&& supported(s, field, find(field, number))
    } ==> #[trigger] legal(s, Move::Attack(number))
}

/// KEY-1.11: a dependent creature needs a partner available to start,
/// and a lone declaration must continue while it has a legal partner.
pub open spec fn KEY_1_11() -> bool {
    KEY_1_11_partnered() && KEY_1_11_attacker() && KEY_1_11_blocker()
}

/// No move leaves a creature that needs a companion attacking or blocking alone.
pub open spec fn KEY_1_11_partnered() -> bool {
    &&& forall|s: State, m: Move| #[trigger] legal(s, m) ==> {
            let field = s.player(s.actor()).battlefield;
            match m {
                Move::Attack(n) | Move::Block(n, _) => {
                    let i = find(field, n);
                    s.cards[field[i].card as int].keywords.needs_companion ==>
                        in_combat(field, i) || partner_available(s, field, i)
                },
                Move::Done => s.phase is DeclareAttackers || s.phase is DeclareBlockers ==>
                    declaration_complete(s, field),
                _ => true,
            }
        }
    // A declaration begun by a creature that needs a companion cannot end with it alone.
    &&& forall|s: State, n: nat|
        #![trigger legal(s, Move::Attack(n))]
        legal(s, Move::Attack(n)) && numbered(s) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion && !in_combat(field, i)
        } ==> (effect_of_move(s, Move::Attack(n)) matches Step::Next(t) && !legal(t, Move::Done))
    &&& forall|s: State, n: nat, a: nat|
        #![trigger legal(s, Move::Block(n, a))]
        legal(s, Move::Block(n, a)) && numbered(s) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion && !in_combat(field, i)
        } ==> (effect_of_move(s, Move::Block(n, a)) matches Step::Next(t) && !legal(t, Move::Done))
    // The partner is another creature, already in combat or able to join.
    &&& forall|s: State, n: nat|
        #![trigger legal(s, Move::Attack(n))]
        legal(s, Move::Attack(n)) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion
        } ==> {
            let field = s.player(s.actor()).battlefield;
            exists|j: int| 0 <= j < field.len() && j != find(field, n) && (!((#[trigger] field[j]).combat is Idle)
                || may_attack(s.cards, field[j]))
        }
    &&& forall|s: State, n: nat, a: nat|
        #![trigger legal(s, Move::Block(n, a))]
        legal(s, Move::Block(n, a)) && {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, n);
            s.cards[field[i].card as int].keywords.needs_companion
        } ==> {
            let field = s.player(s.actor()).battlefield;
            let attackers = s.player(s.active).battlefield;
            exists|j: int| 0 <= j < field.len() && j != find(field, n) && (!((#[trigger] field[j]).combat is Idle)
                || exists|k: int| 0 <= k < attackers.len() && (#[trigger] attackers[k]).combat is Attacking
                    && fit_to_block(s.cards, field[j], attackers[k]))
        }
}

/// With a partner to hand, a first attacker may be declared whatever it requires.
pub open spec fn KEY_1_11_attacker() -> bool {
    &&& forall|s: State, i: int, j: int|
        #![trigger s.player(s.actor()).battlefield[i], s.player(s.actor()).battlefield[j]]
        {
            let field = s.player(s.actor()).battlefield;
            &&& s.priority is None && s.phase is DeclareAttackers && numbered(s) && s.actor() == s.active
            &&& 0 <= i < field.len() && 0 <= j < field.len() && i != j
            &&& may_attack(s.cards, field[i]) && may_attack(s.cards, field[j])
        } ==> legal(s, Move::Attack(s.player(s.actor()).battlefield[i].number))
}

/// Whether a creature may block this attacker, companions aside.
pub open spec fn fit_to_block(cards: Seq<Face>, q: Permanent<nat>, p: Permanent<nat>) -> bool {
    &&& may_block(cards, q) && q.card < cards.len()
    &&& cards[p.card as int].keywords.flying ==> cards[q.card as int].keywords.flying
        || cards[q.card as int].keywords.reach
}

/// The same for a first blocker.
pub open spec fn KEY_1_11_blocker() -> bool {
    &&& forall|s: State, i: int, j: int, k: int, l: int|
        #![trigger s.player(s.actor()).battlefield[i], s.player(s.actor()).battlefield[j], s.player(s.active).battlefield[k], s.player(s.active).battlefield[l]]
        {
            let field = s.player(s.actor()).battlefield;
            let attackers = s.player(s.active).battlefield;
            let p = attackers[k];
            &&& s.priority is None && s.phase is DeclareBlockers && numbered(s)
            &&& s.actor() == s.active.spec_other()
            &&& 0 <= i < field.len() && 0 <= j < field.len() && i != j
            &&& 0 <= k < attackers.len() && p.combat is Attacking
            &&& 0 <= l < attackers.len() && attackers[l].combat is Attacking
            &&& fit_to_block(s.cards, field[i], p) && fit_to_block(s.cards, field[j], attackers[l])
        } ==> legal(s, Move::Block(s.player(s.actor()).battlefield[i].number,
            s.player(s.active).battlefield[k].number))
}

/// KEY-1.1: a flying attacker requires a blocker with flying or reach.
pub open spec fn KEY_1_1() -> bool {
    &&& forall|s: State, blocker: nat, attacker: nat|
            #[trigger] legal(s, Move::Block(blocker, attacker)) ==> {
                let field = s.player(s.actor()).battlefield;
                let theirs = s.player(s.active).battlefield;
                let traits = s.cards[field[find(field, blocker)].card as int].keywords;
                s.cards[theirs[find(theirs, attacker)].card as int].keywords.flying ==>
                    traits.flying || traits.reach
            }
    // A legal pair is offered, where no companion is asked for.
    &&& forall|s: State, blocker: nat, attacker: nat|
        #![trigger legal(s, Move::Block(blocker, attacker))]
        {
            let field = s.player(s.actor()).battlefield;
            let theirs = s.player(s.active).battlefield;
            let q = field[find(field, blocker)];
            let p = theirs[find(theirs, attacker)];
            &&& s.priority is None && s.phase is DeclareBlockers
            &&& on_field(field, blocker) && may_block(s.cards, q)
            &&& !s.cards[q.card as int].keywords.needs_companion
            &&& on_field(theirs, attacker) && p.combat is Attacking
            &&& q.card < s.cards.len()
            &&& s.cards[p.card as int].keywords.flying ==> s.cards[q.card as int].keywords.flying
                || s.cards[q.card as int].keywords.reach
        } ==> legal(s, Move::Block(blocker, attacker))
}

/// KEY-1.2: defenders cannot be declared as attackers.
pub open spec fn KEY_1_2() -> bool {
    forall|s: State, number: nat|
        #[trigger] legal(s, Move::Attack(number)) ==> {
            let field = s.player(s.actor()).battlefield;
            !s.cards[field[find(field, number)].card as int].keywords.defender
        }
}

/// KEY-1.3: the attacker taps exactly when it lacks vigilance.
pub open spec fn KEY_1_3() -> bool {
    forall|s: State, number: nat|
        #[trigger] legal(s, Move::Attack(number)) ==> {
            let field = s.player(s.actor()).battlefield;
            let i = find(field, number);
            effect_of_move(s, Move::Attack(number)) matches Step::Next(t) && {
                let after = t.player(s.actor()).battlefield;
                after[find(after, number)].tapped == !(s.cards[field[i].card as int].keywords.vigilance
                    || field[i].granted.vigilance)
            }
        }
}

// ---- Combat. ----

/// COMBAT-1.1: a block is legal only for an untapped creature of the defending
/// player that blocks nothing yet, against an attacker.
pub open spec fn COMBAT_1_1() -> bool {
    forall|s: State, blocker: nat, attacker: nat|
        #[trigger] legal(s, Move::Block(blocker, attacker)) ==> {
            let defending = s.player(s.active.spec_other()).battlefield;
            let attackers = s.player(s.active).battlefield;
            let q = defending[find(defending, blocker)];
            &&& s.actor() == s.active.spec_other()
            &&& on_field(defending, blocker)
            &&& is_creature(s.cards, q) && !q.tapped && !(q.combat is Blocking)
            &&& on_field(attackers, attacker)
            &&& attackers[find(attackers, attacker)].combat is Attacking
        }
}

/// Whether a permanent of this number is on the battlefield.
pub open spec fn present(s: State, number: nat) -> bool {
    on_field(s.a.battlefield, number) || on_field(s.b.battlefield, number)
}

/// COMBAT-2.1: a move that takes a creature, or any permanent, from the
/// battlefield adds no permanent.
pub open spec fn COMBAT_2_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> {
            (exists|gone: nat| #[trigger] present(s, gone) && !present(t, gone)) ==> forall|n: nat|
                #[trigger] present(t, n) ==> present(s, n)
        })
}

/// COMBAT-3.1: a creature at priority has positive toughness and survives its damage.
pub open spec fn survives_damage(cards: Seq<Face>, p: Permanent<nat>) -> bool {
    is_creature(cards, p) ==> toughness(cards, p) > 0 &&
        ((cards[p.card as int].keywords.indestructible || p.granted.indestructible) || toughness(cards, p) > p.damage)
}

pub open spec fn COMBAT_3_1() -> bool {
    forall|s: State, side: Side, i: int|
        playable(s) && s.priority is Some && 0 <= i < s.player(side).battlefield.len() ==>
            survives_damage(s.cards, #[trigger] s.player(side).battlefield[i])
}

pub open spec fn blocking_with(attacker: nat, count: nat) -> Combat<nat> {
    Combat::Blocking { attacker, assigned: count }
}

/// KEY-1.4: regular creatures skip the earlier step and first strike alone skips the later step.
pub open spec fn KEY_1_4() -> bool {
    &&& forall|cards: Seq<Face>, p: Permanent<nat>, phase: Phase| {
            let kw = cards[p.card as int].keywords;
            !kw.double_strike && (if phase is EarlyDamage {
                !(kw.first_strike || p.granted.first_strike)
            } else { p.struck_early }) ==>
                #[trigger] combat_power(cards, p, phase) == 0
        }
    // Who deals what in each step, and an unblocked attacker deals it to the player.
    &&& forall|cards: Seq<Face>, p: Permanent<nat>| {
        let kw = cards[p.card as int].keywords;
        #[trigger] combat_power(cards, p, Phase::EarlyDamage) == if kw.first_strike
            || p.granted.first_strike || kw.double_strike {
            power(cards, p)
        } else {
            0
        }
    }
    &&& forall|cards: Seq<Face>, p: Permanent<nat>| {
        #[trigger] combat_power(cards, p, Phase::CombatDamage) == if cards[p.card as int].keywords.double_strike
            || !p.struck_early {
            power(cards, p)
        } else {
            0
        }
    }
    &&& forall|phase: Phase, cards: Seq<Face>, field: Seq<Permanent<nat>>, p: Permanent<nat>|
        #[trigger] struck_attacker(phase, cards, field, p).struck_early == if phase is EarlyDamage {
        cards[p.card as int].keywords.first_strike || cards[p.card as int].keywords.double_strike
            || p.granted.first_strike
    } else {
        p.struck_early
    }
    &&& forall|phase: Phase, cards: Seq<Face>, a: Seq<Permanent<nat>>, field: Seq<Permanent<nat>>, q: Permanent<nat>|
        #[trigger] struck_blocker(phase, cards, a, field, q).struck_early == if phase is EarlyDamage {
        cards[q.card as int].keywords.first_strike || cards[q.card as int].keywords.double_strike
            || q.granted.first_strike
    } else {
        q.struck_early
    }
    &&& forall|s: State, p: Permanent<nat>|
        p.combat == (Combat::<nat>::Attacking { blocked: false }) ==> #[trigger] player_damage(s, p)
            == combat_power(s.cards, p, s.phase)
    // The step itself marks each permanent with what its opponents deal it.
    &&& forall|s: State, i: int|
        0 <= i < s.player(s.active).battlefield.len() ==> {
            let p = #[trigger] s.player(s.active).battlefield[i];
            let blocking = s.player(s.active.spec_other()).battlefield;
            let q = struck_attacker(s.phase, s.cards, blocking, p);
            &&& combat_damage(s).player(s.active).battlefield.contains(q)
            &&& q.number == p.number && q.card == p.card
            &&& q.damage == p.damage + if p.combat is Attacking {
                total(blockers(blocking, p.number).map_values(
                    |b: Permanent<nat>| combat_power(s.cards, b, s.phase),
                ))
            } else {
                0
            }
        }
    &&& forall|s: State, i: int|
        0 <= i < s.player(s.active.spec_other()).battlefield.len() ==> {
            let p = #[trigger] s.player(s.active.spec_other()).battlefield[i];
            let attackers = s.player(s.active).battlefield;
            let blocking = s.player(s.active.spec_other()).battlefield;
            let q = struck_blocker(s.phase, s.cards, attackers, blocking, p);
            &&& combat_damage(s).player(s.active.spec_other()).battlefield.contains(q)
            &&& q.number == p.number && q.card == p.card
            &&& q.damage == p.damage + dealt_to(s.phase, s.cards, attackers, blocking, p)
        }
// All of its power to a lone blocker, else what was divided to the blocker.
    &&& forall|s: State, q: Permanent<nat>, attacker: nat, count: nat|
        #![trigger dealt_to(s.phase, s.cards, s.player(s.active).battlefield,
            s.player(s.active.spec_other()).battlefield, q), blocking_with(attacker, count)]
        {
            let field = s.player(s.active).battlefield;
            let i = find(field, attacker);
            q.combat == blocking_with(attacker, count) && i < field.len()
                && field[i].combat is Attacking
        } ==> {
            let field = s.player(s.active).battlefield;
            let blocking = s.player(s.active.spec_other()).battlefield;
            let p = field[find(field, attacker)];
            dealt_to(s.phase, s.cards, field, blocking, q) == if blockers(blocking, attacker).len() == 1
                && !(s.cards[p.card as int].keywords.trample || p.granted.trample) {
                combat_power(s.cards, p, s.phase)
            } else {
                count
            }
        }
}

/// KEY-1.5: only indestructible creatures can survive a deathtouch hit.
pub open spec fn KEY_1_5() -> bool {
    &&& forall|cards: Seq<Face>, p: Player, i: int|
            0 <= i < bury(cards, p).battlefield.len() ==> {
                let q = #[trigger] bury(cards, p).battlefield[i];
                is_creature(cards, q) && q.touched ==> (cards[q.card as int].keywords.indestructible || q.granted.indestructible)
            }
    // Deathtouch marks its creature, in combat or not, and nobody has priority with one marked.
    &&& forall|phase: Phase, cards: Seq<Face>, field: Seq<Permanent<nat>>, p: Permanent<nat>, j: int|
        #![trigger struck_attacker(phase, cards, field, p), field[j]]
        0 <= j < field.len() && blocks(field[j], p.number) && p.combat is Attacking
            && combat_power(cards, field[j], phase) > 0 && (cards[field[j].card as int].keywords.deathtouch
            || field[j].granted.deathtouch) ==> struck_attacker(phase, cards, field, p).touched
    &&& forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let field = s.player(side).battlefield;
            n > 0 && s.cards[item.card as int].keywords.deathtouch && on_field(field, c)
        } ==> {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let t = affect(s, item, Effect::Damage(n), Target::Creature(c));
            t.player(side).battlefield[find(s.player(side).battlefield, c)].touched
        }
    &&& forall|s: State, side: Side, i: int|
        playable(s) && s.priority is Some && 0 <= i < s.player(side).battlefield.len() ==> {
            let q = #[trigger] s.player(side).battlefield[i];
            is_creature(s.cards, q) && q.touched ==> (s.cards[q.card as int].keywords.indestructible
                || q.granted.indestructible)
        }
    &&& forall|phase: Phase, cards: Seq<Face>, attackers: Seq<Permanent<nat>>, field: Seq<Permanent<nat>>,
        q: Permanent<nat>|
        {
            &&& q.combat matches Combat::Blocking { attacker, .. } && {
                let p = attackers[find(attackers, attacker)];
                cards[p.card as int].keywords.deathtouch || p.granted.deathtouch
            }
            &&& dealt_to(phase, cards, attackers, field, q) > 0
        } ==> (#[trigger] struck_blocker(phase, cards, attackers, field, q)).touched
    &&& forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        n > 0 && source_has(s, item, Grant::Deathtouch) && on_field(s.a.battlefield, c)
            ==> affect(s, item, Effect::Damage(n), Target::Creature(c)).a.battlefield[find(
            s.a.battlefield,
            c,
        )].touched
    // A granted deathtouch marks a creature on either side.
    &&& forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        n > 0 && source_has(s, item, Grant::Deathtouch) && !on_field(s.a.battlefield, c)
            && on_field(s.b.battlefield, c) ==> affect(
            s,
            item,
            Effect::Damage(n),
            Target::Creature(c),
        ).b.battlefield[find(s.b.battlefield, c)].touched
}

/// KEY-1.6: positive excess requires lethal damage for every remaining blocker.
pub open spec fn KEY_1_6() -> bool {
    &&& forall|s: State, i: int, j: int|
            #![trigger s.player(s.active).battlefield[i], s.player(s.active.spec_other()).battlefield[j]]
        {
            let attackers = s.player(s.active).battlefield;
            let field = s.player(s.active.spec_other()).battlefield;
            let p = attackers[i];
            let q = field[j];
            0 <= i < attackers.len() && 0 <= j < field.len()
                && find(attackers, p.number) == i && p.combat == (Combat::<nat>::Attacking { blocked: true })
                && blocks(q, p.number) && can_finish(s) && player_damage(s, p) > 0
                ==> (s.cards[p.card as int].keywords.trample || p.granted.trample) && lethal(s.cards, p, q)
        }
    // A trampler whose blockers have lethal damage gives the player the rest.
    &&& forall|s: State, p: Permanent<nat>|
        p.combat == (Combat::<nat>::Attacking { blocked: true }) && can_finish(s) && (
        s.cards[p.card as int].keywords.trample || p.granted.trample) ==> #[trigger] player_damage(s, p)
            == less_by(
            combat_power(s.cards, p, s.phase),
            total(
                blockers(s.player(s.active.spec_other()).battlefield, p.number).map_values(
                    |q: Permanent<nat>| assigned(q),
                ),
            ),
        )
    // The strategy gives a blocker only what is required.
    &&& forall|held: ManaCost, v: Sight|
        v.game.priority is None && (v.game.phase is EarlyDamage || v.game.phase is CombatDamage)
            ==> (#[trigger] choice(held, v) matches Move::Assign(b) ==> {
            let field = theirs(v).battlefield;
            exists|i: int|
                0 <= i < field.len() && (#[trigger] field[i]).number == b && needs_point(v.game, field[i])
        })
    &&& forall|cards: Seq<Face>, p: Permanent<nat>, q: Permanent<nat>|
        #[trigger] lethal(cards, p, q) <==> toughness(cards, q) <= q.damage + assigned(q) || ((
        cards[p.card as int].keywords.deathtouch || p.granted.deathtouch) && assigned(q) > 0)
    // A blocked creature without trample deals the player nothing.
    &&& forall|s: State, p: Permanent<nat>|
        p.combat == (Combat::<nat>::Attacking { blocked: true }) && !(
        s.cards[p.card as int].keywords.trample || p.granted.trample) ==> #[trigger] player_damage(s, p)
            == 0
    // A blocker needs a point while its attacker has damage to give and, trampling, it lacks
    // lethal damage.
    &&& forall|s: State, q: Permanent<nat>|
        #[trigger] needs_point(s, q) <==> (q.combat matches Combat::Blocking { attacker, .. } && {
            let field = s.player(s.active).battlefield;
            let p = field[find(field, attacker)];
            to_give(s, attacker) > 0 && (s.cards[p.card as int].keywords.trample || p.granted.trample
                ==> !lethal(s.cards, p, q))
        })
}

/// KEY-1.7: lifelink and player damage are simultaneous.
pub open spec fn KEY_1_7() -> bool {
    &&& forall|s: State| {
            let t = #[trigger] combat_damage(s);
            let defender = s.active.spec_other();
            let attackers = s.player(s.active);
            &&& t.player(s.active).life == attackers.life + gain(s, s.active)
            &&& t.player(defender).life == less_by(s.player(defender).life + gain(s, defender),
                to_player(s))
        }
    // A spell or ability with lifelink gains what it deals, its source there or not.
    &&& forall|s: State, item: StackItem<nat>, n: nat|
        #![trigger act(s, item, Effect::Damage(n))]
        s.cards[item.card as int].keywords.lifelink && (item.target matches Some(target)
            && still_there(s, target)) ==> act(s, item, Effect::Damage(n)).player(item.controller).life
            == less_by(
            s.player(item.controller).life + n,
            if item.target == Some(Target::<nat>::Player(item.controller)) {
                n
            } else {
                0
            },
        )
    // Lifelink gains what the creature deals, and only that.
    &&& forall|s: State, side: Side, p: Permanent<nat>|
        p.combat == (Combat::<nat>::Attacking { blocked: false }) ==> #[trigger] linked_power(s, side, p)
            == if s.cards[p.card as int].keywords.lifelink || p.granted.lifelink {
            combat_power(s.cards, p, s.phase)
        } else {
            0
        }
    &&& forall|s: State, side: Side, p: Permanent<nat>, attacker: nat, count: nat|
        #![trigger linked_power(s, side, p), blocking_with(attacker, count)]
        {
            let other = s.player(side.spec_other()).battlefield;
            p.combat == blocking_with(attacker, count) && find(other, attacker)
                < other.len() && other[find(other, attacker)].combat is Attacking
        } ==> linked_power(s, side, p) == if s.cards[p.card as int].keywords.lifelink
            || p.granted.lifelink {
            combat_power(s.cards, p, s.phase)
        } else {
            0
        }
    &&& forall|s: State, item: StackItem<nat>, n: nat, side: Side|
        #![trigger affect(s, item, Effect::Damage(n), Target::Player(side))]
        source_has(s, item, Grant::Lifelink) && side != item.controller ==> affect(
            s,
            item,
            Effect::Damage(n),
            Target::Player(side),
        ).player(item.controller).life == s.player(item.controller).life + n
    // A blocked attacker deals its damage, and so gains, while it has someone to deal it to.
    &&& forall|s: State, side: Side, p: Permanent<nat>|
        p.combat == (Combat::<nat>::Attacking { blocked: true }) ==> #[trigger] linked_power(s, side, p)
            == if (s.cards[p.card as int].keywords.lifelink || p.granted.lifelink) && (
        s.cards[p.card as int].keywords.trample || p.granted.trample || blockers(
            s.player(side.spec_other()).battlefield,
            p.number,
        ).len() > 0) {
            combat_power(s.cards, p, s.phase)
        } else {
            0
        }
    // What a side gains, and what the defending player takes, are the sums over its creatures.
    &&& forall|s: State, side: Side|
        #[trigger] gain(s, side) == total(
            s.player(side).battlefield.map_values(|p: Permanent<nat>| linked_power(s, side, p)),
        )
    &&& forall|s: State|
        #[trigger] to_player(s) == total(
            s.player(s.active).battlefield.map_values(|p: Permanent<nat>| player_damage(s, p)),
        )
    // Granted lifelink gains against a creature too.
    &&& forall|s: State, item: StackItem<nat>, n: nat, c: nat|
        #![trigger affect(s, item, Effect::Damage(n), Target::Creature(c))]
        source_has(s, item, Grant::Lifelink) ==> affect(
            s,
            item,
            Effect::Damage(n),
            Target::Creature(c),
        ).player(item.controller).life == s.player(item.controller).life + n
}

/// The permanent is still among them, with its damage, tap and grants.
pub open spec fn stays(field: Seq<Permanent<nat>>, p: Permanent<nat>) -> bool {
    exists|j: int| 0 <= j < field.len() && {
        let q = #[trigger] field[j];
        &&& q.number == p.number && q.card == p.card && q.damage == p.damage
        &&& q.tapped == p.tapped && q.granted == p.granted
    }
}

/// KEY-1.8: the complete indestructible permanent, including marked damage, survives.
pub open spec fn KEY_1_8() -> bool {
    &&& forall|cards: Seq<Face>, p: Player, i: int|
            0 <= i < p.battlefield.len() && toughness(cards, p.battlefield[i]) > 0
            && (cards[p.battlefield[i].card as int].keywords.indestructible || p.battlefield[i].granted.indestructible) ==>
                #[trigger] stays(bury(cards, p).battlefield, p.battlefield[i])
    // A destroy effect leaves an indestructible creature where it is.
    &&& forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #![trigger affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c))]
        {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let p = s.player(side).battlefield[find(s.player(side).battlefield, c)];
            on_field(s.player(side).battlefield, c) && (s.cards[p.card as int].keywords.indestructible
                || p.granted.indestructible)
        } ==> affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c)) == s
}

// ---- Spells and the stack. ----

/// Whether the move resolves the object on top of the stack.
pub open spec fn resolves(s: State, m: Move) -> bool {
    m is Pass && s.passed && s.stack.len() > 0
}

/// SPELL-1.1: resolving an object on the stack leaves the turn number and the
/// phase as they were.
pub open spec fn SPELL_1_1() -> bool {
    forall|s: State, m: Move|
        legal(s, m) && resolves(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.turn
            == s.turn && t.phase == s.phase)
}

/// Whether a target is a player, or a permanent on the battlefield.
pub open spec fn named(s: State, target: Target<nat>) -> bool {
    match target {
        Target::Player(_) => true,
        Target::Creature(number) => present(s, number),
    }
}

/// The permanent named by a spell or activation, if any.
pub open spec fn aims_at(m: Move, p: Permanent<nat>) -> bool {
    match m {
        Move::Cast(_, _, target) | Move::Activate(_, _, _, target) =>
            target == Some(Target::Creature(p.number)),
        _ => false,
    }
}

/// KEY-1.12 at the step boundary.
pub open spec fn KEY_1_12_dealt() -> bool {
    // The second pass on an empty stack ends the step, and a division that is complete is dealt
    // before anyone has priority.
    &&& forall|s: State|
        s.priority is Some && s.passed && s.stack.len() == 0 ==> #[trigger] effect_of_move(
            s,
            Move::Pass,
        ) == advance(s)
    &&& forall|s: State|
        left_to_give(s) == 0 ==> #[trigger] damage_step(s) == give(combat_damage(s), s.active)
    &&& forall|s: State, blocker: nat|
        #[trigger] effect_of_move(s, Move::Assign(blocker)) == Step::<State>::Next(
            damage_step(on_creature(s, blocker, assign_one())),
        )
}

/// KEY-1.12: who brings the earlier step.
pub open spec fn KEY_1_12_early() -> bool {
    // Only a creature in combat brings the earlier step.
    &&& forall|cards: Seq<Face>, field: Seq<Permanent<nat>>|
        #[trigger] has_early(cards, field) <==> exists|i: int| 0 <= i < field.len() && {
            let p = #[trigger] field[i];
            let kw = cards[p.card as int].keywords;
            !(p.combat is Idle) && (kw.first_strike || p.granted.first_strike || kw.double_strike)
        }
    &&& KEY_1_12_dealt()
}

/// KEY-1.12: a second damage step follows exactly when a creature in combat has
/// first or double strike, and priority follows each step's damage.
pub open spec fn KEY_1_12() -> bool {
    &&& forall|s: State|
        s.phase is DeclareBlockers ==> #[trigger] next_damage(s) == if has_early(s.cards, s.a.battlefield)
            || has_early(s.cards, s.b.battlefield) {
            Phase::EarlyDamage
        } else {
            Phase::CombatDamage
        }
    &&& forall|s: State|
        s.phase is DeclareBlockers ==> #[trigger] advance(s) == Step::<State>::Next(
            damage_step(enter_damage(s)),
        ) && enter_damage(s).phase == next_damage(s)
    &&& forall|s: State|
        s.phase is EarlyDamage ==> #[trigger] advance(s) == Step::<State>::Next(
            damage_step(enter_damage(s)),
        ) && enter_damage(s).phase is CombatDamage
    &&& forall|s: State|
        s.phase is CombatDamage ==> (#[trigger] advance(s) matches Step::Next(t) && t.phase is EndCombat
            && t.priority == Some(s.active))
    &&& forall|s: State|
        left_to_give(s) == 0 ==> (#[trigger] damage_step(s)).priority == Some(s.active)
    // The first pass hands priority over.
    &&& forall|s: State|
        s.priority == Some(s.active) && !s.passed && legal(s, Move::Pass) ==> (#[trigger] effect_of_move(
            s,
            Move::Pass,
        ) matches Step::Next(t) && t.priority == Some(s.active.spec_other()) && t.passed && t.phase
            == s.phase)
    &&& KEY_1_12_early()
}

/// KEY-1.13: a granted keyword joins the creature's, and cleanup takes it away.
pub open spec fn KEY_1_13() -> bool {
    &&& forall|s: State, item: StackItem<nat>, g: Grant, c: nat|
        #![trigger affect(s, item, Effect::Grant(g), Target::Creature(c))]
        {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            on_field(s.player(side).battlefield, c)
        } ==> {
            let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
            let i = find(s.player(side).battlefield, c);
            let t = affect(s, item, Effect::Grant(g), Target::Creature(c));
            t.player(side).battlefield[i].granted == granted(s.player(side).battlefield[i].granted, g)
        }
    &&& forall|s: State, side: Side, i: int|
        0 <= i < s.player(side).battlefield.len() ==> (#[trigger] end_turn(s).player(side).battlefield[i]).granted
            == NO_KEYWORDS
    &&& forall|s: State| (#[trigger] end_turn(s)).grants.len() == 0
    // No effect takes a granted keyword or an early strike from what is still there.
    &&& forall|s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, side: Side, j: int|
        #![trigger affect(s, item, effect, target).player(side).battlefield[j]]
        still_there(s, target) && 0 <= j < affect(s, item, effect, target).player(side).battlefield.len() ==> {
            let q = affect(s, item, effect, target).player(side).battlefield[j];
            exists|i: int|
                0 <= i < s.player(side).battlefield.len() && marks_kept(
                    #[trigger] s.player(side).battlefield[i],
                    q,
                )
        }
    &&& forall|s: State, item: StackItem<nat>, effect: Effect, target: Target<nat>, grant: (nat, Grant)|
        s.grants.contains(grant) ==> #[trigger] affect(s, item, effect, target).grants.contains(grant)
    // A grant to the source of a pending ability stays with it, the source there or not.
    &&& forall|s: State, item: StackItem<nat>, g: Grant|
        item.ability is Some ==> #[trigger] source_has(
            affect(s, item, Effect::Grant(g), Target::Creature(item.source)), item, g)
    // Grants last until the turn ends, whatever else happens meanwhile.
    &&& forall|s: State, side: Side| #[trigger] give(s, side).grants == s.grants
    &&& forall|s: State| #[trigger] settle(s) matches Step::Next(t) ==> t.grants == s.grants
}

/// The same permanent, with every keyword it had been granted and its early strike.
pub open spec fn marks_kept(p: Permanent<nat>, q: Permanent<nat>) -> bool {
    let (had, has) = (p.granted, q.granted);
    &&& q.number == p.number && q.card == p.card && q.struck_early == p.struck_early
    &&& had.flying ==> has.flying
    &&& had.reach ==> has.reach
    &&& had.defender ==> has.defender
    &&& had.vigilance ==> has.vigilance
    &&& had.hexproof ==> has.hexproof
    &&& had.indestructible ==> has.indestructible
    &&& had.deathtouch ==> has.deathtouch
    &&& had.first_strike ==> has.first_strike
    &&& had.double_strike ==> has.double_strike
    &&& had.lifelink ==> has.lifelink
    &&& had.trample ==> has.trample
    &&& had.needs_companion ==> has.needs_companion
}

/// The state an object resolves in: off the stack.
pub open spec fn popped(s: State) -> State {
    give(State { stack: s.stack.drop_last(), ..s }, s.active)
}

/// A legal spell that only destroys the permanent of number `c` is about to resolve.
pub open spec fn destroy_resolving(s: State, nb: bool, na: bool, lim: Option<nat>, c: nat) -> bool {
    let item = s.stack.last();
    let side = if on_field(s.a.battlefield, c) { Side::A } else { Side::B };
    let field = s.player(side).battlefield;
    let p = field[find(field, c)];
    &&& numbered(s) && s.stack.len() > 0 && item.ability is None
    &&& !creature_spell(s.cards, item)
    &&& effects_of_item(s.cards, item) == seq![Effect::Destroy(nb, na, lim)]
    &&& item.target == Some(Target::Creature(c)) && on_field(field, c)
    &&& targetable(s, item.controller, Effect::Destroy(nb, na, lim), Target::Creature(c))
    &&& !(s.cards[p.card as int].keywords.indestructible || p.granted.indestructible)
}

/// KEY-1.14 at the offer.
pub open spec fn KEY_1_14_offered() -> bool {
    // Every cast offered at a target may take it, whatever lists the targets.
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Target<nat>, j: int|
        #![trigger legal(s, Move::Cast(card, spend, Some(target))), s.cards[card as int].effects[j]]
        legal(s, Move::Cast(card, spend, Some(target))) && 0 <= j < s.cards[card as int].effects.len()
            && targeted(s.cards[card as int].effects[j]) ==> targetable(s, s.actor(),
            s.cards[card as int].effects[j], target)
}

/// KEY-1.14 over the whole list.
pub open spec fn KEY_1_14_whole() -> bool {
    // The whole list runs while its target serves, and none of it once an effect may not be done.
    &&& forall|s: State|
        s.stack.len() > 0 && !creature_spell(s.cards, s.stack.last()) && (mana_only(
            effects_of_item(s.cards, s.stack.last()),
        ) || has_legal_target(popped(s), s.stack.last())) ==> #[trigger] resolve(s) == spent(
            run_effects(popped(s), s.stack.last(), effects_of_item(s.cards, s.stack.last())),
            s.stack.last(),
        )
    &&& forall|s: State, target: Target<nat>, j: int|
        #![trigger targetable(popped(s), s.stack.last().controller,
            effects_of_item(s.cards, s.stack.last())[j], target)]
        {
            let item = s.stack.last();
            let effects = effects_of_item(s.cards, item);
            &&& s.stack.len() > 0 && !creature_spell(s.cards, item) && item.target == Some(target)
            &&& 0 <= j < effects.len() && targeted(effects[j])
            &&& !targetable(popped(s), item.controller, effects[j], target)
        } ==> resolve(s) == spent(popped(s), s.stack.last())
    &&& KEY_1_14_offered()
}

/// KEY-1.14 effect by effect.
pub open spec fn KEY_1_14_list() -> bool {
    // A list is done effect by effect, each to its target while that is there.
    &&& forall|s: State, item: StackItem<nat>, effects: Seq<Effect>|
        effects.len() > 0 ==> #[trigger] run_effects(s, item, effects) == act(
            run_effects(s, item, effects.drop_last()), item, effects.last())
    &&& forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>|
        item.target matches Some(target) ==> (still_there(s, target) ==> #[trigger] act(s, item,
            Effect::Destroy(nb, na, lim)) == affect(s, item, Effect::Destroy(nb, na, lim), target))
    &&& KEY_1_14_whole()
}

/// KEY-1.14: a destroy effect takes only a creature meeting its restrictions, as
/// it is cast and as resolution begins, and destroys it unless indestructible.
pub open spec fn KEY_1_14() -> bool {
    &&& forall|s: State, who: Side, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #[trigger] targetable(s, who, Effect::Destroy(nb, na, lim), Target::Creature(c)) ==> exists|side: Side|
            {
                let field = #[trigger] s.player(side).battlefield;
                let p = field[find(field, c)];
                &&& on_field(field, c) && is_creature(s.cards, p)
                &&& !(nb && s.cards[p.card as int].colors.b)
                &&& !(na && s.cards[p.card as int].artifact)
                &&& lim is Some ==> toughness(s.cards, p) <= lim->0
            }
    &&& forall|s: State|
        s.stack.len() > 0 && !creature_spell(s.cards, s.stack.last()) && !mana_only(
            effects_of_item(s.cards, s.stack.last()),
        ) && !has_legal_target(
            give(State { stack: s.stack.drop_last(), ..s }, s.active),
            s.stack.last(),
        ) ==> #[trigger] resolve(s) == spent(
            give(State { stack: s.stack.drop_last(), ..s }, s.active),
            s.stack.last(),
        )
    &&& forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #![trigger affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c))]
        numbered(s) && on_field(s.a.battlefield, c) && {
            let p = s.a.battlefield[find(s.a.battlefield, c)];
            !(s.cards[p.card as int].keywords.indestructible || p.granted.indestructible)
        } ==> {
            let t = affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c));
            &&& t.a == destroyed(s.a, c) && !on_field(t.a.battlefield, c)
        }
    &&& forall|s: State, item: StackItem<nat>, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #![trigger affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c))]
        numbered(s) && !on_field(s.a.battlefield, c) && on_field(s.b.battlefield, c) && {
            let p = s.b.battlefield[find(s.b.battlefield, c)];
            !(s.cards[p.card as int].keywords.indestructible || p.granted.indestructible)
        } ==> {
            let t = affect(s, item, Effect::Destroy(nb, na, lim), Target::Creature(c));
            &&& t.b == destroyed(s.b, c) && !on_field(t.b.battlefield, c)
        }
    // A legal destroy spell that resolves destroys.
    &&& forall|s: State, nb: bool, na: bool, lim: Option<nat>, c: nat|
        #[trigger] destroy_resolving(s, nb, na, lim, c) ==> !present(resolve(s), c)
    // One effect that may not aim there stops the whole list.
    &&& forall|s: State, who: Side, effects: Seq<Effect>, target: Target<nat>, j: int|
        #![trigger legal_aim(s, who, effects, target), effects[j]]
        0 <= j < effects.len() && targeted(effects[j]) && !targetable(s, who, effects[j], target)
            ==> !legal_aim(s, who, effects, target)
    &&& KEY_1_14_list()
}

/// KEY-1.15: a spell costs its printed cost, less its discount in generic mana
/// while its target is tapped.
pub open spec fn KEY_1_15() -> bool {
    &&& forall|s: State, c: int, target: Option<Target<nat>>| {
        let info = s.cards[c];
        let price = #[trigger] cast_price(s, c, target);
        let tapped = target matches Some(Target::Creature(n)) && (tapped_on(s.a.battlefield, n)
            || tapped_on(s.b.battlefield, n));
        &&& price.pips == info.cost.pips
        &&& price.generic == if tapped {
            less_by(info.cost.generic, info.discount)
        } else {
            info.cost.generic
        }
    }
    // An instant the pool can pay for at that price may be cast.
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Target<nat>|
        #![trigger legal(s, Move::Cast(card, spend, Some(target)))]
        {
            &&& s.priority is Some && !choosing(s)
            &&& card < s.cards.len() && s.cards[card as int].kind is Instant
            &&& copies_in(s.player(s.actor()).hand, card) > 0
            &&& target_fits(s, s.cards[card as int].effects, Some(target))
            &&& pays_mana(s.player(s.actor()).pool, spend, cast_price(s, card as int, Some(target)))
        } ==> legal(s, Move::Cast(card, spend, Some(target)))
}

/// KEY-1.16: the strategy casts no legendary creature it already controls.
pub open spec fn KEY_1_16() -> bool {
    forall|held: ManaCost, v: Sight|
        v.game.priority is Some ==> (#[trigger] choice(held, v) matches Move::Cast(c, _, _) ==> (c
            < v.game.cards.len() && v.game.cards[c as int].kind is Creature
            && v.game.cards[c as int].supertypes.legendary ==> !duplicate_legend(
            v.game.cards,
            mine(v).battlefield,
            c,
        )))
}

/// KEY-1.9: a legal spell or activation never names an opposing hexproof creature.
pub open spec fn KEY_1_9() -> bool {
    &&& forall|s: State, m: Move, i: int|
        numbered(s) && legal(s, m) && 0 <= i < s.player(s.actor().spec_other()).battlefield.len()
        && #[trigger] aims_at(m, s.player(s.actor().spec_other()).battlefield[i])
        ==> !(s.cards[s.player(s.actor().spec_other()).battlefield[i].card as int].keywords.hexproof || s.player(s.actor().spec_other()).battlefield[i].granted.hexproof)
    // Nor may one aim at it on resolving.
    &&& forall|s: State, who: Side, effect: Effect, n: nat|
        #[trigger] targetable(s, who, effect, Target::Creature(n)) && on_field(
            s.player(who.spec_other()).battlefield,
            n,
        ) ==> {
            let field = s.player(who.spec_other()).battlefield;
            let p = field[find(field, n)];
            !(s.cards[p.card as int].keywords.hexproof || p.granted.hexproof)
        }
}

/// KEY-1.10: whoever is given priority while two legends of a name are out has
/// two of them, can do nothing but choose, and may keep any of those.
pub open spec fn KEY_1_10() -> bool {
    &&& forall|s: State, m: Move|
        (#[trigger] apply(s, m) matches Step::Next(t) && t.priority is Some && (conflicted(
            t.cards,
            t.a.battlefield,
        ) || conflicted(t.cards, t.b.battlefield))) ==> choosing(apply(s, m)->Next_0)
    &&& forall|s: State, m: Move| choosing(s) && #[trigger] legal(s, m) ==> m is Keep
    &&& forall|s: State, i: int|
        s.priority is Some && numbered(s) && #[trigger] shares(
            s.cards,
            s.player(s.actor()).battlefield,
            i,
        ) ==> legal(s, Move::Keep(s.player(s.actor()).battlefield[i].number))
    // The kept permanent stays, and the others with its name go to the graveyard.
    &&& forall|s: State, n: nat|
        #[trigger] legal(s, Move::Keep(n)) ==> {
            let field = s.player(s.actor()).battlefield;
            let card = field[find(field, n)].card;
            effect_of_move(s, Move::Keep(n)) matches Step::Next(t) && {
                let me = t.player(s.actor());
                &&& me.battlefield == field.filter(stays_with(card, n))
                &&& me.graveyard == s.player(s.actor()).graveyard + field.filter(goes_with(card, n))
                    .map_values(|x: Permanent<nat>| x.card)
            }
        }
    // A conflict brings the choice before anything else, and until then only the dying leave.
    &&& forall|s: State|
        #[trigger] settle(s) matches Step::Next(t) ==> t.a == bury(s.cards, s.a) && t.b == bury(
            s.cards,
            s.b,
        ) && (conflicted(t.cards, t.a.battlefield) || conflicted(t.cards, t.b.battlefield)
            ==> choosing(t))
    &&& forall|s: State, m: Move|
        effect_of_move(s, m) matches Step::Next(u) ==> (u.priority is Some ==> #[trigger] apply(s, m)
            == settle(u))
}

/// SPELL-2.1: a legal cast or activation with a target names a player or a
/// permanent on the battlefield.
pub open spec fn SPELL_2_1() -> bool {
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Target<nat>|
        #[trigger] legal(s, Move::Cast(card, spend, Some(target))) ==> named(s, target)
    &&& forall|s: State, number: nat, ability: nat, spend: Five<nat>, target: Target<nat>|
        #[trigger] legal(s, Move::Activate(number, ability, spend, Some(target))) ==> named(
            s,
            target,
        )
}

/// SPELL-3.1: the object that resolves is the last one put on the stack: a move
/// leaves the stack, puts one object at its end, or takes the one at its end.
pub open spec fn SPELL_3_1() -> bool {
    &&& forall|s: State, m: Move|
        legal(s, m) && resolves(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.stack
            == s.stack.drop_last())
    &&& forall|s: State, m: Move|
        legal(s, m) && !resolves(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> t.stack
            == s.stack || (t.stack.len() == s.stack.len() + 1 && t.stack.drop_last() == s.stack))
}

/// SPELL-3.2: an object resolves only on the second of two passes in a row, by
/// different players: the stack shrinks only on a pass after a pass, and only a
/// pass, which hands priority over, leaves a state marked as passed.
pub open spec fn SPELL_3_2() -> bool {
    &&& forall|s: State, m: Move|
        legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> (t.stack.len()
            < s.stack.len() ==> m is Pass && s.passed))
    &&& forall|s: State, m: Move|
        playable(s) && legal(s, m) ==> (#[trigger] apply(s, m) matches Step::Next(t) ==> (t.passed ==> m is Pass
            && !s.passed && t.priority == Some(s.actor().spec_other())))
}

/// SPELL-4.1: resolving with an illegal target changes only the stack and, for a
/// spell, its owner's graveyard. Priority goes to the player whose turn it is,
/// when no legend waits to be chosen.
pub open spec fn SPELL_4_1() -> bool {
    forall|s: State, m: Move|
        playable(s) && chooser(s) is None && legal(s, m) && resolves(s, m) && !creature_spell(s.cards, s.stack.last())
            && !has_legal_target(s, s.stack.last()) && !mana_only(effects_of_item(s.cards, s.stack.last())) ==> {
            let item = s.stack.last();
            let owner = s.player(item.controller);
            let popped = State {
                stack: s.stack.drop_last(),
                priority: Some(s.active),
                passed: false,
                ..s
            };
            #[trigger] apply(s, m) == Step::Next(
                if item.ability is None {
                    popped.with(
                        item.controller,
                        Player { graveyard: owner.graveyard.push(item.card), ..owner },
                    )
                } else {
                    popped
                },
            )
        }
}

// ---- Holding mana back. ----

/// Whether the player to move can pay `held`: with their pool and one mana
/// ability of each of some sources.
pub open spec fn can_hold(s: State, held: ManaCost) -> bool {
    payable(sources(view(s), None), rest(held, s.player(s.actor()).pool))
}

/// HOLD-1.1: if a held cost can be paid before the strategy casts or activates,
/// it can be paid after.
pub open spec fn HOLD_1_1() -> bool {
    forall|held: ManaCost, s: State|
        playable(s) && s.priority is Some && #[trigger] can_hold(s, held) && (choice(
            held,
            view(s),
        ) is Cast || choice(held, view(s)) is Activate) ==> (apply(
            s,
            choice(held, view(s)),
        ) matches Step::Next(t) ==> payable(
            sources(Sight { me: s.actor(), game: t }, None),
            rest(held, t.player(s.actor()).pool),
        ))
}

// ---- Sampling. ----

/// SAMPLE-1.1: in a run of any length, entry `g` is the winner of game `g`.
pub open spec fn SAMPLE_1_1() -> bool {
    forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, games: nat|
        {
            let winners = #[trigger] run(cards, a, b, seed, games);
            &&& winners.len() == games
            &&& forall|g: int|
                0 <= g < games ==> #[trigger] winners[g] == game(cards, a, b, seed, g as nat)
        }
}

/// SAMPLE-1.2: the order a deck's entries are written in changes nothing.
pub open spec fn SAMPLE_1_2() -> bool {
    forall|cards: Seq<Face>, x: Seq<(Seq<char>, nat)>, y: Seq<(Seq<char>, nat)>|
        #![trigger valid(cards, x), y.to_multiset()]
        x.to_multiset() == y.to_multiset() ==> valid(cards, x) == valid(cards, y) && deck_of(
            cards,
            x,
        ) == deck_of(cards, y)
}

// ---- Events. ----

/// LOG-1.1: applying the events of a legal move, in order, to the state it is
/// made in gives the state and the winner making it gives. Of states in which
/// no two permanents share a number, as `playable` has it.
pub open spec fn LOG_1_1() -> bool {
    &&& forall|s: State, m: Move|
        playable(s) && calm(s) && #[trigger] legal(s, m) ==> rebuild(s, events(s, m)) == Some(
            apply(s, m),
        )
    // What disagrees with the state is refused: a source that is not there and
    // was not sacrificed, a draw by another player, a card entering that is not
    // resolving, and any other player the state does not call for.
    &&& forall|s: State, side: Side, number: nat, card: nat, ability: nat, target: Option<
        Target<nat>,
    >|
        !on_field(s.player(side).battlefield, number) ==> #[trigger] rebuild(
            s,
            seq![Event::Activation(side, number, card, ability, target)],
        ) is None
    &&& forall|s: State, side: Side, card: nat|
        side != s.active ==> #[trigger] rebuild(s, seq![Event::Drawn(side, card)]) is None
    &&& forall|s: State, side: Side, card: nat, number: nat|
        #[trigger] rebuild(s, seq![Event::Entering(side, card, number)]) is None
    &&& forall|s: State|
        s.stack.len() == 0 ==> #[trigger] rebuild(s, seq![Event::Resolving]) is None
    &&& forall|s: State, side: Side, what: Awaited|
        #[trigger] rebuild(s, seq![Event::Await(side, what)]) is Some ==> match what {
            Awaited::Keep(_) => chooser(s) == Some(side),
            Awaited::Blocks => side == s.active.spec_other(),
            _ => side == s.active,
        }
    &&& forall|s: State, turn: nat, side: Side|
        #[trigger] rebuild(s, seq![Event::TurnBegun(turn, side)]) is Some ==> side
            == s.active.spec_other()
    &&& forall|s: State, side: Side|
        #[trigger] rebuild(s, seq![Event::PoolEmptied(side)]) is Some ==> s.player(side).pool
            != no_mana()
    &&& forall|s: State, side: Side, passed: bool|
        #[trigger] rebuild(s, seq![Event::GivenPriority(side, passed)]) is Some ==> side
            == if passed {
            s.actor().spec_other()
        } else {
            holder(s, blank())
        }
    &&& forall|s: State, side: Side, amount: nat|
        #[trigger] rebuild(s, Seq::empty().push(Event::Resolving).push(Event::LifeGained(side, amount))) is Some
            ==> s.stack.len() > 0 && side == s.stack.last().controller
    // A gain in combat is of a player with a creature there with lifelink.
    &&& forall|s: State, side: Side, amount: nat|
        #[trigger] rebuild(s, seq![Event::LifeGained(side, amount)]) is Some ==> lifelinking(s, side)
}

/// A game's moves from `start`: where it has come to and what they reported.
/// A move that is not legal where it is tried is not made.
pub open spec fn logged(start: State, moves: Seq<Move>) -> (Step<State>, Seq<Event>)
    decreases moves.len(),
{
    if moves.len() == 0 {
        (Step::Next(start), Seq::empty())
    } else {
        let (reached, said) = logged(start, moves.drop_last());
        match reached {
            Step::Next(s) if legal(s, moves.last()) => (
                apply(s, moves.last()),
                said + events(s, moves.last()),
            ),
            _ => (reached, said),
        }
    }
}

/// LOG-1.2: the events of a game's moves, applied in order to its start, give
/// each state the game passes through, and its winner; and a game's opening is
/// such a start.
pub open spec fn LOG_1_2() -> bool {
    &&& forall|start: State, moves: Seq<Move>|
        playable(start) && calm(start) ==> rebuild(start, (#[trigger] logged(start, moves)).1)
            == Some(logged(start, moves).0)
    &&& forall|cards: Seq<Face>, a: Seq<nat>, b: Seq<nat>, seed: u64, g: nat|
        dealable(cards, a) && dealable(cards, b) && cards_sound(cards) ==> {
            let start = #[trigger] opening(cards, a, b, seed, g);
            playable(start) && calm(start)
        }
}

/// A deck of cards the table has, of a size that can be shuffled.
pub open spec fn dealable(cards: Seq<Face>, deck: Seq<nat>) -> bool {
    &&& card_order(deck).len() <= MOST_CARDS
    &&& forall|i: int| 0 <= i < card_order(deck).len() ==> #[trigger] card_order(deck)[i]
        < cards.len()
}

/// The state a move other than a pass has made before priority is given.
pub open spec fn made_of(s: State, m: Move) -> State {
    effect_of_move(s, m)->Next_0
}

/// LOG-1.3: each move reports the events of events.md, in its order. This is
/// that section, bullet by bullet.
pub open spec fn LOG_1_3() -> bool {
    &&& order_of_priority()
    &&& order_of_plays()
    &&& order_of_activating()
    &&& order_of_declaring()
    &&& order_of_discarding()
    &&& order_of_passes()
    &&& order_of_resolving()
    &&& order_of_steps()
    &&& order_of_combat()
}

/// Priority, and keeping a legend.
pub open spec fn order_of_priority() -> bool {
    // Each of a side's creatures that dies, in the order they entered.
    &&& forall|cards: Seq<Face>, p: Player, side: Side|
        #[trigger] deaths(cards, p, side) == p.battlefield.filter(
            |x: Permanent<nat>| dies(cards, x),
        ).map_values(
            |x: Permanent<nat>|
                Event::Died(
                    side,
                    x.number,
                    x.card,
                    if toughness(cards, x) == 0 {
                        Death::Toughness
                    } else {
                        Death::Damage
                    },
                ),
        )
    // The legends not kept are the others of the card kept.
    &&& forall|card: nat, number: nat, x: Permanent<nat>|
        #[trigger] goes_with(card, number)(x) <==> x.card == card && x.number != number
    &&& forall|s: State, side: Side, passed: bool|
        {
            let said = #[trigger] grant_events(s, side, passed);
            let after = State { a: bury(s.cards, s.a), b: bury(s.cards, s.b), ..s };
            &&& s.a.life == 0 ==> said == seq![Event::Lost(Side::A, Loss::NoLife)]
            &&& s.a.life != 0 && s.b.life == 0 ==> said == seq![
                Event::Lost(Side::B, Loss::NoLife),
            ]
            &&& s.a.life != 0 && s.b.life != 0 ==> said == deaths(s.cards, s.a, Side::A) + deaths(
                s.cards,
                s.b,
                Side::B,
            ) + seq![
                match chooser(after) {
                    Some(owner) => Event::Await(owner, Awaited::Keep(side)),
                    None => Event::GivenPriority(side, passed),
                },
            ]
        }
    &&& forall|s: State, number: nat|
        {
            let me = s.player(s.actor());
            let card = me.battlefield[find(me.battlefield, number)].card;
            #[trigger] events(s, Move::Keep(number)) == me.battlefield.filter(
                goes_with(card, number),
            ).map_values(
                |p: Permanent<nat>| Event::Died(s.actor(), p.number, p.card, Death::Legend),
            ) + grant_events(made_of(s, Move::Keep(number)), s.active, false)
        }
}

/// A land, and casting.
pub open spec fn order_of_plays() -> bool {
    &&& forall|s: State, card: nat|
        #[trigger] events(s, Move::PlayLand(card)) == seq![
            Event::LandPlayed(s.actor(), card, s.next),
        ] + grant_events(made_of(s, Move::PlayLand(card)), s.actor(), false)
    &&& forall|s: State, card: nat, spend: Five<nat>, target: Option<Target<nat>>|
        #[trigger] events(s, Move::Cast(card, spend, target)) == seq![
            Event::SpellCast(s.actor(), card, target),
            Event::ManaSpent(s.actor(), spend),
        ] + grant_events(made_of(s, Move::Cast(card, spend, target)), s.actor(), false)
}

/// Activating an ability.
pub open spec fn order_of_activating() -> bool {
    forall|
        s: State,
        number: nat,
        ability: nat,
        spend: Five<nat>,
        target: Option<Target<nat>>,
    |
        {
            let m = Move::Activate(number, ability, spend, target);
            let side = s.actor();
            let me = s.player(side);
            let card = me.battlefield[find(me.battlefield, number)].card;
            let used = s.cards[card as int].abilities[ability as int];
            #[trigger] events(s, Move::Activate(number, ability, spend, target)) == (if used.cost.filter(|part: Part| part is Mana).len() > 0 {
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
            }) + grant_events(made_of(s, m), side, false)
        }
}

/// Attacks, blocks and assigning damage.
pub open spec fn order_of_declaring() -> bool {
    &&& forall|s: State, number: nat|
        {
            let me = s.player(s.actor());
            let p = me.battlefield[find(me.battlefield, number)];
            #[trigger] events(s, Move::Attack(number)) == (if s.cards[p.card as int].keywords.vigilance
                || p.granted.vigilance {
                Seq::empty()
            } else {
                seq![Event::BecameTapped(number)]
            }) + seq![Event::Declared(number)]
        }
    &&& forall|s: State, blocker: nat, attacker: nat|
        #[trigger] events(s, Move::Block(blocker, attacker)) == seq![
            Event::Blocked(blocker, attacker),
        ]
    &&& forall|s: State, blocker: nat|
        {
            let t = on_creature(s, blocker, assign_one());
            #[trigger] events(s, Move::Assign(blocker)) == seq![Event::Assigned(blocker)]
                + if left_to_give(t) > 0 {
                Seq::empty()
            } else {
                strike_events(t)
            }
        }
}

/// A discard, and `done` after attacks or blocks.
pub open spec fn order_of_discarding() -> bool {
    &&& forall|s: State, card: nat|
        {
            let side = s.actor();
            let me = s.player(side);
            let t = s.with(
                side,
                Player { hand: without(me.hand, card), graveyard: me.graveyard.push(card), ..me },
            );
            #[trigger] events(s, Move::Discard(card)) == seq![Event::Discarded(side, card)]
                + if t.player(t.active).hand.len() > HAND_LIMIT {
                Seq::empty()
            } else {
                finish_turn_events(t)
            }
        }
    &&& forall|s: State|
        !(s.phase is EarlyDamage || s.phase is CombatDamage) ==> #[trigger] events(s, Move::Done)
            == grant_events(made_of(s, Move::Done), s.active, false)
}

/// The two passes.
pub open spec fn order_of_passes() -> bool {
    forall|s: State|
        {
            let said = #[trigger] events(s, Move::Pass);
            let other = s.actor().spec_other();
            &&& !s.passed ==> said == grant_events(
                State { priority: Some(other), passed: true, ..s },
                other,
                true,
            )
            &&& s.passed && s.stack.len() > 0 ==> said == resolve_events(s)
            &&& s.passed && s.stack.len() == 0 ==> said == advance_events(s)
        }
}

/// Resolving, and each effect.
pub open spec fn order_of_resolving() -> bool {
    &&& forall|s: State|
        {
            let item = s.stack.last();
            let popped = State { stack: s.stack.drop_last(), ..s };
            let effects = effects_of_item(s.cards, item);
            #[trigger] resolve_events(s) == seq![Event::Resolving] + (if creature_spell(
                s.cards,
                item,
            ) {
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
    &&& forall|s: State, item: StackItem<nat>, effects: Seq<Effect>|
        #[trigger] effect_events(s, item, effects) == if effects.len() == 0 {
            Seq::empty()
        } else {
            effect_events(s, item, effects.drop_last()) + act_events(
                run_effects(s, item, effects.drop_last()),
                item,
                effects.last(),
            )
        }
    &&& forall|s: State, item: StackItem<nat>, effect: Effect|
        #[trigger] act_events(s, item, effect) == match effect {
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
    &&& forall|s: State, item: StackItem<nat>, n: nat, target: Target<nat>|
        {
            let traits = s.cards[item.card as int].keywords;
            let source = if item.ability is None {
                Source::Spell(item.card)
            } else {
                Source::Permanent(item.source)
            };
            let link = traits.lifelink || source_has(s, item, Grant::Lifelink);
            #[trigger] affect_events(s, item, Effect::Damage(n), target) == gained(
                item.controller,
                if link {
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
        }
    &&& forall|s: State, item: StackItem<nat>, g: Grant, c: nat|
        #[trigger] affect_events(s, item, Effect::Grant(g), Target::Creature(c)) == seq![
            Event::Granting(c, g),
        ]
    &&& forall|s: State, item: StackItem<nat>, p: nat, t: nat, c: nat|
        #[trigger] affect_events(s, item, Effect::Pump(p, t), Target::Creature(c)) == seq![
            Event::Pumped(c, p, t),
        ]
    // Destroying reports nothing of an indestructible creature.
    &&& forall|s: State, item: StackItem<nat>, b: bool, a: bool, most: Option<nat>, c: nat|
        #[trigger] affect_events(s, item, Effect::Destroy(b, a, most), Target::Creature(c)) == {
            let side = if on_field(s.a.battlefield, c) {
                Side::A
            } else {
                Side::B
            };
            let field = s.player(side).battlefield;
            let p = field[find(field, c)];
            if s.cards[p.card as int].keywords.indestructible || p.granted.indestructible {
                Seq::<Event>::empty()
            } else {
                seq![Event::Destroyed(side, c, p.card)]
            }
        }
}

/// A step ending and the next beginning, and the end of a turn.
pub open spec fn order_of_steps() -> bool {
    &&& forall|s: State, phase: Phase|
        #[trigger] enter_events(s, phase) == (if s.a.pool == no_mana() {
            Seq::empty()
        } else {
            seq![Event::PoolEmptied(Side::A)]
        }) + (if s.b.pool == no_mana() {
            Seq::empty()
        } else {
            seq![Event::PoolEmptied(Side::B)]
        }) + seq![Event::StepBegun(phase)]
    &&& forall|s: State|
        {
            let said = #[trigger] advance_events(s);
            let then = |phase: Phase|
                enter_events(s, phase) + grant_events(
                    give(enter(s, phase), s.active),
                    s.active,
                    false,
                );
            let drawing = give(enter(s, Phase::Draw), s.active);
            let library = drawing.player(s.active).library;
            let damage = enter(s, next_damage(s));
            let main = give(enter(s, Phase::SecondMain), s.active);
            let cleaning = enter(s, Phase::Cleanup);
            &&& s.phase is Upkeep && s.turn == 1 ==> said == then(Phase::Draw)
            &&& s.phase is Upkeep && s.turn != 1 && library.len() == 0 ==> said == enter_events(
                s,
                Phase::Draw,
            ) + seq![Event::Lost(s.active, Loss::EmptyLibrary)]
            &&& s.phase is Upkeep && s.turn != 1 && library.len() > 0 ==> said == enter_events(
                s,
                Phase::Draw,
            ) + seq![Event::Drawn(s.active, library[0])] + grant_events(
                drawing.with(s.active, draw(drawing.player(s.active))),
                s.active,
                false,
            )
            &&& s.phase is Draw ==> said == then(Phase::FirstMain)
            &&& s.phase is FirstMain ==> said == then(Phase::BeginCombat)
            &&& s.phase is BeginCombat ==> said == enter_events(s, Phase::DeclareAttackers)
                + seq![Event::Await(s.active, Awaited::Attacks)]
            &&& s.phase is DeclareAttackers && s.attacked ==> said == enter_events(
                s,
                Phase::DeclareBlockers,
            ) + seq![Event::Await(s.active.spec_other(), Awaited::Blocks)]
            &&& s.phase is DeclareAttackers && !s.attacked ==> said == then(Phase::EndCombat)
            &&& (s.phase is DeclareBlockers || s.phase is EarlyDamage) ==> said == enter_events(
                s,
                next_damage(s),
            ) + if left_to_give(damage) > 0 {
                seq![Event::Await(s.active, Awaited::Division)]
            } else {
                strike_events(damage)
            }
            &&& s.phase is CombatDamage ==> said == then(Phase::EndCombat)
            &&& s.phase is EndCombat ==> said == enter_events(s, Phase::SecondMain) + seq![
                Event::CombatEnded,
            ] + grant_events(
                State {
                    a: all_permanents(main.a, |p: Permanent<nat>| leave_combat(p)),
                    b: all_permanents(main.b, |p: Permanent<nat>| leave_combat(p)),
                    ..main
                },
                s.active,
                false,
            )
            &&& s.phase is SecondMain ==> said == then(Phase::End)
            &&& s.phase is End ==> said == enter_events(s, Phase::Cleanup) + if cleaning.player(
                s.active,
            ).hand.len() > HAND_LIMIT {
                seq![Event::Await(s.active, Awaited::Discard)]
            } else {
                finish_turn_events(cleaning)
            }
        }
    &&& forall|s: State|
        {
            let other = s.active.spec_other();
            #[trigger] finish_turn_events(s) == seq![
                Event::CleanedUp,
                Event::TurnBegun(s.turn + 1, other),
                Event::Untapped(other),
            ] + enter_events(s, Phase::Upkeep) + grant_events(end_turn(s), other, false)
        }
}

/// Combat damage, and the priority after it.
pub open spec fn order_of_combat() -> bool {
    &&& forall|s: State|
        #[trigger] combat_events(s) == seq![Event::CombatDealt] + gained(Side::A, gain(s, Side::A))
            + gained(Side::B, gain(s, Side::B)) + s.player(s.active).battlefield.map_values(
            |p: Permanent<nat>| attacker_events(s, p),
        ).flatten() + s.player(s.active.spec_other()).battlefield.map_values(
            |q: Permanent<nat>| blocker_events(s, q),
        ).flatten()
    &&& forall|s: State|
        #[trigger] strike_events(s) == combat_events(s) + grant_events(
            combat_damage(s),
            s.active,
            false,
        )
    &&& forall|s: State|
        s.phase is EarlyDamage || s.phase is CombatDamage ==> #[trigger] events(s, Move::Done)
            == strike_events(s)
    // One hit for each positive share, and one gain for each positive total.
    &&& forall|source: Source, to: Target<nat>, amount: nat, deathtouch: bool|
        #[trigger] dealt(source, to, amount, deathtouch) == if amount > 0 {
            seq![Event::Damaged(source, to, amount, deathtouch)]
        } else {
            Seq::<Event>::empty()
        }
    &&& forall|side: Side, amount: nat|
        #[trigger] gained(side, amount) == if amount > 0 {
            seq![Event::LifeGained(side, amount)]
        } else {
            Seq::<Event>::empty()
        }
    // An attacker's hits: on its blockers in their order, then on the player.
    &&& forall|s: State, p: Permanent<nat>|
        #[trigger] attacker_events(s, p) == {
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
                Seq::<Event>::empty()
            }
        }
    &&& forall|s: State, q: Permanent<nat>|
        #[trigger] blocker_events(s, q) == {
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
                        Seq::<Event>::empty()
                    }
                },
                _ => Seq::<Event>::empty(),
            }
        }
}

/// A `die` or `lose` says a rule that applies to the state it is applied to.
pub open spec fn justified(s: State, e: Event) -> bool {
    match e {
        Event::Died(side, number, card, rule) => exists|i: int|
            0 <= i < s.player(side).battlefield.len() && {
                let p = #[trigger] s.player(side).battlefield[i];
                &&& p.number == number && p.card == card
                &&& ground(s.cards, s.player(side).battlefield, i, rule)
            },
        Event::Lost(side, Loss::NoLife) => s.player(side).life == 0,
        Event::Lost(side, Loss::EmptyLibrary) => s.player(side).library.len() == 0,
        _ => true,
    }
}

/// Why the permanent in place `i` leaves.
pub open spec fn ground(cards: Seq<Face>, field: Seq<Permanent<nat>>, i: int, rule: Death) -> bool {
    let p = field[i];
    match rule {
        Death::Toughness => is_creature(cards, p) && toughness(cards, p) == 0,
        Death::Damage => {
            &&& is_creature(cards, p) && toughness(cards, p) > 0
            &&& !(cards[p.card as int].keywords.indestructible || p.granted.indestructible)
            &&& p.touched || p.damage >= toughness(cards, p)
        },
        Death::Legend => cards[p.card as int].supertypes.legendary && exists|j: int|
            0 <= j < field.len() && j != i && (#[trigger] field[j]).card == p.card,
    }
}

/// `e`, if damage, is `p`'s, with deathtouch when `p` has it.
pub open spec fn dealt_by(cards: Seq<Face>, p: Permanent<nat>, e: Event) -> bool {
    e matches Event::Damaged(source, _, _, deathtouch) ==> source == Source::Permanent(p.number)
        && deathtouch == has_deathtouch(cards, p)
}

/// LOG-1.4: the rule on a `die` or `lose` applies where it is reported, and the
/// source of `damage` is the permanent that dealt it, by its ability or in
/// combat, or the instant that did. Only a creature is declared to attack or
/// block.
pub open spec fn LOG_1_4() -> bool {
    &&& forall|s: State, m: Move, k: int|
        playable(s) && calm(s) && legal(s, m) && 0 <= k < events(s, m).len() ==> (#[trigger] replay(
            s,
            events(s, m).take(k),
        ) matches Some(Step::Next(mid)) && justified(mid, events(s, m)[k]))
    &&& forall|s: State, i: int|
        s.stack.len() > 0 && 0 <= i < resolve_events(s).len() ==> (#[trigger] resolve_events(s)[i]
            matches Event::Damaged(source, _, _, _) ==> source == if s.stack.last().ability is None {
            Source::Spell(s.stack.last().card)
        } else {
            Source::Permanent(s.stack.last().source)
        })
    &&& forall|s: State, i: int|
        0 <= i < combat_events(s).len() && (#[trigger] combat_events(s)[i]) is Damaged ==> exists|
            p: Permanent<nat>,
        |
            {
                &&& s.a.battlefield.contains(p) || s.b.battlefield.contains(p)
                &&& !(p.combat is Idle)
                &&& #[trigger] dealt_by(s.cards, p, combat_events(s)[i])
            }
    &&& forall|s: State, number: nat|
        {
            let field = s.player(s.actor()).battlefield;
            #[trigger] legal(s, Move::Attack(number)) ==> is_creature(
                s.cards,
                field[find(field, number)],
            )
        }
    &&& forall|s: State, blocker: nat, attacker: nat|
        {
            let field = s.player(s.actor()).battlefield;
            #[trigger] legal(s, Move::Block(blocker, attacker)) ==> is_creature(
                s.cards,
                field[find(field, blocker)],
            )
        }
}

} // verus!
