//! The code that plays, held to [`crate::rules`] by what each function
//! `ensures`.

#[cfg(verus_only)]
use crate::cards::*;
use crate::cards::Five;
use crate::deck_list::Deck;
#[cfg(verus_only)]
use crate::deck_list::entries_of;
#[cfg(verus_only)]
use crate::catalog::lemma_catalog_bounds;
#[cfg(verus_only)]
use crate::proofs::lemma_names_distinct;
use crate::load::read_catalog;
use crate::greedy::{least, Catalog};
#[cfg(verus_only)]
use crate::greedy::limited;
use crate::load::Card;
#[cfg(verus_only)]
use crate::load::{faces_of, widen};
#[cfg(verus_only)]
use crate::moves::*;
#[cfg(verus_only)]
use crate::proofs::*;
#[cfg(verus_only)]
use crate::deck::*;
use crate::rules::*;
use crate::strategy::{Greedy, Sight};
#[cfg(verus_only)]
use crate::strategy::*;
use std::rc::Rc;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
use turn_game::{play_out, Game, Side, Step};
use vstd::prelude::*;
#[cfg(verus_only)]
use vstd::seq_lib::*;

verus! {

/// A move, as the program makes it.
pub type Action = AnyMove<usize, Five<u16>>;

impl View for AnyMove<usize, Five<u16>> {
    type V = Move;

    open spec fn view(&self) -> Move {
        match *self {
            AnyMove::PlayLand(card) => AnyMove::PlayLand(card as nat),
            AnyMove::Activate(place, colour, spend) => AnyMove::Activate(
                place as nat,
                colour as nat,
                widen(spend),
            ),
            AnyMove::Cast(card, spend) => AnyMove::Cast(card as nat, widen(spend)),
            AnyMove::Pass => AnyMove::Pass,
        }
    }
}

pub open spec fn card_in(card: HandCard<usize>) -> HandCard<nat> {
    match card {
        HandCard::Known(card) => HandCard::Known(card as nat),
        HandCard::Unknown => HandCard::Unknown,
    }
}

pub open spec fn permanent(p: Permanent<usize>) -> Permanent<nat> {
    Permanent { card: p.card as nat, tapped: p.tapped, since_turn_began: p.since_turn_began }
}

pub open spec fn hand_of(hand: Seq<HandCard<usize>>) -> Seq<HandCard<nat>> {
    hand.map_values(|card: HandCard<usize>| card_in(card))
}

pub open spec fn field_of(battlefield: Seq<Permanent<usize>>) -> Seq<Permanent<nat>> {
    battlefield.map_values(|p: Permanent<usize>| permanent(p))
}

pub open spec fn counts_of(counts: Seq<u16>) -> Seq<nat> {
    counts.map_values(|count: u16| count as nat)
}

pub open spec fn cards_of(cards: Seq<usize>) -> Seq<nat> {
    cards.map_values(|card: usize| card as nat)
}

/// Every card of `hand` is known, and in the file of `n`.
pub open spec fn all_known(hand: Seq<HandCard<usize>>, n: nat) -> bool {
    forall|i: int|
        0 <= i < hand.len() ==> (#[trigger] hand[i] matches HandCard::Known(card) && card < n)
}

pub open spec fn all_cards(battlefield: Seq<Permanent<usize>>, n: nat) -> bool {
    forall|i: int| 0 <= i < battlefield.len() ==> (#[trigger] battlefield[i]).card < n
}

const NO_MANA: Five<u16> = Five { w: 0, u: 0, b: 0, r: 0, g: 0 };

/// One player's side of the table.
pub struct Seat {
    life: u8,
    deck: Vec<u16>,
    hand: Vec<HandCard<usize>>,
    library: Vec<usize>,
    /// How many cards of `library` have been drawn.
    drawn: usize,
    battlefield: Vec<Permanent<usize>>,
    pool: Five<u16>,
    land_allowance: u8,
    lands_played: u8,
}

impl View for Seat {
    type V = Player;

    closed spec fn view(&self) -> Player {
        Player {
            life: self.life as nat,
            deck: counts_of(self.deck@),
            hand: hand_of(self.hand@),
            library: cards_of(self.library@.skip(self.drawn as int)),
            battlefield: field_of(self.battlefield@),
            pool: widen(self.pool),
            land_allowance: self.land_allowance as nat,
            lands_played: self.lands_played as nat,
        }
    }
}

impl Seat {
    /// What keeps the arithmetic in range: nothing is held or in play that was
    /// not drawn, and no mana is unspent that no permanent was tapped for.
    spec fn wf(&self, n: nat) -> bool {
        &&& self.drawn <= self.library@.len() <= MOST_CARDS
        &&& forall|i: int| 0 <= i < self.library@.len() ==> #[trigger] self.library@[i] < n
        &&& all_known(self.hand@, n)
        &&& all_cards(self.battlefield@, n)
        &&& self.hand@.len() + self.battlefield@.len() <= self.drawn
        &&& mana_total(widen(self.pool)) + untapped_things(self@) <= self.battlefield@.len()
        &&& self.lands_played <= self.land_allowance
        &&& self.deck@.len() == n
    }

    // Spec: MANA-3.1
    // Why: emptying a pool keeps a seat in order.
    proof fn lemma_emptied(&self, before: Seat, n: nat)
        requires
            before.wf(n),
            *self == (Seat { pool: NO_MANA, ..before }),
        ensures
            self.wf(n),
            self@ == (Player { pool: no_mana(), ..before@ }),
    {
        assert(widen(NO_MANA) == no_mana());
    }

    /// The pool empties.
    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn empty_pool(&mut self, n: Ghost<nat>)
        requires
            old(self).wf(n@),
        ensures
            final(self).wf(n@),
            final(self)@ == (Player { pool: no_mana(), ..old(self)@ }),
            final(self).drawn == old(self).drawn,
            final(self).library == old(self).library,
            final(self).life == old(self).life,
    {
        self.pool = NO_MANA;
        proof {
            self.lemma_emptied(*old(self), n@);
        }
    }

    #[cfg_attr(not(verus_only), allow(unused_variables))]
    fn draw(&mut self, n: Ghost<nat>)
        requires
            old(self).wf(n@),
            old(self).drawn < old(self).library@.len(),
        ensures
            final(self).wf(n@),
            final(self).drawn == old(self).drawn + 1,
            final(self).library == old(self).library,
            final(self)@ == (Player {
                hand: old(self)@.hand.push(HandCard::Known(old(self)@.library[0])),
                library: old(self)@.library.drop_first(),
                ..old(self)@
            }),
    {
        let card = self.library[self.drawn];
        self.hand.push(HandCard::Known(card));
        self.drawn += 1;
        assert(self@.hand =~= old(self)@.hand.push(HandCard::Known(card as nat)));
        assert(self@.library =~= old(self)@.library.drop_first());
    }

    fn deal(deck: Vec<u16>, library: Vec<usize>) -> (seat: Seat)
        requires
            library@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < library@.len() ==> #[trigger] library@[i] < deck@.len(),
        ensures
            seat.wf(deck@.len()),
            seat@ == deal(counts_of(deck@), cards_of(library@)),
    {
        let ghost n = deck@.len();
        let ghost order = cards_of(library@);
        let ghost counts = counts_of(deck@);
        let count = if library.len() < OPENING_HAND as usize {
            library.len()
        } else {
            OPENING_HAND as usize
        };
        let mut seat = Seat {
            life: STARTING_LIFE,
            deck,
            hand: Vec::new(),
            library,
            drawn: 0,
            battlefield: Vec::new(),
            pool: NO_MANA,
            land_allowance: LAND_ALLOWANCE,
            lands_played: 0,
        };
        proof {
            lemma_untapped_bound(seat@);
            assert(widen(NO_MANA) == no_mana());
            assert(seat@.hand =~= order.take(0).map_values(|card: nat| HandCard::Known(card)));
            assert(seat@.library =~= order.skip(0));
            assert(seat@.battlefield =~= Seq::empty());
        }
        while seat.drawn < count
            invariant
                seat.wf(n),
                seat.drawn <= count <= seat.library@.len(),
                seat.library@ == library@,
                order == cards_of(library@),
                seat@ == (Player {
                    life: STARTING_LIFE as nat,
                    deck: counts,
                    hand: order.take(seat.drawn as int).map_values(
                        |card: nat| HandCard::Known(card),
                    ),
                    library: order.skip(seat.drawn as int),
                    battlefield: Seq::empty(),
                    pool: no_mana(),
                    land_allowance: LAND_ALLOWANCE as nat,
                    lands_played: 0,
                }),
            decreases count - seat.drawn,
        {
            let ghost i = seat.drawn as int;
            seat.draw(Ghost(n));
            assert(order.take(i + 1).map_values(|card: nat| HandCard::Known(card)) =~= order.take(
                i,
            ).map_values(|card: nat| HandCard::Known(card)).push(HandCard::Known(order[i])));
            assert(order.skip(i).drop_first() =~= order.skip(i + 1));
        }
        seat
    }

    /// Takes the first `card` from the hand.
    fn discard(&mut self, card: usize)
        requires
            copies_in(old(self)@.hand, card as nat) > 0,
        ensures
            final(self).hand@.len() + 1 == old(self).hand@.len(),
            forall|n: nat| all_known(old(self).hand@, n) ==> all_known(final(self).hand@, n),
            final(self)@ == (Player { hand: without(old(self)@.hand, card as nat), ..old(self)@ }),
            *final(self) == (Seat { hand: final(self).hand, ..*old(self) }),
    {
        let ghost hand = self@.hand;
        proof {
            lemma_without(hand, card as nat);
        }
        let mut i = 0;
        while i < self.hand.len() && !matches!(self.hand[i], HandCard::Known(held) if held == card)
            invariant
                i <= self.hand@.len(),
                *self == *old(self),
                hand == hand_of(self.hand@),
                place_of(hand, card as nat, 0) == place_of(hand, card as nat, i as int),
                i <= place_of(hand, card as nat, 0) < hand.len(),
                hand[place_of(hand, card as nat, 0)] == HandCard::Known(card as nat),
            decreases self.hand@.len() - i,
        {
            assert(hand[i as int] == card_in(self.hand@[i as int]));
            i += 1;
        }
        assert(i < hand.len());
        assert(hand[i as int] == card_in(self.hand@[i as int]));
        self.hand.remove(i);
        assert(self@.hand =~= without(hand, card as nat));
    }

    /// Pays for `card`, which leaves the hand to be a spell.
    fn cast(&mut self, card: usize, spend: Five<u16>) -> (spell: Spell<usize>)
        requires
            copies_in(old(self)@.hand, card as nat) > 0,
            forall|k: int| 0 <= k < 5 ==> #[trigger] spend.at(k) <= old(self).pool.at(k),
        ensures
            spell.card == card,
            final(self).hand@.len() + 1 == old(self).hand@.len(),
            forall|n: nat| all_known(old(self).hand@, n) ==> all_known(final(self).hand@, n),
            mana_total(widen(final(self).pool)) + mana_total(widen(spend)) == mana_total(
                widen(old(self).pool),
            ),
            final(self)@ == (Player {
                hand: without(old(self)@.hand, card as nat),
                pool: five(|k: int| (old(self)@.pool.at(k) - widen(spend).at(k)) as nat),
                ..old(self)@
            }),
            *final(self) == (Seat { hand: final(self).hand, pool: final(self).pool, ..*old(self) }),
    {
        assert(spend.at(0) <= self.pool.at(0) && spend.at(1) <= self.pool.at(1));
        assert(spend.at(2) <= self.pool.at(2) && spend.at(3) <= self.pool.at(3));
        assert(spend.at(4) <= self.pool.at(4));
        let pool = self.pool;
        self.pool = Five {
            w: pool.w - spend.w,
            u: pool.u - spend.u,
            b: pool.b - spend.b,
            r: pool.r - spend.r,
            g: pool.g - spend.g,
        };
        assert(widen(self.pool) =~= five(
            |k: int| (widen(pool).at(k) - widen(spend).at(k)) as nat,
        ));
        self.discard(card);
        Spell { card }
    }

    /// A resolving spell becomes a creature.
    fn resolve(&mut self, spell: Spell<usize>)
        ensures
            final(self).battlefield@ == old(self).battlefield@.push(
                Permanent { card: spell.card, tapped: false, since_turn_began: false },
            ),
            final(self)@ == (Player {
                battlefield: old(self)@.battlefield.push(arriving(spell.card as nat)),
                ..old(self)@
            }),
            untapped_things(final(self)@) == untapped_things(old(self)@) + 1,
            *final(self) == (Seat { battlefield: final(self).battlefield, ..*old(self) }),
    {
        self.arrive(spell.card);
    }

    /// A card comes onto the battlefield.
    fn arrive(&mut self, card: usize)
        ensures
            final(self).battlefield@ == old(self).battlefield@.push(
                Permanent { card, tapped: false, since_turn_began: false },
            ),
            final(self)@ == (Player {
                battlefield: old(self)@.battlefield.push(arriving(card as nat)),
                ..old(self)@
            }),
            untapped_things(final(self)@) == untapped_things(old(self)@) + 1,
            *final(self) == (Seat { battlefield: final(self).battlefield, ..*old(self) }),
    {
        proof {
            lemma_filter_added(
                self@.battlefield,
                arriving(card as nat),
                |x: Permanent<nat>| !x.tapped,
            );
        }
        self.battlefield.push(Permanent { card, tapped: false, since_turn_began: false });
        assert(self@.battlefield =~= old(self)@.battlefield.push(arriving(card as nat)));
    }

    /// Taps the permanent in `place`.
    fn tap(&mut self, place: usize)
        requires
            place < old(self).battlefield@.len(),
            !old(self).battlefield@[place as int].tapped,
        ensures
            final(self).battlefield@.len() == old(self).battlefield@.len(),
            forall|n: nat|
                all_cards(old(self).battlefield@, n) ==> all_cards(final(self).battlefield@, n),
            final(self)@ == (Player {
                battlefield: old(self)@.battlefield.update(
                    place as int,
                    Permanent { tapped: true, ..old(self)@.battlefield[place as int] },
                ),
                ..old(self)@
            }),
            untapped_things(final(self)@) + 1 == untapped_things(old(self)@),
            *final(self) == (Seat { battlefield: final(self).battlefield, ..*old(self) }),
    {
        let ghost before = self.battlefield@;
        let p = self.battlefield[place];
        proof {
            lemma_filter_update(
                self@.battlefield,
                place as int,
                permanent(Permanent { tapped: true, ..p }),
                |x: Permanent<nat>| !x.tapped,
            );
        }
        self.battlefield.set(place, Permanent { tapped: true, ..p });
        assert(self@.battlefield =~= old(self)@.battlefield.update(
            place as int,
            Permanent { tapped: true, ..old(self)@.battlefield[place as int] },
        ));
        assert forall|n: nat| #[trigger] all_cards(before, n) implies all_cards(self.battlefield@, n) by {
            assert forall|j: int| 0 <= j < self.battlefield@.len() implies (
            #[trigger] self.battlefield@[j]).card < n by {
                assert(before[j].card < n);
            }
        }
    }

    /// Untaps everything, which is then had since the turn began.
    fn untap(&mut self)
        ensures
            final(self).battlefield@.len() == old(self).battlefield@.len(),
            forall|n: nat|
                all_cards(old(self).battlefield@, n) ==> all_cards(final(self).battlefield@, n),
            final(self)@ == (Player {
                battlefield: old(self)@.battlefield.map_values(
                    |p: Permanent<nat>| Permanent { tapped: false, since_turn_began: true, ..p },
                ),
                lands_played: 0,
                ..old(self)@
            }),
            *final(self) == (Seat {
                battlefield: final(self).battlefield,
                lands_played: 0,
                ..*old(self)
            }),
    {
        let ghost before = self.battlefield@;
        let mut i = 0;
        while i < self.battlefield.len()
            invariant
                i <= self.battlefield@.len() == before.len(),
                before == old(self).battlefield@,
                forall|j: int|
                    0 <= j < i ==> #[trigger] self.battlefield@[j] == (Permanent {
                        tapped: false,
                        since_turn_began: true,
                        ..before[j]
                    }),
                forall|j: int|
                    i <= j < before.len() ==> #[trigger] self.battlefield@[j] == before[j],
                *self == (Seat { battlefield: self.battlefield, ..*old(self) }),
            decreases before.len() - i,
        {
            let card = self.battlefield[i].card;
            self.battlefield.set(i, Permanent { card, tapped: false, since_turn_began: true });
            i += 1;
        }
        self.lands_played = 0;
        assert(self@.battlefield =~= old(self)@.battlefield.map_values(
            |p: Permanent<nat>| Permanent { tapped: false, since_turn_began: true, ..p },
        ));
        assert forall|n: nat| #[trigger] all_cards(before, n) implies all_cards(self.battlefield@, n) by {
            assert forall|j: int| 0 <= j < self.battlefield@.len() implies (
            #[trigger] self.battlefield@[j]).card < n by {
                assert(before[j].card < n);
            }
        }
    }

    /// The untapped creatures had since the turn began attack, becoming tapped. Gives their power, up to more than any life total.
    fn attack(&mut self, cards: &[Card]) -> (power: u32)
        requires
            all_cards(old(self).battlefield@, cards@.len()),
            forall|c: int| 0 <= c < cards@.len() ==> (#[trigger] cards@[c]).power <= 20,
        ensures
            power == smaller(strength(faces_of(cards@), old(self)@.battlefield), 255),
            final(self).battlefield@.len() == old(self).battlefield@.len(),
            all_cards(final(self).battlefield@, cards@.len()),
            untapped_things(final(self)@) <= untapped_things(old(self)@),
            final(self)@ == (Player {
                battlefield: old(self)@.battlefield.map_values(
                    |p: Permanent<nat>|
                        if attacks(faces_of(cards@), p) {
                            Permanent { tapped: true, ..p }
                        } else {
                            p
                        },
                ),
                ..old(self)@
            }),
            *final(self) == (Seat { battlefield: final(self).battlefield, ..*old(self) }),
    {
        let ghost before = self.battlefield@;
        let ghost faces = faces_of(cards@);
        let ghost powers = Seq::new(
            before.len(),
            |i: int|
                if attacks(faces, permanent(before[i])) {
                    faces[before[i].card as int].power
                } else {
                    0
                },
        );
        let ghost open = |x: Permanent<nat>| !x.tapped;
        let mut power: u32 = 0;
        let mut i = 0;
        while i < self.battlefield.len()
            invariant
                i <= self.battlefield@.len() == before.len(),
                before == old(self).battlefield@,
                faces == faces_of(cards@),
                open == (|x: Permanent<nat>| !x.tapped),
                powers == Seq::new(
                    before.len(),
                    |i: int|
                        if attacks(faces, permanent(before[i])) {
                            faces[before[i].card as int].power
                        } else {
                            0
                        },
                ),
                all_cards(before, cards@.len()),
                forall|c: int| 0 <= c < cards@.len() ==> (#[trigger] cards@[c]).power <= 20,
                power == smaller(total(powers.take(i as int)), 255),
                forall|j: int|
                    0 <= j < i ==> #[trigger] self.battlefield@[j] == if attacks(
                        faces,
                        permanent(before[j]),
                    ) {
                        Permanent { tapped: true, ..before[j] }
                    } else {
                        before[j]
                    },
                forall|j: int|
                    i <= j < before.len() ==> #[trigger] self.battlefield@[j] == before[j],
                field_of(self.battlefield@).filter(open).len() <= field_of(before).filter(
                    open,
                ).len(),
                *self == (Seat { battlefield: self.battlefield, ..*old(self) }),
            decreases before.len() - i,
        {
            let p = self.battlefield[i];
            assert(before[i as int] == p);
            assert(p.card < cards@.len());
            assert(faces[p.card as int] == face(cards@[p.card as int]@));
            proof {
                assert(powers.take(i + 1).drop_last() =~= powers.take(i as int));
            }
            let card = &cards[p.card];
            if !card.land && !p.tapped && p.since_turn_began {
                power = least(power + card.power as u32, 255);
                let tapped = Permanent { tapped: true, ..p };
                proof {
                    let was = field_of(self.battlefield@);
                    lemma_filter_update(was, i as int, permanent(tapped), open);
                    assert(field_of(self.battlefield@.update(i as int, tapped)) =~= was.update(
                        i as int,
                        permanent(tapped),
                    ));
                }
                self.battlefield.set(i, tapped);
            }
            i += 1;
        }
        proof {
            assert(powers.take(i as int) =~= powers);
            assert(powers =~= Seq::new(
                old(self)@.battlefield.len(),
                |j: int|
                    if attacks(faces, old(self)@.battlefield[j]) {
                        faces[old(self)@.battlefield[j].card as int].power
                    } else {
                        0
                    },
            ));
            assert(self@.battlefield =~= old(self)@.battlefield.map_values(
                |p: Permanent<nat>|
                    if attacks(faces, p) {
                        Permanent { tapped: true, ..p }
                    } else {
                        p
                    },
            ));
        }
        assert forall|j: int| 0 <= j < self.battlefield@.len() implies (
        #[trigger] self.battlefield@[j]).card < cards@.len() by {
            assert(before[j].card < cards@.len());
        }
        power
    }
}

/// The game between two moves.
pub struct Table {
    catalog: Rc<Catalog>,
    mover: Side,
    turn: u32,
    phase: Phase,
    me: Seat,
    them: Seat,
}

/// What the player to move can see: all of it, though the strategy reads only
/// some.
#[cfg_attr(not(verus_only), allow(dead_code))]
pub struct Seen {
    pub catalog: Rc<Catalog>,
    pub turn: u32,
    pub phase: Phase,
    pub my_life: u8,
    pub their_life: u8,
    pub my_deck: Vec<u16>,
    pub my_hand: Vec<HandCard<usize>>,
    pub their_hand: Vec<HandCard<usize>>,
    pub my_battlefield: Vec<Permanent<usize>>,
    pub their_battlefield: Vec<Permanent<usize>>,
    pub my_pool: Five<u16>,
    pub their_pool: Five<u16>,
    pub my_library: usize,
    pub their_library: usize,
    pub my_land_allowance: u8,
    pub my_lands_played: u8,
}

/// The rules of the game, for the `turn-game` layer.
pub struct Magic;

/// The draw of the turn under way, if it is still to come.
spec fn coming(phase: Phase, turn: nat) -> nat {
    if phase is Upkeep && turn > 1 {
        1
    } else {
        0
    }
}

impl Table {
    spec fn fits(&self) -> bool {
        let n = self.catalog.cards@.len();
        &&& self.catalog.wf()
        &&& self.me.wf(n)
        &&& self.them.wf(n)
        &&& !(self.phase is Untap)
        &&& 1 <= self.turn <= 1 + self.me.drawn + self.them.drawn + coming(
            self.phase,
            self.turn as nat,
        )
    }

    /// The phase changes, and both pools empty.
    fn enter(&mut self, phase: Phase)
        requires
            old(self).catalog.wf(),
            old(self).me.wf(old(self).catalog.cards@.len()),
            old(self).them.wf(old(self).catalog.cards@.len()),
        ensures
            final(self).me.wf(old(self).catalog.cards@.len()),
            final(self).them.wf(old(self).catalog.cards@.len()),
            final(self).catalog == old(self).catalog,
            final(self).turn == old(self).turn,
            final(self).mover == old(self).mover,
            final(self).phase == phase,
            final(self).me.drawn == old(self).me.drawn,
            final(self).them.drawn == old(self).them.drawn,
            final(self).me.library == old(self).me.library,
            Magic::model(*final(self)) == enter(Magic::model(*old(self)), phase),
    {
        let ghost n = self.catalog.cards@.len();
        self.phase = phase;
        self.me.empty_pool(Ghost(n));
        self.them.empty_pool(Ghost(n));
    }

    /// Goes on to the next phase.
    fn pass(self) -> (step: Step<Table>)
        requires
            self.fits(),
        ensures
            match step {
                Step::Next(table) => table.fits() && pass(Magic::model(self)) == Step::Next(
                    Magic::model(table),
                ),
                Step::Won(side) => pass(Magic::model(self)) == Step::<State>::Won(side),
            },
    {
        let ghost n = self.catalog.cards@.len();
        let ghost s = Magic::model(self);
        let mut table = self;
        match table.phase {
            // No table stands in the untap phase.
            Phase::Untap | Phase::Upkeep => {
                table.enter(Phase::Draw);
                if table.turn != 1 {
                    if table.me.drawn == table.me.library.len() {
                        assert(table.me@.library.len() == 0);
                        return Step::Won(table.mover.other());
                    }
                    assert(table.me@.library.len() > 0);
                    table.me.draw(Ghost(n));
                    assert(Magic::model(table) == draw(enter(s, Phase::Draw)));
                }
                Step::Next(table)
            },
            Phase::Draw => {
                table.enter(Phase::FirstMain);
                Step::Next(table)
            },
            Phase::FirstMain => {
                table.enter(Phase::Combat);
                let ghost entered = Magic::model(table);
                proof {
                    lemma_untapped_bound(table.me@);
                    assert forall|c: int| 0 <= c < n implies (
                    #[trigger] table.catalog.cards@[c]).power <= 20 by {
                        assert(faces_of(table.catalog.cards@)[c].power <= 20);
                    }
                }
                let power = table.me.attack(&table.catalog.cards);
                if table.them.life as u32 <= power {
                    return Step::Won(table.mover);
                }
                table.them.life -= power as u8;
                proof {
                    lemma_untapped_bound(table.them@);
                }
                assert(Magic::model(table) == combat(entered));
                Step::Next(table)
            },
            Phase::Combat => {
                table.enter(Phase::SecondMain);
                Step::Next(table)
            },
            Phase::SecondMain => {
                table.enter(Phase::End);
                Step::Next(table)
            },
            Phase::End => {
                let mut table = Table {
                    catalog: table.catalog,
                    mover: table.mover.other(),
                    turn: table.turn + 1,
                    phase: table.phase,
                    me: table.them,
                    them: table.me,
                };
                let ghost theirs = Magic::model(table);
                table.enter(Phase::Untap);
                proof {
                    lemma_untapped_bound(table.me@);
                }
                table.me.untap();
                proof {
                    lemma_untapped_bound(table.me@);
                }
                assert(Magic::model(table) == untap(enter(theirs, Phase::Untap)));
                table.enter(Phase::Upkeep);
                Step::Next(table)
            },
        }
    }
}

impl Game for Magic {
    type State = Table;

    type Model = State;

    type Seen = Seen;

    type Sight = Sight;

    type Move = Action;

    closed spec fn model(table: Table) -> State {
        State {
            cards: faces_of(table.catalog.cards@),
            mover: table.mover,
            turn: table.turn as nat,
            phase: table.phase,
            me: table.me@,
            them: table.them@,
        }
    }

    open spec fn sight(seen: Seen) -> Sight {
        Sight {
            cards: faces_of(seen.catalog.cards@),
            turn: seen.turn as nat,
            phase: seen.phase,
            my_life: seen.my_life as nat,
            their_life: seen.their_life as nat,
            my_deck: counts_of(seen.my_deck@),
            my_hand: hand_of(seen.my_hand@),
            their_hand: hand_of(seen.their_hand@),
            my_battlefield: field_of(seen.my_battlefield@),
            their_battlefield: field_of(seen.their_battlefield@),
            my_pool: widen(seen.my_pool),
            their_pool: widen(seen.their_pool),
            my_library: seen.my_library as nat,
            their_library: seen.their_library as nat,
            my_land_allowance: seen.my_land_allowance as nat,
            my_lands_played: seen.my_lands_played as nat,
        }
    }

    /// What the strategy's code needs of what it sees.
    open spec fn sound(seen: Seen) -> bool {
        let n = seen.catalog.cards@.len();
        &&& seen.catalog.wf()
        &&& seen.my_deck@.len() == n
        &&& all_known(seen.my_hand@, n)
        &&& all_cards(seen.my_battlefield@, n)
        &&& seen.my_hand@.len() <= MOST_CARDS
        &&& seen.my_battlefield@.len() <= MOST_CARDS
        &&& mana_total(widen(seen.my_pool)) <= MOST_CARDS
    }

    closed spec fn wf(table: Table) -> bool {
        table.fits()
    }

    /// A state the game can be in: see `every_ability_taps`, without which
    /// abilities might never run out; no move is made in the untap phase.
    open spec fn inv(s: State) -> bool {
        playable(s)
    }

    open spec fn mover(s: State) -> Side {
        s.mover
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

    open spec fn count(s: State) -> nat {
        count(s)
    }

    // Spec: PLAY-2, every game ends.
    // Why: the game meets what the layer asks of rules.
    proof fn lemma_rules(s: State, m: Move) {
        lemma_move_counts(s, m);
    }

    // Spec: PLAY-2, every game ends.
    // Why: every table the program makes is a state the game can be in.
    proof fn lemma_wf(table: Table) {
        assert forall|c: int, k: int|
            0 <= c < table.catalog.cards@.len() && 0 <= k < 5 implies (
            #[trigger] faces_of(table.catalog.cards@)[c].mana.at(k) matches Some(cost) ==> taps_in(
                cost,
            ) > 0) by {
            lemma_tapping_cost();
        }
    }

    fn whose(table: &Table) -> (side: Side) {
        table.mover
    }

    fn see(table: &Table) -> (seen: Seen) {
        let mut their_hand = Vec::new();
        while their_hand.len() < table.them.hand.len()
            invariant
                their_hand@.len() <= table.them.hand@.len(),
                forall|i: int|
                    0 <= i < their_hand@.len() ==> #[trigger] their_hand@[i] == HandCard::<
                        usize,
                    >::Unknown,
            decreases table.them.hand@.len() - their_hand@.len(),
        {
            their_hand.push(HandCard::Unknown);
        }
        assert(hand_of(their_hand@) =~= unknown(table.them@.hand));
        proof {
            lemma_untapped_bound(table.me@);
        }
        Seen {
            catalog: Rc::clone(&table.catalog),
            turn: table.turn,
            phase: table.phase,
            my_life: table.me.life,
            their_life: table.them.life,
            my_deck: vstd::slice::slice_to_vec(table.me.deck.as_slice()),
            my_hand: vstd::slice::slice_to_vec(table.me.hand.as_slice()),
            their_hand,
            my_battlefield: vstd::slice::slice_to_vec(table.me.battlefield.as_slice()),
            their_battlefield: vstd::slice::slice_to_vec(table.them.battlefield.as_slice()),
            my_pool: table.me.pool,
            their_pool: table.them.pool,
            my_library: table.me.library.len() - table.me.drawn,
            their_library: table.them.library.len() - table.them.drawn,
            my_land_allowance: table.me.land_allowance,
            my_lands_played: table.me.lands_played,
        }
    }

    fn apply(table: Table, m: Action) -> (step: Step<Table>) {
        let ghost s = Self::model(table);
        let ghost n = table.catalog.cards@.len();
        let mut table = table;
        proof {
            lemma_untapped_bound(table.me@);
        }
        match m {
            AnyMove::PlayLand(card) => {
                table.me.discard(card);
                table.me.arrive(card);
                table.me.lands_played += 1;
                assert(Self::model(table) == apply(s, m@)->Next_0);
                Step::Next(table)
            },
            AnyMove::Activate(place, colour, _) => {
                proof {
                    lemma_tapping_cost();
                    let held = s.me.battlefield[place as int].card as int;
                    assert(s.cards[held].mana.at(colour as int) == Some(tapping()));
                    assert(widen(m->Activate_2).at(0) == 0 && widen(m->Activate_2).at(1) == 0);
                    assert(widen(m->Activate_2).at(2) == 0 && widen(m->Activate_2).at(3) == 0);
                    assert(widen(m->Activate_2).at(4) == 0);
                }
                assert(permanent(table.me.battlefield@[place as int])
                    == s.me.battlefield[place as int]);
                table.me.tap(place);
                let pool = table.me.pool;
                table.me.pool = Five {
                    w: pool.w + if colour == 0 {
                        1u16
                    } else {
                        0
                    },
                    u: pool.u + if colour == 1 {
                        1u16
                    } else {
                        0
                    },
                    b: pool.b + if colour == 2 {
                        1u16
                    } else {
                        0
                    },
                    r: pool.r + if colour == 3 {
                        1u16
                    } else {
                        0
                    },
                    g: pool.g + if colour == 4 {
                        1u16
                    } else {
                        0
                    },
                };
                assert(Self::model(table) == apply(s, m@)->Next_0);
                Step::Next(table)
            },
            AnyMove::Cast(card, spend) => {
                proof {
                    lemma_casting_cost(s.cards[card as int]);
                }
                assert(pays_mana(s.me.pool, widen(spend), s.cards[card as int].cost));
                assert forall|k: int| 0 <= k < 5 implies #[trigger] spend.at(k)
                    <= table.me.pool.at(k) by {
                    assert(widen(spend).at(k) <= s.me.pool.at(k));
                }
                let spell = table.me.cast(card, spend);
                table.me.resolve(spell);
                assert(Self::model(table) == apply(s, m@)->Next_0);
                Step::Next(table)
            },
            AnyMove::Pass => table.pass(),
        }
    }
}

/// How many of each card of the file a deck holds.
fn deck_counts(deck: &Deck) -> (counts: Vec<u16>)
    ensures
        counts_of(counts@) == deck@,
{
    let counts = deck.counts();
    let mut out: Vec<u16> = Vec::new();
    let mut i = 0;
    while i < counts.len()
        invariant
            i <= counts@.len(),
            counts@.map_values(|count: usize| count as nat) == deck@,
            forall|j: int| 0 <= j < counts@.len() ==> #[trigger] counts@[j] <= MOST_CARDS,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == counts@[j],
        decreases counts@.len() - i,
    {
        assert(counts@[i as int] <= MOST_CARDS);
        out.push(counts[i] as u16);
        i += 1;
    }
    assert(counts_of(out@) =~= counts@.map_values(|count: usize| count as nat));
    out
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
/// decks that `a` and `b`, each names with counts, make of the card file `text`.
pub fn play_files(
    text: &[u8],
    a: &[(Vec<u8>, usize)],
    b: &[(Vec<u8>, usize)],
    seed: u64,
    games: u32,
) -> (result: Result<Vec<Side>, Refusal>)
    ensures
        match result {
            Ok(winners) => {
                &&& catalog(text@) is Some
                &&& valid(catalog(text@)->0, entries_of(a@))
                &&& valid(catalog(text@)->0, entries_of(b@))
                &&& winners@ == run(
                    catalog(text@)->0,
                    deck_of(catalog(text@)->0, entries_of(a@)),
                    deck_of(catalog(text@)->0, entries_of(b@)),
                    seed,
                    games as nat,
                )
            },
            Err(Refusal::Cards) => catalog(text@) is None,
            Err(Refusal::DeckA) => catalog(text@) is Some && !valid(
                catalog(text@)->0,
                entries_of(a@),
            ),
            Err(Refusal::DeckB) => catalog(text@) is Some && !valid(
                catalog(text@)->0,
                entries_of(b@),
            ),
        },
{
    let cards = match read_catalog(text) {
        Some(cards) => cards,
        None => return Err(Refusal::Cards),
    };
    proof {
        lemma_catalog_bounds(text@, faces_of(cards@));
        lemma_names_distinct(text@);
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

/// The winners of games 0 to `games - 1`.
// Verus has no specification of `is_multiple_of`.
#[allow(clippy::manual_is_multiple_of)]
#[cfg_attr(not(verus_only), allow(unused_variables))]
fn play(cards: Vec<Card>, a: &Deck, b: &Deck, seed: u64, games: u32) -> (winners: Vec<Side>)
    requires
        limited(faces_of(cards@)),
        a@.len() == cards@.len(),
        b@.len() == cards@.len(),
    ensures
        winners@ == run(faces_of(cards@), a@, b@, seed, games as nat),
{
    let ghost faces = faces_of(cards@);
    let n = cards.len();
    let catalog = Rc::new(Catalog::new(cards));
    let order_a = a.cards();
    let order_b = b.cards();
    let counts_a = deck_counts(a);
    let counts_b = deck_counts(b);
    let mut winners = Vec::new();
    let mut g: u32 = 0;
    while g < games
        invariant
            g <= games,
            catalog.wf(),
            faces_of(catalog.cards@) == faces,
            catalog.cards@.len() == n,
            counts_of(counts_a@) == a@,
            counts_of(counts_b@) == b@,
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
        let stream = 2 * g as u64;
        let deck_a = vstd::slice::slice_to_vec(counts_a.as_slice());
        let deck_b = vstd::slice::slice_to_vec(counts_b.as_slice());
        assert(deck_a@ =~= counts_a@);
        assert(deck_b@ =~= counts_b@);
        let first = library(order_a.as_slice(), seed, stream, Ghost(n as nat));
        let second = library(order_b.as_slice(), seed, stream + 1, Ghost(n as nat));
        let me = Seat::deal(deck_a, first);
        let them = Seat::deal(deck_b, second);
        let (mover, me, them) = if g % 2 == 0 {
            (Side::A, me, them)
        } else {
            (Side::B, them, me)
        };
        let table = Table {
            catalog: Rc::clone(&catalog),
            mover,
            turn: 1,
            phase: Phase::Upkeep,
            me,
            them,
        };
        assert(Magic::model(table) == opening(faces, a@, b@, seed, g as nat));
        winners.push(play_out::<Magic, _, _>(table, &Greedy, &Greedy));
        g += 1;
    }
    winners
}

} // verus!
