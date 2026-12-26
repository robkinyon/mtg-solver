//! The code that plays, held to [`crate::rules`] by what each function
//! `ensures`.

use crate::deck::*;
use crate::rules::*;
use turn_game::{play_out, Game, Side, Step, Strategy};
#[cfg(verus_only)]
use crate::proofs::*;
#[cfg(verus_only)]
use seeded_shuffle::spec::shuffled;
#[cfg(verus_only)]
use vstd::multiset::Multiset;
use vstd::prelude::*;

verus! {

/// The kinds of card: the powers 0 to 20.
const KINDS: usize = MOST_POWER as usize + 1;

/// The cards held, from how many there are of each power.
pub open spec fn held(counts: Seq<u16>) -> Multiset<nat> {
    Multiset::from_map(
        Map::new(Set::<nat>::range(0, counts.len()), |card: nat| counts[card as int] as nat),
    )
}

/// The total power of the creatures in `hand` with a power up to `most`.
pub open spec fn power(hand: Multiset<nat>, most: nat) -> nat
    decreases most,
{
    if most == 0 {
        0
    } else {
        power(hand, (most - 1) as nat) + most * hand.count(most)
    }
}

pub open spec fn powers(cards: Seq<u8>) -> Seq<nat> {
    cards.map_values(|card: u8| card as nat)
}

/// How many copies a deck holds of each power.
#[derive(Clone, Copy)]
pub struct Deck {
    counts: [usize; KINDS],
}

impl View for Deck {
    type V = Seq<nat>;

    closed spec fn view(&self) -> Seq<nat> {
        self.counts@.map_values(|count: usize| count as nat)
    }
}

impl Deck {
    #[verifier::type_invariant]
    spec fn fits(&self) -> bool {
        card_order(self@).len() <= MOST_CARDS
    }

    /// The deck that `entries`, each a power and a count, make.
    pub fn new(entries: &[(u8, usize)]) -> (deck: Option<Deck>)
        ensures
            deck is Some <==> valid(entries@),
            deck matches Some(deck) ==> deck@ == deck_of(entries@),
    {
        let mut counts = [0;KINDS];
        let mut seen = [false;KINDS];
        let mut total = 0;
        let mut i = 0;
        proof {
            lemma_no_entries(counts@.map_values(|count: usize| count as nat));
        }
        while i < entries.len()
            invariant
                i <= entries@.len(),
                total == size(entries@.take(i as int)),
                valid(entries@.take(i as int)),
                forall|power: int|
                    0 <= power < KINDS ==> #[trigger] counts@[power] == copies(
                        entries@.take(i as int),
                        power as nat,
                    ),
                forall|power: int|
                    0 <= power < KINDS ==> (#[trigger] seen@[power] <==> exists|j: int|
                        0 <= j < i && (#[trigger] entries@[j]).0 == power),
                card_order(counts@.map_values(|count: usize| count as nat)).len() == total,
            decreases entries@.len() - i,
        {
            let (power, count) = entries[i];
            proof {
                lemma_next_entry(entries@, i as int);
            }
            if power > MOST_POWER || seen[power as usize] || count > MOST_CARDS - total {
                proof {
                    if power <= MOST_POWER && seen@[power as int] {
                        let j = choose|j: int| 0 <= j < i && (#[trigger] entries@[j]).0 == power;
                        assert(entries@[j].0 == entries@[i as int].0);
                    } else if power <= MOST_POWER {
                        lemma_size_prefix(entries@, i + 1);
                    }
                }
                return None;
            }
            proof {
                lemma_absent(entries@.take(i as int), power as nat);
                lemma_add_copies(
                    counts@.map_values(|count: usize| count as nat),
                    power as nat,
                    count as nat,
                    MOST_POWER as nat,
                );
                assert(counts@.update(power as int, count).map_values(|count: usize| count as nat)
                    =~= counts@.map_values(|count: usize| count as nat).update(
                    power as int,
                    count as nat,
                ));
            }
            counts[power as usize] = count;
            seen[power as usize] = true;
            total += count;
            i += 1;
            assert forall|p: int| 0 <= p < KINDS implies (#[trigger] seen@[p] <==> exists|j: int|
                0 <= j < i && (#[trigger] entries@[j]).0 == p) by {
                if p == power {
                    assert(entries@[i - 1].0 == p);
                }
            }
        }
        assert(entries@.take(i as int) == entries@);
        let deck = Deck { counts };
        assert(deck@ =~= deck_of(entries@));
        Some(deck)
    }

    /// The deck's cards in card order.
    pub fn cards(&self) -> (cards: Vec<u8>)
        ensures
            powers(cards@) == card_order(self@),
            cards@.len() <= MOST_CARDS,
    {
        proof {
            use_type_invariant(self);
        }
        let mut runs: Vec<(u8, usize)> = Vec::new();
        let mut power = MOST_POWER + 1;
        while power > 0
            invariant
                power <= KINDS,
                power == KINDS ==> runs@.len() == 0,
                power < KINDS ==> powers(listing(runs@)) + descending_below(self@, power as nat)
                    =~= card_order(self@),
            decreases power,
        {
            power -= 1;
            proof {
                lemma_next_run(self@, runs@, power, self.counts@[power as int]);
            }
            runs.push((power, self.counts[power as usize]));
        }
        list(runs.as_slice())
    }
}

/// One player's side of the table.
struct Seat {
    life: u8,
    hand: [u16; KINDS],
    field: usize,
    library: Vec<u8>,
    /// How many cards of `library` have been drawn.
    drawn: usize,
}

impl View for Seat {
    type V = Player;

    closed spec fn view(&self) -> Player {
        Player {
            life: self.life as nat,
            hand: held(self.hand@),
            field: self.field as nat,
            library: powers(self.library@.skip(self.drawn as int)),
        }
    }
}

impl Seat {
    /// What keeps the arithmetic in range: nothing is held or in play that was
    /// not drawn.
    spec fn wf(&self) -> bool {
        &&& self.drawn <= self.library@.len() <= MOST_CARDS
        &&& forall|i: int| 0 <= i < self.library@.len() ==> #[trigger] self.library@[i] <= MOST_POWER
        &&& forall|card: int| 0 <= card < KINDS ==> #[trigger] self.hand@[card] <= self.drawn
        &&& self.field + power(held(self.hand@), MOST_POWER as nat) <= MOST_POWER * self.drawn
    }

    fn draw(&mut self)
        requires
            old(self).wf(),
            old(self).drawn < old(self).library@.len(),
        ensures
            final(self).wf(),
            final(self).library == old(self).library,
            final(self).drawn == old(self).drawn + 1,
            final(self)@ == (Player {
                hand: old(self)@.hand.insert(old(self)@.library[0]),
                library: old(self)@.library.drop_first(),
                ..old(self)@
            }),
    {
        let card = self.library[self.drawn] as usize;
        proof {
            lemma_held_add(self.hand@, card as int);
            lemma_power_insert(held(self.hand@), card as nat, MOST_POWER as nat);
        }
        self.hand[card] += 1;
        self.drawn += 1;
        assert(self@.library =~= old(self)@.library.drop_first());
    }

    fn deal(library: Vec<u8>) -> (seat: Seat)
        requires
            library@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < library@.len() ==> #[trigger] library@[i] <= MOST_POWER,
        ensures
            seat.wf(),
            seat@ == deal(powers(library@)),
    {
        let ghost cards = powers(library@);
        let count = if library.len() < OPENING_HAND as usize {
            library.len()
        } else {
            OPENING_HAND as usize
        };
        let mut seat = Seat { life: STARTING_LIFE, hand: [0;KINDS], field: 0, library, drawn: 0 };
        proof {
            lemma_held_empty(seat.hand@);
            lemma_power_none(held(seat.hand@), MOST_POWER as nat);
            assert(cards.take(0) =~= Seq::empty());
            assert(cards.take(0).to_multiset() =~= Multiset::empty()) by {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;

            }
            assert(cards.skip(0) =~= cards);
            assert(seat@.library =~= cards.skip(0));
        }
        while seat.drawn < count
            invariant
                seat.wf(),
                seat.drawn <= count <= seat.library@.len(),
                seat.library@ == library@,
                cards == powers(library@),
                seat@ == (Player {
                    life: STARTING_LIFE as nat,
                    hand: cards.take(seat.drawn as int).to_multiset(),
                    field: 0,
                    library: cards.skip(seat.drawn as int),
                }),
            decreases count - seat.drawn,
        {
            let ghost n = seat.drawn as int;
            seat.draw();
            assert(cards.take(n + 1) =~= cards.take(n).push(cards[n]));
            assert(seat@.library =~= cards.skip(n + 1));
            proof {
                broadcast use vstd::seq_lib::group_to_multiset_ensures;

            }
        }
        seat
    }

    /// Puts a creature of power `card` from hand onto the battlefield.
    fn play(&mut self, card: u8)
        requires
            old(self).wf(),
            1 <= card <= MOST_POWER,
            old(self)@.hand.count(card as nat) > 0,
        ensures
            final(self).wf(),
            final(self)@ == (Player {
                hand: old(self)@.hand.remove(card as nat),
                field: old(self)@.field + card as nat,
                ..old(self)@
            }),
    {
        let kind = card as usize;
        proof {
            lemma_held_count(self.hand@, card as nat);
            lemma_held_remove(self.hand@, card as int);
            lemma_power_remove(held(self.hand@), card as nat, MOST_POWER as nat);
        }
        self.hand[kind] -= 1;
        self.field += card as usize;
    }
}

/// The game between two moves.
pub struct Table {
    mover: Side,
    me: Seat,
    them: Seat,
}

/// What the player to move can see.
// The layer hands this to any strategy; the program's one looks at none of it.
#[allow(dead_code)]
pub struct Seen {
    my_life: u8,
    their_life: u8,
    my_field: usize,
    their_field: usize,
    my_library: usize,
    their_library: usize,
    hand: [u16; KINDS],
}

/// The rules of the creature game, for the `turn-game` layer.
pub struct Creatures;

impl Table {
    /// A turn other than the game's first begins: draw, then attack.
    fn begin_turn(mut self) -> (step: Step<Table>)
        requires
            self.me.wf(),
            self.them.wf(),
        ensures
            match step {
                Step::Next(table) => Creatures::wf(table) && begin_turn(Creatures::model(self))
                    == Step::Next(Creatures::model(table)),
                Step::Won(side) => begin_turn(Creatures::model(self)) == Step::<State>::Won(side),
            },
    {
        if self.me.drawn == self.me.library.len() {
            return Step::Won(self.mover.other());
        }
        if self.them.life as usize <= self.me.field {
            return Step::Won(self.mover);
        }
        self.me.draw();
        self.them.life -= self.me.field as u8;
        Step::Next(self)
    }
}

impl Game for Creatures {
    type State = Table;

    type Model = State;

    type Seen = Seen;

    type Sight = Sight;

    type Move = Move;

    closed spec fn model(table: Table) -> State {
        State { mover: table.mover, me: table.me@, them: table.them@ }
    }

    closed spec fn sight(seen: Seen) -> Sight {
        Sight {
            my_life: seen.my_life as nat,
            their_life: seen.their_life as nat,
            my_field: seen.my_field as nat,
            their_field: seen.their_field as nat,
            my_library: seen.my_library as nat,
            their_library: seen.their_library as nat,
            hand: held(seen.hand@),
        }
    }

    closed spec fn wf(table: Table) -> bool {
        table.me.wf() && table.them.wf()
    }

    open spec fn mover(s: State) -> Side {
        s.mover
    }

    open spec fn legal(s: State) -> Seq<Move> {
        legal(s)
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
    // Why: the creature game meets what the layer asks of rules.
    proof fn lemma_rules(s: State, m: Move) {
        lemma_move_counts(s, m);
    }

    fn whose(table: &Table) -> (side: Side) {
        table.mover
    }

    fn moves(table: &Table) -> (moves: Vec<Move>) {
        let ghost hand = table.me@.hand;
        let mut moves = Vec::new();
        let mut card = MOST_POWER;
        while card > 0
            invariant
                card <= MOST_POWER,
                hand == held(table.me.hand@),
                moves@ + plays(hand, card as nat) == plays(hand, MOST_POWER as nat),
            decreases card,
        {
            proof {
                lemma_held_count(table.me.hand@, card as nat);
            }
            let ghost before = moves@;
            if table.me.hand[card as usize] > 0 {
                moves.push(Move::Play(card));
            }
            assert(moves@ + plays(hand, (card - 1) as nat) =~= before + plays(hand, card as nat));
            card -= 1;
        }
        assert(moves@ =~= plays(hand, MOST_POWER as nat));
        moves.push(Move::End);
        moves
    }

    fn see(table: &Table) -> (seen: Seen) {
        Seen {
            my_life: table.me.life,
            their_life: table.them.life,
            my_field: table.me.field,
            their_field: table.them.field,
            my_library: table.me.library.len() - table.me.drawn,
            their_library: table.them.library.len() - table.them.drawn,
            hand: table.me.hand,
        }
    }

    fn apply(table: Table, m: Move) -> (step: Step<Table>) {
        match m {
            Move::Play(card) => {
                proof {
                    lemma_legal_play(Self::model(table), card);
                }
                let mut table = table;
                table.me.play(card);
                Step::Next(table)
            },
            Move::End => Table {
                mover: table.mover.other(),
                me: table.them,
                them: table.me,
            }.begin_turn(),
        }
    }
}

impl Strategy<Creatures> for Greedy {
    open spec fn choice(&self, sight: Sight, moves: Seq<Move>) -> int {
        0
    }

    // Spec: PLAY-1, only legal moves are made.
    // Why: ending the turn is always legal, so there is a first move.
    proof fn lemma_choice(&self, sight: Sight, moves: Seq<Move>) {
    }

    fn choose(&self, _seen: &Seen, _moves: &[Move]) -> (picked: usize) {
        0
    }
}

/// Game `g`'s library for a deck listed as `cards`.
fn library(cards: &[u8], seed: u64, stream: u64) -> (library: Vec<u8>)
    requires
        cards@.len() <= MOST_CARDS,
        forall|i: int| 0 <= i < cards@.len() ==> #[trigger] cards@[i] <= MOST_POWER,
    ensures
        powers(library@) == shuffled(powers(cards@), seed, stream),
        library@.len() == cards@.len(),
        forall|i: int| 0 <= i < library@.len() ==> #[trigger] library@[i] <= MOST_POWER,
{
    let mut library = vstd::slice::slice_to_vec(cards);
    seeded_shuffle::shuffle(library.as_mut_slice(), seed, stream);
    proof {
        lemma_shuffled_map(cards@, |card: u8| card as nat, seed, stream);
        lemma_shuffled_all(cards@, |card: u8| card <= MOST_POWER, seed, stream);
    }
    library
}

/// The winners of games 0 to `games - 1`.
// Verus has no specification of `is_multiple_of`.
#[allow(clippy::manual_is_multiple_of)]
pub fn play(a: &Deck, b: &Deck, seed: u64, games: u32) -> (winners: Vec<Side>)
    ensures
        winners@ == run(a@, b@, seed, games as nat),
{
    let cards_a = a.cards();
    let cards_b = b.cards();
    proof {
        lemma_powers_in_range(cards_a@, a@);
        lemma_powers_in_range(cards_b@, b@);
    }
    let mut winners = Vec::new();
    let mut g: u32 = 0;
    while g < games
        invariant
            g <= games,
            powers(cards_a@) == card_order(a@),
            powers(cards_b@) == card_order(b@),
            cards_a@.len() <= MOST_CARDS,
            cards_b@.len() <= MOST_CARDS,
            forall|i: int| 0 <= i < cards_a@.len() ==> #[trigger] cards_a@[i] <= MOST_POWER,
            forall|i: int| 0 <= i < cards_b@.len() ==> #[trigger] cards_b@[i] <= MOST_POWER,
            winners@ == run(a@, b@, seed, g as nat),
        decreases games - g,
    {
        let stream = 2 * g as u64;
        let me = Seat::deal(library(cards_a.as_slice(), seed, stream));
        let them = Seat::deal(library(cards_b.as_slice(), seed, stream + 1));
        let table = if g % 2 == 0 {
            Table { mover: Side::A, me, them }
        } else {
            Table { mover: Side::B, me: them, them: me }
        };
        assert(Creatures::model(table) == opening(a@, b@, seed, g as nat));
        winners.push(play_out::<Creatures, _, _>(table, &Greedy, &Greedy));
        g += 1;
    }
    winners
}

} // verus!
