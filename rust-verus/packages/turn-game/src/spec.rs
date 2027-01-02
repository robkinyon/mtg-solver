//! What a game and a strategy must provide, and what playing them out means.

#[cfg(verus_only)]
use crate::proofs;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    A,
    B,
}

impl Side {
    pub open spec fn spec_other(self) -> Side {
        match self {
            Side::A => Side::B,
            Side::B => Side::A,
        }
    }

    pub fn other(self) -> (other: Side)
        ensures
            other == self.spec_other(),
    {
        match self {
            Side::A => Side::B,
            Side::B => Side::A,
        }
    }
}

/// What a move leads to.
pub enum Step<S> {
    Next(S),
    Won(Side),
}

/// `a` is below `b`: in its first part, or with that equal in its second. No
/// such chain goes on for ever.
pub open spec fn lower(a: (nat, nat), b: (nat, nat)) -> bool {
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// The rules of a game, twice: as mathematics over `Model` and `Sight`, and as
/// the code over `State` and `Seen`, which must agree with it.
pub trait Game {
    /// A state between two moves, and what it stands for.
    type State;

    type Model;

    /// What the player to move can see of a state, and what that stands for.
    type Seen;

    type Sight;

    /// A move, and what it stands for.
    type Move: View;

    /// One thing a move reports, and what that stands for.
    type Event: View;

    spec fn model(state: Self::State) -> Self::Model;

    spec fn sight(seen: Self::Seen) -> Self::Sight;

    /// What the code needs of a state, kept by every move.
    spec fn wf(state: Self::State) -> bool;

    /// What holds of every state that play can come to. Nothing is asked of the
    /// rules elsewhere.
    spec fn inv(s: Self::Model) -> bool;

    spec fn mover(s: Self::Model) -> Side;

    /// The legal moves. A strategy must name one, so there is always one.
    spec fn legal(s: Self::Model, m: <Self::Move as View>::V) -> bool;

    spec fn after(s: Self::Model, m: <Self::Move as View>::V) -> Step<Self::Model>;

    spec fn view(s: Self::Model) -> Self::Sight;

    /// What a legal move reports.
    spec fn events(s: Self::Model, m: <Self::Move as View>::V) -> Seq<<Self::Event as View>::V>;

    /// Lowered, as [`lower`] has it, by every legal move that does not end the
    /// game.
    spec fn count(s: Self::Model) -> (nat, nat);

    /// What the code needs of what a player sees.
    spec fn sound(seen: Self::Seen) -> bool;

    // Spec: PLAY-2, every game ends.
    // Why: a game must have a count its moves use up.
    proof fn lemma_rules(s: Self::Model, m: <Self::Move as View>::V)
        requires
            Self::inv(s),
            Self::legal(s, m),
        ensures
            Self::after(s, m) matches Step::Next(t) ==> Self::inv(t) && lower(
                Self::count(t),
                Self::count(s),
            ),
    ;

    // Spec: PLAY-2, every game ends.
    // Why: the code's states are among those that play can come to.
    proof fn lemma_wf(state: Self::State)
        requires
            Self::wf(state),
        ensures
            Self::inv(Self::model(state)),
    ;

    fn whose(state: &Self::State) -> (side: Side)
        requires
            Self::wf(*state),
        ensures
            side == Self::mover(Self::model(*state)),
    ;

    fn see(state: &Self::State) -> (seen: Self::Seen)
        requires
            Self::wf(*state),
        ensures
            Self::sight(seen) == Self::view(Self::model(*state)),
            Self::sound(seen),
    ;

    /// `apply`, giving the move's events back with its result.
    fn make(state: Self::State, m: Self::Move) -> (made: (Step<Self::State>, Vec<Self::Event>))
        requires
            Self::wf(state),
            Self::legal(Self::model(state), m@),
        ensures
            match made.0 {
                Step::Next(next) => Self::wf(next) && Self::after(Self::model(state), m@)
                    == Step::Next(Self::model(next)),
                Step::Won(side) => Self::after(Self::model(state), m@) == Step::<Self::Model>::Won(
                    side,
                ),
            },
            made.1@.map_values(|e: Self::Event| e@) == Self::events(Self::model(state), m@),
    ;

    /// `make`, for a caller that does not ask for the events.
    fn apply(state: Self::State, m: Self::Move) -> (step: Step<Self::State>)
        requires
            Self::wf(state),
            Self::legal(Self::model(state), m@),
        ensures
            match step {
                Step::Next(next) => Self::wf(next) && Self::after(Self::model(state), m@)
                    == Step::Next(Self::model(next)),
                Step::Won(side) => Self::after(Self::model(state), m@) == Step::<Self::Model>::Won(
                    side,
                ),
            },
    ;
}

/// A player. It is given what its player can see, which with the rules fixes the
/// legal moves, and nothing else.
pub trait Strategy<G: Game> {
    /// The move it picks.
    spec fn choice(&self, sight: G::Sight) -> <G::Move as View>::V;

    // Spec: PLAY-1, only legal moves are made.
    // Why: whatever state shows this sight, the move picked is legal in it.
    proof fn lemma_choice(&self, s: G::Model)
        requires
            G::inv(s),
        ensures
            G::legal(s, self.choice(G::view(s))),
    ;

    fn choose(&self, seen: &G::Seen) -> (m: G::Move)
        requires
            G::sound(*seen),
        ensures
            m@ == self.choice(G::sight(*seen)),
    ;
}

/// The move made in `s`, with `a` playing side A and `b` side B.
pub open spec fn chosen<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) -> <G::Move as View>::V {
    match G::mover(s) {
        Side::A => a.choice(G::view(s)),
        Side::B => b.choice(G::view(s)),
    }
}

/// The winner of the game played out from `s`, a state play can come to.
pub open spec fn winner<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) -> Side
    decreases G::count(s).0, G::count(s).1,
    via winner_ends::<G, A, B>
{
    if !G::inv(s) {
        arbitrary()
    } else {
        match G::after(s, chosen::<G, A, B>(s, a, b)) {
            Step::Won(side) => side,
            Step::Next(t) => winner::<G, A, B>(t, a, b),
        }
    }
}

// Spec: PLAY-2, every game ends.
// Why: `winner` follows moves until one side has won.
#[verifier::decreases_by]
proof fn winner_ends<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) {
    if G::inv(s) {
        proofs::lemma_move_lowers::<G, A, B>(s, a, b);
    }
}

/// `moves` moves made one after another, stopping at a winner.
pub open spec fn played<G: Game, A: Strategy<G>, B: Strategy<G>>(
    step: Step<G::Model>,
    a: A,
    b: B,
    moves: nat,
) -> Step<G::Model>
    decreases moves,
{
    match step {
        Step::Next(s) if moves > 0 => played::<G, A, B>(
            G::after(s, chosen::<G, A, B>(s, a, b)),
            a,
            b,
            (moves - 1) as nat,
        ),
        _ => step,
    }
}

/// Playing move after move from `s` comes to `side` winning.
pub open spec fn reaches<G: Game, A: Strategy<G>, B: Strategy<G>>(
    s: G::Model,
    a: A,
    b: B,
    side: Side,
) -> bool {
    exists|moves: nat| #[trigger] played::<G, A, B>(Step::Next(s), a, b, moves) == Step::<G::Model>::Won(
        side,
    )
}

} // verus!
