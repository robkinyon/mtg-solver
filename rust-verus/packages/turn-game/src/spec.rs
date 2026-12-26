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

/// The rules of a game, twice: as mathematics over `Model` and `Sight`, and as
/// the code over `State` and `Seen`, which must agree with it.
pub trait Game {
    /// A state between two moves, and what it stands for.
    type State;

    type Model;

    /// What the player to move can see of a state, and what that stands for.
    type Seen;

    type Sight;

    type Move: Copy;

    spec fn model(state: Self::State) -> Self::Model;

    spec fn sight(seen: Self::Seen) -> Self::Sight;

    /// What the code needs of a state, kept by every move.
    spec fn wf(state: Self::State) -> bool;

    spec fn mover(s: Self::Model) -> Side;

    spec fn legal(s: Self::Model) -> Seq<Self::Move>;

    spec fn after(s: Self::Model, m: Self::Move) -> Step<Self::Model>;

    spec fn view(s: Self::Model) -> Self::Sight;

    /// Lowered by every legal move that does not end the game.
    spec fn count(s: Self::Model) -> nat;

    // Spec: PLAY-2, every game ends.
    // Why: a game must have a legal move and a count its moves use up.
    proof fn lemma_rules(s: Self::Model, m: Self::Move)
        ensures
            Self::legal(s).len() > 0,
            Self::legal(s).contains(m) ==> (Self::after(s, m) matches Step::Next(t) ==> Self::count(
                t,
            ) < Self::count(s)),
    ;

    fn whose(state: &Self::State) -> (side: Side)
        requires
            Self::wf(*state),
        ensures
            side == Self::mover(Self::model(*state)),
    ;

    fn moves(state: &Self::State) -> (moves: Vec<Self::Move>)
        requires
            Self::wf(*state),
        ensures
            moves@ == Self::legal(Self::model(*state)),
    ;

    fn see(state: &Self::State) -> (seen: Self::Seen)
        requires
            Self::wf(*state),
        ensures
            Self::sight(seen) == Self::view(Self::model(*state)),
    ;

    fn apply(state: Self::State, m: Self::Move) -> (step: Step<Self::State>)
        requires
            Self::wf(state),
            Self::legal(Self::model(state)).contains(m),
        ensures
            match step {
                Step::Next(next) => Self::wf(next) && Self::after(Self::model(state), m)
                    == Step::Next(Self::model(next)),
                Step::Won(side) => Self::after(Self::model(state), m) == Step::<Self::Model>::Won(
                    side,
                ),
            },
    ;
}

/// A player. It is given what its player can see and the legal moves, and
/// nothing else.
pub trait Strategy<G: Game> {
    /// Which of `moves` it picks.
    spec fn choice(&self, sight: G::Sight, moves: Seq<G::Move>) -> int;

    // Spec: PLAY-1, only legal moves are made.
    // Why: a strategy must point inside the moves it is given.
    proof fn lemma_choice(&self, sight: G::Sight, moves: Seq<G::Move>)
        requires
            moves.len() > 0,
        ensures
            0 <= self.choice(sight, moves) < moves.len(),
    ;

    fn choose(&self, seen: &G::Seen, moves: &[G::Move]) -> (picked: usize)
        requires
            moves@.len() > 0,
        ensures
            picked == self.choice(G::sight(*seen), moves@),
    ;
}

/// The move made in `s`, with `a` playing side A and `b` side B.
pub open spec fn chosen<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) -> G::Move {
    let moves = G::legal(s);
    let picked = match G::mover(s) {
        Side::A => a.choice(G::view(s), moves),
        Side::B => b.choice(G::view(s), moves),
    };
    moves[picked]
}

/// The winner of the game played out from `s`.
pub open spec fn winner<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) -> Side
    decreases G::count(s),
    via winner_ends::<G, A, B>
{
    match G::after(s, chosen::<G, A, B>(s, a, b)) {
        Step::Won(side) => side,
        Step::Next(t) => winner::<G, A, B>(t, a, b),
    }
}

// Spec: PLAY-2, every game ends.
// Why: `winner` follows moves until one side has won.
#[verifier::decreases_by]
proof fn winner_ends<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B) {
    proofs::lemma_move_lowers::<G, A, B>(s, a, b);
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
