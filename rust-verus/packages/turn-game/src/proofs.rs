//! Why every game ends with one winner.

#[cfg(verus_only)]
use crate::spec::*;
use vstd::prelude::*;

verus! {

// Spec: PLAY-1 and PLAY-2, the move made is legal and the game ends.
// Why: a strategy picks among the legal moves, and each lowers the count.
pub proof fn lemma_move_lowers<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B)
    requires
        G::inv(s),
    ensures
        G::legal(s, chosen::<G, A, B>(s, a, b)),
        G::after(s, chosen::<G, A, B>(s, a, b)) matches Step::Next(t) ==> G::inv(t) && lower(
            G::count(t),
            G::count(s),
        ),
{
    a.lemma_choice(s);
    b.lemma_choice(s);
    G::lemma_rules(s, chosen::<G, A, B>(s, a, b));
}

// Spec: PLAY-2, every game ends with one winner.
// Why: the moves reach the winner named.
pub proof fn lemma_reaches_winner<G: Game, A: Strategy<G>, B: Strategy<G>>(s: G::Model, a: A, b: B)
    requires
        G::inv(s),
    ensures
        reaches::<G, A, B>(s, a, b, winner::<G, A, B>(s, a, b)),
    decreases G::count(s).0, G::count(s).1,
{
    lemma_move_lowers::<G, A, B>(s, a, b);
    reveal_with_fuel(played, 2);
    let side = winner::<G, A, B>(s, a, b);
    match G::after(s, chosen::<G, A, B>(s, a, b)) {
        Step::Won(_) => {
            assert(played::<G, A, B>(Step::Next(s), a, b, 1) == Step::<G::Model>::Won(side));
        },
        Step::Next(t) => {
            lemma_reaches_winner::<G, A, B>(t, a, b);
            let moves = choose|moves: nat| #[trigger]
                played::<G, A, B>(Step::Next(t), a, b, moves) == Step::<G::Model>::Won(side);
            assert(played::<G, A, B>(Step::Next(s), a, b, moves + 1) == played::<G, A, B>(
                Step::Next(t),
                a,
                b,
                moves,
            ));
        },
    }
}

// Spec: PLAY-2, every game ends with one winner.
// Why: any side the moves reach is that winner.
pub proof fn lemma_only_winner<G: Game, A: Strategy<G>, B: Strategy<G>>(
    s: G::Model,
    a: A,
    b: B,
    side: Side,
    moves: nat,
)
    requires
        G::inv(s),
        played::<G, A, B>(Step::Next(s), a, b, moves) == Step::<G::Model>::Won(side),
    ensures
        winner::<G, A, B>(s, a, b) == side,
    decreases moves,
{
    lemma_move_lowers::<G, A, B>(s, a, b);
    reveal_with_fuel(played, 2);
    if moves > 0 {
        match G::after(s, chosen::<G, A, B>(s, a, b)) {
            Step::Won(_) => {},
            Step::Next(t) => lemma_only_winner::<G, A, B>(t, a, b, side, (moves - 1) as nat),
        }
    }
}

} // verus!
