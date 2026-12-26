//! The code that plays a game out.

#[cfg(verus_only)]
use crate::proofs;
use crate::spec::*;
use vstd::prelude::*;

verus! {

/// Plays from `state` until a side has won.
pub fn play_out<G: Game, A: Strategy<G>, B: Strategy<G>>(state: G::State, a: &A, b: &B) -> (side:
    Side)
    requires
        G::wf(state),
    ensures
        side == winner::<G, A, B>(G::model(state), *a, *b),
{
    let mut at = state;
    loop
        invariant
            G::wf(at),
            winner::<G, A, B>(G::model(at), *a, *b) == winner::<G, A, B>(G::model(state), *a, *b),
        decreases G::count(G::model(at)),
    {
        proof {
            proofs::lemma_move_lowers::<G, A, B>(G::model(at), *a, *b);
        }
        let moves = G::moves(&at);
        let seen = G::see(&at);
        proof {
            a.lemma_choice(G::sight(seen), moves@);
            b.lemma_choice(G::sight(seen), moves@);
        }
        let picked = match G::whose(&at) {
            Side::A => a.choose(&seen, moves.as_slice()),
            Side::B => b.choose(&seen, moves.as_slice()),
        };
        assert(moves@[picked as int] == chosen::<G, A, B>(G::model(at), *a, *b));
        match G::apply(at, moves[picked]) {
            Step::Next(next) => at = next,
            Step::Won(side) => return side,
        }
    }
}

} // verus!
