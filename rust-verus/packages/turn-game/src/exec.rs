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
    proof {
        G::lemma_wf(at);
    }
    loop
        invariant
            G::wf(at),
            G::inv(G::model(at)),
            winner::<G, A, B>(G::model(at), *a, *b) == winner::<G, A, B>(G::model(state), *a, *b),
        decreases G::count(G::model(at)).0, G::count(G::model(at)).1,
    {
        proof {
            proofs::lemma_move_lowers::<G, A, B>(G::model(at), *a, *b);
        }
        let seen = G::see(&at);
        let m = match G::whose(&at) {
            Side::A => a.choose(&seen),
            Side::B => b.choose(&seen),
        };
        assert(m@ == chosen::<G, A, B>(G::model(at), *a, *b));
        match G::apply(at, m) {
            Step::Next(next) => {
                proof {
                    G::lemma_wf(next);
                }
                at = next;
            },
            Step::Won(side) => return side,
        }
    }
}

} // verus!
