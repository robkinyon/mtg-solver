//! The layer with a game of its own: players take one to three stones in turn,
//! and whoever takes the last one wins. This is plain Rust, so Verus does not
//! check that these rules are a game.

use turn_game::{Game, Side, Step, Strategy, play_out};

struct Nim;

#[derive(Clone, Copy)]
struct Heap {
    stones: u32,
    mover: Side,
}

impl Game for Nim {
    type State = Heap;
    type Model = ();
    type Seen = u32;
    type Sight = ();
    type Move = u32;
    type Event = u32;

    fn whose(heap: &Heap) -> Side {
        heap.mover
    }

    fn see(heap: &Heap) -> u32 {
        heap.stones
    }

    fn make(heap: Heap, taken: u32) -> (Step<Heap>, Vec<u32>) {
        (Self::apply(heap, taken), vec![taken])
    }

    fn apply(heap: Heap, taken: u32) -> Step<Heap> {
        if taken == heap.stones {
            Step::Won(heap.mover)
        } else {
            Step::Next(Heap {
                stones: heap.stones - taken,
                mover: heap.mover.other(),
            })
        }
    }
}

/// Leaves a multiple of four when it can.
struct Leave;

impl Strategy<Nim> for Leave {
    fn choose(&self, stones: &u32) -> u32 {
        (*stones % 4).max(1)
    }
}

struct TakeOne;

impl Strategy<Nim> for TakeOne {
    fn choose(&self, _: &u32) -> u32 {
        1
    }
}

#[test]
fn a_move_comes_back_with_its_events() {
    let heap = Heap {
        stones: 3,
        mover: Side::A,
    };
    let (step, events) = Nim::make(heap, 2);
    assert!(matches!(step, Step::Next(Heap { stones: 1, .. })));
    assert_eq!(events, [2]);
}

#[test]
fn each_side_is_played_by_its_strategy() {
    for stones in 1..200 {
        let heap = Heap {
            stones,
            mover: Side::A,
        };
        // Against a player who leaves multiples of four, one stone at a time
        // wins only from a heap of one.
        let expected = if stones == 1 { Side::A } else { Side::B };
        assert_eq!(play_out::<Nim, _, _>(heap, &TakeOne, &Leave), expected);
        let expected = if stones % 4 == 0 { Side::B } else { Side::A };
        assert_eq!(play_out::<Nim, _, _>(heap, &Leave, &Leave), expected);
    }
}
