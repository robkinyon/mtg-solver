// The native scheduler applies a pure function once to each input, preserving order.
module {:extern "ParallelMap"} ParallelMap {
  // Bound the number of pending results while keeping all workers occupied.
  method {:extern} {:axiom} BatchSize() returns (size: nat)
    ensures size > 0

  method {:extern} {:axiom} Map<A, B>(f: A --> B, inputs: seq<A>) returns (outputs: seq<B>)
    requires forall x <- inputs :: f.requires(x)
    ensures |outputs| == |inputs|
    ensures forall i | 0 <= i < |inputs| :: outputs[i] == f(inputs[i])
}
