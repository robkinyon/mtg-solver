module OutcomeKernel {
  // Each completed deal either has a lethal turn or runs out of cards.
  datatype Outcome = Win(turn: nat) | Exhausted
}
