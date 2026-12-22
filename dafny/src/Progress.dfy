module Progress {
  datatype Seating = SingleDeck | AOnPlay | BOnPlay

  // Observe exact weighted deals and turn-layer progress without changing solver state.
  trait AnalysisProgress {
    method Start(totalDeals: nat)
    method Credit(deals: nat)
    method Report(seating: Seating, turn: nat, completed: nat, total: nat)
  }

  // Convert a prefix weight to physical deals while isolating the multiplication proof.
  opaque function WeightedDeals(prefix: nat, suffix: nat): nat
  {
    prefix * suffix
  }
}
