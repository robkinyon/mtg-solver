# Dafny's guarantees

Where the Dafny solver stands on each entry of
[the shared list](../spec/guarantees.md).

- **proved**: the verifier checks the declarations named.
- **assumed**: stated as an axiom over native code, which the native tests cover.
- **not covered**: native code with no contract in Dafny, or a layer Dafny lacks.

From milestone 3, [the goals](../spec/goals.md) split a guarantee into clauses,
stated and proved in three pairs of files: `src/SharedStatements.dfy` and
`src/SharedGuarantees.dfy`, then `Sampling…` and `Exact…`.

| ID | Status | Declarations |
|---|---|---|
| SAFE-1 | proved | every verified declaration |
| SAFE-2 | proved | every verified declaration |
| SHUFFLE-1 | assumed | `Shuffle.Shuffled` |
| SHUFFLE-2 | assumed | `Shuffle.Shuffled` |
| SHUFFLE-3 | assumed | `Shuffle.Shuffled` |
| SHUFFLE-4 | assumed | `Shuffle.Shuffled` |
| DECK-1 | proved | `Decks.RemoveAvailableCard` |
| GAME-1 | proved | `MatchPlay.TakeMatchTurn` `MatchPlay.PlayDrawnTurn` |
| GAME-2 | proved | `MatchPlay.TakeMatchTurn` |
| GAME-3 | proved | `MatchGame.Rank` `MatchSample.Winner` |
| SAMPLE-1 | proved | `MatchSample.PlayGames` `MatchSample.SampledWinner` |
| PLAY-1 | not covered | |
| PLAY-2 | not covered | |
| PLAY-3 | not covered | |
| CARDS-1 | proved | `CardCatalog.LoadCatalog` `CardCatalog.DistinctNames` |
| CARDS-2 | proved | `CardCatalog.CatalogOrderIrrelevant` `CatalogOrder.SortIgnoresOrder` |
| CARDS-3 | proved | `CardCatalog.Normalized` |
| DECK-2 | proved | `Decks.RemoveOpeningHand` `OpeningTurn.RunOpeningTurn` |
| MANA-1 | proved | `Mana.PayMana` |
| MANA-2 | proved | `Mana.FundCost` |
| MANA-3 | proved | `TurnEngine.StartTurn` `TurnEngine.FinishLandPhase` |
| MANA-4 | proved | `Mana.FundCost` |
| TURN-1 | proved | `TurnEngine.BeginTurn` `TurnEngine.RunTurn` |
| TURN-2 | proved | `TurnEngine.PlayCard` `TurnEngine.PolicyMove` |
| TURN-3 | proved | `TurnEngine.PlayCard` `TurnEngine.BeginTurn` |
| TURN-4 | proved | `TurnEngine.PolicyMove` `TurnEngine.ResolveCardBehaviors` |
| TURN-5 | proved | `TurnEngine.PlayCard` `TurnEngine.PolicyMove` |
| TURN-6 | proved | `TurnEngine.FirstPlayable` `TurnEngine.PreferredLand` `TurnEngine.BestPlay` |
| TURN-7 | not covered | |
| COMBAT-1 | proved | `MatchCombat.PairBlockers` |
| COMBAT-2 | proved | `MatchSpells.RemoveTarget` |
| SPELL-1 | proved | `MatchSpells.ResolveMatchSpells` `Lookahead.PhaseResult` |
| SPELL-2 | proved | `MatchSpells.TargetCreature` |
| HOLD-1 | not covered | |
| LOOK-1 | proved | `Lookahead.CompareForecast` |
| SAMPLE-2 | proved | `MatchSample.UndrawnCardsAreUnread` |
| SAMPLE-3 | proved | `MatchSample.PlayPair` |
| PARALLEL-1 | assumed | `ParallelMap.Map` |
| SIDE-1 | proved | `BestOf.LegalPreservesCards` |
| SIDE-2 | proved | `BestOf.MatchOddsGrow` |
| SIDE-3 | proved | `BestOf.SeriesIsMajority` |
| BOUNDS-1 | not covered | |
| BOUNDS-2 | not covered | |
| EXACT-1 | proved | `ExactGuarantees.EXACT_1_1` `ExactGuarantees.EXACT_1_6` |
| EXACT-2 | proved | `ExactGuarantees.EXACT_2_1` `ExactGuarantees.EXACT_2_2` |
| COMBAT-3 | not covered | |
| SPELL-3 | not covered | |
| SPELL-4 | not covered | |
| DECK-3 | not covered | |
| KEY-1 | not covered | |
| TRIG-1 | not covered | |
| LAND-1 | not covered | |
| SHUFFLE-5 | not covered | |
| STRAT-1 | not covered | |
| STRAT-2 | not covered | |
| STRAT-3 | not covered | |
| LIMIT-1 | not covered | |
| LIMIT-2 | not covered | |
| PERF-1 | not covered | |
| PERF-2 | not covered | |

Every result also relies on the two assumed modules, `Shuffle` and `ParallelMap`.
