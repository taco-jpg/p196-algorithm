# Four two-column paths for the power-of-two schedule family
**LEAN-VERIFIED.** Converts [Agent16F2TwoColumnFamily](../../../reports/nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md).
For every `r>=1`, base `b=2^(r+1)` and schedule `1 0^r 11 0^(r+1)`, four distinct complete rooted two-edge paths are constructed.
The first edge reuses the verified ParametricRoot history with its two free carries equal to `m`; its exact coefficient word and successor cut ports are derived.
The second edge uses the source's two coefficient branches, selected by `m`, with an independent first carry `f`.
Every carry quotient, coefficient bound and temporal transition is proved for arbitrary `r`, including both final wrap cases.
`two_position_edges` supplies both exact source PositionEdges with valid carry/digit ports and positive first coefficient.
A complete width-two SourcePrefix lifts to the original `MultiCounterJunction.TStep` relation, restoring unused partner digits and mismatch flags.
The lift preserves both literal coefficient words and every high carry.
`four_distinct_two_column_paths` gives a duplicate-free four-element list of actual prefixes; the two chosen bits are visible in separate spatial high ports at time zero.
These are four exhibited paths; no exhaustive count of all two-column paths, longer continuation, SCC, center, ordinary integer orbit, Lychrel/196 conclusion, or finite-control census is claimed.
Lean: `lean/P196/Automata/RootLanguages/ParametricTwoColumns/`; registry: `lean/registry.d/automata/root-languages/parametric-two-columns/ParametricTwoColumns.json`.
Coverage: [PaperParametricTwoColumnsCoverage.md](../../../reports/automata/carry-transducers/parametric-two-column-family-coverage.md).
