# Parametric canonical roots in every base and temporal phase
**LEAN-VERIFIED.** Converts the mathematical theorem in [Agent16F2ParametricRootFamily](../../../reports/nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md).
For every `r>=1`, base `b>=2` and cyclic rotation of `1 0^r 11 0^(r+1)`, roots exist exactly in bases `4..6` when `r=1`, and `2^(r+1)..2^(r+2)-3` when `r>=2`.
Every admitted base and rotation has exactly four complete, distinct, time-closed first-column carry histories.
The proof uses the existing exact `MultiCounterJunction.TStep` and retains each outgoing high carry.
Arbitrary zero-overflow runs are proved equivalent to their complete binary carry encodings, including all coefficient and carry bounds in the converse.
The forced middle reset derives the three possible first post-overflow coefficients `1,2,3`, then the paper's three parameter cases and exact base intervals.
The two binary blocks are unique; only carries at times `0` and `r+2` are free, and all four choices are constructed.
The duplicate-free exhaustive enumeration is transported through an invertible rotation of the full initial-coefficient/carry data.
Original canonical-column bridges preserve every source coefficient; the stronger prescribed-carry bridge retains every given carry unchanged.
No repeated temporal schedule beyond this single parametric word, higher spatial column, SCC, center, ordinary integer orbit, Lychrel/196 result, or finite-control census is claimed.
Lean: `lean/P196/Automata/RootLanguages/ParametricRoot/`; registry: `lean/registry.d/automata/root-languages/parametric-root/ParametricRoot.json`.
Coverage: [PaperParametricRootCoverage.md](../../../reports/automata/carry-transducers/parametric-first-column-root-coverage.md).
