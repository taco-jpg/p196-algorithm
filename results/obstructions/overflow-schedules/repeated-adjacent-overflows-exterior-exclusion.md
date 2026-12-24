# Agent12AdjacentOnesFamilyNoGo

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperAdjacentCounts](../../../lean/registry.d/automata/root-languages/adjacent-counts/AdjacentCounts.json), [PaperAdjacentOnes](../../../lean/registry.d/automata/root-languages/adjacent-ones/AdjacentOnes.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF:** For every integer r>=1 and k>=1, the exact base-10 canonical-root position automaton for the time-rooted overflow word g=(11 0^r)^k has **no reachable spatial directed cycle**, at any exterior width.
For r=1,2,4 the complete first-column one-block edge relation starts only at coefficient 9 and ends respectively in {2,3}, {4,5,6,7}, {16,17,18}, so no k-block root return. For r>=5 there is no even one-block root edge. Only r=3 has time-closed root trajectories (exactly 2^k); this case is excluded at six spatial columns by the committed all-k sixth-column theorem `Agent12SixthColumnNoGoAllK`.
**COMPUTED independent checks:** finite first-column enumeration r=1..50, full-word DP k=1..12; separate C++ per-time DP all 1200 pairs r=1..100, k=1..12, exact counts 0 except 2^k at r=3. Existing six-column transfer checker reproduces the all-k r=3 obstruction; independent full-SCC base9/base13 controls reproduce 956310/250302 states, 7/5 SCCs.
New source: `calculation/obstructions/overflow-clocks/adjacent-ones/{family_exact.py,family_independent.cpp,full_scc_controls.cpp}`; full proof/commands: `reports/obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md`.
Run `python3 calculation/obstructions/overflow-clocks/adjacent-ones/family_exact.py --rmax 50 --kmax 12`, compile both C++17 checkers and run `family_independent 100 12` and `full_scc_controls`; also run `python3 calculation/obstructions/overflow11000/six-columns/sixcol_transfer.py` for the r=3 prerequisite.
Scope: only time-rooted adjacent-ones overflow family for all r,k; no other overflow words, ordinary decimal Lychrel certificate, conclusion about 196, or Lean verification.
