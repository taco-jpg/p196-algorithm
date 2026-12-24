# Agent16F2TwoColumnFamily

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperParametricTwoColumns](../../../lean/registry.d/automata/root-languages/parametric-two-columns/ParametricTwoColumns.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For every integer `r>=1` and base `b=2^(r+1)`, the
canonical-root position automaton for overflow word `g_r=1 0^r 11 0^(r+1)`
has at least **four distinct paths of exactly two spatial transitions**.
Both transitions are time-closed at temporal period `2r+4`.
The four paths are given explicitly, with arbitrary parameters
`mode,free in {0,1}` and no state-search cap.

This is an infinite family of **two-column prefixes**, not a reachable
periodic exterior SCC, a complete band or Lychrel certificate,
or a conclusion about base 10 or the seed 196.
Proof and formulas: `reports/nondecimal/rooted-exterior-schedules/power-of-two-overflow-two-column-paths.md`.
Replay controls: `python3 calculation/digit-carry/rooted-cut-transfers/two_column_family.py`.
