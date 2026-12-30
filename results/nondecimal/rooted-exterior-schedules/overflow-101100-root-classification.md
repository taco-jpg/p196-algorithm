# Agent16F2Base4RootClassification

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperRepeated101100](../../../lean/registry.d/PaperRepeated101100.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For the canonical root of the `bauto3` position automaton,
fixed overflow word `g=101100` (or any of its six cyclic rotations),
a time-closed first-spatial-column transition exists **iff** the integer base
is `b=4,5,6`; in each such base exactly four carry assignments work.

The corresponding coefficient trajectories for `g=101100` are respectively
`(4,1,3,4,1,2)`, `(6,2,4,5,1,3)`, `(7,2,5,6,1,3)`.
This is a necessary first-column filter, not a full reachable SCC criterion,
not a complete band certificate, and not a result for other overflow words,
other formats, base 10 Lychrel existence, or 196.

Proof: [overflow 101100 root classification](../../../reports/nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md).
Reproduce independent checks: `python3 calculation/decimal_frontier/lattice_formats/code/base4_root_f1_check.py`.
