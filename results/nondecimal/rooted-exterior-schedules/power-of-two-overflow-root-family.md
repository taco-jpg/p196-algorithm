# Agent16F2ParametricRootFamily

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperParametricRoot](../../../lean/registry.d/PaperParametricRoot.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For each integer `r>=1`, let the binary overflow schedule be
`g_r = 1 0^r 11 0^(r+1)` (temporal length `2r+4`, or any cyclic rotation).
The `bauto3` canonical-root first-spatial-column map has a closed time path
in base `b>=2` **iff** `4<=b<=6` when `r=1`, or
`2^(r+1)<=b<=2^(r+2)-3` when `r>=2`. There are **exactly four**
compatible carry assignments for each admissible `(r,b)`, and zero otherwise.

This gives arbitrarily large bases with a *first-coordinate* closure,
not an exterior SCC, a parametric Lychrel certificate, or a base-10 result.
The complete proof is [power of two overflow root family](../../../reports/nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md).
Independent dynamic-programming control for all rotations, r=1..7, and
all b=2..`2^(r+2)+3`:
`python3 calculation/decimal_frontier/lattice_formats/code/parameterized_f1_f2_census.py`.
