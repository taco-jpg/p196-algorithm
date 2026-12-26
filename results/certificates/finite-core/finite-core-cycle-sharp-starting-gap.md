# Agent19SharpCycleBudget

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [CertificateBounds208](../../../lean/registry.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Exact phase-aligned minimum source band-gap parameter for any already accepted closed nonshrinking mirrored finite-core cycle, obtained from the minimum signed SOURCE prefix sum.
Sharp only for the finite checker's edge-length guards, not for actual Lychrel existence or nonexistence below the guard.
Proof: reports/certificates/finite-core/finite-core-cycle-sharp-starting-gap.md.
Reproduce from repository root: python3 calculation/bands/finite-core-pumping/sharp-budget/sharp_budget.py . (Python 3 stdlib; imports earlier committed finite checker).
Exhaustive controls: 76,955 signed-shift/phase cases; known base-26 signed four-edge gauge shifts [+2,-2,+3,-2], sharp gap 2 versus conservative 6, 2,000 independent integer steps.
No Lean verification, decimal certificate, new base-26 existence result, or claim about 196.
