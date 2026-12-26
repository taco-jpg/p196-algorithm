# Agent5P12AllPhaseKernel

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [K1Finite](../../../lean/registry.d/periodic/bulk/finite-controls/K1Finite.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Complete single-symmetric-site response kernel for the
published decimal p=12, m=9 lattice, all 12 temporal phases, both input
length parities, and every sufficiently interior site (any band length).
With a common unchanged exterior and overflow, a changed coefficient
is invisible after one reverse-and-add pair-word step exactly at:
phase 0 residues 0..6,8; phase 4 residues 0..3,5..8;
phase 8 residues 0,2..8; no residues in the nine non-overflow phases.
The unique replacement at each allowed residue is the ±9 value in
`reports/periodic/p12-defects/p12-all-phase-kernel.md`. Carry reset and two local equations
prove completeness; a finite 12x9x19 enumeration checks the arithmetic.
Scope: single symmetric coefficient change in the interior, not arbitrary
centres, any-period no-go, a decimal Lychrel certificate, or the orbit 196.
Reproduce: `python3 calculation/boundaries/periodic-lattice-centres/local-diagnostics/classify_all_phase.py`.