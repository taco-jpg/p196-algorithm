# AgentS12EvenCentreCarrySourceDelta

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperPhysical101](../../../lean/registry.d/digit-carry/flux/physical101/Physical101.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For every fixed rooted prefix/suffix, even palindromic centre, and charge-zero U3 motif, the exact mod-101 physical carry source changes by the formula in calculation/digit-carry/cocycles/even-centre-modular-projection/NOTES.md under k→k+5.
The proof uses carry reset on U and reverse(U), together with (-10)^4=1 mod 101; it is uniform for all q and k≥1.
The induced two-epoch checksum condition is stated in NOTES.md and can be used as a phase-interface constraint for the epoch-map search.
Reproducible controls: epoch_delta.cpp (compiled carry scan) and epoch_delta.py (independent native-bigint reverse-add).
Both check 2,400 cases: 30 U motifs, four even-centre collars, and 20 (q,k) pairs including q,k=20,40,80,160.
**Scope:** exact carry-source identity and necessary checksum only; no full 120/240-step seam return, universal no-go, or decimal Lychrel certificate.