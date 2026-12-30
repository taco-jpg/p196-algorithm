# AgentS38OddCentreCarrySourceDelta

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperPhysical101](../../../lean/registry.d/PaperPhysical101.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Extends S12's exact all-width mod-101 five-copy carry-source delta to odd-length palindromic T* centres. The formula is parity-independent; odd physical centres require an even midpoint coefficient.

**Missing-lemma contribution:** a parity-complete physical-carry checksum for the T* seam search, including the odd-centre branch. This is a necessary invariant, not a seam return, global no-go, or decimal Lychrel certificate.

Proof: reports/AgentS38OddCentreCarrySourceDelta.md.
Reproducible controls: calculation/new_structures/digit-carry/odd-centre-mod101-cocycles/odd_centre_delta.cpp and calculation/new_structures/digit-carry/odd-centre-mod101-cocycles/verify_odd_centre_delta.py.
