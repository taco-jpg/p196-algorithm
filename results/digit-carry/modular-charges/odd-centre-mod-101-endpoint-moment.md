# AgentS38OddCentreEndpointMoment

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperPhysical101](../../../lean/registry.d/PaperPhysical101.json). See the [statement-level coverage evidence](../../../reports/verification/paper-statement-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Derives the all-width mod-101 folded endpoint formula for odd-length palindromic T* centres, the exact k-to-k+5 E/O moment transition, and the resulting unique necessary 120-step physical carry checksum.

**Missing-lemma contribution:** a parity-complete endpoint target for composing the physical epoch carry cocycle with odd-centre T* states. This is necessary, not sufficient, for a seam return.

Proof: reports/AgentS38OddCentreEndpointMoment.md.
Reproduce: python3 calculation/new_structures/digit-carry/odd-centre-mod101-cocycles/verify_odd_centre_endpoint.py.
Scope excludes any claim of a 120-step seam return, all-phase safety, or decimal Lychrel existence.
