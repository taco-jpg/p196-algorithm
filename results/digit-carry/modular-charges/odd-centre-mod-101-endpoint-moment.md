# AgentS38OddCentreEndpointMoment

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperPhysical101](../../../lean/registry.d/digit-carry/flux/physical101/Physical101.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** Derives the all-width mod-101 folded endpoint formula for odd-length palindromic T* centres, the exact k-to-k+5 E/O moment transition, and the resulting unique necessary 120-step physical carry checksum.

**Missing-lemma contribution:** a parity-complete endpoint target for composing the physical epoch carry cocycle with odd-centre T* states. This is necessary, not sufficient, for a seam return.

Proof: reports/digit-carry/modular-charges/odd-centre-mod-101-endpoint-moment.md.
Reproduce: python3 calculation/digit-carry/cocycles/odd-centre-endpoint-moments/verify_odd_centre_endpoint.py.
Scope excludes any claim of a 120-step seam return, all-phase safety, or decimal Lychrel existence.
