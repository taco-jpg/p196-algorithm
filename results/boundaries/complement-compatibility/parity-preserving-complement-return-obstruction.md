# Agent14ComplementTwist

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [K1Finite](../../../lean/registry.d/periodic/bulk/finite-controls/K1Finite.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** In the four stored reachable decimal non-self-mirror lattices
(p8 rec0/rec1 m=20, rec2 m=48; p12 m=9), no starting time phase and no
positive parity-preserving time advance can align the whole periodic bulk
with its coefficient complement under the actual centre displacement.

The finite exact reductions have return periods 80, 80, 192, 72, and
minimal complement mismatches 16, 16, 39, 7, respectively; no state caps.
This excludes *parity-preserving complement-twisted centre returns* of any
finite width, not ordinary centres, other exteriors or any decimal Lychrel
certificate.

Proof: reports/boundaries/complement-compatibility/parity-preserving-complement-return-obstruction.md.
Reproduce: python3 calculation/digit-carry/carry-perturbations/charge-and-parity/complement_twist.py.