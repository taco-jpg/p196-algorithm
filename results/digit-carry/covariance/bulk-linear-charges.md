# Agent3BulkLinearCharges

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperBulkLinearCharges](../../../lean/registry.d/periodic/bulk/bulk-linear-charges/BulkLinearCharges.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF.** For any base b>=2, cyclic bulk period m>=1 and modulus M>=2, the additive linear charges whose coefficients cancel independently variable ascending/descending carries in both overflow cases are exactly q[i]=b^i z (mod M) with (b²-1)z=(b^m-1)z=0 (mod M).
Their number is gcd(M,b²-1) for even m, gcd(M,b-1) for odd m. Their update multipliers are 2 (overflow 0) and b+1 (overflow 1).
For base 10, rec2 spatial period 48 and overflow 10101010, this class contains only mod-9 ordinary-sum and mod-11 alternating-sum information; every rec2 bulk row has zero charge modulo 99.
Scope: *cyclic bulk and formally independent carry streams only*. Does not classify physical carry correlations, finite-centre boundary terms or nonlinear invariants, and does not exclude any centre width or establish a decimal certificate.
Proof: reports/digit-carry/covariance/bulk-linear-charges.md.
Executable checks: python3 calculation/digit-carry/physical-carry-invariants/source-flux/charge_invariants.py.
