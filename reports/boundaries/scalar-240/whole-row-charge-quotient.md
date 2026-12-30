# W23 whole-row charge quotient

Status: LEAN-VERIFIED by source21322d16, run51541372816, with one fresh official kernel replay and four endpoint audits.

For the actual original capsB23 rows, let E be the sum of even-position coefficients and O the sum of odd-position coefficients. Existing coefficient bounds give E≤216 and O≤198. The existing full240 phase-charge theorem gives (E−O)%11=q(t), with q(t)=oddWidthCharges[t]. The proposed adapter proves equivalence to E+198=O+11*k+q with k<38. This enables a whole-row bounded arithmetic encoding using the existing adder; it neither formalizes that Python encoder nor activates a constraint.

Source: lean/P196/Boundaries/Scalar240/Charges/ChargeQuotient.lean. Registered endpoints: splitCharge_alt, splitCharge_bounds, bounded_quotient_iff, caps_charge_quotient in namespace W20ScalarT240.ChargeQuotient. The original capsB premise, actual row t<240 and the full phase table are retained. No cap, search result, raw return, all-width exclusion, or P196 decision is supplied.

This is a thin consumer of P196.Boundaries.Scalar240.Charges.PhaseCharge. The baseline circuit remains preserved separately; the current stopped query/recovery input cannot be changed by this package. Independent exact-source semantic review passed. Main integration preserves the complete W20 assembly published at4901050eb671f0c420a08b306067d17a4a545f8f. The reconciliation gate checks the unchanged quotient source against that main base.

Canonical correspondence: [ChargeQuotient.lean](../../../lean/P196/Boundaries/Scalar240/Charges/ChargeQuotient.lean), [registry](../../../lean/registry.d/W20ScalarT240ChargeQuotient.json), and [reconciliation receipt](whole-row-charge-quotient/evidence/verification.json). The opening fresh-replay statement refers to [run51541372816](https://github.com/taco-jpg/p196-algorithm/actions/runs/51541372816) at its original source. The retained reconciliation receipt is separately bound to `a7313c39a72bbc8b44df0770a557f365e674b79f` and records one accepted unchanged replay key with four endpoint audits; it is not another fresh replay or an encoder verification.
