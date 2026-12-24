# W23 whole-row charge quotient

Status: LEAN-VERIFIED by the exact canonical receipt.

For the actual original capsB23 rows, let E be the sum of even-position coefficients 和 O the sum of odd-position coefficients. Existing coefficient bounds give E≤216 和 O≤198. The existing full240 phase-charge theorem gives (E−O)%11=q(t), with q(t)=oddWidthCharges[t]. The proposed adapter proves equivalence to E+198=O+11*k+q with k<38. This enables a whole-row bounded arithmetic encoding using the existing adder; it neither formalizes that Python encoder nor activates a constraint.

Source: lean/P196/W20ScalarT240/ChargeQuotient.lean. Registered endpoints: splitCharge_alt, splitCharge_bounds, bounded_quotient_iff, caps_charge_quotient in namespace W20ScalarT240.ChargeQuotient. The original capsB premise, actual row t<240 和 the full phase table are retained. No cap, search result, raw return, all-width exclusion, or P196 decision is supplied.

This is a thin consumer of P196.W20ScalarT240.PhaseCharge. The baseline circuit remains preserved separately; the current stopped query/recovery input cannot be changed by this package. Semantic review 和 unchanged source verification must pass before any established-result claim.
