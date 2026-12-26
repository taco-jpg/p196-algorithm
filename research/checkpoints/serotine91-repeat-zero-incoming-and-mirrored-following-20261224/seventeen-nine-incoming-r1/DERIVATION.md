# Actual E17/A9 continuation with retained inner carry

Source-only; independent and native verification pending.

The offset-seven exceptional branch supplies E_m17, E-back_m1, E-low_(m+1)1 and A_m9, A-back_m1, A-back_(m+1)1, A-low_(m+1)0. Preserve actual U/T/R low cuts001 and reflected cuts111 at k=m+1. No original196 occurrence or recurrence is asserted.

Actual A growth now gives E_k=output(A,k)=A_k%10<=9. Actual E growth gives U_k=(E_k+1)%10+7+Eback_k. The existing actual reflected following theorem restricts U_k to9,14,17,18. The E scalar equation therefore leaves only U9/E1 or U14/E6, both with E-back and next low carry zero. The retained reflected A carry1 gives A_k>=9, while A_k<=18 and E_k=A_k%10 force A11 or16, with next low carry1. The stronger A11 conclusion in the E1 branch uses the actual inner reflected carry; dropping it would lose that restriction.

The existing following-row result gives T=R9,Q0, inner U/T/R carries111 and next T/R low cuts01. The next U low is0 at U9 and1 at U14. The full explicit audit retains both alternatives, not only the zero-U-low continuation.

Direct searched its held post-U14 and offset1..5 APIs and found no supplier for this exact E17/A9/inner1 interface; its E17/A7 and E1/A9 results concern different histories. Root owns this continuation; Direct's U1/U2 filter is separate.

## Exact original failure repair

Original run51920695909 completed the preceding TenSeven module, then this module failed only its two final arithmetic conclusion goals. The revised proof first establishes explicitly typed local A11/A16 equalities and passes them directly to the unchanged conclusion. All public hypotheses, full audit and other proof bytes remain unchanged. The failed object is not accepted. This repair still requires independent review and native compilation.
