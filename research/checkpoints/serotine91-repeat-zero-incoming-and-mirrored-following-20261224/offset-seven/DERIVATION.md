# Actual offset-seven boundary

Status: source-only Lean draft, independent review and native compilation pending.

Let k=m+1. Keep the same admissible a/e rows, E=A+1, both growth carries equal to one, and the actual a-to-e relation. Assume e_m=10, reflected E carry at m equal to one, current E low carry at k equal to one, a_m=7+9h, current A low carry h, and nextColumns(e,E,k)=9.

The actual growth identity gives e_k+h=output(a,k)+7+Aback_k. Its bounded output and carries give 6<=e_k<=17. Applying the same identity to E cancels the previous 10 with the previous reflected carry, giving (e_k+1)%10+Eback_k=9. The actual reflected transition and current low transition therefore give precisely e_k=8 with reflected/next-low carries 0/0, or e_k=17 with carries 1/1.

The actual A column equation then gives e_k+10*A_low(k+1)=a_k+7+Aback_k. At e_k=8, the existing affine arithmetic yields a_k=1+9*Aback_k and A_low(k+1)=Aback_k. At e_k=17, the ten-wrap equation forces a_k=9, reflected A carry at k and inner reflected carry both one, next low carry zero, and h=0. Thus current low carry is zero and a_m=7.

The full audit retains both alternatives and every correlated carry. The finite scalar enumeration checks only these arithmetic implications; it does not assert global realizability or provide a Lean certificate. No previous U=14 history, prefix coverage, original196 occurrence, or recurrence assumption is added.

Coordination: Root owns this offset-seven boundary. Direct owns the separately bounded offsets1..5 pair and current U1/U2 exclusions. The three reused private arithmetic/interface helpers are copied byte-for-byte from incoming source40a78086 with their original provenance; the only project import is the already accepted Foundation.
