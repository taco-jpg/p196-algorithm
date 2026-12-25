# Actual seventh-column terminal profile

Status: source-only. Independent review 和 native Lean verification are pending. Original decimal196 remains UNRESOLVED.

The source keeps the SAME actual rows R(k)=(iterPairs s L k).2 和 widths W(k). The nine carry clock, seven heads, admissibility, terminal all-low condition 和 original11 caller arguments are unchanged. Initial coefficients6/7=9 occur only as conclusion-side implications.

Write Z(k)=R(k)(5), U(k)=R(k)(6), E(k)=carry(R(k),W(k)-6), F(k)=carry(R(k),W(k)-7). Under the earlier branch s(5)=1,R(6)(4)=18 和 s(6)=9, the new endpoint derives

E(2)=E(4)=1, E(5)=0, Z(6)=5, E(7)=E(8)=1,
F(2)=0, F(4)=1, F(5)=F(1), U(6)=9+9F(1).

It also derives L>=8. Adding s(7)=9 derives L>=9, F(1)=1 和 U(6)=18.

The proof uses actual folded emission laws to compute U(2)=12+F(1), U(3)=5+2F(1)+F(2), U(4)=11+2F(1)+F(2), U(5)=3+4F(1)+2F(2)+F(4). Applying the finite growing-nine boundary at actual row1,index6 gives F(1)=1 -> F(2)=0, hence U(5)<=8. This selects E(5)=0 和 the earlier terminal sixth-column case Z(6)=5.

The last two upper cuts force U(6) in {9,18}. Combining that support with U(6)=7+8F(1)+4F(2)+2F(4)+F(5) yields the linked parameter equalities. The additional initial9 at index7 excludes F(1)=0 through its first two actual emissions 和 F(2)=0.

All arithmetic helpers are proved in the Lean source; no computed support table or assumed recurrence replaces the actual rows. The finite-boundary dependency requires its own native acceptance. The result supplies neither a global nine-step selector nor a proof of P196.
