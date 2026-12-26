# SAME actual three-step return from [5,2,3,0]

Status: unreviewed Lean source, native pending, excluded from every gate.

The first endpoint is preserved byte-for-byte from draft4d7b. It supplies the SAME actual k-1 canonical row with [2,11,1,0], unchanged width W and both carry arrays. The new endpoint constructs canonical k-2 and k-3 predecessors with the existing Foundation representation transport. The width bound W>=6 ensures that both constructions satisfy the existing width-five helper guard.

The existing two-incoming-two-eleven theorem is called once on those SAME two edges. It gives NG at k-2, G at k-3, and the width equality R+1=W. The already saved conditional profiles determine [1,5,10,9] at k-2 and [10,4+9*u,6+9*v,3+9*w] at k-3, with u/v/w the actual reflected carries. Since k>=7 and R>=5, the accepted ReturnedFourth endpoint applies to that same canonical k-3 row and gives u=0. The final lists retain all six actual carry arrays and all three complete column equalities.

This is a necessary ancestry statement. It does not prove that this branch occurs or that it is impossible. The R179 two-eleven supplier remains source-reviewed/native-pending in the retained coordination; accepted dependency object custody remains uninspected. No proof rerun or native action was performed. The eight executed checks concern exact source/audit construction and reuse only.
