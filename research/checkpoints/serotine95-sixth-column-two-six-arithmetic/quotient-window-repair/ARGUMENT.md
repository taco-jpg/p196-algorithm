# Explicit quotient-window repair

The original run 51726562244 failed at the two private proof obligations middle_cases 和 first_residue, before producing any object. The original diagnostic is preserved in the sibling gate evidence directory. Failed elaboration printed sorryAx; that output is not an accepted theorem.

For middle_cases, the actual source now splits (Y3+C3)/10 into0 or1. Quotient0 givesY3<10, so its remainder equalsY3≥7 和 the growing output cannot lie below10. Quotient1 givesY3≥9;Y3=9 is excluded directly. Otherwise Y3/10=1 and the exact Nat.mod_add_div identity makes the remaining two alternatives linear.

For first_residue, Y1<9 supplies exact zero quotients 和 unchanged remainders; the equation forcesY1=0. The boundaryY1=9 is resolved by the existing two bit bounds. ForY1≥10, both shifted quotients equal1; the exact remainder identity contradicts output4. The private theorem statements, every other source byte, complete public type/proof 和 full imported audit are preserved.

This source is complete but independently unreviewed 和 uncompiled. The original fixed4/4 packet remains unchanged. P196 remains unresolved.
