# Uniform mirrored first-exit center restriction

For the SAME admissible q, G-NG-NG successors S,Z,W, previous coefficient9, mirrored incoming carries, an actual exit q_i in{10,11,14}, uniform W<=9, and2*i+1<=L, the proposed full endpoint concludes q_i=10 or2*i+3<=L.

If the margin fails, L is2*i+1 or2*i+2. The existing accepted mirrored point theorem supplies the exact successor cuts in each exit branch.

For odd L=2*i+1, the center coefficient is even, excluding11. In the14 branch, the next backward Z carry is0 while the next low Z carry is1; these are the SAME indexi+1, contradiction.

For even L=2*i+2, q_i=q_(i+1). The growth emission gives S_(i+1)=2*((q_i+1)%10). Ifq_i=14, this is10; its low input carry is0, hence the next S carry is1. The existing mirrored14 branch fixes that SAME carry to0. Ifq_i=11, S_(i+1)=4. SAME widthL+1 centered nongrowths with low carries0 giveZ_(i+1)=8 andW_(i+1)=16, contradicting uniform smallness.

The coefficient10 remains an explicit alternative. This does not exclude the whole actual196 branch or assert existence of a global word. A separate actual-row continuation examines this remaining case.

All public hypotheses are expanded in ImportedAudit.lean.txt. Source review, strict Lean compilation, SAME-object replay and endpoint axiom/type audit remain separate stages. No old accepted theorem is reproved; the original mirrored point theorem and accepted Foundation emission/admissibility identities are imported.
