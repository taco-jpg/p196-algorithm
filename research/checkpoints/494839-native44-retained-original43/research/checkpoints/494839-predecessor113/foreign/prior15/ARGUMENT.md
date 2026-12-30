# Actual15 pair witnesses

Status: qualified local compilation PASS; independent source/API review pending.

The actual theorem needs only original caps, b=0/80/160, width≥12. Apply it to the SAME rows 和 b as the original-V5 actual16 witness theorem.

Let U=Q15[10], V=Q15[11], K=L15(10), L=L15(11), H=H15(11), e=H15(12), B=Q16[10], C=Q16[11]. Actual15 is stationary with clock0 和 leftLow0. The same depth12 edge gives B=(U+K)%10+(U+H)%10, C=(V+L)%10+(V+e)%10, H=(V+e)/10, L=(U+K)/10. Actual coefficients are≤18; actual carries are≤1.

| Output | Correlated actual source witnesses |
|---|---|
| B5 | U2/12; K+H1; L=U/10 |
| B14 | U7/17,K=H0, or U6/16,K=H1; L=U/10 |
| B0 | U0/10,K=H0, or genuine U9,K=H1 |
| B9 | U4/14/9; K+H1 |
| C4 | L=e0,V2/12, or L=e1,V1/11 |
| C13 | V6/16; L+e1 |

All source9 alternatives remain. No new exclusion or chosen carry is asserted.

The uninvoked preliminary draft used erroneous residue representatives differing by9. Fourteen exact literal replacements corrected them to base-ten representatives differing by10 before attempt01; that draft 和 inverse are preserved. Attempt01 failed Decidable synthesis 和 two unavailable Nat.div_le_div_right references. Attempt02 reused norm_carry_le_one; only combined Decidable synthesis remained. Attempt03 factored the first finite proof into four small kernel decisions, preserving all three invoked types 和 the attempt02 actual body. It passed9.973953712993534 seconds. Both finite axiom lists are empty; actual endpoint has propext, Classical.choice, Quot.sound. Failed error-generated sorryAx is not acceptance. No dependency rebuild or state census occurred.
