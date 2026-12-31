# Actual [11,9,1,11,9] continuation

Status: SOURCE_ONLY_UNCOMPILED. No Lean/parser/native run, accepted-provider replay, object acquisition, ref mutation, or occurrence claim.

## Exact new conclusion

The supplied actual canonical row Q has own width n>=6 and head5 [11,9,1,11,9]. The public history theorem has no additional time, carry, or width premise. It returns one SAME actual nongrowing predecessor P at time t-1 and width n, its canonical/admissible evidence, all-column map, zero top carry, and all ten lower/reflected boundary carries.

For bits a,b with a+b<=1, P has head5
[5,9+5a,10,15-10a,4+5b].
The lower cuts at1..5 are [0,a,1,1-a,b].
The reflected cuts at n-1..n-5 are [1,1,1-a,0,a].

These are exactly three possible first-five profiles. Both neutral-nine cases are retained. The neutral9/lo1/hi0 supplier is pending source663ff3, not silently promoted to an accepted object.

The theorem also retains these implications inside that SAME P witness:
- Q reflected carry at n-4 zero implies n>=11.
- Q reflected carry at n-5 zero implies a+b=1, Q5<=9, Q5=9 implies Q reflected carry at n-6 zero, and the exact remaining P5 restrictions.
Here Q5/P5 mean zero-based index5, the sixth column.

Thus Root's original far4=far5=0 ports reduce the three branches to:
1. a=0,b=1: P head5 [5,9,10,15,9], with P5<=4 or P5=9.
2. a=1,b=0: P head5 [5,14,10,5,4], with 9<=P5<=14.
The third branch a=b=0 is removed using an actual-row theorem, not local-profile absence.

## Actual six-column cut

The standalone cut source imports only Lean and the accepted BTen module. Its exact124 inherited provider rows are unchanged.

First, actual [2,9,15,7,v], v<=4, width>=7 is impossible:
- NG yields the SAME actual [1,4,17]. Head-one forces incoming G; accepted interior balance fixes its second source at3+9a, and the following-output bound gives third<=13, contradicting17.
- G balances the first three cells to [11,7+9a,8+9b,...]. The fourth output7 is the A8 minus-one boundary, forcing the fourth source9, its low carry1, and next reflected carry0. The fifth output is then at least9, contradicting v<=4.

Second, actual [5,9,10,15,4,w], w<=4, width>=7 is impossible:
- Its G arm balances to first sources14,4+9a,6+9b. The fourth output15 forces the fourth source9 or18, with the exact reverse relation retained. Its fifth emitted value is at least8, contradicting4.
- Its NG arm keeps both source-nine branches. The first gives actual [2,9,15,7,2], removed by the previous theorem.
- The other gives the SAME actual [2,14,14,17,1,s], 10<=s<=12. G is impossible because head2 bounds the second output by12. NG gives actual [1,7,7,8,10,r], r>=14.
- This final head-one row has a genuine G predecessor. Four accepted interior-balance calls yield source constants10,6+9a,1+9b,7+9c,3+9d. The accepted following-output bound forces its sixth output<=13, a contradiction.
Every actual predecessor is obtained at its own positive clock from canonical width>=7. No initial time subtraction assumption is introduced.

## Reflection and local limits

For Q, widths6/7/8 contradict its own reflected coefficients and width9 contradicts its odd center9. Hence n>=10. At width10, Q4=Q5=9 and Q low5=1 force low6=1, contradicting the supplied reflected n-4 carry0; hence n>=11.

The new bounded check explicitly supplies an admissible symmetric width11 word for each of the three first NG branches, satisfying the original Q ports. These are not claimed to lie in orbit196. In particular, the eliminated branch's physical local word does not invalidate the actual-row cut: the cut needs genuine earlier orbit history.

## Evidence boundaries

The 608-cell first-prefix scan,31 sixth-cell profiles,and seven fresh fixed G checks are independent diagnostics supporting author checking. The Lean proofs do not import them.
Existing FwdW3 source inspection finds all three relevant triples present with value0. No closure recomputation or new Fwd certificate is performed.
The original history draft b2108995 and original cut draft38672525 remain preserved. The cut successor only adds an explicit carry-bound normalization before any native entry; there is no native failure.
