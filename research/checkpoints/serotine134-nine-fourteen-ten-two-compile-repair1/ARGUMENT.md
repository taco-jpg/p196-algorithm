# NineFourteenTenTwo private conjunction repair

## Observed failure and exact scope

Root's saved original run 51946220340 / job 160607703403 failed the first strict compilation at line 240, column 43 in `growing_five_after_affine_six`. The saved diagnostic reports `No usable constraints found`; it does not display the complete residual goal. The printed public theorem contains `sorryAx` because this original elaboration failed. No module or object was accepted, and the other three targets were unattempted. The original endpoint remains CLOSED1.

The current pair changes only this private proof body. All 27 declaration headers, the other 26 whole declarations, the entire public proof, its 2,897-byte full type and ten callers, all imports/options, the source axiom command, and the full imported audit are unchanged. The complete one-frame source inverse is recorded in SOURCE_DELTA.json.

## The same eight bit cases

The unchanged hypotheses are x ≤ 18; c,e,f ≤ 1; e=(x+f)/10; and (x+c)%10+(6+9*c+e)%10=5. The unchanged conclusion is c=1, x=9, e=0, f=0.

1. If c=0, the second summand is 6+e, hence either 6 or 7. A natural-number sum with that summand cannot equal 5. This covers four assignments of e and f.
2. If c=1 and e=1, the second summand is 16%10=6. Again the sum cannot equal 5. This covers both assignments of f.
3. If c=1, e=0 and f=1, the backward quotient gives (x+1)/10=0, so x+1<10. The emission equation requires (x+1)%10=0. In this range the remainder equals x+1, contradicting its positivity.
4. If c=1, e=0 and f=0, the backward quotient gives x/10=0, so x≤9. The emission equation gives (x+1)%10=0. Since 1≤x+1≤10, it follows that x+1=10 and x=9.

The repaired proof preserves these eight binary cases. Contradictory leaves still use ordinary omega after simplifying only the two arithmetic hypotheses. In the consistent leaf, omega proves the scalar equality `hxNine : x = 9`, then `exact ⟨rfl, hxNine, rfl, rfl⟩` constructs the original conjunction. The goal is not included in the simplifying tactic. This follows the proof structure of the already published analogous growing_one_fourth repair at 275ece, with the correct local variables and conclusion order.

## Preservation and limits

The SAME canonical predecessor witnesses, times k−1/k−2/k−3, widths, whole-column joins, and both third-clock alternatives remain byte-identical. No public assumption, fourth-column correlation, import, resource option, axiom declaration, or conclusion is added. No bounded enumeration is repeated. The static checker verifies the exact one-body delta, complete source/audit/API bindings, original failure partition, and every retained declaration. Static checks are not Lean acceptance. Root owns the genuine source review and any subsequent strict compile, same-object replay and full audit.
