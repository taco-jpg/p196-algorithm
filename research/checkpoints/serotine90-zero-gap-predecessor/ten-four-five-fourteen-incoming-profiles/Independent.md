# Independent review of the complementary10/4/(5 or14)/(5 or14) incoming supplier

Status: PASS_SOURCE_ONLY_NATIVE_PENDING. Selected source5c1017909f53cca75fc5a54ac958eccc1e32e8fc is unchanged. Author49 was reproduced byte exactly; the separate root review has32 passing checks. No Lean compiler, provider archive, ref mutation, or unknown-state search was used.

## Mathematical statement 和 assumptions

The sole public theorem ten_four_five_fourteen_incoming_profile has all8 arguments q,L,hq,hW,h0,h1,h2,h3. Its width hypothesis is the successor condition4≤nextWidth q L. Source width4 is a conclusion. The result is a necessary classification on the SAME admissible q; it does not assert independent realization of each profile. The full imported example uses every input unchanged.

For a nongrowing row, the first two folded emissions force q0=5,q1=2, low carries0,0 和 reflected carries0,0. The third target5 forces q2=2 with reflected cut1; target14 forces q2=7 with reflected cut0. Feeding those actual cuts into the fourth column yields exactly the four displayed pairs (q2,q3)=(2,12),(2,17),(7,2),(7,7). Both cross targets are retained. The previous tentative NG10455 exclusion is explicitly withdrawn; it omitted the q3=12/lowcarry4=1 branch.

For a growing row, the outer emission forces q0=9, lowcarry1=0 和 reflectedcut1=1. The next emission forces q1=14/lowcarry2=1. Target5 then splits into q2=0 with lowcarry3=0/reflectedcut2=0, or q2=9 with both cuts1; target14 forces q2=18 with both cuts1. Applying the column3 equations to these same cuts yields three growing10455 profiles 和 two10414/14 profiles. Mixed growing target pairs are excluded by the arithmetic equations. The final reflected carry is kept bounded rather than assigned an unsupported value.

The source-width3 edge case is discharged before the column3 emission: the q2=0 case contradicts carry q3=1 at the endpoint, while the other two cases force carry q1=1 against the previously proved carry q1=0. Thus the proof does not accidentally assume an out-of-range fourth source column. This was checked in the source argument, not inferred from a generic large-width calculation.

## Exact retained interfaces 和 verification

All3 support definitions are byte-identical across the source, API 和 public-type record. The imported example has the exact full8 statement 和 theorem application. Source carries are bounded through the existing accepted Foundation, with no additional axiom or representation choice. Both copied private helpers are already tracked by the author packet; the additional growing_step uses the Foundation interior-overflow identity with explicit subtraction bounds. Every public branch retains its actual target values 和 carry correlations.

The independent verifier recomputes only the9 displayed profile equations 和 the specified10039224 control. For that value, reversal42293001 produces52332225, source row[5,2,2,12,12,2,2,5], carries[0,0,0,0,1,1,0,0,0], 和 target row[10,4,5,5,5,5,4,10]. All8 emitted digits are compared to the SAME numerical sum. This single fixed witness establishes the concrete correction; it is not a search for actual196 occurrences.

The4 complete creation inverses preserve the entire source/API/types/audit bodies. No source changes were needed. Reproduce with the complete saved author inputf5cca156686df89088ec882d664b14e445bb1233 和 independent verifier6f9dc16ded8c8e608aff326718223ca9267e4f0c, invoking independentReview(input); expected result is eb9f2205910c361f0604cdf20c5b70824ba3096a.

## Boundary

This result is still native pending. The source review 和 exact displayed arithmetic do not replace Lean elaboration, official FIRST replay, or full imported audit. The packet remains outside frozen18. Its significance is to classify the complementary oldest incoming branches left by the104189 return analysis, while retaining the surviving nongrowing10455 branch that a premature exclusion would have lost. Original196 remains unresolved.
