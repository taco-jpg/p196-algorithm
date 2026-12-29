# Author source review: physical000 fourth-column lower bound

Status: AUTHOR_SOURCE_REVIEW_COMPLETE; native Lean invocations: 0.

Module: P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound.
Endpoint: physical000_ten_nine_third_nine_or_seventeen.
Author: /root/native_route.

## Contract

The endpoint has twelve explicit inputs:
u, L, hu, hL, hu0, hcU, hcV, hcR, hG, hG1, hu2, hu3.

Relative to the original full10 physical theorem, the width condition becomes L≥4 和 the new inputs are U2=4, U3≥9. The original admissible row, U0=1, growth pattern000 和 final prefix G0=10,G1=9 remain unchanged.

The conclusion contains the entire old full10 result as its first outer conjunct, copied literally. The second conjunct gives G2=9 or G2=17. All old second-column equations, profiles, widths, reflected carries, third-column correlations, bounds 和 conditional exclusions remain available.

The module has no actual-orbit, incoming164 or terminal100 premise. Those later applications require their own actual-row attachment.

## Physical derivation

Write V=nextColumns U L, R=nextColumns V L 和 G=nextColumns R L. The existing full10 theorem gives ThirdProfiles for exactly these rows. Its existing scalar four_output_profile endpoint applies with U2=4.

One correlated case has V2=9 和 already supplies G2=9. The proof returns that value directly, preserving the old complete result.

The other correlated case has V2=8, reflected carry cU(L-3)=0, 和
G2=14+2*cV(L-3)+cR(L-3).

The proof examines column3 only in this case. Width≥4 supplies the active-index fact3<L. The reflected index identity L-1-3=L-4 holds for natural subtraction, including the shortest permitted widths.

The folded carry equation at U3 gives
0=(U3+cU(L-4))/10.
Since U3≥9 和 carries are natural numbers, U3=9 和 cU(L-4)=0.

The old exact second-column port theorem supplies ordinary carries cU(2)=0 和 cV(2)=1. From U2=4, the ordinary carries cU(3)=0 和 cU(4)=0 follow by their actual recurrences.

The no-growth emission equation at column3 retains both carry terms:
V3+10*(cU(4)+cU(L-3))
 =2*U3+cU(3)+cU(L-4).
Substitution gives V3=18.

The next reflected carry satisfies
cV(L-3)=(18+cV(L-4))/10.
The actual admissible-row carry bound gives cV(L-4)≤1, hence cV(L-3)=1.

From V2=8 和 cV(2)=1, the ordinary recurrence gives cV(3)=0. From V3=18, it gives cV(4)=1. This next ordinary carry is retained; omitting it would change the balance by ten.

The V-to-R emission therefore becomes
R3+20=36+cV(L-4),
so R3=16+cV(L-4).

Admissibility bounds cR(L-4)≤1 as well. Thus
cR(L-3)=(R3+cR(L-4))/10=1,
because the numerator lies between16 和18.

Returning to the exact correlated third-column equation gives
G2=14+2*1+1=17.
Together with the first case, the desired set is {9,17}.

## Existing providers 和 actual arguments

The old full10 physical result is reused once. Its ThirdProfiles field is passed to the existing full9 four_output_profile scalar theorem; no new profile enumeration is performed.

The exact full10 physical000_ten_nine_profile theorem supplies the ordinary second-column carries. Admissibility of V 和 R follows from admissible_next 和 the supplied no-growth flags. There are three folded-carry calls at index3, two no-growth emission calls at index3, 和 two actual carry bounds at L-4.

All column equations use the same u,L,v,r,g definitions. The reflected index is L-4 throughout. The result does not replace a physical carry with a free scalar bit.

## Proof organization 和 audit

Eight private helpers cover elementary natural-index arithmetic 和 the isolated scalar statements. At most three natural variables occur in any scalar helper. The public theorem contains zero omega calls; its proof composes the physical equations 和 these small helpers.

The imported audit reproduces the entire full12 contract, including the complete old result, 和 applies the endpoint with all twelve arguments. No sorry, admit, custom axiom, unsafe declaration or native_decide occurs in the source/audit pair.

## Exact comparison history

The first author comparison produced11PASS 和1 observer failure. The failed observer expected five declaration binders for carry_bounded. The actual accepted declaration has three binders, followed by an index quantifier 和 its bound premise in the result. Its total application arity is five, exactly as both submitted Lean calls use.

A separate focused comparison preserved the original result 和 checked this distinction, both complete physical calls, 和 the unchanged source/audit/provider identities. Its three checks passed. No full-comparison rerun, source edit or audit edit occurred.

This is author source review, not independent review or native Lean verification. Source, audit, first complete record, actual comparison outcomes 和 exact provider bodies are retained for the native owner. The theorem’s actual compilation status must come from the execution receipts for these precise source bytes.

## Relevance

The conditional fourth-column restriction removes14,15,16 from the prior five possible G2 values. Attaching U3≥9 to a literal196 predecessor is a separate task. A later terminal cut may further restrict the remaining values, but this module imports no such cut 和 claims no global P196 resolution.
