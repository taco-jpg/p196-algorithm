# Original25 through28: forced second coefficients

Status: complete source, independent source review PASS; native verification pending.

## First bound from moving24

The accepted head theorem gives actual24 head14 and actual25 head8. Projecting the original moving24 edge at source depth3 gives source[14,p,q], target[8,T] and its actual inlet c≤1. The first target coordinate is

(p+1)%10+(14+(p+(q+c)/10)/10)%10=8.

Both normalization quotients lie in0/1, so p is3 or12. The next target coordinate is a decimal low digit plus(p+(q+c)/10)%10. This high digit is at most4 in either p branch. Consequently actual25second T≤13.

## Exclusion of actual26 second14

The actual stationary25 depth2 edge would be [8,a]→[17,14]. Its head equation gives(a+c)/10=1. The coefficient a=9 would give second output9, so a≥10. The second output14 then gives2a+c=34. Since c≤1, a=17,c=0. This contradicts the unconditional actual25 second≤13 bound. No suffix or width case is omitted.

## Joint original-row consequence

The actual moving28 depth2 edge is [9,a28]→[17]. Its head equation forces a28=7. The SAME actual stationary27 depth2 edge [14,a27]→[9,7] forces a27=13 and H27(2)=0.

The SAME actual stationary26 depth2 edge [17,a26]→[14,13] gives a26=5 or14. The proved exclusion removes14, leaving5. Finally the actual stationary25 depth2 edge [8,a25]→[17,5] forces a25=12 and H25(2)=1.

Thus the joint statement is a25=12,H25(2)=1,a26=5,a27=13,H27(2)=0,a28=7. Each a is the second coefficient of the actual original row at b+s. No H-value from another row or depth is substituted, and the three allowed offsets remain independent.

## Significance and verification boundary

This removes a surviving original26 branch used in the earlier necessary-history analyses. It can shorten the source31third13 fourth-bound argument and later backward refinements. It does not decide the construction or ordinary196. The direct public imports PrefixWindowCaps,ExceptionalHead,WidthSix,JointPhysical are accepted foundations; copied private helper provenance does not introduce a pending theorem dependency.

Original WidthSix supplies physical depths2/3. Exact moving/stationary equations are reduced from the original partialEdgeB predicate; there is no finite-census shortcut or independently chosen inward carry. All five new scalar proofs and all three public adapters are included in sourcec04b9e4186824574f7ebc7e273e4579923cd5171. Independent source review8c1deb7a9ec0a3aacbeee09773aa4accd0e42e3d passed. Actual Lean compilation, official kernel replay 和 endpoint audits remain required.
