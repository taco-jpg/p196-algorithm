# Fifth-predecessor correlation for the selected ten-twelve branch

Status: complete Lean source and full imported audit, not compiled. Paired origin: 2d95ddf4f6ce05a52414ec4e890de29e79a218ed. The existing three endpoints from 7c84 are unchanged. Their genuine ff49df2b review is source/API approval, not native acceptance.

## Same-history statement

The new endpoint keeps the original canonical witness for orbit 196 at time k, width W, and prefix [10,12,11,9]. It strengthens only its own time guard to k >= 6 and keeps W >= 5. It derives W >= 7 and returns canonical rows T at time k-4, width W-1, and U at time k-5, width W-2. It includes their actual admissibility, clocks, next widths, all in-range U-to-T column equalities, low carries, and reflected carries.

T has prefix [3,12,10,10], low cuts [0,0,1,1,1], and reflected cuts [0,1,1,1,1]. U grows and has prefix [12,18,1+9b,9+9b], low cuts [0,1,1,b,b], and reflected cuts [1,1,b,b,f], with b <= 1 and f <= b. Both b values remain. The f bit is the actual reflected cut at depth four; b is both actual low cuts at depths three and four.

## Proof chain and the extra positive-time use

The retained selected endpoint gives the actual R at time k-2 with prefix [14,10,4,5], width W-1 >= 5. Existing incoming_fourteen_affine at bits (1,0,0) forces its nongrowing predecessor S=[7,5,2,2]. Existing incoming_seven_affine at the same bits forces the next nongrowing predecessor T=[3,12,10,10]. These are actual canonical predecessors obtained through the retained exact column join.

A nongrowing predecessor of T would start [1,16]. The accepted Actual196OuterOneGlobal.actual196_outer_one_tail theorem applies to that SAME canonical predecessor and gives its second coefficient <=10, so T must have a growing predecessor U.

The growing outer relation gives U0=12 and low1=1. The second-column relation forces U1=18, low2=1, and reflected1=1. New scalar implications then give U2=1+9b and low3=b; U3=9+9c and low4=c; reflected2=b, reflected3=c, reflected4=f, with b<=c and f<=c. Every quotient relation uses the actual lower and reflected cuts of U.

The mixed arm b=0,c=1 would make U=[12,18,1,18]. A growing preimage is impossible because a growing output's first folded coefficient is at most ten. In the nongrowing case the first three NgCell relations force predecessor coefficients [6,9,0], with low3=0 and reflected3=1. The fourth NgCell x 0 1 18 is inconsistent. This is a new private generic image exclusion, applied to the actual predecessor of U. Its existence requires k-5>0, which explains the new k>=6 guard.

Before that extra pullback, actual columnSum reflection excludes width four for U: U0=U3 would require 12=9+9c. Thus U's width is at least five, and actual_predecessor supplies its predecessor with width at least four. No unsupported short-width premise is used. The contradiction leaves b=c and the two correlated surviving prefixes.

## Reuse, verification, and limits

All 70 old declarations, all three old public proofs/types, imports/options, and the complete 6078-byte audit prefix are preserved. Three source insertions and one audit append have exact forward and inverse reconstruction. No accepted helper or public result is reproved. The source still directly imports Foundation, GrowingNineUpperCutBoundary, and Actual196OuterOneGlobal; its existing accepted object/custody inventory is reused without any new acquisition, validator invocation, or proof replay.

Four bounded diagnostics check the four new scalar implications over 608 assignments. These are author arithmetic diagnostics only. They do not establish Lean acceptance, whole-row realization, original196 occurrence, or complete branch exclusion. The saved partial port frontier is not used by the Lean proof and is not claimed complete.

Root acknowledged 2d95/full4 as the future candidate because 7c84 has no native attempt and no consumer cohort is frozen. The incremental genuine source review and subsequent native verification remain pending. The immediate fixed cohort is unchanged. If the older module becomes accepted before selection, its accepted endpoints must not be rebuilt merely to append this result.
