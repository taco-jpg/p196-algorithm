# Conditional third-six predecessor refinement

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

This package contains2 modules 和3 endpoints. It extends the frozen `Terminal53SixFourthFinite`/`Terminal53SixFourth` package without modifying either source.

## Finite conditional classification

The theorem `Terminal53SixFourthRefinement.source_of_six_fourth_ge_twelve` concerns one original edge
`partialEdgeB 52 (q ++ [x,y]) dst c = true`.
Its premises retain `q ∈ terminalDomain 52`, `x ≤ 18`, `y ≤ 18`, `c ≤ 1`, target third coefficient6 和 the explicit lower bound12 on target fourth.

The conclusion is:

- `q = [13,8,11]`, `[13,17,2]` or `[13,17,11]`.
- Either `x = 4` with `y = 8,9,17,18`, or `x = 13` with `y = 8,17,18`.

For `q=[13,a,z]`, the exact original moving52 coordinate equations use `l=(z+(a+1)/10)/10`, the deeper carry `(y+c)/10` 和 the next carry `(x+(y+c)/10)/10`. The same coefficients determine these carries; no independent replacement bit is introduced.

The existing seven source triples yield only the four symbolic `(z,l)` cases `(2,0),(6,0),(11,1),(15,1)`. Target third6 restricts `x`. The additional target-fourth lower bound excludes `z=6,15` 和 yields the displayed fourth/fifth alternatives in the remaining cases. The short private coordinate helper is copied unchanged, with attribution, from finite source `ca2e42e3`; the prior upper14 theorem is not reproved.

The42 saved records described in issue481/comment8036312209 motivate this universally quantified conditional statement. No prefix census or solver was rerun.

## Actual-row consumers

`Terminal53SixPredecessor.caps_phase53_six_predecessor_of_twelve` applies that classification to original `capsB` rows. It retains the target lower12 premise explicitly. WidthFive supplies both source positions; the source fifth coefficient 和 depth5 high carry belong to the same complete row. The physical adapter preserves the moving crop from source `take5` to target `take4`, with independent offsets0,80,160.

`Terminal53SixPredecessor.caps_phase53_six_fourteen_predecessor` instead consumes target third6 和 fourth14. It reuses the existing `fourteen_of_six_edge` classifier to prove that the actual source `take5` is one of
`[13,8,11,4,9]`, `[13,17,2,4,9]`, `[13,17,11,4,9]`,
和 the actual source high carry at depth5 equals1.

## Limits

The lower12 law is an ordinary hypothesis, not supplied by this package. No pending forward fourth-domain theorem is imported. The equality14 result does not exclude14 or infer any target high carry. Neither endpoint supplies a cap witness or identifies different laps. The frozen candidate50 tree remains unchanged, 和 P196 is not decided by these results.

<!-- w20-post50-23:start -->

## Changed-only canonical verification

Verification: source `b1388a5bee75b4e02b317659ccc5754b7f4ddf69` against accepted50 publication `eb9eacc82540dba8743515d5a201f7d4bb8c37f7` passed the unchanged canonical verifier for23 new modules,13 groups and70 endpoints. All23 received first official replay. All50 earlier accepted keys and87 authenticated foundation objects remained unchanged; none received a new compilation or replay invocation. The original50 workflow remains recorded as a mathematical/resource pass followed by a maintenance failure, with its separate successful publication recovery retained. Unselected peer objects with earlier receipt-authenticated acceptance retain their actual missing ledger entries; no keys were invented. Twenty-one genuine previously compiled but unreplayed objects were reused; their earlier object-bound compile times were added to first replay, while failed no-object and diagnostic-only costs remain separate retained evidence. Current compile-plus-replay time was measured under one worker,6GiB virtual memory and1200 seconds per module. Historical costs remain attached to the same objects; unknown earlier cost is not reported as zero. Every registered hypothesis remains explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post50Integration/verification.json) | [Source manifest](research/W20Post50Integration/source_manifest.json) | [Object and resource binding](research/W20Post50Integration/cache-binding.json)

<!-- w20-post50-23:end -->
