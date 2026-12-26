# Moving observations: endpoint return 和 the sheared step

Status: **SOURCE ONLY, UNCOMPILED**. Source Git 6f0fe5f8006e572a0497e8f4c34f1966bb3ea547, SHA256 b402d2a2491195c54552a31edb476266156517796853d4fbfe9b9e70221e8302, 12557 bytes. No compiler, original artifact/log/object operation, finite census, graph query, helper invocation, ref change or job activation was performed.

## Mathematical result

Let P=304*k, N=3*P, D(u)=u*10/76, C(u)=periodicRow P R u, Q(u)=word u++C(u), w=(R 0).length, 和 c(u)=(rightFrameAt u).targetLeft.length. The original complete ReturningRightCaps P R is retained.

The moving absolute observation is K(u,r)=D(u)+8+r. For r+2<w, the three coefficients at K(u,r), K(u,r+1), K(u,r+2), 和 the actual forward inlet at K(u,r) return after N. The proof uses the previously reviewed exact original-fixture readout, the SAME periodic cap row, 和 the unchanged lowIn periodicity. It requires no width120*k margin. This is a return of moving observations, not equality at one fixed absolute K.

The exact physical update at a fixed cap index is:
C(u+1)[r] = interiorValue(u,Q(u),actualLowIn,actualHighIn,8+r+c(u)).
The strict source guard r+c(u)<w is retained. The last output is excluded whenever that guard fails; no interior equation is extended through a terminal boundary.

Consequently, the unshifted moving update at source index8+r holds exactly when the two actual interior expressions at8+r+c(u) 和8+r agree. This is an equality of the SAME physical source expressions, with both actual carry scans preserved.

## Exact D13 interface comparison

The complete accepted source FiniteNormalizedComputedEdges, Git acfb72780859870d8a7f89be9511c0d455044edc / SHA a1816665b82dc40513bd4fa6a9043d800a91cb96aaaa9f993d54c397f0b7a392 / 10,206 bytes, was inspected. The original source-preparation metadata identifies this exact body; no saved graph computation or object body was read.

Its actual_three_tail witness uses the same source K in the source row 和 next target row. Its fields_normalized_computed_edge therefore proves membership for observedCode E rotation (u+1) K(u), whereas a moving stream needs observedCode E rotation (u+1) K(u+1).

The original normalized_three_tail_edge accepts any explicitly valid observed target vertex whose three coefficients agree with the actual fixed-K target. Its target inlet is kept through target ValidNode; a separate target-inlet equality is not required for this per-edge transfer. This fact does not create target validity, uniform tails, Fields.Laws, or the original MWEdge checker premise.

The source proves the exact coefficient-matching condition at the moving target. Under1<=r 和 r+2<w:

- If c(u)=0, K(u+1,r)=K(u,r), so matching is automatic.
- If c(u)=1, the three target matches hold exactly when C(u+1)[r-1], C(u+1)[r], C(u+1)[r+1], C(u+1)[r+2] are all equal.

This is necessity 和 sufficiency for the stated coordinate equality. It is only a sufficient route to reuse the accepted fixed-K edge witness. It is NOT claimed to be necessary for every abstract compressed graph edge: another legitimate lift may be weaker. No such alternative lift is constructed here.

The normalized phase in observedCode depends on fixed rotation 和 time, independently of K. The already accepted phase theorem applies through6|N. Spatial displacement120*k being divisible by6 does not supply a per-step edge.

## Concrete local countercontrol

The last endpoint exhibits Q=[0,2,3,0], Z=[4,6,0,0], one-cell crop, odd parity 和 incoming low/high carries0. Both arrays have length4 和 coefficients bounded by18. Every carry in interiorValue is computed from the SAME Q through the accepted lowAt/highAt definitions; there are no independently assigned column carries.

For every positive strict interior source index j<4, the cropped equation holds:
Z[j-1]=interiorValue(1,Q,0,0,j).
The three retained equations are4=4,6=6,0=0. Nevertheless:
Z[1]=6 while interiorValue(1,Q,0,0,1)=4.

Thus boundedness, equal complete lengths, actual source scans 和 all odd interior crop equations do not justify dropping the crop shift from the update. The proof is one explicit small countercontrol, not a census of possible caps.

It has NO full Accept premise, NO original MWEdge checker, NO Fields.Laws, NO D13 uniform-tail/ValidNode contract 和 NO ReturningRightCaps. It is not a counterexample to any complete physical theorem. The unspecified prefix/suffix/terminal acceptance obligations are not silently asserted.

## Remaining physical obligation

The SAME fixed-K spatial endpoint equalities from the earlier transport packet still have no proof from ReturningRightCaps. The new moving observation gives endpoint return, but changes the intermediate stream.

A valid physical-to-D13 moving stream would still need:

1. The original MWEdge acceptance 和 Fields.Laws on the actual fixture data, with their original time, width, origin 和 terminal guards.
2. The exact D13 source uniform-tail values at old K+3/K+4 和 next target old K+3, without replacing them by moving coordinates.
3. Validity or an actual supplied coreId/observedCode binding for the moved target vertex.
4. On crop1, a proof that the SAME observed source vertex supports the sheared target triple. A four-cell plateau is sufficient for the direct accepted witness. A weaker alternative requires a valid compressed-edge lift; the local interior equations do not establish it.

This fourth item is the precise new non-plateau residual. The source does not restate frame acceptance as a conclusion, infer hidden-row return, supply an inherited monitor Entry, or claim original196.

## Exact dependency status

The sole direct import is pending EightBulkD13CoordinateTransport, unchanged Git3fd5b079e75e1912d56c9e8e9ea35865a5078296. Its corrected reference-binding candidate is4a9e3f032bcf9b2972b94b6d1024e69f816c9fa0, source peer8914dbcde9bf03f064dd18125cead4fd68c5d0fc. Its102 complete accepted imports come from actual Local616 publicationb9539404939e4a7a27ee16baf3eb34fae0b2bd60, map91ab69d07929147801518e10c2574cbb02811c93. They remain byte-exact.

Therefore this new module has103 logical import nodes:102 accepted pairs 和 one explicitly pending source prerequisite. No new object or merged D13 input is claimed. The D13 definitions, accepted edge source 和 saved-window source are reference evidence only; this Lean module does not import them or reprove their phase, injectivity, graph, or membership theorems.

A future first native cohort must compile the pending coordinate source before this dependent module, unless that prerequisite has independently become accepted. No source-freeze/native control is activated by this packet.
