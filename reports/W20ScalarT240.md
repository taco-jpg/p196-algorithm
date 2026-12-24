# Coupled outer-head rigidity for the original W20 T240 cap

Status: UNVERIFIED COMPLETE SOURCE CHECKPOINT. The physical adapters compiled locally and source review passed. Canonical run51525095025 rejected source7843d397e404ac53e92c74c42e8fb2ac365081cc because HeadDomains used the unavailable Std name Nat.strong_induction_on. The repaired source uses Nat.strongRecOn with its ind constructor. The full canonical build, official replay and axiom audit remain pending; downstream compiler-generated sorryAx in the rejected build is not an accepted result. P196 remains unresolved.

## Exact result and scope

For the original W20ScalarT240.capsB width rows=true, at every actual t<240, caps_head_bulk_except45 states that headDigit(rows.getD t []) equals (leftRow t).getD(cut t%20)0 when t%80 is not45. At times45,125,205, caps_head_domain instead supplies membership in{4,9}. These are three independent choices in a necessary condition; no assertion says all eight combinations extend to complete caps.

All240 unknown rows, actual scalar-side inlets, both normalization exits, complete physical windows, and true239-to0 closure remain. Only known lattice-port data repeat80. Neither cap words nor their inward carries are identified between laps. The scalar inlet does not have period80.

The theorem concerns the particular moving W20/scalar-start8 mask1000 family. It does not classify every unrestricted rec0 centre. Head equality alone does not permit deleting a column: its actual inward carry must match the required port. No accepted cap, complete ordinary return, Lychrel instance or P196 decision is supplied.

## Coupled physical obstruction

OuterHead derives the head equation from actual acceptance while retaining both exits and the actual reverse-suffix carry. Moving edges constrain the consumed raw head, not the next row's head. HeadDomains checks the original ports at all240 phases. Moving-edge anchors and at most three backwards nonmoving steps yield the first necessary domains, including the real239-to0 edge.

The first domains permit6-to12-to9 at25/26/27 and4or9 at45, independently in every80-step lap. OuterSecond retains the shared second coefficient and the actual suffix-after-two carry. Its carry link is proved from sequential normalization; no independently chosen replacement bit is introduced.

For each b=0,80,160, use the same four actual rows at26+b through29+b. Suppose the phase26 head is12. Low1/high1/preceding-digit6 force the next head9 and its second coefficient B<=12. At27, low0/high1 force actual inward carry1; hence (B+C)/10=1 for the actual deeper carry C<=1. The next second coefficient is D=B%10+(B+C)%10, lying in{0,1,2,3,4,5,9}. At28, low1/high0 and head9 force inward carry0. This edge moves, so the next head17 comes from raw index1 and requires (D+1)%10+9=17. That requires D in{7,17}, a contradiction.

The argument includes width2, where the deeper suffix is empty and its carry is the original scalar-side inlet. Width1 is excluded using the existing scalar-tail theorem (sole coefficient8 at0) and the head-domain theorem (head17 at0). Width0 is excluded by the original predicate. caps_width_two means width is AT LEAST2, not that a width2 example exists. The adjacent head equations eliminate the25/27 alternatives after phase26 is excluded.

## Provenance and verification

Spec.lean is byte-identical to T240Spec.lean at a351479a348b329da35aec31b55f87ca101a9594. Tail.lean reuses4363's already verified scalar-tail and odd-carry proofs, with only the canonical import path and four public aliases. Original/migrated hashes and Tail.api.patch are retained under reports/research/W20ScalarT240. These foundations are prior work, not additional discoveries.

The elementary no-overflow mergers connect to the earlier Q03 first-contact mechanism. The Q51 overflow correction is unnecessary here because the new obstruction uses direct arithmetic. The new contribution is its exact temporal coupling through three physical edges. Older captured-front and isolated matched-port exclusions retain their stricter hypotheses.

The unchanged canonical gate selects the seven new modules against main176aec86de8fc458671e44bfc73cbb11d6b70888. The source-bound receipt is reports/research/W20ScalarT240/verification.json; catalog and local-reference checks follow. No sorry, admit, custom axioms or native_decide. Only propext, Classical.choice and Quot.sound are permitted. This is changed-source coverage, not a full-repository replay.

Local shared-volume ENOSPC was handled by moving only private scratch builds to available temporary memory storage; no foreign research was removed. Spec/Tail/OuterHead/OuterSecond had compiled. Spec replay passed; Tail replay was safely interrupted without a verdict and later replays had not started. Those partial statuses do not substitute for the hosted full gate.

## Recovery and computational limits

Research branch research/494839-w20-outer-head retains initial checkpoint1f36fe023e7d3ba897bae19f09094a111fa86c01 and full intermediate source checkpointa6a62a9448d832e035839d684c5ee3275b4ef445. Incomplete historical proofs remain recoverable there; canonical imports now live under lean/P196/W20ScalarT240.

Independent V8/Python controls agree on the first head domains. The coherent two-column overapproximation has eight surviving head profiles, at most six pair states perphase, and two phase0 pair states. These are COMPUTED relaxation facts, not accepted caps. Actual programs, fixtures and data are retained under research/checkpoints/494839-w20-outer-head. Three-column continuation still omits deeper temporal consistency, full low-exit and scalar-boundary obligations.

Coordination: issue481 claims8022658864 and8022811800; the independent0/80/160 interface requested in8022754506 is preserved.

Canonical source e58396d951a88b9976c9a2ce5619278e17ea0628 passed the corrected HeadDomains compilation but failed three final getD simplifier rewrites. The repair makes those rewrites explicit before arithmetic simplification. Neither rejected run is counted as verified; both are retained in branch history.
