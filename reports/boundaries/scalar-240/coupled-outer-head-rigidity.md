# Coupled outer-head rigidity for the original W20 T240 cap

Status: LEAN-VERIFIED. Compilation, official kernel replay and endpoint axiom audit passed for source 6fc94219c960aa020db5b655f49dc0790e2b6b50. P196 remains unresolved.

## Exact result and scope

For the original W20ScalarT240.capsB width rows=true, at every actual t<240, caps_head_bulk_except45 states that headDigit(rows.getD t []) equals (leftRow t).getD(cut t%20)0 when t%80 is not45. At times45,125,205, caps_head_domain instead supplies membership in{4,9}. These are three independent choices in a necessary condition; no assertion says all eight combinations extend to complete caps.

The outstanding [Spec.Construction](../../../lean/P196/Boundaries/Scalar240/Core/Spec.lean) is exactly `∃ width rows, 23 ≤ width ∧ capsB width rows = true`. Every accepted cap has width at least 2 by `caps_width_two`; that necessary bound supplies no accepted cap at width 2 or at the required width 23. The original predicate retains all 240 edges, including 239-to-0. The later [paired-domain package](third-penultimate-paired-domains.md) strengthens the necessary lower bound to3 via `caps_width_three`; the original `caps_width_two` theorem remains unchanged, and the width>=23 construction remains open.

All240 unknown rows, actual scalar-side inlets, both normalization exits, complete physical windows, and true239-to0 closure remain. Only known lattice-port data repeat80. Neither cap words nor their inward carries are identified between laps. The scalar inlet does not have period80.

The theorem concerns the particular moving W20/scalar-start8 mask1000 family. It does not classify every unrestricted rec0 centre. Head equality alone does not permit deleting a column: its actual inward carry must match the required port. No accepted cap, complete ordinary return, Lychrel instance or P196 decision is supplied.

Current conditional follow-through: [W20Assembly](complete-raw-return-assembly.md) now proves that the original complete capsB cycle gives a literal240-step raw return with exterior gain3 for every q>=1, exact243-tile core enlargement, and ordinary all-time safety already atq1. It consumes an accepted cycle; it does not construct one. The width>=23 Spec.Construction premise remains open, and a separate decimal Lychrel seed would not decide the orbit of196.

## Coupled physical obstruction

OuterHead derives the head equation from actual acceptance while retaining both exits and the actual reverse-suffix carry. Moving edges constrain the consumed raw head, not the next row's head. HeadDomains checks the original ports at all240 phases. Moving-edge anchors and at most three backwards nonmoving steps yield the first necessary domains, including the real239-to0 edge.

The first domains permit6-to12-to9 at25/26/27 and4or9 at45, independently in every80-step lap. OuterSecond retains the shared second coefficient and the actual suffix-after-two carry. Its carry link is proved from sequential normalization; no independently chosen replacement bit is introduced.

For each b=0,80,160, use the same four actual rows at26+b through29+b. Suppose the phase26 head is12. Low1/high1/preceding-digit6 force the next head9 and its second coefficient B<=12. At27, low0/high1 force actual inward carry1; hence (B+C)/10=1 for the actual deeper carry C<=1. The next second coefficient is D=B%10+(B+C)%10, lying in{0,1,2,3,4,5,9}. At28, low1/high0 and head9 force inward carry0. This edge moves, so the next head17 comes from raw index1 and requires (D+1)%10+9=17. That requires D in{7,17}, a contradiction.

The argument includes width2, where the deeper suffix is empty and its carry is the original scalar-side inlet. Width1 is excluded using the existing scalar-tail theorem (sole coefficient8 at0) and the head-domain theorem (head17 at0). Width0 is excluded by the original predicate. caps_width_two means width is AT LEAST2, not that a width2 example exists. The adjacent head equations eliminate the25/27 alternatives after phase26 is excluded.

## Provenance and verification

Spec.lean is byte-identical to T240Spec.lean at a351479a348b329da35aec31b55f87ca101a9594. The first canonical Tail intake reused4363's scalar-tail and odd-carry proofs through import relocation and four public aliases, preserved by [provenance.json](coupled-outer-head-rigidity/evidence/provenance.json) and [Tail.api.patch](coupled-outer-head-rigidity/evidence/Tail.api.patch). The later [inner-column migration](inner-column-domains/evidence/source-migration.json) adds `norm_length_eq`, `leftLow_le_one` and `scalar_facts_all` as three further aliases of existing proof terms. The seven-module package now registers29 endpoints; the original26-endpoint receipt below remains historical. No original predicate or existing proof body changed.

The elementary no-overflow mergers connect to the earlier Q03 first-contact mechanism. The Q51 overflow correction is unnecessary here because the new obstruction uses direct arithmetic. The new contribution is its exact temporal coupling through three physical edges. Older captured-front and isolated matched-port exclusions retain their stricter hypotheses.

The original unchanged canonical gate selected the seven then-new modules against main176aec86de8fc458671e44bfc73cbb11d6b70888. The source-bound receipt is reports/boundaries/scalar-240/coupled-outer-head-rigidity/evidence/verification.json; catalog and local-reference checks follow. No sorry, admit, custom axioms or native_decide. Only propext, Classical.choice and Quot.sound are permitted. This is changed-source coverage, not a full-repository replay.

Local shared-volume ENOSPC was handled by moving only private scratch builds to available temporary memory storage; no foreign research was removed. Spec/Tail/OuterHead/OuterSecond had compiled. Spec replay passed; Tail replay was safely interrupted without a verdict and later replays had not started. Those partial statuses do not substitute for the completed hosted changed-source gate covering all seven package modules and 26 registered endpoints. Complete repository coverage is documented separately in [VERIFICATION.md](../../../docs/VERIFICATION.md#current-active-verification).

## Recovery and computational limits

Research branch research/494839-w20-outer-head retains initial checkpoint1f36fe023e7d3ba897bae19f09094a111fa86c01 and full intermediate source checkpointa6a62a9448d832e035839d684c5ee3275b4ef445. Incomplete historical proofs remain recoverable there; canonical imports now live under lean/P196/W20ScalarT240.

Independent V8/Python controls agree on the first head domains. The coherent two-column overapproximation has eight surviving head profiles, at most six pair states perphase, and two phase0 pair states. These are COMPUTED relaxation facts, not accepted caps. Actual programs, fixtures and data are retained under research/checkpoints/494839-w20-outer-head. The later [W20OuterTriple](coherent-three-column-limits.md) formally checks eight concrete projected 240-row traces and four interface controls, while its three-column relation still omits deeper temporal consistency, full low-exit and scalar-boundary obligations. Its six registered endpoints do not certify these earlier external search counts or supply an accepted cap.

Coordination: issue481 [initial claim8022658864](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022658864) and [coupled-obstruction claim8022811800](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022811800); the independent0/80/160 interface requested in [comment8022754506](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022754506) is preserved.

Canonical source e58396d951a88b9976c9a2ce5619278e17ea0628 passed the corrected HeadDomains compilation but failed three final getD simplifier rewrites. The repair makes those rewrites explicit before arithmetic simplification. Neither rejected run is counted as verified; both are retained in branch history.
