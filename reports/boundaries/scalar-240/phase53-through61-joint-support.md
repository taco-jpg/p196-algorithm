# Original cap joint second/third support from phase53 to61

Status: LEAN-VERIFIED. The [original receipt](phase53-through61-joint-support/evidence/verification.json) records two fresh replays and three endpoint audits; the [integration receipt](phase53-through61-joint-support/evidence/integration-verification.json) records two accepted-key reuses, zero fresh repeats and the same three audits. The package is included in the pinned main snapshot `1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86`. The separately published [end-head intake binding](../../../docs/audit/end_head_intake_binding.json) retains the original acceptance and completed source reconciliation; it is an additional evidence lineage for the same three endpoints.

Historical publication observation, retained: Status: LEAN-VERIFIED by the original eae1efde canonical receipt; publication reconciliation pending.

For original `capsB width rows=true`, width>=3, and independently indexed k:Fin3, let t=53+80*k. The actual pair `((rows.getD t []).getD 1 0, (rows.getD t []).getD 2 0)` necessarily belongs to:

| Actual second | Allowed actual third |
|---|---|
|10|0,1,2,4,5,6,7|
|14|10,11,12,14,15,16,17|

The endpoint `W20ScalarT240.OuterJoint53To61.caps_pair_domain` transfers this joint restriction from eight original shared prefix edges at phases53 through60. Prefix lengths are3,3,3,3,2,2,2,2,1. Every incoming carry is the normalization carry of the same actual row's omitted reversed suffix; no independent carry assignment is substituted for a physical row. All original high exits, consumed cells, and next-head guards are retained. Width3 includes the empty omitted suffix. No equality between actual rows separated by80 is assumed.

The finite endpoint `pair_of_chain` uses six closed Fin19 checks and the already accepted `OuterThird49.prefixChainB`; `pair_domain_eight_edges` is the original-edge interface. The separate accepted `OuterSecond53.caps_second_domain` discharges the actual second-domain hypothesis. The copied private edge-assembly helpers are reused proof scaffolding and are not counted as new mathematical results.

The exact one-time diagnostic was saved at commit4f8106ac8ba9d300bbbd34c9d5cc3cf3a2425827 under `research/checkpoints/4363-joint-prefix53/`: counts38,76,82,122,70,92,94,150,14 with1448attempts per offset. It is computational evidence only. The original frozen model's third53 mask was{1,2,4,5,6,7,10,11,12,14,15,16}; this restriction removes no old unary value. It excludes12cross-pairs per lap from the old unary product. The full shared-carry network may already imply those exclusions; no propagation or solver-speed claim is made.

Original verification protocol, retained: the two new modules and three registered endpoints require the unchanged canonical verification gate, official same-object kernel replay, and the standard axiom policy. The original acceptance receipt and exact compiled object archive are retained with the report after success. Accepted dependencies are restored only after exact source/object/receipt binding; no previously accepted proof is recounted as new.

These are necessary cap restrictions. No surviving pair is claimed to extend to a cap. No actual cap, SAT/UNSAT verdict, general decimal Lychrel witness, or resolution of196 follows from this result alone.

## Canonical correspondence and computational remainder

The [registry](../../../lean/registry.d/W20ScalarT240OuterJoint53To61.json) owns [OuterJoint53To61Finite.lean](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterJoint53To61Finite.lean) and [OuterJoint53To61.lean](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterJoint53To61.lean). `pair_of_chain` and `pair_domain_eight_edges` assume the separate phase53 second-domain premise and prove necessary membership. `caps_pair_domain` discharges that premise using the accepted phase53 actual-cap theorem. The eight-edge depth3 carries are not the earlier four-edge depth2 carries.

The [saved diagnostic checkpoint](../../../research/checkpoints/4363-joint-prefix53/CHECKPOINT.md) contains the exact input, code, result and old-mask comparison. The 14-pair survivor census, representative path existence, intermediate counts, 1,448 attempts per offset and external-program equivalence are not separate registered theorems. Intersecting the 14 necessary pairs with the old 24-pair unary product leaves 12 old pairs: the newly allowed third values 0 and 17 were outside that old mask. This comparison supplies no measured propagation gain or cap witness. The [verification checkpoint](../../../research/checkpoints/4363-outer-joint53-61/CHECKPOINT.md) retains the original successful proof phases and later reference-check failure separately.
