# Original cap joint second/third support from phase53 to61

Status: LEAN-VERIFIED and published on main at a7665f7bb60e7aad973a9381e9bfc01f53bebb62. The original eae1efde mathematical receipt and separate successful integration receipt are preserved.

For original `capsB width rows=true`, width>=3, and independently indexed k:Fin3, let t=53+80*k. The actual pair `((rows.getD t []).getD 1 0, (rows.getD t []).getD 2 0)` necessarily belongs to:

| Actual second | Allowed actual third |
|---|---|
|10|0,1,2,4,5,6,7|
|14|10,11,12,14,15,16,17|

The endpoint `W20ScalarT240.OuterJoint53To61.caps_pair_domain` transfers this joint restriction from eight original shared prefix edges at phases53 through60. Prefix lengths are3,3,3,3,2,2,2,2,1. Every incoming carry is the normalization carry of the same actual row's omitted reversed suffix; no independent carry assignment is substituted for a physical row. All original high exits, consumed cells, and next-head guards are retained. Width3 includes the empty omitted suffix. No equality between actual rows separated by80 is assumed.

The finite endpoint `pair_of_chain` uses six closed Fin19 checks and the already accepted `OuterThird49.prefixChainB`; `pair_domain_eight_edges` is the original-edge interface. The separate accepted `OuterSecond53.caps_second_domain` discharges the actual second-domain hypothesis. The copied private edge-assembly helpers are reused proof scaffolding and are not counted as new mathematical results.

The exact one-time diagnostic was saved at commit4f8106ac8ba9d300bbbd34c9d5cc3cf3a2425827 under `research/checkpoints/4363-joint-prefix53/`: counts38,76,82,122,70,92,94,150,14 with1448attempts per offset. It is computational evidence only. The original frozen model's third53 mask was{1,2,4,5,6,7,10,11,12,14,15,16}; this restriction removes no old unary value. It excludes12cross-pairs per lap from the old unary product. The full shared-carry network may already imply those exclusions; no propagation or solver-speed claim is made.

The two modules and three registered endpoints passed the unchanged canonical verification gate, official same-object kernel replay, and the standard axiom policy. Original sourceeae1efde passed2 fresh official replays and3 audits. Full integration sourceccd28a633061c7025e2440ad6ce7cc52ffdc84c0/run51582456331/job159427627523 then passed with2 accepted keys reused,0 fresh repeated replays and3 audits, followed by publication at maina7665f7bb60e7aad973a9381e9bfc01f53bebb62 and exact readback. The original receipt and accepted object archive remain unchanged, separately from the integration receipt and historical diagnostic-path failure. Accepted dependencies were restored only after exact source/object/receipt binding; no previously accepted proof was recounted as new.

These are necessary cap restrictions. No surviving pair is claimed to extend to a cap. No actual cap, SAT/UNSAT verdict, general decimal Lychrel witness, or resolution of196 follows from this result alone.
