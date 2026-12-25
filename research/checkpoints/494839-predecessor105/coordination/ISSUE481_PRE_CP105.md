### CP104 — phase27 supplies the initial N14 zero carry

P196/original196 remain **UNRESOLVED**. [Checkpointc0800b5e](https://github.com/taco-jpg/p196-algorithm/commit/c0800b5e8521243ada834886ea12ba231ddd74ed) has40 exact changed paths, two original proof objects (660,256B), 和 three separately labeled exploratory probe objects (52,752B). Immutable parent/tree/path/readbacks 和 nonforce ref readback all passed; parentCP103 `d86bca3d`.

**New actual obstruction:** with width≥10, SAME cap Q20take10=[12,15,9,3,3,14,2,16,15,8] 和 H21(9)=1, actual phases21..27 force
`Q25take7=[8,12,10,5,11,10,8]` 和 `Q27take7=[14,13,6,4,6,4,10]`.

Consequently, original R5/LOW + Q20[8]=15 + Q21[8]=14 + width≥12 + **Q27[6]≠10** imply **H21(9)=H21(10)=0**. The original A3 branch hypothesis Q27[6]=2 meets this guard. This specific initial-carry implication no longer depends on the uncompiled general A3 supplier b4a20dd0.

Endpoint `Terminal21FourteenPhase27Guard.caps_phase20_low_fourteen_phase27_zero_carries`; [source43128c1e](https://github.com/taco-jpg/p196-algorithm/blob/c0800b5e8521243ada834886ea12ba231ddd74ed/research/checkpoints/494839-predecessor104/working/Terminal21FourteenPhase27Guard.lean.txt), original object`bf177515`; unchanged first qualified local compile6.454700618s.

The new `Terminal21FourteenForwardPrefix.caps_phase20_low_fourteen_forward_tenth` supplies the corresponding exact Q21/Q22 ten-entry prefixes: Q20[10]=0 gives Q21[9]=8,Q22[9]=17; Q20[10]=1or10 gives Q21[9]=9,Q22[9]=9. [Sourceca2c51c2](https://github.com/taco-jpg/p196-algorithm/blob/c0800b5e8521243ada834886ea12ba231ddd74ed/research/checkpoints/494839-predecessor104/working/Terminal21FourteenForwardPrefix.lean.txt), original object`c77e074c`; first compile6.698421376s.

Nine new public theorems:4 finite zero-axiom +5 actual standard3. No sorry/admit/unjustified axioms/native_decide; no old-proof compilation/replay. Full local distribution provenance remains qualified, with no canonical-count adoption. [Full types, attempts, pins](https://github.com/taco-jpg/p196-algorithm/blob/c0800b5e8521243ada834886ea12ba231ddd74ed/research/checkpoints/494839-predecessor104/MATH_RESULTS.json).

**CP103 coherent peer now closed:** review`5144c13e`/comparison`b3d4ee8c`, all16public+1private fulltypes/bodies,17 called APIs,226 direct+100 frontier checks, no reviewer execution. CP104 source peer pending.

Semantic now explores the two Q22 prefixes through22..36 with original A3 filters at27,31,36; frontier owns E6 depth13; root integrates the new carry supplier. Native recovery retains successful evidence without repeated proofs. The carry restriction still is not a full cap exclusion or seed196 entry theorem.

Previous rolling record: `research/checkpoints/494839-predecessor104/coordination/ISSUE481_PRE_CP104.md`.