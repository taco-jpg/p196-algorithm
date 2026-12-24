# Accepted complementary fourth-column ancestors

Original decimal196 remains UNRESOLVED. These two necessary-case theorems retain the actual same A→B→C history, widths L,L,L+1, L≥4, known first-three prefixes, nongrowth at A, growth at B, 和 C3≥16. They use accepted GrowingPredecessorFourth directly. They do not assert a predecessor before A or claim that every case is realizable.

Producing source:51f32d05d867033adcbbd5f11b215da75a199be3. Actual run51679364195, job159750734900, artifact17806795910.

## Exact accepted cases

Namespace:`P196.Prefix10176.RemainingPredecessorFourth`.

`physical_6314_predecessor_fourth_cases`, for A6314→B1279→C31016, proves `carry A (L-3)=1` 和:

| A3 | B3 | C3 | carry A(L-4) |
|---:|---:|---:|---:|
|13|7|16|0|
|13|8|17|1|
|14|9|18|0|

`physical_689_predecessor_fourth_cases`, for A689→B121618→C31016, proves the following tuples together with A's high carry0, A3≤9, B's high cut at L-2 equal to1, B's low carry at3 equal to1, 和 its original growing fourth-column equation.

| A3 | B3 | C3 | carry A(L-4) | carry B(L-3) |
|---:|---:|---:|---:|---:|
|3|7|16|1|0|
|4|8|17|0|0|
|8|16|16|0|1|
|8|17|17|1|1|
|9|18|18|0|1|

The proof retains the actual quotient `carry B(L-3)=(B3+carry B(L-4))/10`. Treating that cut as an independent bit would spuriously allow B3=6; the accepted statement does not make that relaxation. Together with the previously accepted A639 case, these cover the three explicit earlier head branches identified by the separate FullClock work. The head classification itself is not reproved here.

## Actual native evidence

Strict Lean4.19.0 compile7.244325s, official same-object replay3.984426s, imported full2-type audit0.429526s: all exit0. Source7055B/SHA9d0d3f2cdadf099b4b3e2f3d5be634ae76c4d681be994639a990f7528f697d60; audit2695B/SHA68f2e7781651fb8b0fa0f17d1f9b8c08f1b3f19915943238e62e3c40bc21f932; object1360304B/SHA9ed15d354d099e1cb84729471863b9c9c84537e2ca86f6e77595590d35557969. Both endpoints report only propext, Classical.choice, Quot.sound. No custom axiom or proof hole occurs. The object is TARGET_ONLY accepted; no trace/key is fabricated.

Exactly3 original accepted imports 和34 original selected receipt members were reused; no old compile/replay occurred. Actual full preflight passed in CI. The earlier local limitation concerning absent old archive carriers did not bypass this gate.

The complete original73-member archive is11507123B/SHA658fab4daafb8770edd7819b0f8d87c24f911197c21226a2c49fdb87767baa4f. All23 new original proof/evidence members are retained byte-for-byte in proof-evidence.zip481094B/SHAbe2755fd0d6df5a6fd2d1b7c1a052d1ce1661d025057537b9ac3d3da550efd08, blob4ffe2e71fe0a73cad5fa087151776b113ee5db5c. The full inventory identifies50 omitted unchanged packet/dependency copies, preserved in the immutable producing candidate 和 original archives. Raw three-stage receipts/streams, complete source/audit, object, runtime/intake/collection, original job log 和 producing identities are retained. The completed workflow is removed in this acceptance checkpoint.
