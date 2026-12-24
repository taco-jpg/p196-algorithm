# Actual moving-edge complementary nine-tail obstruction

Status: LEAN-VERIFIED; changed-only canonical build, official replay and two standard-axiom audits at 74a5e2c465e38777949a3bc4257c4ef346445874.

The two endpoints in `P196.W20ScalarT240.MovingNineTail` concern one original accepted `edgeB width t Q Z` with clock1, advance1 和 a depth `0<d<=width`. They forbid a source nine at position `d-1` when the SAME actual source low/high carry pair at depth `d` is1/0 or0/1 和 the actual target high carry at depth `d-1` equals the source high bit. Target normalization time `u` remains arbitrary.

The physical moving-cell equation propagates the nine 和 complementary carry invariant to the next coefficient. Width-minus-depth induction reaches the common source endpoint. Existing `edge_physical_data` equates BOTH source terminal carries to the SAME `scalarCarry t`, yielding a contradiction. No scalar value is fixed, including at original time212.

Seven private normalization helpers are copied unchanged from the accepted JointPhysical source because their original declarations are private. The substantive work consists of the shared actual-cell argument 和 the two complementary obstruction endpoints. Existing public Tail 和 JointPhysical theorems are reused. No new finite census, external solver, cap witness or P196 decision is claimed.

This isolated group is a temporary verification boundary for these two endpoints. The final combined CarryBoundary registry must not register the module twice. The hosted lane uses the unchanged canonical verifier, official same-object replay 和 allowed-axiom audit. The separate resource monitor applies a6GiB process-address-space limit 和1200-second invocation/module totals, with one compiler worker 和 one replay worker. Historical dependency objects 和 their actual saved replay ledger come from immutable accepted21 artifact17764716771; source, object, trace 和 ledger identities remain explicit.
