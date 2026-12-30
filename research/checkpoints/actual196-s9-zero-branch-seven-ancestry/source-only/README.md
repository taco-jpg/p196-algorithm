# S9 zero-branch seven-column actual ancestry

Status: **SOURCE_ONLY_UNCOMPILED**. No new native invocation, kernel acceptance, or resolution of P196 is claimed.

## Exact result being formalized

For every actual canonical column map f at clock k and own width K>=13 with first seven coefficients [13,5,6,18,3,15,0], the source constructs the SAME five earlier actual maps:
F <-NG J=[6,12,12,18,11,7,0] <-NG Z=[3,6,6,9,5,13,9] <-G Q=[12,12,12,15,9,3,6] <-NG A=[6,6,6,7,9,11,12] <-G B=[15,0,15,10,8+9h,12,18], h<2.
Every edge retains its complete canonical clock, admissibility, width equation, forward map for every column, physical overflow mode, target prefix, source prefix. The final two branches both remain.

ZeroAncestryWitness states K>=15, Q/A width L>=14, B width M>=13, k>=6, L+1=K and M+1=L. The K=13 boundary is excluded by the odd center Z[6]=9. The M=12 boundary is excluded by the reflected pair B[5]=12 != B[6]=18. No finite orbit computation is substituted for the arbitrary clock.

same_witness_zero_ancestry takes the already supplied S9 IncomingWitness, SelectedSeventhRefinement, and its existing frontier bits a=0,b=1,c=1. It preserves the entire original witness and selection, retains ZeroBranchRefinement, and attaches the above history to the SAME f at clock k-2. The current S9 word has own width W>=16 and clock k>=8. These frontier bits are not equated to any earlier R/Q branch bits.

## Reuse, not repeated search

All exact inverse rows already existed in cache blob7799da94f33dfd03aa901a542ea2f9e663e37406 at d4b6ddd3657f3c7b6b65e98722e0d987d684ac52, under research/checkpoints/actual196-s9-selected-seven-ancestry-exclusions/source-only/search.
No inverse expansion was performed for this packet.

The complete discarded-side forest has47 roots,649 nodes,558 nongrowing edges,69 growing edges,207 leaves and maxrank7. The present proof stops at41 nodes already contained in the prior1490-node certificate and invokes that exact pending rank theorem directly. Its new balanced tree contains336 nodes:295 fresh original-prefix row obligations and41 reuse boundaries. It does not reprove the previous1490 row obligations.
Each fresh row is proved with kernel decide against original SevenColumn.prefixPredecessors. Each reuse boundary is checked against the exact prior certificate. The actual width>=8 adapter retains the same predecessor and excludes width7 by reflected-pair asymmetry.

## Files and status

S9ZeroBranchSevenAncestry.lean.txt is the complete proposed module.
ImportedAudit.lean.txt calls all3 endpoints with all28 explicit arguments, audits all13 complete new/inherited public definitions, and checks the entire reused private rank interface.
API_BINDINGS.json pins full endpoint types (158/176/399 bytes), callers and complete definition bodies.
DEPENDENCY_CLOSURE.json retains107 accepted providers without replay, plus4 explicit SOURCE_ONLY_UNCOMPILED dependencies: shared5/6 cuts, S9 incoming history, the old1490-node seven certificate, and the thin SAME-witness refinement. The dependency-only graph is111 nodes/180 edges with no holes or cycles.
PREPARATION_INPUTS.json contains the actual source, audit, supplier bodies, full retained first cache chunk, full649-node forest, reduced336-node forest, exact path, and all metadata needed to reproduce source checks. The remaining complete75,254-node search frontier is unchanged in its existing remote checkpoint.
verify.cjs is a pure source/custody verifier, not Lean. AUTHOR_CHECKS.json records405/0 checks. The independent source review and native compile/replay are separate.

Before publication, a declaration-parser prefix collision (ZeroAncestry versus ZeroAncestryWitness) was caught and corrected in the generated audit/API. A checker-only expected clock-normalization count was corrected from5 to4, accounting for the final clock used directly. A temporary checker word-boundary escaping error was corrected. The mathematical source was unchanged by these audit/checker repairs.

Original54 is adopted941/556. M191 owns the concrete shared-native admission/snapshot work. This source is not inserted into its existing two-target request. Root95's interrupted M257R1 remains UNKNOWN_NO_REENTRY. The host is offline and was not probed. Publication is detached under the existing live-ref retirement hold.

## Narrow source-compatibility repair

Receiver identified two by_contra uses as unavailable in the exact Lean4.19/P196 closure. Both are replaced by apply Classical.byContradiction followed by intro. The complete public types, complete imported audit, certificate, maps, arithmetic arguments and provider closure remain literal. No native invocation occurred. PEER_COMPATIBILITY_REPAIR.json binds the exact two-frame change; previous source8ef0 remains in immutable history.
