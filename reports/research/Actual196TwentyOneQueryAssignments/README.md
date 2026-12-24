# Four necessary query assignments for the labelled21-state constructor

> **Current source and history map.** The [pairwise-distinctness module](../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryDistinctness.lean), [labelled-assignment module](../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryAssignments.lean) and [eight-entry registry](../../../lean/registry.d/Actual196TwentyOneQueryAssignments.json) correspond to the [accepted canonical receipt](verification.json). The [original failed attempt](source_history/attempt_0001_failure.json) and its [publication manifest](source_history/attempt_0001_publication_manifest.json) retain the earlier OOM proof identity. Pending labels in the [current source packet](source_manifest.json) record packet creation; they do not replace the later accepted receipt.

Status: canonical compilation, two fresh official kernel replays, and all eight owned endpoint axiom audits passed. The source-bound receipt is verification.json; P196 remains unresolved.

The query prefixes are A=[6,13], B=[4,11], C=[13], and D=[6,10,4,4,6]. Six endpoints show that their reached states differ pairwise under the original full-word Closed, Safe, and accepted actual196-seed assumptions, for every number of states. They reuse previously verified accepted/rejected words; no arithmetic chain is repeated.

For DFA21, the assignment theorem explicitly assumes NativeAnchorLabels: the empty prefix gets label0, followed by the other nineteen certificate prefixes in their original order. The anchors occupy labels0 through19; label20 is the remaining state. Only these tuples in A/B/C/D order are permitted:

| A | B | C | D |
|---|---|---|---|
|19|16|17|20|
|20|16|17|19|
|19|20|17|16|
|19|16|20|10|

These are necessary constraints. No tuple is asserted to extend to a satisfying full invariant. The unconditional D domain before the final exclusions is {10,16,19,20}; the two earlier conditional exclusions are preserved. The proof uses the separately verified universal state disjunction. No additional lower bound is asserted.

Two owned modules have eight printed endpoints. Existing definitions, verifier, scanner, toolchain, and axiom policy remain unchanged. No native input is modified by this publication. P196 remains unresolved.
