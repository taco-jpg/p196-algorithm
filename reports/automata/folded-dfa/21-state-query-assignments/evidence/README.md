# Four necessary query assignments for the labelled21-state constructor

Status: canonical compilation, two fresh official kernel replays, and all eight owned endpoint axiom audits passed. The [source-bound receipt](verification.json) and [publication summary](canonical_publication_summary.json) record changed-source verification of these two modules; P196 remains unresolved.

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

## Exact canonical mapping and source history

[The registry](../../../../../lean/registry.d/Actual196TwentyOneQueryAssignments.json) owns eight endpoints:

| Active source | Registered statement |
| --- | --- |
| [QueryDistinctness.lean](../../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryDistinctness.lean) | `state613_ne_state411`, `state613_ne_state13`, `state411_ne_state13`, `time19_ne_state613`, `time19_ne_state411` and `time19_ne_state13`, under `Agent104.DFASafety.TwentyOneStateLowerBound`. All six retain arbitrary `N`, original `Closed`, `Safe` and seed acceptance. |
| [QueryAssignments.lean](../../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/QueryAssignments.lean) | `four_numeric_assignments` combines the four explicit finite domains, six inequalities and the transfer disjunction. `four_labelled_query_assignments` applies it to `DFA 21` under the additional `NativeAnchorLabels` premise. |

The assignment theorem reuses [the universal state disjunction](../../universal-state-constraint/evidence/README.md), [the existing comparison certificate](../../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Comparisons.lean) and [Negative016](../../../../../lean/P196/FoldedDFAMonitor/NativeSamples/Negative016.lean). It proves neither a state-renaming theorem that establishes `NativeAnchorLabels` for an arbitrary DFA nor feasibility of any listed tuple. The finite numeric lemma exhausts its 32 domain cases; this is a proof of the stated implication, not an additional native-search census.

**Later formal follow-through:** [Actual196AnchorNormalForm](../../../orbit196-anchor-normal-form/evidence/README.md) now supplies the separate state-renaming bridge for exactly `DFA 21` under the original `Closed`, `Safe` and actual196-seed hypotheses. Its `exists_four_case_normal_form` constructs a `NativeAnchorLabels` representative with the same acceptance for every original `Word`, then reuses these four necessary tuples. Thus the label convention no longer restricts this exact 21-state search up to language-preserving renaming. The original assignment theorem retains its explicit premise and ownership; no tuple feasibility, CNF completeness, labelled refutation, accepting invariant or unconditional 22-state bound follows.

[The saved pre-namespace text](source_history/QueryAssignments_before_namespace_fix.lean.txt) becomes [the saved first-attempt text](source_history/QueryAssignments_a538_oom.lean.txt) by adding the file-local `FinitePrefixCertificate` namespace opening. [The first canonical attempt](source_history/attempt_0001_failure.json) then failed with an explicit out-of-memory diagnostic in QueryAssignments, after QueryDistinctness built. Its exact earlier input identities remain in the [failed-attempt publication manifest](source_history/attempt_0001_publication_manifest.json). [The recorded proof repair](finite_numeric_frontier_review.json) replaces exactly the numeric lemma's `simp only [Prod.mk.injEq]; omega` proof with 32 explicit domain substitutions followed by simplification. Its imports, definitions, premises, conclusions and endpoints are unchanged. Those two failed/preparation source variants remain historical text; the successful current receipt applies to the repaired active source.

[Source recovery](source_recovery.json), [initial independent review](independent_packet_review.json), [preparation controls](preparation_controls.json) and the saved failed-attempt manifests preserve their original pending/failed statuses. [The schema-binding receipt](schema-binding.json) distinguishes current source identities from the historical failed input without rewriting original fields. See [current repository coverage](../../../../../docs/VERIFICATION.md#current-active-verification) for the separately composed whole-source acceptance.
