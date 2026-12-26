# Actual196 anchor normalization at arbitrary state count

Status: canonical compilation, complete source-bound kernel checks, and all four owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

The original folded DFA has start state zero. Existing verified prefix distinctions give twenty distinct anchor states. Two finite injections are extended to mutually inverse state permutations by successive transpositions. The empty anchor fixes zero, so the already verified relabeling lemmas transfer the accepted language, closure, safety, and actual196 seed acceptance.

`exists_native_anchor_normal_formN` quantifies over every original state count. It returns a representative satisfying `NativeAnchorLabelsN` and acceptance equivalence for every original `Word`. This includes DFA22; no four-case restriction is imposed. The original twenty prefix distinctions are reused. The final refutation-transfer theorem keeps the labelled refutation as an explicit premise.

The changed-source gate covers two modules and four exact endpoints. It retains the unchanged canonical compiler, official kernel replay, axiom auditor, tooling tests, catalogs, references, checkpoint audit, and preservation audit. Accepted compiled objects are exported with their official source-bound keys.

P196 remains unresolved. No invariant witness, CNF completeness theorem, or unconditional new state bound is claimed.

## Canonical mapping and current verification

The [registry](../../../../lean/registry.d/Actual196AnchorNormalFormN.json) owns four endpoints. [FiniteInjectionExtension.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/FiniteInjectionExtension.lean) proves `Agent104.DFASafety.DFARelabeling.finite_injections_extend`: any two injective maps `Fin K -> Fin N` extend to mutually inverse permutations mapping the first list to the second. [NativeAnchorNormalFormN.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalFormN.lean) applies this as `exists_native_anchor_normal_formN`, `native_anchor_existence_iffN` and `no_dfa_of_native_refutationN` in `Agent104.DFASafety.TwentyOneStateLowerBound`.

The actual196 theorem keeps the original `Closed`, `Safe` and seed-acceptance premises at arbitrary `N`; existing anchor injectivity supplies the necessary `20 <= N` internally. Only the twenty prescribed anchor labels are fixed. This generalizes [the earlier 21-state normalization](../../orbit196-anchor-normal-form/evidence/README.md), while its four query cases remain specific to `DFA 21`; they are not imposed on `DFA 22` or larger machines. The generic theorem constructs a representative from a hypothesized DFA; it does not construct such an invariant in the first place.

[The original changed-source receipt](verification.json) and [publication summary](canonical_publication_summary.json) accept two modules, two fresh official kernel replays and four endpoint audits at source `0af751078dccc6a3f982c18cbfc60e50bb5aaac9`. Whole-repository composition is separate in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification). The pending statuses in [the independent source review](independent_source_review.json), [preparation controls](preparation_controls.json), [source manifest](source_manifest.json) and [publication manifest](publication_manifest.json) remain exact preparation history. [The earlier bridge readback](prior_bridge_readback.json) records the distinct nine-endpoint 21-state packet.
