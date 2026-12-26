# Actual196 anchor normal form

Status: canonical compilation, complete source-bound kernel checks, and all nine owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

This packet removes the explicit NativeAnchorLabels hypothesis as a restriction on the original21-state DFA search. Under the original Closed, Safe, and accepted folded seed([7],some18) hypotheses, it constructs a language-equivalent DFA21 with the constructor's exact anchor labels. The existing twenty-prefix injectivity theorem is reused.

The DFA's start state is fixed to zero. The checked empty prefix is anchor7 and its native label is zero, so the constructed permutation fixes that start. The transition and final functions are conjugated together. Acceptance is preserved for every original Word, including every optional-center value, without a restriction to the finite sample set.

[Relabeling.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean) proves run, acceptance, closure, and safety transport. [NativeAnchorNormalForm.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean) provides the actual196-specific representative, existence equivalence, the four-case representative, and conditional refutation transfers.

The final theorem requires a refutation of every labelled DFA21 as an explicit premise. This packet does not supply that refutation, prove CNF encoding completeness, or establish an unconditional22-state bound. It supplies no satisfying invariant or proof/disproof of P196.

The [source manifest](source_manifest.json), [publication manifest](publication_manifest.json), and [registry](../../../../lean/registry.d/Actual196AnchorNormalForm.json) bind the two sources and nine endpoints. They retain their preparation identities; the later canonical receipt records actual gate results.

## Exact accepted scope and preserved preparation history

The [canonical changed-source receipt](verification.json) and [publication summary](canonical_publication_summary.json) record two selected modules, two fresh official kernel replays and all nine owned endpoint audits at source `524d9a5e8aad6e0833e4af99c6529ac6e4119397`. This is the original two-module execution; current whole-repository coverage is documented separately in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification).

| Canonical source | Registered scope |
| --- | --- |
| [Relabeling.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/Relabeling.lean) | `run_relabel`, `accepts_relabel`, `closed_relabel` and `safe_relabel` in `Agent104.DFASafety.DFARelabeling`. The generic run lemma assumes `backward (forward s) = s`; acceptance, closure and safety transport also require the original start state to be fixed. |
| [NativeAnchorNormalForm.lean](../../../../lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/NativeAnchorNormalForm.lean) | `exists_native_anchor_normal_form`, `exists_four_case_normal_form`, `native_anchor_existence_iff`, `no_dfa21_of_native_refutation` and `twenty_two_of_native_refutation` in `Agent104.DFASafety.TwentyOneStateLowerBound`. The representative has exactly 21 states, original closure, safety and seed acceptance, with equivalent acceptance for every original `Word`. |

The four-case representative reuses [QueryAssignments](../../folded-dfa/21-state-query-assignments/evidence/README.md): its A/B/C/D tuple is `(19,16,17,20)`, `(20,16,17,19)`, `(19,20,17,16)` or `(19,16,20,10)`. The anchor convention is therefore exhaustive up to language-preserving state renaming for this exact 21-state search. This does not make any tuple feasible. A refutation of every labelled 21-state DFA remains an explicit premise of the transfer to `22 <= N`; neither a CNF-to-Lean completeness bridge nor such a refutation is supplied.

The [saved earlier normal-form source](source_history/NativeAnchorNormalForm_before_four_case.lean.txt) is an exact historical variant: removing only the later four-case corollary and its axiom-print command from the active source reproduces it byte-for-byte. It is retained outside the active Lean build, without inheriting a compilation claim for its historical hash. [The first packaging incident](attempt_0001/incident.json) and [complete job log](attempt_0001/job.log) record a catalog failure before Lean started: the saved snapshot initially retained a `.lean` extension, then received its exact-byte `.lean.txt` history suffix. This was not a failed mathematical proof.

The `UNCOMPILED` and pending-gate fields in [the original semantic review](independent_source_review.json), [four-case composition record](four_case_composition.json), [packet review](packet_review.json), [preparation controls](preparation_controls.json) and the two manifests above describe their preparation stages. Their original values, hashes and source bytes remain unchanged; the later exact receipt establishes the accepted active scope.

## Later generalization and closure-completeness boundary

[Actual196AnchorNormalFormN](../../orbit196-anchor-normal-form-general/evidence/README.md) now normalizes the same twenty anchors at arbitrary original state count, preserving the full accepted language under the original closure, safety and seed premises. It includes `DFA 22`; the four-case conclusion owned by this earlier packet remains specific to `DFA 21`.

[NativeEncodingClosureCompleteness](../../../certificates/folded-closure-completeness/evidence/README.md) separately proves that original `Closed` is equivalent to existence of a canonical propositional Horn witness and a Boolean witness accepted by `checkHorn`. [NativeEncodingSafetyCompleteness](../../../certificates/folded-safety-completeness/evidence/README.md) later proves that original `Safe` supplies a Boolean witness for all canonical four-state safety rows, together with exact Boolean-DFA representation on the valid pair alphabet and optional centers. These are completed canonical component results. The later native-row and checked-clause results below close their exact forward semantic subsets. Exact selected numeric-CNF correspondence, actual labelled refutation and invariant existence remain open applications; no unconditional 22-state bound follows.

## Later native row and checked-clause follow-through

[NativeVendorClosureCompleteness](../../../certificates/native-closure-row-completeness/evidence/README.md) now supplies forward native-row soundness, including both INIT views and the delay/sentinel convention, and `Closed M`-based propositional closure witnesses. [NativeCNFClauseCompleteness](../../../certificates/native-cnf-clause-completeness/evidence/README.md) supplies a Boolean satisfying assignment for every checked typed rule list under original `Closed M`, `Safe M` and separately proved `FactsSound M f`. Numeric transfer additionally requires exact equality of the **entire** relabelled CNF clause list with those checked rules. These generic forward results do not certify any selected numeric instance, its external sample/prefix facts or a solver refutation. Concrete identifiers, full instance correspondence, invariant existence and P196 remain separate. The earlier canonical components retain their original owners.

## Earlier native-interface wording (retained history)

> Native INIT/sentinel/table correspondence, exact CNF identifiers, a combined native encoding/solver-certificate bridge, actual labelled refutation and invariant existence remain open interfaces; no unconditional 22-state bound follows.

These passages retain the earlier publication boundary. The current follow-through above supersedes only the listed native-row and generic typed-clause obligations.
