# Canonical folded closure witness completeness

Status: canonical compilation, complete source-bound kernel checks, and all nine owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

The new implication starts from the original `Closed` property, reconstructs the unread half of each accepted transducer path using the existing canonical theorem, and obtains the exact terminal output obligation. A semantic reachable-product relation then satisfies every original canonical Horn start, edge and terminal row. This proves equivalence between `Closed`, existence of a propositional Horn witness, and existence of a Boolean Horn witness checked by the existing `checkHorn`.

At this packet's original publication, the native INIT/sentinel representation and concrete CNF identifiers were separate interfaces. The later native-row and checked-clause results below now close their exact forward semantic subsets. A selected numeric-instance equality, solver-refutation transfer and an actual closed/safe invariant remain separate; P196 remains unresolved.

Every new source is listed with exact hashes in the [source manifest](source_manifest.json) and [publication manifest](publication_manifest.json). The original publication requirement was the unchanged repository verifier, official replay and nine endpoint audits. [The completed changed-source receipt](verification.json) and [publication summary](canonical_publication_summary.json) now record two selected modules, two fresh official replays and nine endpoint audits at source `d356bbcf959b6fa77126988e3ce13a51ec899ff8`.

## Exact semantic scope and remaining interfaces

The [registry](../../../../lean/registry.d/NativeEncodingClosureCompleteness.json) maps all nine endpoints to two active modules:

| Source | Registered statements |
| --- | --- |
| [ClosedPaths.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClosedPaths.lean) | `closed_accepting_path` and `closed_iff_accepting_paths`. The unread half is reconstructed from an accepted canonical path; no separate symmetry premise on the original unread coefficients is required. |
| [ProductWitness.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ProductWitness.lean) | `product_initial`, `product_edge`, `prefix_terminal_accepted`, `product_terminal`, `productReachable_horn`, `closed_iff_exists_horn` and `closed_iff_exists_boolean_horn`, all in `Agent104.DFASafety.NativeEncodingCompleteness`. |

The equivalences quantify over arbitrary `DFA N`. They concern the original `Closed` property alone, with no `Safe`, seed-acceptance or small-state premise. Initial and edge reachability are generic; the terminal implication uses `Closed`. A product witness records an actual finite transition prefix with its input/output DFA runs. The optional terminal pair and center are carried through the existing exact output semantics.

The Boolean-witness existence proof uses classical decidability of semantic reachability. It does not compute a witness, prove a native variable-numbering map, or establish completeness of the external native CNF generator. [NativeEncodingSafetyCompleteness](../../folded-safety-completeness/evidence/README.md) subsequently proves that original `Safe M`, for arbitrary `DFA N`, supplies a Boolean witness satisfying every canonical four-state safety row for `booleanOfDFA M`. Its Boolean-DFA acceptance equivalence retains the bounded pair alphabet and valid-center premises. Canonical closure and safety witness existence are therefore separately formalized. The later native-row and checked-clause follow-through below supplies additional conditional semantic results. Exact selected-instance identifiers/equality, encoder/parser correspondence, solver-proof transfer and an actual satisfying or refuted full invariant remain separate.

[The failed source](failed_attempt_0001/ProductWitness.source.txt), [failure record](failed_attempt_0001/record.json) and [complete log](failed_attempt_0001/verification.log) preserve the first compile failure. The repair changes only four local proof fragments: explicit emission arguments for `run_ofFn_succ`, conditional simplification, and exposure of input/output lists before dependent-width rewrites. Statements, definitions and endpoint names are unchanged. The failed log's `sorryAx` output belongs to incomplete elaboration, not to the accepted proof. Its old source hash does not inherit current acceptance. Preparation-time `UNCOMPILED` manifest fields remain unchanged; current whole-source coverage is recorded separately in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification).

## Later native row and checked-clause follow-through

[NativeVendorClosureCompleteness](../../native-closure-row-completeness/evidence/README.md) now supplies forward native-row soundness, including both INIT views and the delay/sentinel convention, and `Closed M`-based propositional closure witnesses. [NativeCNFClauseCompleteness](../../native-cnf-clause-completeness/evidence/README.md) supplies a Boolean satisfying assignment for every checked typed rule list under original `Closed M`, `Safe M` and separately proved `FactsSound M f`. Numeric transfer additionally requires exact equality of the **entire** relabelled CNF clause list with those checked rules. These generic forward results do not certify any selected numeric instance, its external sample/prefix facts or a solver refutation. Concrete identifiers, full instance correspondence, invariant existence and P196 remain separate. The earlier canonical components retain their original owners.

## Earlier native-interface wording (retained history)

> The native constructor uses a different INIT/sentinel representation. Its finite state correspondence and CNF identifier assignment remain separate obligations. These modules do not assert the native UNSAT result as a Lean theorem, supply a closed safe invariant, or resolve P196.

> Vendor INIT/sentinel/table correspondence, exact CNF identifiers, encoder/parser/solver-certificate correspondence, a combined native encoding theorem and a satisfying or refuted full invariant remain separate.

These passages retain the earlier publication boundary. The current follow-through above supersedes only the listed native-row and generic typed-clause obligations.
