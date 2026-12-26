# Canonical Boolean certificate completeness

Status: canonical compilation, complete source-bound kernel checks, and all five owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

At each fixed state count, an original Closed/Safe actual196 DFA exists exactly when the original finite canonical Boolean certificate has a passing witness. Boolean extraction preserves the original valid alphabet and center slots. The forward construction uses the new closure and safety witnesses; the reverse implication reuses the already verified Horn and monitor soundness theorems.

No new invariant is constructed and no native SAT result is asserted. Later native-row and checked-clause results close the exact forward semantic subsets described below; concrete selected-instance identifiers/equality and finite proof lifting remain separate. P196 remains unresolved.

## Exact registered scope

[CanonicalCertificate.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/CanonicalCertificate.lean) and [its registry](../../../../lean/registry.d/CanonicalBooleanCertificateCompleteness.json) own five endpoints in `Agent104.DFASafety.NativeEncodingCompleteness`:

| Endpoint | Exact implication |
| --- | --- |
| `booleanOfDFA_admissible_accepts` | The extracted Boolean DFA and original DFA agree on folds of original `Admissible L q` words. |
| `booleanOfDFA_closed` | Original `Closed M` implies closure of the extracted Boolean DFA; admissibility of the actual next word is reused. |
| `booleanOfDFA_safe` | Original `Safe M` implies safety of the extracted Boolean DFA. |
| `boolean_certificate_complete` | Original closure, safety and acceptance of `⟨[7], some 18⟩` supply safety/Horn relations making `checkBooleanCertificate196` return true. |
| `exists_boolean_certificate_iff` | For each same state count `N`, an original closed/safe seed-accepting `DFA N` exists iff a `BooleanDFA N` with passing canonical safety/Horn witnesses exists. Neither existence claim is asserted. |

The forward implication reuses [closure completeness](../../folded-closure-completeness/evidence/README.md) and [safety completeness](../../folded-safety-completeness/evidence/README.md); the reverse implication reuses [the original certificate soundness components](../../orbit196-boolean-dfa/evidence/README.md). This completes the combined **canonical finite checker** interface. Acceptance preservation retains the valid folded-language domain; it does not assert equivalence on arbitrary out-of-alphabet words. State count is unchanged.

[The original changed-source receipt](verification.json) and [publication summary](canonical_publication_summary.json) accept one module, one group and five endpoint audits at `a43585bc08c7e5e35bcb972cd8287acf9086a17b`, with one fresh official replay. [The later original structural receipt](../../../../docs/audit/history/structural_cap_696a4dd_report.json) also includes this exact module in its broader 43-module/11-group/75-entry scope; that broader execution is not a one-module gate. Whole-source composition is tracked separately in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification).

The input-only and pending fields in [source_manifest.json](source_manifest.json), [publication_manifest.json](publication_manifest.json) and [independent_source_review.json](independent_source_review.json) retain their preparation meaning. No native vendor/DIMACS correspondence, concrete identifier map, solver-refutation transfer, satisfying invariant, new unconditional state lower bound or P196 verdict follows. This result does not claim that every possible proof of P196 must use a finite DFA.

## Later native row and checked-clause follow-through

[NativeVendorClosureCompleteness](../../native-closure-row-completeness/evidence/README.md) now supplies forward native-row soundness, including both INIT views and the delay/sentinel convention, and `Closed M`-based propositional closure witnesses. [NativeCNFClauseCompleteness](../../native-cnf-clause-completeness/evidence/README.md) supplies a Boolean satisfying assignment for every checked typed rule list under original `Closed M`, `Safe M` and separately proved `FactsSound M f`. Numeric transfer additionally requires exact equality of the **entire** relabelled CNF clause list with those checked rules. These generic forward results do not certify any selected numeric instance, its external sample/prefix facts or a solver refutation. Concrete identifiers, full instance correspondence, invariant existence and P196 remain separate. The earlier canonical components retain their original owners.

## Earlier native-interface wording (retained history)

> No new invariant is constructed, and no native SAT result is asserted. The vendor table, concrete identifier map and finite proof lifting remain separate. P196 remains unresolved.

These passages retain the earlier publication boundary. The current follow-through above supersedes only the listed native-row and generic typed-clause obligations.
