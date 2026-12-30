# Semantic Boolean and four-state safety completeness

Status: canonical compilation, complete source-bound kernel checks, and all fourteen owned endpoint axiom audits passed. The receipt records the exact fresh or accepted-unchanged replay partition. P196 remains unresolved.

The finite Boolean arrays use the original deterministic transition function and exact11 terminal slots. Slot0 is no center; slot v+1 is coefficient2v. The extracted Boolean DFA agrees on every valid original folded word, and the sample-prefix and acceptance clauses have their actual-run interpretations.

The semantic safety relation contains exactly original DFA/monitor pairs reached by a finite bounded positive-outer prefix. Completing such a prefix with an applicable valid center gives an original admissible symmetric word. The original Safe premise therefore supplies every terminal rejection clause, establishing a Boolean witness for all canonical four-state safety rows.

This packet supplies no native solver model or refutation. The later native-row and checked-clause results below close their exact forward semantic interfaces; exact selected numeric-instance correspondence and refutation remain separate. P196 remains unresolved.

## Exact registered scope

The [registry](../../../../lean/registry.d/NativeEncodingSafetyCompleteness.json) binds fourteen endpoints to the following three active modules. The [original changed-source receipt](verification.json) and [publication summary](canonical_publication_summary.json) record three selected modules, three fresh official kernel replays, zero accepted-unchanged replay keys and fourteen endpoint audits at source `538962eb6e23b6047853d3ecf7e68890fbbbc71a`. This is the original three-module execution; whole current-tree evidence is documented separately in [VERIFICATION](../../../../docs/VERIFICATION.md#current-active-verification).

| Active source | Exact registered content |
| --- | --- |
| [BooleanAssignment.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/BooleanAssignment.lean) | Nine endpoints: `decodeCenter_valid`, `decodeCenter_code`, `booleanOfDFA_oneHot`, `booleanOfDFA_step`, `booleanOfDFA_final`, `booleanOfDFA_run`, `booleanOfDFA_accepts`, `sample_prefix_transition` and `sample_acceptance_iff`. |
| [FoldCompletion.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/FoldCompletion.lean) | `bounded_prefix_completion` realizes the exact finite prefix and center as an original admissible symmetric word. |
| [SafetyWitness.lean](../../../../lean/P196/FoldedDFAMonitor/NativeEncodingCompleteness/SafetyWitness.lean) | `monitor_product_initial`, `monitor_product_edge`, `monitor_product_terminal` and `safe_exists_boolean_safety` use actual DFA/monitor reachability. |

All endpoint names above belong to `Agent104.DFASafety.NativeEncodingCompleteness`. The Boolean representation is defined for arbitrary original `DFA N`. Agreement of the extracted Boolean DFA's transitions and runs requires pair coefficients below 19; final-state agreement requires `Encoding.CenterValid c`. Consequently, `booleanOfDFA_accepts` proves language equivalence for words satisfying both bounds, not for arbitrary out-of-alphabet `Word` values. The sample-prefix implication and sample-acceptance equivalence instead use the stated actual original run; the prefix theorem permits arbitrary original natural-number letters. Slot 0 means `none`, slot 1 means `some 0`, and slot 10 means `some 18`; absence of a center remains distinct from a zero center.

The completion theorem assumes each of the first `k` pair coefficients is at most 18, a positive outer coefficient when `k > 0`, a valid optional center, and a positive singleton center when `k = 0`. The last premise excludes an empty/no-center word and the zero singleton. It has no finite-width cutoff. The completed word has length `2*k + c.toList.length`.

The final safety-witness theorem requires only the original `Safe M` premise for arbitrary `N`. It constructs, by classical decidability of actual finite-prefix reachability, a Boolean relation satisfying every unchanged canonical four-state row in `checkSafetyRows (booleanOfDFA M)`. Initial and edge closure are generic; the terminal rejection uses `Safe`, admissible completion and the original proved monitor correspondence. No `Closed`, seed-acceptance or small-state hypothesis is required for this implication.

[Canonical closure completeness](../../folded-closure-completeness/evidence/README.md) separately supplies the original `Closed`/Horn-witness equivalences. The canonical global safety-witness existence obligation is proved under `Safe`. The later native-row and checked-clause results below build on these components; they retain explicit finite-fact, rule-check and whole-clause equality premises. No native solver model, selected numeric-instance transfer, labelled refutation or actual closed/safe seed-accepting invariant is supplied. P196 remains unresolved.

## Preserved failed attempts

[Attempt 1](failed_attempt_0001/record.json) retains the earlier [BooleanAssignment source](failed_attempt_0001/BooleanAssignment.source.txt), [SafetyWitness source](failed_attempt_0001/SafetyWitness.source.txt) and [complete log](failed_attempt_0001/verification.log). The build stopped in BooleanAssignment before official replay. Its repair replaces an unavailable simplification with explicit nonzero/even-quotient facts and closes the acceptance equivalence by reflexivity. Two explicit `boolImplies_iff` arguments were also supplied in SafetyWitness. FoldCompletion compiled during that attempt but did not complete the official replay gate.

[Attempt 2](failed_attempt_0002/record.json) retains its [SafetyWitness source](failed_attempt_0002/SafetyWitness.source.txt) and [complete log](failed_attempt_0002/verification.log). The remaining Boolean-case proof required `rfl` after substitution instead of the old pre-substitution equation. Exact comparison of all three saved variants with their active counterparts finds only these local proof-fragment changes; definitions, theorem statements and endpoint names are unchanged. Failed elaboration's printed `sorryAx` belongs to those unsuccessful source hashes, which do not inherit acceptance from the repaired sources.

The preparation-time `UNCOMPILED`, `LEAN_GATE_PENDING` and input-only statuses in the [source manifest](source_manifest.json), [publication manifest](publication_manifest.json) and [independent source review](independent_source_review.json) remain historical records. The original source review's separate-closure obligation is already covered by the linked canonical closure package; its retained wording does not reopen that completed canonical result. No saved source, log, manifest or proof file is rewritten by this documentation update.

## Later native row and checked-clause follow-through

[NativeVendorClosureCompleteness](../../native-closure-row-completeness/evidence/README.md) now supplies forward native-row soundness, including both INIT views and the delay/sentinel convention, and `Closed M`-based propositional closure witnesses. [NativeCNFClauseCompleteness](../../native-cnf-clause-completeness/evidence/README.md) supplies a Boolean satisfying assignment for every checked typed rule list under original `Closed M`, `Safe M` and separately proved `FactsSound M f`. Numeric transfer additionally requires exact equality of the **entire** relabelled CNF clause list with those checked rules. These generic forward results do not certify any selected numeric instance, its external sample/prefix facts or a solver refutation. Concrete identifiers, full instance correspondence, invariant existence and P196 remain separate. The earlier canonical components retain their original owners.

## Earlier native-interface wording (retained history)

> This does not claim a native solver model or refutation. The separate vendor closure-state/table correspondence and exact CNF identifier mapping remain explicit obligations. P196 remains unresolved.

> The canonical global safety-witness existence obligation is now proved under `Safe`; these component results do not supply a native solver model, a combined native-CNF completeness theorem, vendor INIT/sentinel/table correspondence, exact CNF variable identifiers, a solver-certificate transfer, a labelled refutation, or an actual closed/safe seed-accepting invariant.

These passages retain the earlier publication boundary. The current follow-through above supersedes only the listed native-row and generic typed-clause obligations.
