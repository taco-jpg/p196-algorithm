# Actual196 Boolean-certificate integration

The six exact Lean sources passed the unchanged canonical repository gate: compilation, fresh official kernel replay, and all 21 endpoint axiom audits. [The source-bound receipt](verification.json) records the exact source commit and checks. This is changed-source verification; it is not a full-repository build claim. The source manifest preserves the status at packet creation. No satisfying invariant certificate is supplied, and P196 remains unresolved.

The [registry](../../../../lean/registry.d/automata/actual196/foldeddfa/Actual196BooleanCertificate.json), [publication manifest](publication_manifest.json), and [source manifest](source_manifest.json) identify all six canonical files and their exact endpoints. The [current source binding](../../../../docs/audit/boolean_intake_binding.json) records their inclusion in the current repository. [Dependency correspondence](canonical_dependency_equivalence.json) retains the original canonical monitor rather than replacing it with the locally modified import copy.

The [first](first_attempt_repair_receipt.json), [second](second_attempt_repair_receipt.json), and [third](third_attempt_repair_receipt.json) repair receipts preserve the failed attempts and exact before/after source hashes. Their pending labels are historical. The original staging-manifest digest resolves to the first failed source `55921d27aa1852b1777ca9abbe30b9d99b28b7a5`; the separate previous-failed-source field identifies `af00672d434535e627e4b91441d9796a5eba9054`. Neither is the current successful receipt. The retained [ShortExtension19 local receipt](short_extension19_local_receipt.json) remains separate from that canonical gate.

The principal conditional theorem is `Agent104.DFASafety.checkBooleanCertificate196_sound`: a Boolean DFA passing the one-hot, safety-row, Horn-closure, and exact196-seed checks implies the original `Decimal196Conjecture`. No satisfying Boolean certificate is supplied. The minimum-state wrappers apply the already verified20-state theorem to such a certificate.

The saved-candidate module records all380 transitions and220 terminal bits of candidate110. It checks acceptance of the actual196 seed, acceptance of `([6,14],some18)`, rejection of its exact successor `([13,9],some18)`, and failure of full successor closure. It reuses saved evidence; it performs no new SAT search or trajectory search.

Canonical dependencies remain untouched. `Agent104DFABadMonitor`, `Agent107DFAHorn`, and `Agent107DFAArithmetic` were fetched at the pinned canonical base. The local monitor differs only by a temporary split-Foundation import; that altered dependency is deliberately excluded. The prior canonical15-module project already supplies `Core` and `GenericMinimumStates` in the original Foundation/DFA namespace.

The two borrowed generic minimum-state endpoints printed by `MinimumStates.lean` are excluded from this registry to avoid registering them twice. The exact source/registry mapping and dependency equivalence checks are in the accompanying manifests. P196 remains unresolved.

ShortExtension19 reuses the existing time10 acceptance certificate and checks only the nine additional saved transitions through time19. Its five endpoints are new to this registry. The source manifest records the first failed attempt and exact proof-only repairs.

## Canonical source map

| Active source | Registered endpoints | Scope |
| --- | --- | --- |
| [Correspondence.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/Correspondence.lean) | 1 | The original four-state monitor recognizes exactly the two original forbidden admissible full-word patterns, including one-digit and optional-center boundaries. |
| [SafetyRows.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/SafetyRows.lean) | 1 | The finite safety rows imply rejection of every forbidden admissible word under the original one-hot requirement. |
| [Actual196Certificate.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/Actual196Certificate.lean) | 4 | Exact seed encoding and conditional soundness for the original `Lychrel196.Decimal196Conjecture`. |
| [MinimumStates.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/TwentyStateLowerBound/MinimumStates.lean) | 2 | Reused generic lower bound: any satisfying Boolean certificate needs at least 20 total states, including any rejecting sink. |
| [Candidate110Closure.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/NativeRefinements/Candidate110Closure.lean) | 8 | The exact saved candidate accepts the seed but violates full admissible-word successor closure. |
| [ShortExtension19.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/ActualPositiveSamples/ShortExtension19.lean) | 5 | Nine exact saved steps from time 10 through time 19 and forced acceptance by any closed seed-accepting DFA. |

[The registry](../../../../lean/registry.d/automata/actual196/foldeddfa/Actual196BooleanCertificate.json) maps every endpoint to its defining module. [The earlier generic 20-state certificate](../../../automata/orbit196-minimum-states/evidence/README.md) remains the source of that lower bound; its two borrowed printed endpoints are not registered again here. The seed uses coefficient word `([7], some 18)`; the Boolean center alphabet puts `some 18` at slot 10, while `none` and `some 0` remain distinct. The soundness proof connects this seed to `step 196 = 887` and handles the initial value 196 separately. This is a conditional proof about 196 itself, not merely an existence statement about some other decimal seed.

The candidate's accepted input is not asserted to lie on the actual 196 orbit. Its explicit closure failure supplies no general nonexistence theorem for larger or different DFA models. ShortExtension19 extends only a finite saved prefix; it supplies no all-time invariant.

## Preserved verification history

[The source manifest](source_manifest.json), [publication manifest](publication_manifest.json) and [canonical dependency comparison](canonical_dependency_equivalence.json) preserve exact source identities and the unchanged canonical dependencies. The [first](first_attempt_repair_receipt.json), [second](second_attempt_repair_receipt.json) and [third](third_attempt_repair_receipt.json) attempt records retain the original failed gates and proof-only repairs. Their pending labels describe those stages. The successful receipt at `41df88515639f3ce8e5b6cc07602ce235885f15f` selects these six modules against base `ea9e7f0847c2bcb7d2a96fc129c85890b084a721`, with six fresh official replays and 21 endpoint audits. [The publication summary](canonical_publication_summary.json) records that exact changed-source result; [current whole-tree coverage](../../../../docs/VERIFICATION.md#current-active-verification) is tracked separately.
