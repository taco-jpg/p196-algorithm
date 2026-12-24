# Shared-suffix proof reuse for saved native counterexamples

Status: canonical compilation and all three endpoint axiom audits passed. The initial fresh kernel receipt is primary_verification.json; verification.json records the current checked or accepted-unchanged execution. P196 remains unresolved.

Three reusable composition lemmas under the original Closed/Safe predicates: all words of a checked bad chain are rejected; a physical predecessor of a rejected word is rejected; and a checked forward segment reaching a rejected word rejects its start. No new numerical trajectory, accepted invariant, state bound, or P196 resolution is asserted.

This core supports composing the existing saved counterexample chains as a shared directed acyclic graph. Existing checked chains supply rejected suffixes without rechecking their transitions. New graph data and its finite edge checks remain separate; this packet contains only the three generic proofs.

The canonical dependency and original transition/checker semantics are unchanged. The original preparation requirement was a fresh one-module build and kernel replay plus all three endpoint audits before guarded, nonforce publication. Both the [initial receipt](primary_verification.json) and the [current publication receipt](verification.json) record one selected module, one fresh replay and three endpoint audits. The later replay restored a lost accepted object; it adds no new mathematical result. [The publication summary](canonical_publication_summary.json), [object-loss record](object_loss_incident.json) and [recovery execution](object_recovery_execution.json) retain those distinct observations.

## Exact formalization and remaining work

The canonical [Core.lean](../../../lean/P196/FoldedDFAMonitor/NativeContinuation/Core.lean) is owned by the [Actual196NativeSuffixCore registry](../../../lean/registry.d/Actual196NativeSuffixCore.json). Its three endpoints have different premises:

| Endpoint | Exact required evidence |
|---|---|
| `badChain_all_rejected` | Original `Closed M`, `Safe M`, and `checkBadChain w ws = true`; every member of `w :: ws` is rejected. |
| `rejected_predecessor` | Original `Closed M`, `Ready w`, `stepWord w = v`, and rejection of `v`; no separate `Safe` or seed premise is needed. |
| `forwardChain_rejected` | Original `Closed M`, `checkForwardChain w ws = true`, a rejected `v` in `w :: ws`; rejection at any stored member suffices, not only at the final word. |

No graph instance, new numerical chain, universal trajectory closure or DFA witness is supplied here. New graph data, its finite edge checks and any construction using these lemmas remain separate. Preparation-time `PENDING_CANONICAL_GATE` fields in the [source manifest](source_manifest.json), [publication manifest](publication_manifest.json) and [saved earlier README](source_history/README_before_packaging_repair.md.txt) are retained history. Current acceptance is recorded by the exact receipts above and the repository's [composed coverage](../../../docs/VERIFICATION.md).
