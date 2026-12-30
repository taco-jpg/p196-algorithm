# Shared-suffix proof reuse for saved native counterexamples

Status: canonical compilation and all three endpoint axiom audits passed. The initial fresh kernel receipt is primary_verification.json; verification.json records the current checked or accepted-unchanged execution. P196 remains unresolved.

Three reusable composition lemmas under the original Closed/Safe predicates: all words of a checked bad chain are rejected; a physical predecessor of a rejected word is rejected; and a checked forward segment reaching a rejected word rejects its start. No new numerical trajectory, accepted invariant, state bound, or P196 resolution is asserted.

This core supports composing the existing saved counterexample chains as a shared directed acyclic graph. Existing checked chains supply rejected suffixes without rechecking their transitions. New graph data and its finite edge checks remain separate; this packet contains only the three generic proofs.

The canonical dependency and original transition/checker semantics are unchanged. The original preparation requirement was a fresh one-module build and kernel replay plus all three endpoint audits before guarded, nonforce publication. Both the [initial receipt](primary_verification.json) and the [current publication receipt](verification.json) record one selected module, one fresh replay and three endpoint audits. The later replay restored a lost accepted object; it adds no new mathematical result. [The publication summary](canonical_publication_summary.json), [object-loss record](object_loss_incident.json) and [recovery execution](object_recovery_execution.json) retain those distinct observations.

## Exact formalization and remaining work

The canonical [Core.lean](../../../../../lean/P196/FoldedDFAMonitor/NativeContinuation/Core.lean) is owned by the [Actual196NativeSuffixCore registry](../../../../../lean/registry.d/Actual196NativeSuffixCore.json). Its three endpoints have different premises:

| Endpoint | Exact required evidence |
|---|---|
| `badChain_all_rejected` | Original `Closed M`, `Safe M`, and `checkBadChain w ws = true`; every member of `w :: ws` is rejected. |
| `rejected_predecessor` | Original `Closed M`, `Ready w`, `stepWord w = v`, and rejection of `v`; no separate `Safe` or seed premise is needed. |
| `forwardChain_rejected` | Original `Closed M`, `checkForwardChain w ws = true`, a rejected `v` in `w :: ws`; rejection at any stored member suffices, not only at the final word. |

No graph instance, new numerical chain, universal trajectory closure or DFA witness is supplied here. New graph data, its finite edge checks and any construction using these lemmas remain separate. Preparation-time `PENDING_CANONICAL_GATE` fields in the [source manifest](source_manifest.json), [publication manifest](publication_manifest.json) and [saved earlier README](source_history/README_before_packaging_repair.md.txt) are retained history. Current acceptance is recorded by the available-source [current receipt](verification.json) and the repository's [composed coverage](../../../../../docs/VERIFICATION.md).

## Receipt availability and current acceptance

The separately published [end-head intake binding](../../../../../docs/audit/end_head_intake_binding.json) records that the initial report's source `bac0dcde8b0f2c68aa36daf6b6fc43fe2c70438e` was unavailable to its final integration: Git rejected the reference and an independent API lookup returned 404. The initial report and all packaging/cache-loss incident records remain preserved, explicitly nonparticipating historical evidence for current acceptance. Their reported successful phases are not a reconstruction or acceptance of the unavailable source snapshot. The available source `49e7e0d2` completed its own one-module, one-fresh-replay, three-endpoint gate in run `51583547085`; current acceptance uses that source, its actual artifact and exact current dependencies/configuration/tools.
