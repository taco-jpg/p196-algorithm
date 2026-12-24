# Actual196 Boolean-certificate integration

The six exact Lean sources passed the unchanged canonical repository gate: compilation, fresh official kernel replay, 和 all 21 endpoint axiom audits. [The source-bound receipt](verification.json) records the exact source commit 和 checks. This is changed-source verification; it is not a full-repository build claim. The source manifest preserves the status at packet creation. No satisfying invariant certificate is supplied, 和 P196 remains unresolved.

The [registry](../../../lean/registry.d/Actual196BooleanCertificate.json), [publication manifest](publication_manifest.json), and [source manifest](source_manifest.json) identify all six canonical files and their exact endpoints. The [current source binding](../../../docs/audit/boolean_intake_binding.json) records their inclusion in the current repository. [Dependency correspondence](canonical_dependency_equivalence.json) retains the original canonical monitor rather than replacing it with the locally modified import copy.

The [first](first_attempt_repair_receipt.json), [second](second_attempt_repair_receipt.json), and [third](third_attempt_repair_receipt.json) repair receipts preserve the failed attempts and exact before/after source hashes. Their pending labels are historical. The original staging-manifest digest resolves to the first failed source `55921d27aa1852b1777ca9abbe30b9d99b28b7a5`; the separate previous-failed-source field identifies `af00672d434535e627e4b91441d9796a5eba9054`. Neither is the current successful receipt. The retained [ShortExtension19 local receipt](short_extension19_local_receipt.json) remains separate from that canonical gate.

The principal conditional theorem is `Agent104.DFASafety.checkBooleanCertificate196_sound`: a Boolean DFA passing the one-hot, safety-row, Horn-closure, and exact196-seed checks implies the original `Decimal196Conjecture`. No satisfying Boolean certificate is supplied. The minimum-state wrappers apply the already verified20-state theorem to such a certificate.

The saved-candidate module records all380 transitions and220 terminal bits of candidate110. It checks acceptance of the actual196 seed, acceptance of `([6,14],some18)`, rejection of its exact successor `([13,9],some18)`, and failure of full successor closure. It reuses saved evidence; it performs no new SAT search or trajectory search.

Canonical dependencies remain untouched. `Agent104DFABadMonitor`, `Agent107DFAHorn`, and `Agent107DFAArithmetic` were fetched at the pinned canonical base. The local monitor differs only by a temporary split-Foundation import; that altered dependency is deliberately excluded. The prior canonical15-module project already supplies `Core` and `GenericMinimumStates` in the original Foundation/DFA namespace.

The two borrowed generic minimum-state endpoints printed by `MinimumStates.lean` are excluded from this registry to avoid registering them twice. The exact source/registry mapping and dependency equivalence checks are in the accompanying manifests. P196 remains unresolved.

ShortExtension19 reuses the existing time10 acceptance certificate and checks only the nine additional saved transitions through time19. Its five endpoints are new to this registry. The source manifest records the first failed attempt and exact proof-only repairs.
