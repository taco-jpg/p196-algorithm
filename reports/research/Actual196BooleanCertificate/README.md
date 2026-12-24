# Actual196 Boolean-certificate integration

The six exact Lean sources passed the unchanged canonical repository gate: compilation, fresh official kernel replay, 和 all 21 endpoint axiom audits. [The source-bound receipt](verification.json) records the exact source commit 和 checks. This is changed-source verification; it is not a full-repository build claim. The source manifest preserves the status at packet creation. No satisfying invariant certificate is supplied, 和 P196 remains unresolved.

The principal conditional theorem is `Agent104.DFASafety.checkBooleanCertificate196_sound`: a Boolean DFA passing the one-hot, safety-row, Horn-closure, and exact196-seed checks implies the original `Decimal196Conjecture`. No satisfying Boolean certificate is supplied. The minimum-state wrappers apply the already verified20-state theorem to such a certificate.

The saved-candidate module records all380 transitions and220 terminal bits of candidate110. It checks acceptance of the actual196 seed, acceptance of `([6,14],some18)`, rejection of its exact successor `([13,9],some18)`, and failure of full successor closure. It reuses saved evidence; it performs no new SAT search or trajectory search.

Canonical dependencies remain untouched. `Agent104DFABadMonitor`, `Agent107DFAHorn`, and `Agent107DFAArithmetic` were fetched at the pinned canonical base. The local monitor differs only by a temporary split-Foundation import; that altered dependency is deliberately excluded. The prior canonical15-module project already supplies `Core` and `GenericMinimumStates` in the original Foundation/DFA namespace.

The two borrowed generic minimum-state endpoints printed by `MinimumStates.lean` are excluded from this registry to avoid registering them twice. The exact source/registry mapping and dependency equivalence checks are in the accompanying manifests. P196 remains unresolved.

ShortExtension19 reuses the existing time10 acceptance certificate and checks only the nine additional saved transitions through time19. Its five endpoints are new to this registry. The source manifest records the first failed attempt and exact proof-only repairs.
