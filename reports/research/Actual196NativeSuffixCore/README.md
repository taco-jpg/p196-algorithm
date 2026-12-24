# Shared-suffix proof reuse for saved native counterexamples

Status: canonical compilation and all three endpoint axiom audits passed. The initial fresh kernel receipt is primary_verification.json; verification.json records the current checked or accepted-unchanged execution. P196 remains unresolved.

Three reusable composition lemmas under the original Closed/Safe predicates: all words of a checked bad chain are rejected; a physical predecessor of a rejected word is rejected; and a checked forward segment reaching a rejected word rejects its start. No new numerical trajectory, accepted invariant, state bound, or P196 resolution is asserted.

This core supports composing the existing saved counterexample chains as a shared directed acyclic graph. Existing checked chains supply rejected suffixes without rechecking their transitions. New graph data and its finite edge checks remain separate; this packet contains only the three generic proofs.

The canonical dependency and original transition/checker semantics are unchanged. A fresh one-module build and kernel replay plus all three endpoint audits are required before guarded, nonforce publication to main.
