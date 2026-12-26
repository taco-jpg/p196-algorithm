# NativeAcceptanceCacheTrace — uncompiled source

The pinned learner returns the integer stored in `words[w]` on an acceptance-cache hit. Earlier Prefix and Edge sources retained cache membership and used a supplied final pool for each acceptance ID. This packet checks the missing numeric cache relation directly.

The new finite input contains the prefix cache, the word-to-integer rows, the implication cache, and an ordered edge list with an optional acceptance-ID lookup receipt for each source and target call. A hit requires no lookup receipt. A miss requires a positive observed return equal to the same final pool's literal acceptance key. An ID may have existed already: the model does not allocate or assume freshness. Duplicate edges require both receipts absent.

The emitted miss rows are defined independently using the returned numeric value. They retain the original per-state forward/backward order and literal polarities. A new edge marks the implication cache, executes the source acceptance model, executes the target model against that updated cache, then emits its implication clause. The proofs derive exact equality with the existing ordered Edge delta. In particular, a target inserted by the source is a numeric cache hit rather than a second allocation event.

Four proposed endpoints cover a single checked call, a checked edge, an exact finite trace refinement, and preservation of the original assignment. The final endpoint reuses NativeEdgeAdmissionBridge; it keeps the same M, rc, x, pool, label, old clauses and Boolean assignment. It does not construct a different satisfying witness.

## Explicit boundary

This is a finite successful-call specification. No actual Python trace or pool snapshot has been checked. Binding the actual canonical tuples, initial caches and observed lookup receipts remains required. State, transition and terminal IDPool calls still rely on the existing final-pool model and RequestAgreement. This packet does not prove IDPool's implementation, full allocator history, signed-integer serialization, complete original formula coverage or a P196 conclusion.

There are 30 accepted transitive imports and four pending modules: PrefixAcceptanceContinuation, NativeSuccessorNormalization, EdgeAcceptanceContinuation and NativeEdgeAdmissionBridge. The prospective import count is 34 and the target closure is 35. The first two have separately observed strict objects in the recorded dependency snapshot; full acceptance remains pending there. The other two remain source-only. No dependency or new source is executed by this packet.

## Validation

The source was inspected against exact saved Python and Lean sources plus Lean 4.19 library signatures. The included metadata validator checks identities, exact statements, source shapes, import graph, Python excerpts and honest pending statuses. These checks do not elaborate Lean or evaluate the new finite checker. Compiler, official replay and imported endpoint audit fields remain null.
