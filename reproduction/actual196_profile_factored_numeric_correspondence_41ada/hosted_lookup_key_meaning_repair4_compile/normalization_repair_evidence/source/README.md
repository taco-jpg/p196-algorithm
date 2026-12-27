# Factored lookup-key meaning normalization repair4

This is an uncompiled source-only repair of the failed route branch in `lookup_key_meaning`. It introduces a private pure singleton selector before the dependent singleton hypothesis, uses that selector in the existing private helper's result, and replaces the route branch's `simpa only [lookupKey]` with one definitional `change` followed by the same helper and accepted `route_singleton_eq` application.

All existing public definitions and all four public theorem statements remain exact. The private helper's proof body and all source bytes from progress marker04 onward remain exact. No premise, witness, key, assignment, import, resource limit or global option is changed. The 87 accepted dependency pairs and 88-module prospective closure remain the same. The new selector is solely a private proof-normalization definition.

The retained repair2 failure shows a proof-dependent inline match in the helper result. Repair3 then failed at `whnf` with an effective 200000-heartbeat report despite the exact source declaring 4000000. No retained context trace establishes why. This repair does not increase the limit or assert that the precise internal resource cause is known. Its elaboration and resource behavior remain unobserved.

The original descriptor1 compilation is permanently closed with one log acquisition, one decoder invocation and no archive acquisition. Its failed compiler receipt, absent object/report records and three rejected error-generated `sorryAx` reports are preserved. The separately prepared Python saved-failure verifier remains uninvoked; its source is not a successful verification result.

One unexecuted draft doc-comment placement was corrected before publication; the exact draft and correction record remain in history. P196 remains unresolved.
