# Native sample-unit continuation — source only

The new module specifies successful `Learner.add_positive` and `Learner.add_negative` calls from the retained 11,588-byte encoder. It preserves the outer sample-cache duplicate return separately from an acceptance-cache hit. A new sample emits the complete acceptance-call delta followed by exactly one unit using that call's returned numeric ID.

The finite checker reuses the accepted cache receipt and same-label checkers. Its semantic theorems retain one supplied `M`, `rc`, `x`, full pool, label and old assignment. Finite membership in `Facts.positive` or `Facts.negative`, together with `FactsSound M facts`, supplies the appropriate unit fact. No acceptance/prefix proof or alternate literal semantics is introduced.

## Three proposed endpoints

- `checked_sample_call_exact`: final numeric cache coherence, positive same-pool return on a new sample, and exact ordered signed output.
- `checked_sample_preserves_same_assignment`: appending one checked sample delta preserves the given old assignment.
- `checked_sample_trace_preserves_same_assignment`: ordered induction through checked positive/negative calls and both cache-hit cases.

## Scope and evidence

The target source is uncompiled. Both direct imported modules are FULL accepted; their exact union has 38 imported modules and a prospective 39-module closure. The pending `NativeFiniteTraceLabelAgreement` source is included only for bounded deduplication and is not imported.

The source metadata check performed 221 new text, identity, API and dependency comparisons. It did not parse, elaborate, compile or execute Lean, Python, solvers, encoders, decoders, fixtures, proofs or old accepted validators. The proof bodies require independent review and first compilation.

The negative-chain guard, exception/partial-state behavior, actual caches, shared allocator, pool/label and raw request conversion still need an authentic execution binding. `FactsSound` does not establish that the Python chain validator has run or is sound. Lists represent membership, not Python insertion order. No whole-encoder or P196 conclusion is asserted.

All exact source/API inputs and the bounded novelty record are retained. Three earlier local reference copies had one extra final LF; exact accepted immutable blobs are used here, with the discrepancy preserved in `metadata/local_copy_identity_observation.json`.

Future execution belongs to Root after review. This packet creates no ref or workflow and authorizes no execution.
