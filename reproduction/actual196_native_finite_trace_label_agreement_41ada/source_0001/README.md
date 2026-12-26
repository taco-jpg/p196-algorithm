# Finite label certificates for the complete numeric edge trace

Status: new Lean source; independent source review and compilation are pending. P196 remains unresolved.

The accepted cache-trace API leaves a RequestAgreement premise for each source and target request in an ordered edge trace. The new per-request finite label checker provides exactly that predicate for the caller's existing pool and label. This module composes those two interfaces with exact certificate-list matching. It requires one source/target certificate pair for every event, including duplicate edges; it is a sufficient check and does not claim minimal certificate size.

`checkLabeledCacheTrace` combines initial cache coherence, the existing native-edge/lookup-receipt check, and all finite label checks. The proposed `checked_labeled_cache_trace` endpoint derives the ordered old-delta equality, native admission, final cache coherence, and satisfaction of the extended CNF under the same old Boolean assignment. Closedness of the supplied DFA and satisfaction of the original CNF remain assumptions.

No original execution, actual capture, allocator run, final-pool authenticity, new assignment, full encoder equivalence or resolution of P196 is claimed. This draft must not be used as a compiled import. Both direct imports require exact FULL acceptance before its first target compile.

The source introduces two endpoint proofs and no custom axioms, placeholders or native decision bypass. Their successful elaboration and actual axiom dependencies remain to be established by the strict compiler and same-object kernel/fresh imported audit.
