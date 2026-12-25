# Candidate command repair after an actual bounded measurement

## Measured boundary

Original diagnostic run51789510448/job160107337395 entered command004, `def candidate`, at original line64. The preceding `withPrefix` command returned. The command remained open at the300-second wall ceiling; the classifier process returned−9. The workflow succeeded in recording this diagnostic, not in accepting a proof. The complete original observation5a06f1ed is hash-bound in ORIGINAL_MEASUREMENT_BINDING.json.

No later edge certificate or `candidate_support` proof was reached. The boundary does not distinguish elaboration, kernel checking, equation generation, executable compilation, or another internal phase. The original diagnostic also omitted `.olean` export. Neither an internal cause nor resolution of the earlier full-compile failure is claimed.

## Exact change

The repair inserts exactly `noncomputable ` before the existing `def candidate`. This adds14 bytes 和 no line. The complete type/value text, 213-byte canonical public theorem type, public proof body, original639-byte audit, imports, options,272 literal edge certificates, 和454 transition branch wirings remain exact. Every other333 declaration block is byte-identical. The full inverse operation recovers the original111080-byte source.

This change targets the measured declaration command through a standard Lean compiler boundary. It does not reorganize any arithmetic proof or evaluate the finite candidate table.

## Official Lean4.19 meaning

At official commit6caaee842e9495688c1567e78c0e68dbb96942aa, PreDefinition/Main selects `addNonRec` for an explicitly noncomputable nonrecursive definition. PreDefinition/Basic still constructs a safe regular definition using the same `preDef.type` 和 `preDef.value`, then calls `addDecl`. The conditional executable-code generation is skipped. Equation realization 和 eager equation generation remain on the common path. The exact source identities 和 relevant excerpts are in API_AND_CONSUMER_BINDINGS.json.

The ordinary `unfold` tactic uses an unfolding equation or delta expansion of the stored definition. It does not require generated candidate code. Thus the checked mathematical predicate remains available to the existing proof consumers.

## Explicit computational tradeoff

Compiled `#eval candidate` support is intentionally removed. This is a real interface fact, not an assertion that no code-generation phase was needed or that its cost was measured. No alternate implementation, axiom, unsafe declaration, opaque replacement, linter suppression, heartbeat increase, or resource change is introduced.

The exact pending consumers were read from the original gate scope. Physical4a1a uses `candidate`, `unfold candidate`, 和 `candidate_support` only in `nine_step_fourth_column_support`. Pair373a 和 Refinedfbea contain no code-level candidate reference. None of these three source snapshots requests an executable candidate or native evaluation. The check does not claim compatibility with arbitrary future executable clients.

## Remaining obligation

65 author static checks pass. They establish the reversible source delta, preserved contracts, official API path, actual measurement binding, 和 selected-consumer compatibility. No Lean/native/checker process was run. Root independent source review 和 a fresh strict native attempt are still required. The selected compiler path is changed, but any performance improvement remains unmeasured. All original failures 和 accepted dependencies retain their original provenance.
