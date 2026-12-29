# Reproduction

Restore the original accepted141 context. Install the draft source at its module path. Run strict Lean4.19.0 compilation, official same-object lean4checker replay, then the complete ImportedAudit.lean. Save the actual original output. None of these native actions has yet been performed for this draft.

The source checker takes source_checks/INPUTS.json 和 the existing hashRuntime H; it checks publication structure only. It is not a theorem verifier.
