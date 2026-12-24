# Existing Global1 cache recovery

This recovery-only candidate must be reviewed before moving the still-existing Global1 ref. Its parent is exactly 6d11ef00afa11c1c6de7157f5c8698ca7a07948b. It disables the proof workflow's push trigger and adds no active Lean or trusted-verifier changes.

The workflow restores only the exact cache saved by failed run 51666013426, without fallback or cache save. The exporter reuses the unchanged b273c59a original-artifact validator in read-only mode. It authenticates the accepted Uniform2 archive, report, complete manifest, binding, and original ledger before comparing every current old source/object/trace triple with those original bytes.

Existing .ilean and .c files are streamed unchanged to RUNNER_TEMP; any existing .bc file is also retained. Every input is bounded, must be a regular non-symlink file, and is checked again after export. Missing or mismatched old triples, missing ancillaries, or a changed ledger produce a failing receipt. Available ancillary bytes and mismatch observations remain uploadable for diagnosis; that state is not eligible for reuse. No accepted object, trace, ledger, or source is rewritten by the exporter, and no Lean or kernel replay is invoked.

Ancillary provenance is the FAILED Global1 cache. Proof acceptance remains bound to the ORIGINAL accepted source, object, trace, report, and native ledger. A successful export does not itself accept any new theorem.

The separate selection/cache correction supersedes only the earlier review's erroneous 20-module/59-audit delta expectation. The protected changed selector legitimately selects seven new modules and thirteen endpoints in one project. Thirteen accepted modules and forty-six accepted endpoints remain dependencies.

No runtime or syntax-test success is claimed for this source-only candidate. Root review and a final live-ref lease check are required before the explicitly authorized update; a retired ref must not be recreated.
