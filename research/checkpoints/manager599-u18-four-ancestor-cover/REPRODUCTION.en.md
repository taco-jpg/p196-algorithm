# Recovery and original commands

Materialize an isolated root with all47 original accepted source/object pairs from PROVIDER_BINDINGS.json. Keep exact module paths and hashes. Reuse original objects; do not rebuild or replay providers. Copy only the two final archived .lean.in sources/audits to corresponding .lean names. Keep failed attempts outside that module root.

Decode both object gzip carriers and verify compressed/raw hashes from RESULT.json. Raw sizes:1,019,776 bytes for U18FourAncestorCover607,299,120 bytes for U18ActualFourCover599. The latter imports the former exact checked object.

Pinned compiler:Lean4.19 SHA92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023. Official checker commit e11f65c651edd58d68ba260015d2bfde5102cd7f, binary SHA4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9. Existing archive pointer/expiry is in PINNED_RUNTIME_RECOVERY_REFERENCE.json.

These are the original already-completed commands, with LEAN_PATH set to the isolated root. They are not a request to rerun accepted work.

```sh
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18FourAncestorCover607.olean U18FourAncestorCover607.lean
lean4checker U18FourAncestorCover607
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18FourAncestorCover607Audit.lean
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18ActualFourCover599.olean U18ActualFourCover599.lean
lean4checker U18ActualFourCover599
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18ActualFourCover599Audit.lean
```

Every original argv/start/terminal/log and controlled runner is retained. Historical host paths are evidence, not required recovery paths. No absolute symlink is archived. No provider invocation was added.

The packaging script only reads frozen evidence, checks hashes/receipts/header equality, creates deterministic gzip carriers and writes metadata. It runs no Lean, checker, provider build or old research controller. Further native execution needs a distinct new verification obligation.
