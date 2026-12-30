# Recover the four checked modules

Restore the54 accepted source/object pairs listed in B11_PROVIDER_OVERLAY.json, retaining exact module paths and all hashes. Reuse original objects; do not rebuild or replay providers. The new four-module dependency graph is in RESULT.json. Restore the final .lean.in sources/audits as .lean files in a separate root, with failed history excluded.

Decode the four ACCEPTED_EXACT_ORIGINAL_OBJECT gzip carriers and verify both compressed/raw identities. The .unverified.gz under binary01 history is a possibly truncated diagnostic artifact, never a dependency or accepted object.

Use pinned Lean4.19 compiler SHA92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023 and official checker commit e11f65c651edd58d68ba260015d2bfde5102cd7f / binary SHA4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9. The preceding1227c4a5 checkpoint preserves the original runtime archive pointer17860608186 and its2027-03-25 expiry; no runtime archive is copied here.

The original already-completed commands follow. Set LEAN_PATH to the isolated root containing all exact dependencies. These commands are evidence, not a request to rerun accepted work.

```sh
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18BinaryPullbackLanguage607.olean U18BinaryPullbackLanguage607.lean
lean4checker U18BinaryPullbackLanguage607
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18BinaryPullbackLanguage607Audit.lean
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18FourAncestorAttachment639.olean U18FourAncestorAttachment639.lean
lean4checker U18FourAncestorAttachment639
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18FourAncestorAttachment639Audit.lean
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18BinaryTailActual607.olean U18BinaryTailActual607.lean
lean4checker U18BinaryTailActual607
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18BinaryTailActual607Audit.lean
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true -o U18ForcedFourthRow607.olean U18ForcedFourthRow607.lean
lean4checker U18ForcedFourthRow607
lean --trust=0 -j1 -DElab.async=false -DwarningAsError=true U18ForcedFourthRow607Audit.lean
```

Original controlled runners and every argv/start/terminal/log are preserved. The binary02 receipt's abbreviated path field is explicitly bound by BINARY02_ENV_BINDING.json to its actual full environment; later receipts already record that full value. Historical absolute host paths are provenance, not archived symlinks.

Preparation scripts run only data operations: read frozen evidence, validate hashes/receipts/axiom-report identities, compress original objects and produce metadata. They do not execute Lean/checker/providers or diagnostic search scripts. The F4/F5 lookup script is archived as inert text; its saved outputs remain computational-only provenance.
