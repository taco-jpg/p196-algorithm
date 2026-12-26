# Reproduce source DATA checks

Read `DATA_INPUT_BINDINGS.json`. Build the `files` object using only its `input_rows`, in that exact array order, with complete UTF8 file bodies. Build `apiBodies` using its `api_body_paths` and the complete same packet bodies; four are unchanged accepted-source copies and two are retained pending sources. Pass `reuse_rows` unchanged. No network or project executable is needed.

Load `DATA_HASH_HELPERS.js` and obtain `fingerprint`, `treeIdentity`, and `utf8`. Load `AUTHOR_DATA_CHECKER.js` and call:

```javascript
verifySeventeenthFirst(files, binding.reuse_rows, apiBodies, binding.input_rows, H)
```

The expected result is `PASS_SOURCE_DATA_ONLY_UNCOMPILED`, with 1860 exact predicate records and no failures. Compare the entire returned object with `AUTHOR_DATA_CHECKS.json`. These checks inspect exact source/type strings, metadata, original-source/API spans, declaration hashes, graph edges, and retained authorities. They do not run Lean, a model, an accepted proof, a controller, a native checker, or a provider. Native acceptance and independent source approval of this target remain pending.

`BODY_BINDINGS.json` and `SOURCE_MANIFEST.json` are finalized after this fixed input scope and are checked separately during publication/readback. The early five proof/type/claim/scope files remain exact; `FINAL_STATUS.json` supplies the completed current metadata status without rewriting their historical pending note.
