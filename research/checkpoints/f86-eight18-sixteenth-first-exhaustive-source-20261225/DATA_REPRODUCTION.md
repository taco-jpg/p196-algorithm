# Reproduce source DATA checks

Read DATA_INPUT_BINDINGS.json. Build `files` from the exact listed input_rows in array order. Build `apiBodies` from its three api_body_paths using the complete current packet bodies. Pass inherited_rows and reuse_rows unchanged. Evaluate only the standalone DATA_HASH_HELPERS.js definitions and AUTHOR_DATA_CHECKER.js definition, then call:

```javascript
verifySixteenthFirstCases(files, binding.reuse_rows, binding.inherited_rows, apiBodies, binding.input_rows, H)
```

The expected complete result equals AUTHOR_DATA_CHECKS.json: PASS_SOURCE_DATA_ONLY_UNCOMPILED with 1571 predicate records and no failures. This inspects UTF8 bodies, hashes, public types, exact copied text and API headers, graph closure, and original authority records. It does not execute Lean, a finite model, a native stage, a controller, an accepted proof, a provider or a ref operation. The five literal support rows are compared as source text only.

The input list is frozen before final manifests. Current BODY_BINDINGS.json and SOURCE_MANIFEST.json are checked separately during publication/readback. All five early files remain unchanged. FINAL_STATUS.json supersedes only their historical metadata-pending qualification.
