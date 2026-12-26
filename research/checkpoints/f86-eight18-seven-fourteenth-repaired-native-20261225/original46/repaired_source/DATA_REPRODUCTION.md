# Pure DATA reproduction

Read `AUTHOR_DATA_INPUT_BINDINGS.json`, load each listed text into a map keyed by its packet-relative path, and read `REUSE_BINDINGS.json`. Evaluate the ordinary JavaScript declarations in `DATA_HASH_HELPERS.js` and `AUTHOR_DATA_CHECKER.js`, then call `verifyZeroTailFalseElimination(files, reuseRows, expectedBodies, {fingerprint})`, where `reuseRows` is the reuse file array and `expectedBodies` is the input-binding file array.

The 730 named checks compare exact text, UTF8 bytes, SHA256, Git blob identities, the single forward/inverse substitution, all declaration headers and unchanged blocks, complete public types, original failure semantics, unchanged accepted authority records, and the dependency graph. The 46 accepted-source rows are authenticated existing Git reuses; this checker does not claim new whole-body retrieval of them. It invokes no Lean process, model, controller, helper executable, original endpoint, or ref operation.

The packet maps and actual publication tree are checked separately during publication. Earlier parser and access observations are preserved in `PREPARATION_OBSERVATIONS.json`.
