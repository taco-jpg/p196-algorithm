# Pure DATA reproduction

Read every text body listed in DATA_INPUT_BINDINGS.json exactly, preserving the paths as keys. Read ACCEPTED_SOURCE_REUSE.json as reuseRows. Evaluate only DATA_HASH_HELPERS.js to obtain fingerprint and the ordinary UTF8/SHA helpers, then call verifySevenChainRepair(files, reuseRows, H) from AUTHOR_DATA_CHECKER.js. Compare the complete returned checks with AUTHOR_DATA_CHECKS.json. This runs text/hash/schema/graph checks only and invokes no project program, native process, Lean, model, controller, helper or provider.

The five-source selection remains source-only. Original source reviews and the original failed compilation are separate preserved evidence. Independent current source review is still required.
