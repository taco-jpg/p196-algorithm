# Pure DATA reproduction

Read each path in DATA_INPUT_BINDINGS.json completely into a relative-path text map. Read the unchanged body records from REUSE_BINDINGS.json. Evaluate only DATA_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js, then call verifySixteenthFourPruning(textMap, reuseRows, {fingerprint, treeIdentity, utf8}). The checker performs string/hash/JSON/graph comparisons only. It never imports project code, runs a Lean file, evaluates an old or new finite model, invokes a controller or accesses a provider.

The 18 inherited accepted API header records are compared to their unchanged authenticated prior binding body; the three pending API headers are also checked directly against the complete current source texts. Original whole-body custody is reused honestly where the current body is preserved by its Git identity.
