# Pure DATA reproduction

Read every path listed in DATA_INPUT_BINDINGS.json into a relative-path text map. Obtain the 46 unchanged accepted-source records from ACCEPTED_SOURCE_REUSE.json. Evaluate only DATA_HASH_HELPERS.js to expose fingerprint/treeIdentity/utf8 and AUTHOR_DATA_CHECKER.js to expose verifyLaterQuotientRepair. Call verifyLaterQuotientRepair(textMap, reuseRows, helpers). No project source, model, controller or helper is executed. The earlier missing-alias DATA failure is preserved in preparation/.
