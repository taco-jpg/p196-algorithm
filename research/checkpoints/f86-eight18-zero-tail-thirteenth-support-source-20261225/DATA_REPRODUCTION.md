# Pure DATA reproduction

Load all current textual packet files except the final AUTHOR_DATA_CHECKS, AUTHOR_DATA_INPUT_BINDINGS, BODY_BINDINGS and SOURCE_MANIFEST self-binding files. Load the exact parent closure/input/type JSON from TwelfthZero0b48 and the current accepted-source row map from REUSE_BINDINGS. Provide complete retained API provider texts at the paths in API_BINDINGS; these are authenticated copies, not proof objects.

Evaluate DATA_HASH_HELPERS.js to expose fingerprint/treeIdentity/utf8, then evaluate AUTHOR_DATA_CHECKER.js and invoke verifyThirteenthSource(input,H). The input fields and every complete input identity are recorded in AUTHOR_DATA_INPUT_BINDINGS.json. This evaluates only strings, hashes, JSON and graph relations. It neither interprets Lean nor evaluates any scalar model. The prospective152 source proof branches are not executed.
