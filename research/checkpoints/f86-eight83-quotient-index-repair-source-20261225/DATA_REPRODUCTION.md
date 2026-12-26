# DATA-only repair verification

Read all current packet text files as UTF-8 into a path-to-text map. Read authenticated_inputs from AUTHOR_DATA_INPUT_BINDINGS.json. Load DATA_HASH_HELPERS.js and obtain fingerprint; load AUTHOR_DATA_CHECKER.js and call verifyEight83RepairData({files, authenticated_inputs}, H). This checks strings, hashes, exact inverses, schema and preserved original receipts only. It never invokes Lean, a project helper, a controller, a finite model, or an original endpoint.
