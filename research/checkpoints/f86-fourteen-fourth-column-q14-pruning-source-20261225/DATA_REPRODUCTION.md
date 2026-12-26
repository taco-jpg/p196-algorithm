# DATA reproduction

Read the exact files in AUTHOR_DATA_INPUT_RECIPE.json in its explicit order. Read AUTHOR_HASH_HELPERS.js as DATA, evaluate only those pure identity functions, and supply H={pins,canon,treeFromFiles}. Evaluate AUTHOR_DATA_CHECKER.js and call verifyFourthColumnPruningSource(files,H). The result is compared as complete serialized JSON with AUTHOR_DATA_CHECKS.json. This is a bounded source/identity/type/closure check; it does not invoke Lean, any project helper, a finite model, controller or provider.

All 1082 author checks passed. The exploratory text-use scan and unavailable TextEncoder display are preserved in PREPARATION_HISTORY.json. Neither was a Lean failure or source change.
