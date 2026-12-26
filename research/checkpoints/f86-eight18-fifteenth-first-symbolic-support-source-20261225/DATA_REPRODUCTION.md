# Pure DATA reproduction

1. Read AUTHOR_DATA_INPUT_BINDINGS.json. Assemble its exact named current packet strings and verify every full UTF8 byte size, SHA256, Git blob identity and mode.
2. Read REUSE_BINDINGS.json.accepted_sources. Supply API_BINDINGS.json provider strings from their exact retained accepted source copies and reference/fourteenth_joint/Source.lean.txt. Four accepted API source bodies and one pending parent source are required; no new original provider request is necessary.
3. Define DATA_HASH_HELPERS.js and expose fingerprint and utf8 as H. These are standard text/hash operations.
4. Define AUTHOR_DATA_CHECKER.js and call verifyFifteenthFirst(files, reuseRows, apiBodies, expectedBodies, H), with expectedBodies = AUTHOR_DATA_INPUT_BINDINGS.json.files.
5. Compare the 2,127 unique named predicate records with AUTHOR_DATA_CHECKS.json. Iterate the expected-body array in its saved order.

The checker performs string, hash, exact declaration/header/type, dependency graph and provenance checks only. It does not invoke Lean, a model, project helper, controller, native process, original Actions endpoint or a ref update. Its author DATA report is separate from independent source review and native acceptance.
