# Pure DATA reproduction

Use only the exact current packet strings and retained accepted API source texts.

1. Read AUTHOR_DATA_INPUT_BINDINGS.json. Assemble the exact named files from the current packet, checking their full UTF8 byte size, SHA256 and Git blob identity.
2. Load REUSE_BINDINGS.json.accepted_sources and API_BINDINGS.json.bindings. For each named API provider, supply the exact current reference body; the four accepted API provider files and the pending parent source are already authenticated reusable texts, not new proof executions.
3. Evaluate DATA_HASH_HELPERS.js as standard hash functions. Expose fingerprint and utf8 as H.
4. Define the single function in AUTHOR_DATA_CHECKER.js and call verifyFourteenthJoint(files, reuseRows, apiBodies, expectedBodies, H), with expectedBodies from AUTHOR_DATA_INPUT_BINDINGS.json.
5. Compare the 1,405 uniquely named predicate records with AUTHOR_DATA_CHECKS.json. This performs string, hash, declaration, graph and provenance inspection only.

Do not compile Lean, evaluate an earlier finite model, execute a project helper/controller, fetch an original Actions endpoint, or change a ref. The result is an author DATA report and does not replace independent source review or native acceptance.
