# Bounded source DATA reproduction

Read every complete text named by `AUTHOR_DATA_INPUT_RECIPE.json`, plus the recipe itself, into a `files` object keyed by exact packet-relative path. Evaluate only `AUTHOR_HASH_HELPERS.js` 和 `AUTHOR_DATA_CHECKER.js` in a pure JavaScript environment. Obtain `{fingerprint, canon}` from the helper 和 call `verifyTwentiethLowCarrySource(files, H)`. Serialize the result with `JSON.stringify(result, null, 2) + "\n"`; it must equal `AUTHOR_DATA_REPORT.json` byte-for-byte.

The author executed this current checker once in Cloud: 294 passed, zero failed. No local Node run or historical-suite rerun occurred. The checker does not run Lean, the controller, project helpers, a decoder, the original verifier, or native programs. It does not access original-provider endpoints or mutate refs.

The actual failed compiler output remains under `failure/`. The new source is uncompiled. Independent source review 和 a separately reviewed fresh inactive gate are still required before any Root-owned native attempt.
