# Case39 saved failure evidence review

This packet independently checks the preserved failed original run 52120367441 / job 161163587129. It rejects native acceptance. The actual compile exited 1 after 72.920291684 seconds; all five diagnostics are inside private declaration 38, grand_predecessor_nineteen_bound.

The 50 progress markers do not establish successful elaboration. The failed axiom output includes sorryAx. No new object, replay log, or imported full audit is present. The original run reports unchanged 59 accepted inputs and runtime after failure.

## Reproduction

Fetch only the already saved immutable Git files listed in INPUT_RECIPE.json into INPUT_DIR using the exact input_file paths. Verify their identities. No original-provider URL is needed.

Evaluate HASH_HELPERS.js and INDEPENDENT_FAILURE_DATA_CHECKER.js, then call verifyCase39SavedFailure(I,H) with the documented input shape. The saved report has 162 passing checks. The optional Node wrapper is:

```sh
node REPRODUCE_FAILURE_DATA.cjs REVIEW_DIR INPUT_DIR REPORT.json
```

The Cloud JavaScript checker and serialized-input reproduction were executed. The portable Node wrapper was supplied but not executed. It reads only these DATA inputs and writes the resulting report.

Do not invoke the compact decoder, success verifier, Lean, project helpers, controllers, or original providers. The prior 178-check context and 85-check initial metadata suites remain historical and were not rerun. Complete original log custody remains at 93a3d8085e37d31617af9b2a4c33bd85226a6c39; the six saved decoded members and failure receipt remain at 8da0d0c5582db7695ee3ca08f159ebed5df3b9cf.
