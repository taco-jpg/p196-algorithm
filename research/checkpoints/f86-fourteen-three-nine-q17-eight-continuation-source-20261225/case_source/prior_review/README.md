# Independent source review

Current candidate: `47a745402c0fea72bf5bfaea94250811aace412b`.

Read `INDEPENDENT_SOURCE_REVIEW.json` for the full operative schema, source/audit identities, complete literal types 和 qualifications. `MATHEMATICAL_REVIEW.md` records the complete proof assessment. Source remains uncompiled.

## Reproduction

Provide the 128 exact candidate files under one directory, preserving relative paths. Then run:

```sh
node REPRODUCE_REVIEW.mjs CANDIDATE_DIRECTORY OUTPUT_DIRECTORY
```

The wrapper reads only saved candidate/review bodies, runs pure DATA checks, 和 writes reports to the output directory. It must reproduce all 5,084 independent records, 2,673 author records 和 34 schema checks exactly. It never imports or executes Lean, a project helper, a controller, a native proof, or a model. Cloud execution of these exact functions passed; the local wrapper remains unexecuted while the host is offline.

The original failure belongs to Seventeenth. Both selected source-only suppliers remain pending. Current source controls, live ownership, native admission 和 original acquisition remain Root's separate responsibilities.
