# Original A6 / Gate12 archive recovery

This application recovers original historical data. It does not run Lean, a compiler, a checker, replay, or an acceptance update.

## Frozen scope

- Parent: checkpoint73, commit d280d00bd8b63d977c973f73c8172d7e96a54374.
- Historical dependency graph: 136 pairs. Six pairs already have exact exporter04 mappings and are excluded from new binary reads.
- Recovery targets: 130 pairs, comprising 62 from A6 and 68 from Gate12.
- Required identities: all130 source and object SHA256 values, all known byte counts, and all source Git blob IDs.
- Eighty-one trace hashes and sizes are already bound and are required. Forty-nine object sizes remain unknown until measured from the verified original bytes. Additional traces for those49 records are optional observations from the original container, without a prior individual trace-hash claim.
- This package produces no new mathematical acceptance. The four pending mathematical modules in the graph are excluded.

## Original containers

A6 artifact17788453198 must match ZIP SHA256 a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1.
Gate12 artifact17762999876 must match ZIP SHA256 7a4f181c6a09a9ed85e2eecf01e6228ba2dd82fcf4e1f3ad2acc716e65188ac7.

The complete ZIP fingerprint is verified before opening its directory. The directory is recorded before member selection. A required member must have its exact canonical name or one unique full-module path suffix. Missing, nested, unsafe, duplicate or ambiguous layouts remain explicit blockers. No flat ZIP layout has been observed during preparation.

The downloader uses the fixed repository/artifact API endpoints and the workflow's GitHub token. It accepts only the documented302 from the artifact endpoint, validates the HTTPS storage origin, and sends a separate unauthenticated storage request. It forwards no Authorization header to storage, performs no retry or credential fallback, and publishes only bounded redacted diagnostics. It never publishes signed storage URLs.

## Portable output

Each validated original member is compressed as a fresh zlib transport and split into bounded complete JSON documents. The original uncompressed bytes, SHA256, measured size, computed Git blob ID, original ZIP identity and member name are retained in a descriptor. Fresh transport compression is explicitly distinct from the archive's original compression.

Read RECOVERY_INDEX.json, then the referenced descriptors and their numbered parts. Parse every part as a separate JSON document; concatenate only decoded compressed slices. Verify every slice identity, the complete compressed stream, and the exact inflated member size/SHA256/Git ID. Preserve the optional-trace qualification.

Raw ZIP files remain read-only in the temporary incoming directory during the job. They are not copied into the repository's report directory; the retained original artifacts and the recovery receipts identify those containers. The reports contain validated portable member bytes and inventories.

## Review and execution boundary

All source and data preparation is uninvoked. The author checked immutable metadata and the complete reader text; no native syntax/runtime/AST test or archive decode occurred. Root owns independent review and sole activation. Original proof workflows are unchanged, and their attempts are never rerun.

The workflow has one data-only job. Download and recovery each run at most once. Recovery may preserve a valid partial archive result after a download failure, while the job still fails and the receipt remains incomplete. Report upload and Git publication use the same nonempty report path. Report-only commits cannot match the workflow's application/workflow path filter.
