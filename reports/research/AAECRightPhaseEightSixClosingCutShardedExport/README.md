# Q6 original evidence shard delivery

Status: source-only data-delivery proposal. No proof is executed by this workflow.

The original native run is 51777663125. Its completed successful data export is 51779671666 at e0f89edb65e25df295df0b2b4c42cd66ac6f7b4a. Two log reads returned Transport closed without bytes; a separately reported alternate GET returned unsupported-endpoint HTTP400. These observations do not establish the cause. The original exporter, proof artifact 和 failure receipts remain unchanged.

## Exact retained inputs

Each delivery job validates the original proof artifact 17845477079, 8,071,978 bytes, SHA256 b0db6f4fdb47dd04727b97c16bc97fb5736c28a54014c9ffe2943e22b122740a.

Each job also validates original export-record artifact 17846372634, 13,573 bytes, SHA256 35359d93cbbd30cfa4bed3781353c28e06337388ab5a603ce7a9b14fa68e85c8. It requires exactly the retained EXPORT_MANIFEST.json 和 EXPORT_CONFIG.json regular files. Their expected root layout follows the reviewed original upload paths; an unexpected layout fails closed.

The retained original config must have its exact previously reviewed hash. The complete original manifest must equal the manifest obtained from current validation of the same original bytes, using only its recorded original elapsed value. The recorded native proof, index, source, receipt, object, replay, external setup 和 39 input-copy validation rules stay unchanged. No missing manifest bytes are invented.

## Four serial logs

The workflow has four fixed matrix jobs, maximum parallelism one. Each job performs the complete validation, constructs the same exact original BEGIN/CHUNK/END JSON records, then emits only ordinals whose remainder modulo 4 equals its shard index. The original manifest bytes come from the retained original data artifact.

Each log contains SHARD_BEGIN, its assigned SHARD_FRAME records, then SHARD_END. Each frame carries its original compact JSON text 和 hash. Headers bind the common complete frame-sequence hash, original artifact identities, original manifest, current delivery input 和 current run. End records bind the exact local ordinal/hash sequence. Maximum emitted framed text is 5 MiB per job.

No raw artifact text is executed or interpreted as a workflow command. The read token remains private to fixed GET requests; signed-storage requests receive no Authorization header.

## Mandatory reassembly

The separately retained JavaScript checker requires four distinct logs for the actual reviewed delivery run. Missing shards, duplicate ordinals, wrong modulo assignments, corrupted JSON, incomplete file chunks, differing global streams or any original hash mismatch are rejected. The checker requires every original frame exactly once before returning any validated result.

The checker preserves raw logs. It strips only an optional leading Unicode BOM plus an exact GitHub timestamp for frame extraction; this handles the three observed BOM-prefixed lines in the separate Width5 transport. Source 和 artifact bytes remain unchanged.

Reassembly validates the complete original manifest, every selected original byte stream, original index, all required source/control copies, every console pin 和 the exact separate setup member. Native-command/replay/axiom acceptance remains an independent audit; transport completion itself grants no theorem acceptance.

## Explicit data resources

Per job: one CPU, 512 MiB address space, 120 CPU seconds, 300 controller wall seconds, ten outer job minutes. Existing ZIP, expansion, file, selected-raw 和 total encoded-data caps remain unchanged. Combined simultaneous downloads are 8,085,551 bytes 和 remain below the original ZIP cap; combined expansion is explicitly bounded.

This is an explicit four-job data campaign: maximum 480 aggregate CPU seconds, 1200 aggregate controller wall seconds, forty aggregate outer-job minutes, 32,342,204 total download bytes. Only one job runs at a time. It is not represented as a single original export invocation.

Permissions remain contents:read 和 actions:read. There are no compiler, checker, solver, repository-write, proof-cache or ref calls. Uploads retain only small original/delivery manifests, configs 和 shard receipts, not another proof artifact.

## Review 和 release

The original successful export candidate is the sole parent. This candidate adds a distinct branch-scoped workflow 和 report package, preserving the original four files. Exact root/peer source 和 input reviews plus fresh lifecycle checks precede activation. No proof job is started by this delivery.
