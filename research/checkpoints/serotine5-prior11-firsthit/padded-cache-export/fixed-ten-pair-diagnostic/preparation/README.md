# Fixed ten-pair diagnostic

This is a source-only preparation packet for manager83 contract5296. It has not restored a cache, invoked the diagnostic, or established new proof acceptance.

## Exact scope and existing provenance

The sole restore key is the retained main60f key ending in `60f846f71b8d872c2ae59fbd8968ee9ae3860442-51680675507-1`. There is no prefix fallback or cache-save step. The ten non-Foundation names and twenty physical paths come from the preserved run51685936996 restoration estimate. The supplied Foundation context is retained; its cache pair is not visited.

The historical exporter remains the exact 18,631-byte source with SHA256 `c2f25ad5c19de87ddf57a67462c929fc0fbaa6ffdfbb8ac1e7954743433bed48`. The new producer loads those hashed bytes under a non-main name and calls its existing pure `check_packet` once. The old copier's `main` is never called. Historical source/report/import/parser/toolchain checks are reused intact.

## Physical observations

Each fixed cache path is opened read-only without following symlinks. The producer requires a regular file, bounds each read and aggregate bytes, records before/after stat identities, and checks the opened file and ancestor path identities. Both ledger observations are read-only. Before bytes are preserved unchanged; differing after bytes get a separate member. Equal after bytes reference the same preserved before member. No ledger or cache content is written.

A key is calculated only with both real, stable files:
`SHA256(UTF8("leanprover/lean4:v4.19.0") || object || trace)`.
The expected value is the unchanged original passed92af report key. Missing trace means `MISSING_TRACE` and a null observed key. No empty/synthetic trace or object-only key is substituted.

Matching pairs are retained under `matching_pairs/` as raw diagnostic evidence. An absent module entry is labeled `MATCH_WITH_PRESENT_TRACE_LEDGER_ABSENT`; an absent or unparsable ledger file is distinct. Nonmatching/missing pairs preserve per-file observations without raw payload copies. The reader can independently rehash retained pairs; nonretained hashes remain authenticated producer reports.

## Observation completion is not acceptance

`DIAGNOSTIC_COMPLETE_OBSERVATIONS_ONLY` means the fixed observations completed consistently, even if zero pairs match. All results retain `accepted_transport=false`, `accepted_modules={}`, and `new_proof_acceptance=false`. Proof/compiler/checker counts are zero. The old failed-copy result remains byte-identical with status `COPY_NOT_ACCEPTED`.

The workflow uses the existing finite researcher5 route and concurrency group. It records source commit/run/attempt/restore outputs/input hash. Its finalizer does not rewrite `result.json`; it validates the finite output index and adds a separate workflow outcome. Any later decision about historical pair reuse is outside this packet.

## Preparation and ownership

Historical baseline: `1c7a26b26ccc74d43808bc759a1a06ec1cf6dfd1`. The same historical paths persist in root checkpoint `a73bb658c411a63726edd0d7c3a55c07a873d2ad`. Root selects publication/activation; the formalizer reviews controls and manager83 reviews this implementation contract. This lane performs source syntax checks only. The environment agent owns the separate original-artifact reader. No mathematical source or pending native gate is changed.
