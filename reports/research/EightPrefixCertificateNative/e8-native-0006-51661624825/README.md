# Native6 original result: six passed targets, final conditional leaf rejected

GitHub run [51661624825, attempt1](https://github.com/taco-jpg/p196-algorithm/actions/runs/51661624825) finished with a failed whole-job status. Its original gate receipts establish a six-target passed prefix: five proof modules with twelve public endpoints, plus one definition-only literal module with zero endpoints. The seventh target failed strict compilation; it has no accepted object, official replay, or imported endpoint audit.

The original failed master is preserved unchanged. This publication does not convert the whole batch into a success. Original243 source/object inputs were reused without recompilation or replay. The P196 conjecture, complete source-domain checks, 和 HeadRigid7 remain outside this result.

## Exact source 和 workflow identities

| Identity | Value |
|---|---|
| Workflow publication commit | `eb084e9d2867fa461635aca2602f88f665ec5a23` |
| Actual native run ID | `e8-native-0006-51661624825` |
| Actual job ID | `159692017499` |
| Frozen proof source commit | `7ead1da10229488343804ec8431b1a69921286b9` |
| Frozen proof source tree | `a6be2cff24f184d4ab94ef06603ac8301cbf1e5b` |
| Source-plan SHA256 | `68ba3848a9cbcfa9e283304412a29e829848593d038aa76aa5bc8c4f56bed966` |
| Unchanged native controller | `b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5` |
| Original failed master SHA256 | `1a75878f9175fed9381bbeafd1b77225c36e52b4e168ab0c8bf50640c0c6d8d2` |
| Original692-entry gate manifest SHA256 | `262ba858fd9bfd00f75420b32fc4ae741e351dcdd541fbbcf7524a2fab34f411` |

The source freeze differs from the public report commit. The exact original source bundle is retained in `result_packet/native_source/native_source.bundle`; its sole prerequisite is the public source commit `d788998ed6ac44d7ec5c3549ab48990e47ec417d`.

## Actual stage outcomes

Seconds below are original wall times. Detailed CPU usage, argv, resource limits, source/object hashes 和 logs remain in each original target receipt. `max_child_rss_so_far_kib` is cumulative child-process evidence 和 must not be presented as an isolated per-target memory peak.

| Target | Status | Strict build | Same-object replay | Imported audit | Accepted endpoints |
|---|---|---:|---:|---:|---:|
| D2 retained full-range assembly | passed | 0.519464 | 0.268522 | 0.269307 | 2 |
| D2 source [2496,2752) | passed | 3.875065 | 3.674770 | 0.267321 | 1 |
| D2 source [11008,11264) | passed | 4.176666 | 4.026046 | 0.268685 | 1 |
| Original Depth3 literal | passed | 164.135182 | 0.518743 | 0.217217 | 0 |
| Depth3 retained tree | passed | 612.553150 | 0.369547 | 0.367792 | 5 |
| Split Depth3 production | passed | 0.367791 | 0.269411 | 0.318893 | 3 |
| Conditional Depth3 source [0,64) | failed | 0.318959 | Not run | Not run | 0 |

Every passed target has exit0 at all three stages. Both 256-index source samples use the unchanged source predicate 和 original certified rank. The retained assembly imports the previously checked interval leaves; it does not evaluate those finite predicates again. The original Depth3 literal has no theorem credit.

The final diagnostic is retained verbatim in [strict-build-6.log](gate/strict-build-6.log):

```text
error: expected type must not contain free variables
  rangeCheck (sourceCheck3 hI) 0 64 = true
Use the '+revert' option to automatically cleanup and revert free variables.
```

The diagnostic concerns a free proof parameter in the attempted finite check. It is not a computed false predicate. The failed error-recovery axiom listing contains `sorryAx`, which the strict gate rejected. No repaired source or later attempt is included in this result.

## Original evidence 和 independent review

- [Original failed execution master](gate/execution.json), [complete original gate manifest](gate/artifact_files.json), [source plan](gate/source_pins.json), 和 [native context](gate/native_context.json).
- All seven original target receipts, nineteen original stage receipts/logs, six imported-audit sources, 和 all seven exact target source files are retained under `gate/`.
- [Complete receipt audit](recovery/RECOVERY_AUDIT.json), SHA256 `07d293d3ff1a3d71f03b729e03e81c82a3c65c2071534815499f6c9dbf0210e6`, checks the passed prefix 和 explicitly rejects the last leaf.
- [Independent compact review](reviews/periodic_gluing_actual_result_compact_review.json), SHA256 `61e0174406460c9e252dfec7c7f84728f95d23eeabd8a6b02a7618a8c31512f9`, preserves the completed second audit. It has its own identity 和 does not claim to be the lost earlier30085-byte review.
- [Actual GitHub job log](recovery/github_job.log), [terminal job metadata](recovery/github_job_terminal.json), [artifact metadata](recovery/github_artifacts.json), 和 [actual upload receipt](recovery/ACTUAL_UPLOAD.json).
- The wrapper's original runtime/source restoration receipts, invocation records, first-attempt guard 和 controls are retained under `receipts/` 和 `evidence/`.

The original GitHub artifact17799661694 is66899296 bytes with SHA256 `ceec15db1aaac46cf5e421ad55fcfd86e435a8d4aedc8955995979942afd06f7`. The small upload-receipt artifact17800300411 is378 bytes with SHA256 `131fbf83a4e84952b23517f36da9deac0959b781affa531c926025d1ba150779`.

## Exact original native packet transport

The original packer completed successfully after the target failure. Its unchanged native packet is13395725 bytes with SHA256 `6737c5de7559d955bf34533b041eac8af466317f1230375dd491b1d0ce59a5ba`. Publication does not repackage this ZIP. Four opaque parts preserve its exact bytes:

- [Part manifest](result_packet/native_result.parts/PARTS.json), SHA256 `61ce1d13c1540d1deea92af5e55194eb1be7185788e0b7db8f29e92dff4b9998`.
- Concatenate `native_result.zip.part000`, `part001`, `part002`, `part003` in that order into a fresh `result_packet/native_result.zip`.
- Require exactly13395725 bytes 和 the complete SHA256 above before opening the ZIP or invoking the original intake helper.
- [Original transport metadata](result_packet/transport_artifact.json), [original packer receipt](result_packet/PACKER_RECEIPT.json), 和 [original packet member inventory](result_packet/PACKET_FILES.json) remain unchanged.

The first whole-blob publication attempt did not create the expected Git object; its subsequent404 check 和 unknown cause are retained in [the failure record](recovery/PACKET_BLOB_UPLOAD_FAILURE.json). This transport failure did not modify the archive or any proof receipt. The source bundle 和 source-delta ZIP are also retained directly under `result_packet/native_source/`.

## Host reset 和 metadata continuity

The original artifact was downloaded 和 audited before a native-host reset. It was later restored from the same GitHub artifact IDs, with both complete ZIP hashes unchanged. All808 original artifact files were extracted with their sizes, CRCs 和 hashes checked. The fresh restoration record is [separately identified](recovery/ORIGINAL_OUTPUT_FILES.host_restore_02.json); the first local recovery receipt is not synthesized.

The complete07d293 audit was deterministically recovered from original receipts 和 its retained schema, 和 was written only after its original17447-byte size 和 exact prior SHA256 matched. [The review recovery record](recovery/REVIEW_RECOVERY.host_restore_02.json) states this explicitly. No proof or intake was rerun to recover that review file.

The first metadata-only 249-input intake completed before the host reset, but its original receipt bytes were not retained. [Historical pins](historical_native249_metadata_pins.json) preserve that distinction. A fresh root-owned metadata recovery completed with exit0 after the reset. Its [source plan](accepted249_host_recovered/source_pins.json) 和 [249-module map](accepted249_host_recovered/modules.json) match the exact prior809a9086 和 f03ba865 bytes. Its [new actual receipt](accepted249_host_recovered/intake_receipt.json), SHA256 `ca8b1e483053af7c1e57e0ca724dd1bcd0a0305def4a884619bee6a57eb5a9f2` (127588 bytes), has a separate identity from the lost historical38562 receipt. The [recovery plan](accepted249_host_recovered/intake249_recovery_plan.json) records the metadata-only action; no accepted proof was repeated.

The substantive acceptance/failure coordination is [Issue481 comment8045931621](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045931621). This report adds no canonical main integration, theorem reproof, graph query, or workflow rerun.
