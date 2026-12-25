# Boundary original-byte chunk recovery

This is an inactive preparation for the same original successful native run 51844442989, attempt 1, job 160282493031, head 043c5f4ed16ac4cdb6ff27e296ab05565c4f4b73. Its original evidence artifact is 17871995210, exactly 54,681,896 bytes, SHA-256 3dbf76a7b9157f057285e9c486e01f1d5e3929faff9472699343da69306394fa.

## Observed history

The exact saved receipt from original archival run 51846648827 records one complete original ZIP acquisition and digest verification. Its first whole-ZIP Git blob POST then failed with API_HTTP_422 in preserve-original-archive. The recorded blob inventory is empty and carrier_commit is null. The independent DATA-only inspection is pinned at c2620f86bd6f683e1f53fbaab97c2730cdcf3aef; its small failure wrapper contains no original ZIP.

This preparation therefore requests one bounded recovery acquisition: prior 1, current 1, cumulative 2. It is not a first acquisition. No original artifact, original job log, Lean command, checker, replay, or native evidence validator was invoked during preparation.

## Storage and retained bytes

The complete original ZIP is divided consecutively into 27 original-byte chunks of at most 2,097,152 bytes. Chunks 0–25 are full-sized; chunk 26 is 155,944 bytes. Their offsets exactly cover [0,54681896). Each stored chunk has its actual byte size, SHA-256 and Git blob identity. The actual stored CHUNKS.json has a separately authenticated file descriptor.

The whole original ZIP Git identity is computed from the original ZIP serialization and explicitly marked COMPUTED_ONLY. original_zip_git_blob and original_zip_path are null, with status ABSENT. The carrier contains no original-artifact.zip. FILE_MANIFEST.json lists only actually stored blobs. Map-file bytes and hashes never substitute for ZIP bytes and hashes.

The original member loop remains byte-identical: every original ZIP member is checked for allowed path, type, compression, size and CRC; every original manifest pin and run identity is verified; all original members are preserved. Native acceptance is not reassessed by this transport.

The failure upload now includes the local original.zip. Such bytes count as a complete original ZIP only when the same run's receipt records successful full size and digest verification; a partially acquired local file must remain explicitly partial.

## Preserved controls

There are nine exact controller substitutions and one workflow insertion relative to the actual failed exporter. The hook, download_once, original_metadata, API allowlist, signed redirect handling, credential stripping, complete member validation, single-parent activation guard and expected-head nonforce publication are unchanged. All 32 callable spans are inventoried: 26 remain byte-identical; the six changed spans implement request/version/provenance handling, chunk-only archive preservation, corresponding inventory fields and added negative request fixtures.

The existing 64 MiB archive/member, 256 MiB expanded total, 255 ZIP-member, 296 carrier-file, 16 MiB API-response, 2 MiB chunk, 1,200-second copier and 30-minute workflow limits remain unchanged. Even the maximum permitted member count yields at most 295 carrier files.

## Inactive status and verification

REQUEST.json is UNFROZEN, with actual controller/hook/workflow identities but null root_control_review and expected_activation_parent_sha. The executable archival workflow is absent at the paired snapshot. Root retains review, exact two-path activation and publication ownership.

The published JavaScript verifier executed 128 source and identity checks. It checked the complete forward/inverse delta, fixed original/provenance identities, chunk geometry, controls and protected methods. No local Python runtime is available; Python parsing and the existing self-test remain workflow gates, not claimed executed checks. An initial static scanner incorrectly included the enclosing self-test tail in its nested regular helper; HARNESS_CORRECTION.json records the exact harness correction. Production code did not change for that correction.

The old root review, original CONTROL_DELTA and original READBACK_RECEIPT at the transport root remain immutable historical evidence. Current review is pending. The separate pending native-consumer adapter and independent original-byte intake must recognize the versioned chunk storage; no current original custody descriptor is fabricated.
