# ProfileOutputSupport: isolated hosted first compile

This is an inert source packet. No restoration, runtime probe, source installation, compiler, checker, proof replay, control, or native query has run from it.

## Exact scope

The existing reviewed first-compile harness is copied without modification. It accepts only P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileOutputSupport. Its first attempt retains 60 seconds, 8 GiB address-space limit, one Lean thread, stack 262144 KiB, 和 warningAsError=true. The original maximum allowed per-file cap remains 1200 seconds; this packet selects 60 seconds.

All 820 original protected paths are restored from 543 exact payloads. The original 79 accepted import pairs 和 their actual direct-import graph are checked before the new source is installed. Existing objects are copied from immutable Git blobs or three hash-pinned original artifacts; they are never reconstructed by compilation or proof replay. The canonical SDK 和 checker paths are hardlinks to the exact verified runtime export.

The unchanged tools-only runtime restorer performs three declared probes: lean --version, ldd lean, 和 ldd lean4checker. Those probes are not P196 proof invocations. Its original manifest, bundle, tool hashes, export status, 和 catalogue outcome remain checked.

## Prior local interruption

Session 13138 ran only the retained installation/preflight program. Installation completion remains UNKNOWN after executor disconnection. No Z compiler command was dispatched; compiler, checker, 和 replay-helper calls in that submitted program were zero. The original source text 和 offline observation are retained without inventing a host receipt.

The hosted installer has one exact change: stream SHA256 computation rather than reading entire files into memory. Its inverse restores the exact submitted preflight bytes. This change does not assign a cause to the disconnection.

The parent task explicitly authorizes this separately reviewed fresh hosted first compiler invocation without waiting for local reconnection. Any local continuation remains governed by the original UNKNOWN observation 和 must not run in parallel.

## Review 和 activation contract

Root independently reviews the complete packet before activation. The prepared commit contains workflow.yml.draft only. It creates no ref 和 no active workflow.

A single activation child of the independently reviewed commit must add:
- independent_hosted_review.json with status PASS_PROFILE_OUTPUT_SUPPORT_HOSTED_FIRST_COMPILE_PACKET.
- dispatch.json with schema p196-profile-output-support-hosted-first-compile-dispatch-v1 和 mode FIRST_NEW_TARGET_COMPILE_ONLY.
- The byte-identical workflow draft at .github/workflows/research-41ada-profile-output-support-first-compile.yml.

The review must contain reviewed_commit, module, accepted_dependencies=79, protected_paths=820, old_import_compiles=0, old_proof_replays=0, 和 these exact identity fields: plan_sha256, coordinator_sha256, source_manifest_sha256, restorer_sha256, installer_sha256, requirements_sha256, harness_sha256, execution_inputs_sha256, workflow_sha256. The dispatch repeats those identity fields, sets expected_parent to reviewed_commit, 和 binds independent_review_sha256.

Only the owned branch research/41ada-profile-output-support-first-compile, push event, run attempt 1, exact source parent, 和 exact workflow/run metadata are accepted. Root owns fresh-ref/source-run checks 和 activation. The coordinator also refuses another listed run for the same source/workflow.

## Execution 和 retention

A fresh isolated workspace is mandatory. A pre-existing target, object, attempt directory, restoration marker, or checkout execution-evidence directory refuses repetition. The original compile harness is invoked once only after actual byte restoration 和 installation receipts pass. A harness process exit code alone never establishes success: the coordinator checks its genuine strict compile receipt, original started record, snapshot, log, object magic/size/hash, exact mirrors, full old protection map, 和 additive 80-module closure.

The workflow always retains the immutable sources, current dispatch/review, restoration receipts, original compile staging, logs, all attempt histories, 和 any genuine new object. SDK 和 downloaded archive caches are excluded from the result artifact; their exact restoration descriptors remain retained. Failures remain incomplete 和 require explicit review, with no automatic retry.

Success is COMPILED_ONLY_OFFICIAL_PENDING. Official replay, eight fresh imported endpoint audits, 和 full kernel acceptance are not claimed. P196 remains unresolved.

## Preservation

All source files 和 locator metadata are published as immutable Git objects while the user executor is offline. A new Library archive cannot be created locally in that state; Library retention is pending an available file-upload environment. The prior reviewed Z packet remains Library-backed as libfile_793fdf10acec8191a686342356398adc v0.
