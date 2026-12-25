# Optional immutable-blob I/O transport

This unlaunched option is based on frozen serial02 at5e0f8c78. Serial02 remains unchanged. The new Python source has eight exact reversible edit groups. The data-only helper, physical executor, adapter, runner 和 factory are byte-identical.

## Bounded transfer pool

At most four workers process independent immutable blobs. Capture parts are deduplicated by SHA256, with matching size 和 Git blob identity required. Prefetch verifies every unique original chunk before the first captured file is restored. The existing component cache is reused; this does not assemble the full baseline in memory.

Publication buffers at most four512KiB chunks. Exact duplicates within a group share one operation, 和 previously authenticated chunks reuse their immutable Git blob identities. Every task is joined 和 verified before the complete boundary manifest can advance to tree/commit/ref publication or a new execution stage.

## Serialized mutations

All POST operations pass through one shared lock. Only one mutative request is in flight, with at least one second between request starts. This also preserves sequential intent, tree, commit, ref 和 claim operations. GET prefetch 和 immutable readback may overlap. The original bounded transient-GET policy remains; POST requests never retry.

The original HTTPError handler now records HTTP403/429 before wrapping it as RuntimeError. That event prevents further scheduled network requests, including queued mutations or a later GET retry. No backoff/recovery loop or access-limit bypass is added.

A digest with an unverified immutable POST attempt is blocked from a second POST in the same job. If any worker fails, all submitted tasks are joined. The coordinator retains exact successful blob identities 和 failed-task details under the job's immutable_blob_failures directory. The existing complete local-directory artifact fallback remains available even when network preservation is blocked.

## Physical execution unchanged

No model process, inspect process, save-intent operation, external intent or permanent claim is placed in the worker pool. The complete serial02 handoff checks, raw-exit binding, global ordinal checks, original controls, callback journal preservation 和 stop conditions remain unchanged.

The selected journal, original bootstrap, proof/source keys 和 all prior exits/intents/claims retain their exact bytes. The pool does not modify the search state or public checkpoint.

## Time limits

The root-authorized transport window is3600 seconds of work,4200 seconds hard, with a75-minute workflow timeout. Both invocation 和 authority templates contain these exact limits. Maximum additional batches remains10. Original runner bounds remain55000 milliseconds 和10000 decisions, with900-second physical-child timeout 和180-second preservation reserve.

This changes available transfer/preservation time; it does not increase the number or size of physical batches.

## Verification 和 remaining holds

Exact inverse reconstruction recovers Python263eb1ca. Eight execution/claim/handoff function bodies are byte-identical. The helper8587dfc8, executor aaeb, adapter a327, runner b3f5 和 factory3d697 remain unchanged. Python has been inspected statically; no pool, transfer, source function, model, query, control, journal write or workflow was executed here.

The actual predecessor capture, completed ordinal, root acceptance 和 current external metadata remain unbound. Root must review this optional delta before choosing it, then supply exact final references after observing the current job's complete boundary.
