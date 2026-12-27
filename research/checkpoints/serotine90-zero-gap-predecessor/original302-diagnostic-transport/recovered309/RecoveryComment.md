## Original306 completed-job log recovery

Source: 8445c9ee93a6a9a60a0f672fe8fac4637aade881; run 52030181685; job 160874489354; attempt 1.
Classification: WHOLE_LOG_AND_ALL_SELECTED_RAW_BYTES_CONFIRMED.
Only complete Git readbacks below are published identities. Missing or rejected raw members remain explicit.

| Raw record | Git blob | Bytes |
|---|---|---:|
| original306-job.log | 2fc3cecd4ed384affc393bde37dbf9a969a089c5 | 15326177 |
| selected/artifact-bindings.json | 6c0e010da83e43829bddb3c77ab84ceabf062cb2 | 53332 |
| selected/child/evidence/stage-results/12-compile.json | 7c1405bd2b37fa8a28c7feedcb76333ee7642206 | 25131 |
| selected/child/evidence/stage-inputs/12-compile.json | ab399a972f3d0a6b15b1e2683b1255364ab46366 | 24730 |
| selected/child/evidence/stages/12-compile/started.json | c1464ba0e5ef15671e778af9f3d7b9045e4306f2 | 1443 |
| selected/child/evidence/stages/12-compile/process-result.json | 044d089fb826163b0fdfc3c2ff6c8d689b3bdf65 | 2465 |
| selected/child/evidence/stages/12-compile/stdout.bin | 4410212728abfd190555475c0a0c562f1ed1d74b | 1867 |
| selected/child/evidence/stages/12-compile/stderr.bin | e69de29bb2d1d6434b8b29ae775ad8c2e48c5391 | 0 |
| selected/logs/child.stdout.bin | ebce16edb38540a2ff4c7f31418f0844ae60c3ff | 17455 |
| selected/logs/child.stderr.bin | e69de29bb2d1d6434b8b29ae775ad8c2e48c5391 | 0 |
| summaries/ORIGINAL302_DIAGNOSTIC_CUSTODY-1.original.json | c9da2b66274ac5fb6293054366b9786bf00968db | 482 |
| metadata/attempt1-jobs.original.json | 56319853b0a1a188a3366e72d83796da2cefa641 | 2487 |
| recovery-result.json | a32bc730ce364762cc1a475e1e1cc658e869da83 | 20103 |

Actual captured summaries:
- ORIGINAL302_DIAGNOSTIC_FAILURE: absent from the received log; no cause is inferred.
- ORIGINAL302_DIAGNOSTIC_CUSTODY: {"current_request_counts":{"current_job_metadata_requests":1,"original302_archive_endpoint_requests":1,"original302_storage_transfers":1},"custody_errors":0,"files":224,"native_acceptance":false,"prior_connector_requests":1,"status":"COMPLETE_OUTPUT_INVENTORY","unverified":0,"whole_original302_verified":true}

Missing or not independently authenticated: none.
Prior Root log tools: two calls, zero delivered bytes; underlying provider attempts unknown.
This relay: one new direct job-log endpoint at most; no original302/306 archive request, native execution, acceptance, cancellation, or ref mutation.
