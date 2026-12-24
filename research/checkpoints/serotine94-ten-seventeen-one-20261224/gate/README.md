# R94 canonical core gate — prepared, unexecuted

This packet activates only `P196.Direct196Nongrowth.TenSeventeenOneInverse` with the four `Direct196TenSeventeenOne` endpoints. The source remains the 10186-byte corrected Git blob `7a32f00da8774e77539fa0ea7e6ee086116e1f2c`; SHA256 `5c5ad5d13ce5fe0f354380eb80c6b1ca73ebbd8b0492a31a27e8e6d2c9bb74b6`.

The comparison base is `20deb2832d44e1b60cbcd7b2d1f1fcb84b1c1a8d`. Its checkpoint variants remain inactive. The only Lean-tree changes are the core module 和 `registry.d/Direct196TenSeventeenOneInverse.json`.

## Accepted import carrier

`accepted_pair.tar.gz` reuses existing Git blob `1f70556031ef5f7113c9a85e8c8b6829f9af1c4f`, 5577941 bytes, SHA256 `2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8`.

Original carrier:
`37e939127d4b814595dfe62a9826050ade0133ec:research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz`.

The controller selects exactly eight source/cache files for each of:
- `P196.Foundations.LychrelDigitSums`;
- `P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction`.

It also binds the actual R92 build/replay/imported-audit receipts 和 logs. It does not extract R92's mathematical target or its target-only replay ledger. Foundation's acceptance key is `24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7`. Prefix's recovered key is exactly the original `f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9`.

`original-accepted-report.json` reuses Git blob `fe957dc781a172e73ced728f21e2f10a62d5a337`, 4009636 bytes, SHA256 `8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d`. Its original source snapshot is `92af573a93dc23479019fd189ca711318fb086a1`.

R92's mathematical gate passed. Its later publication metadata check failed separately. This packet does not rerun R92 mathematics or repair that metadata.

## Execution protocol

1. Bind the exact manifest, source, registry, controller, audit, accepted archive 和 original report.
2. Require the two-module source closure; compare all canonical verifier/toolchain/Lake policy files to the immutable base.
3. Restore only the selected accepted cache bytes.
4. Install the SHA256-pinned official Lean 4.19 release; build the official checker at `e11f65c651edd58d68ba260015d2bfde5102cd7f`.
5. Run `lake --no-build build <Foundation> <Prefix>`. A stale cache exits before a dependency build; any nonzero exit blocks the canonical run.
6. Run the unchanged `python3 tools/verify.py --changed <base> --report-json <path>` exactly once. Require one selected build module, one fresh official replay, one audited project, all four endpoint reports, no full-check reasons, no incomplete replay, 和 allowed axioms only.
7. Compare the actual object/trace key with the canonical accepted key, then compile the imported explicit-type audit. It contains four typed theorem uses 和 three imported-definition availability examples. It registers no additional theorem endpoints.
8. Recheck all dependency bytes 和 the same target key, then write `acceptance.json`.

The canonical verifier retains its existing build flags. The imported explicit-type audit uses `-j1 -s65536 -DwarningAsError=true -DautoImplicit=false -DElab.async=false`. The target source already sets `Elab.async false`. Native stages inherit one CPU affinity, `LEAN_NUM_THREADS=1`, an 8 GiB address-space limit, a 64 MiB stack, 和 a 1200-second wall/CPU bound.

Logs are written during execution; failure collection preserves actual source, object, trace, audit, receipts, runtime identity, controller inputs 和 official checker identity/build receipts. Success requires both mathematical acceptance 和 the final accepted-import identity check. The finite job grants repository contents-write permission for manifest-pinned evidence publication. Its publication step uses the GitHub Git-data API only on the same finite branch, requires the remote tip to equal the original workflow source commit, 和 requests a non-forced update. The commit changes only this run’s evidence directory outside `gate/`. An explicit workflow path filter 和 `[skip ci]` prevent an evidence-only commit from starting another proof run. Main is never a publication destination.

## Status 和 publication boundary

Prepared source is not a proof receipt. This packet has not run, 和 its controller has not been executed in the unavailable local environment. Independent review precedes any finite CI ref update. No workflow was launched while preparing these immutable blobs.

A successful mathematical receipt survives a later metadata-only failure. Fixing such metadata must reuse the saved mathematical objects 和 acceptance report; it does not require another mathematical run. P196 remains unresolved by the four local inverse statements.

## Durable evidence publication

`persist.py` runs after collection 和 outcome recording, including when mathematical verification failed. It publishes a complete actual-evidence archive, directly readable JSON/log/type-audit receipts, 和 the exact gate controls under `research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence/run-<id>-<attempt>/`. `PUBLICATION.json` records the archive’s immutable blob identity, bytes, SHA256, readable-file identities, original source commit, 和 the actual mathematical acceptance or explicit incomplete status. It performs no mathematical computation, dependency rebuild, or replay.

The archive’s single-blob identity or ordered chunk identities are logged before further API operations. If the finite ref advances, publication rejects the ref update; any already-created immutable archive or evidence commit stays recoverable from the logged identities. A later publication/metadata failure does not erase the mathematical receipt or authorize another proof run. The original packet passed independent source/JSON review; this persistence delta receives a separate review before activation.

## Actual first attempt 和 transport repair

Run `51663214478`, candidate `ad42eb5786f2c09b4d6bf42c0837de0ce4b64a5c`, passed the accepted-dependency no-build guard but failed the new core Lean build at lines 78, 125, 182, 和 184. The four statements are unchanged in the corrected source. The initial publisher received HTTP 422 on its first archive POST; an evidence commit was not created.

The original ZIP remains Actions artifact `17800045547`, 54556130 bytes, SHA256 `5f64e2092d07ce3c1b52765efe8c362bcc0bf10262dfd8450afb6a6fd9caf64e`. Its ZIP bytes are **not claimed as Git-preserved**. Full raw job log blob `c603467701b4957c31e6a9c8038c7179fce4053f` 和 failure metadata are preserved in ancestry commit `9c69264e1b9aa6f67dba90468f246e26965cafd6`, the parent for this corrected candidate. Canonical comparison base remains `20deb2832d44e1b60cbcd7b2d1f1fcb84b1c1a8d`.

Collection omits only the duplicate official checker executable from the evidence copy. `tooling-byte-omission.json` records its actual byte count/hash when available, the pinned source commit, 和 the identity/build receipts retained. All actual mathematical sources, objects, traces, logs, 和 receipts remain collected. This change does not reconstruct or replay a dependency.

Transport bounds each individual Git blob to 8 MiB. Larger archives or readable files are split into ordered 4 MiB raw-byte parts with a `.parts.json` descriptor recording part paths, offsets, sizes, blob identities, SHA256 values, 和 the complete reconstructed-file size/hash. `PUBLICATION.json` identifies single-blob versus chunked storage. HTTP failures retain at most 4096 response-body bytes, with the token redacted if present; headers are not logged. Failed-proof recovery performs no proof execution.
