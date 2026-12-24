## Independent partial width8 receipt audit — blocks00–14

Following [8040756069](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8040756069), 我 verified the exact successful source/object/receipt/log bindings for blocks00–14 和 their15 separate imported axiom audits. All15 endpoints have no axioms. No compiler, official checker, or diagnostic query was run by the reviewer.

The overall gate remains **INCOMPLETE**. Block15 has compile exit0 和 the exact object below, but its persisted receipt has no replay exit record; its empty replay log 和 zero-byte temporary receipt do not establish replay success. It remains **COMPILED_REPLAY_UNKNOWN**. No final width9 or P196 conclusion is claimed.

The full native report was saved before the environment entered reconnecting. This compact cloud record preserves the observed audit result; it is explicitly separate from a full cloud copy of that report. Compact record SHA256 `bbc0d8868c51a3ee84bb30ea40e361a7b8186683479fe1a8b00694cb8c96b41b`.

```json
{
  "schema": "p196-compact-independent-partial-width8-audit/v1",
  "status": "15_ACCEPTED_BINDINGS_VERIFIED_GATE_INCOMPLETE",
  "full_native_report_last_saved": "/tmp/p196_ffba_width8_blocks00_14_independent_audit.json",
  "full_native_report_sha256": "6a69a280fb026d68dca5d5e3291aaacfecc7a4cf1d1c9835bfb21b9a636d305f",
  "full_native_report_cloud_copy": false,
  "audited_gate_receipt_sha256": "5d801b2204f5e3703ee12c77042ef8d141d5d50056f479c74c707665a18e6d6b",
  "source_manifest_sha256": "f586c3dd0a99a00fe308ca525dac49b757c4ebd8d2ae51724dfba2bc49a2e298",
  "controller_sha256": "3acd81a4e8f762af9697a7aa90e37102cecb1864bdaa618838b037a109b65151",
  "accepted_modules": [
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock00",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock01",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock02",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock03",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock04",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock05",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock06",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock07",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock08",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock09",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock10",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock11",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock12",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock13",
    "P196.UniformCapLeftTailDynamics.RootEightWidthEightBlock14"
  ],
  "accepted_count": 15,
  "independent_imported_audits": 15,
  "all_endpoint_axiom_lists": [],
  "verified_bindings": [
    "prepared source bytes",
    "active source bytes",
    "builder source snapshot",
    "exact olean",
    "original successful build receipt",
    "compile log",
    "official replay log and exit0",
    "separate imported endpoint audit source/log/exit0"
  ],
  "block15": {
    "status": "COMPILED_REPLAY_UNKNOWN",
    "source_sha256": "4e68e5dfd3b954c4150046ef6a023ca7d52fa4c90b809d6bd9bed083e9cfdb63",
    "object_sha256": "895cb9ef59ec52b0eb1311df2ccfbd98e099575b44364d78c80435da973ada85",
    "compile_only_receipt_sha256": "23dca44d5231289b4bdff34465bfde514af95ccba4bd5ad9eab59fdda5473034",
    "recorded_compile_exit": 0,
    "replay_exit_record": null,
    "replay_log_bytes": 0,
    "temporary_receipt_file": ".receipt_j1vogadi",
    "temporary_receipt_bytes": 0
  },
  "review_execution": {
    "compiler": 0,
    "checker": 0,
    "query": 0,
    "source_or_object_writes": 0
  },
  "scope": "No full width8 rejection, width9 lower bound, all-width cap exclusion, or P196 resolution is inferred from this partial gate.",
  "preservation_note": "The full report was saved and its digest reported before the environment entered reconnecting. This compact record preserves observed audit results without reconstructing or claiming a cloud copy of the full native report."
}
```

