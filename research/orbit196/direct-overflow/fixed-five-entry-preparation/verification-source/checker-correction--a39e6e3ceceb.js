{
  "schema": "P196_QUEUE5_AUTHOR_CHECKER_RECEIPT_SCHEMA_CORRECTION_V1",
  "finding": "OBSERVER_RECEIPT_FIELDS_ONLY",
  "original_checker": {
    "bytes": 17995,
    "sha256": "6aaebc727bb69305e815fc2b5b6c208cf7765c572c0e0d4c2c77054df72c9101",
    "git_blob": "0b4508ac4d3c1c1c3a09c418ec63a0d438751e58"
  },
  "original_result": {
    "bytes": 349826,
    "sha256": "7660d05880e9ab426a16ba238c77c69783665f4f2e2ae0f701db38589b3fe93d",
    "git_blob": "243712759baee1f422e35e60582ec8537ac48f80"
  },
  "selected_checker": {
    "bytes": 18168,
    "sha256": "5fb197c522fe43506158ad54f2861f4b98e24dc3666cbfb173185ab22d4cf997",
    "git_blob": "7e9873a419ff68dd0c04ba5e9d714082f3185431"
  },
  "selected_result": {
    "bytes": 349065,
    "sha256": "7bed6e94755c43ee468b4f5dc029859bada79a759ad30b3e04ade6ba921c2c12",
    "git_blob": "951d958d0ca5ed5b6521186ec2373b9f9347e45b"
  },
  "edits": [
    {
      "old": "samePin(done.report,E.report.pin)",
      "new": "samePin(done.result,E.report.pin)"
    },
    {
      "old": "done.automatic_retry===false",
      "new": "cons.automatic_reentry_allowed===false&&cons.module===m&&cons.source===row.source.git_blob&&done.actual_stages===4&&done.started_stages===4&&done.provider_executions===0&&done.not_run_stages.length===0"
    }
  ],
  "forward_inverse_exact": true,
  "initial_checks": {
    "checks": 2521,
    "passed": 2515,
    "failed": 6
  },
  "selected_checks": {
    "checks": 2521,
    "passed": 2521,
    "failed": 0
  },
  "candidate_source_plan_spec_or_evidence_changes": 0,
  "explanation": "The initial observer expected completion.report and completion.automatic_retry. The actual original singleton completion uses result, while the exclusive source-consumption receipt carries automatic_reentry_allowed. The selected observer reads those exact original fields and also checks their module/source and all-four-stage completion. Original native documents, source closure, builder, overlays, specs and graph remain byte-identical."
}
