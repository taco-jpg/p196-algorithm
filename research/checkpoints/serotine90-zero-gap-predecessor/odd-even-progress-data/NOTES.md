{
  "schema": "serotine90-original-odd-even-progress-data-author-notes-v2",
  "status": "COMPLETE_INACTIVE_DATA_ONLY_PACKET_NOT_EXECUTED",
  "purpose": "Inspect the original persisted report, current verifier log, fresh source bytes, fresh target product inventory and complete Odd .ilean without executing Lean, Lake, a verifier, a replay, or archive content.",
  "original": {
    "candidate": "ee56f3b483df05f734cffd112b6d62ce54cb5788",
    "run_id": 51776768308,
    "job_id": 160066622656,
    "artifact": {
      "id": 17845940270,
      "name": "serotine90-odd-even-ancestry-exclusions-evidence-51776768308-1",
      "bytes": 62476741,
      "sha256": "8dfde935ccf42568a8ef2a9858559b9b42e81fe0950df1a13519e11fa572a048"
    },
    "evidence": "fb492de7d22f3df475745ff398c83250526a50ce",
    "independent_failure_reviews": [
      "4e23c8db167854600d3b1120ad19be953f496496",
      "46004ebd42639dca264adff602bcd4ebe3708976"
    ]
  },
  "files": {
    "driver": {
      "sha": "a73dea7d83742e58b1478b0d53b8629c57478523",
      "bytes": 17105,
      "exact_readback": true
    },
    "manifest": {
      "sha": "c5242c0be46920853542341cead89e78dc4d65a5",
      "bytes": 5266,
      "exact_readback": true
    },
    "workflow": {
      "sha": "37a1218c5d6d036e2c3db9ccd5dba69789321fcc",
      "bytes": 6301,
      "exact_readback": true
    }
  },
  "activation": {
    "base_commit": null,
    "root_owned_candidate_only": true,
    "available_clean_checkpoint": "bfee1413fc15e39b2f01cdff4b52dda80bd50337",
    "required_final_change": "Bind only diagnostic-inputs.json base_commit to the reviewed clean direct parent. Preserve this guarded original."
  },
  "transport": {
    "metadata_first": true,
    "original_zip_download_commands": 1,
    "original_zip_sha256_checked_before_parsing": true,
    "safe_member_catalog_before_selected_reads": true,
    "zip_extraction": false,
    "zip_reexport": false,
    "archive_file_count": 658,
    "bound_payload_count": 657,
    "expected_missing_count": 14
  },
  "scope": {
    "selected_original_inputs": [
      "artifact-bindings.json",
      "serotine90-odd-even-ancestry-exclusions-verification.json",
      "serotine90-odd-even-ancestry-exclusions-verification.log",
      "serotine90-odd-even-ancestry-exclusions-intake.json",
      "lean/.lake/kernel-replay-ok.json",
      "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenTenEighteenAncestryExclusion.lean",
      "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenOneNineAncestryExclusion.lean",
      "Any actually present products of those two fresh modules, currently only the original Odd .ilean."
    ],
    "output": "A fresh RUNNER_TEMP directory containing inspection.json and byte-identical selected original members; no accepted import products are selected.",
    "untouched": [
      "Canonical verification/parser scripts",
      "Every lean/ checkout path",
      "Original failed report/source/product bytes",
      "Genuine original 3166-byte live ledger"
    ],
    "commands": "The workflow uses read-only Git metadata/diff checks, two fixed GitHub API routes (metadata then one ZIP), and standard-library Python byte/JSON inspection. The driver has no process or network API.",
    "limits": {
      "max_zip_entries": 2000,
      "max_member_bytes": 67108864,
      "max_total_uncompressed_bytes": 1073741824,
      "wall_seconds": 300,
      "cpu_seconds": 300,
      "memory_kib": 8388608,
      "workers": 1
    }
  },
  "interpretation": {
    "original_observation": "Original exit 124 after 300.025 seconds; no visible Lean diagnostic or source location; no acceptance or official replay/audit. Only the fresh Odd .ilean is present among fourteen target product paths.",
    "ilean_schema": "Lean 4.19.0 Ilean v3 is a JSON module/reference index. Reference definitions and source ranges are recorded metadata, not kernel proof objects or a diagnostics log.",
    "error_gate": "The pinned frontend writes the .ilean after runAndReport and before its final !hasErrors result; writing is not conditional on a successful elaboration result.",
    "captured_stdout": "The unchanged canonical verifier captures lake build stdout/stderr and prints only after subprocess return. A timeout may leave no persisted captured child output. This inspector cannot reconstruct absent output.",
    "no_timing_inference": "ZIP timestamps and maximal recorded definition positions are not interpreted as elapsed-time or slow-lemma evidence.",
    "conclusion_limit": "The diagnostic may remain inconclusive. A definition entry, endpoint entry, source range, or .ilean filename never creates a compiled-proof or acceptance claim.",
    "raw_report": "The complete original report bytes and current log are retained and read by the future diagnostic; they have not been acquired or inspected in this preparation."
  },
  "primary_sources": [
    {
      "url": "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Server/References.lean",
      "git_blob": "8ced67d0246295fba2d68f060840aa5f0b3e6931",
      "fact": "Ilean version 3 module/references schema"
    },
    {
      "url": "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/Frontend.lean",
      "git_blob": "4e0447c1b1765c1886d7301a72b51e4f1eb88e41",
      "fact": "runAndReport, optional .ilean write, final !hasErrors result"
    },
    {
      "url": "https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Data/Lsp/Internal.lean",
      "git_blob": "c1377db4f87901c611ebe2113570128c9f9495d9",
      "fact": "Compact reference identities and packed definition/usage range encoding"
    },
    {
      "url": "https://github.com/taco-jpg/p196-algorithm/blob/ee56f3b483df05f734cffd112b6d62ce54cb5788/tools/verify.py",
      "git_blob": "10fbd2b28ebef21370adac7f9a18f0a91632b5d3",
      "fact": "Captured lake build output is emitted only after subprocess return"
    }
  ],
  "validation": {
    "source_read": true,
    "static_checks": {
      "self_pin": true,
      "base_null": true,
      "artifact_fixed": true,
      "manifest_roundtrip": true,
      "one_payload_command": true,
      "metadata_before_payload": true,
      "exact_driver_paths": true,
      "no_proof_commands": true,
      "no_cache_actions": true,
      "no_zip_upload": true,
      "no_driver_execution": true,
      "no_extract": true,
      "canonical_controls_guard": true,
      "source_mutation_guard": true,
      "data_only_status": true,
      "unexpired_metadata_guard": true,
      "archive_hash_guard": true,
      "raw_binding_guard": true,
      "no_false_acceptance": true,
      "stdout_after_success": true,
      "stdout_before_upload": true,
      "stdout_whole_value": true,
      "stdout_bound": true,
      "stdout_raw_pin": true
    },
    "python_execution": false,
    "yaml_parser_execution": false,
    "native_or_replay_execution": false,
    "artifact_payload_acquired": false,
    "branch_or_ref_mutation": false,
    "limitation": "Validation here consists of full source review, 24 explicit static guards and exact immutable Git readbacks. Runtime behavior remains unexecuted."
  },
  "stdout_export": {
    "delta_git_blob": "830aa6aa4f4365aeecad46628f2e215b898a7b11",
    "complete_inspection_semantic_json": true,
    "maximum_raw_inspection_bytes": 2097152,
    "raw_output_bytes_sha256_and_computed_git_identity": true,
    "original_report_and_ilean_bytes_remain_artifact_only": true,
    "zero_extra_payload_reads": true
  },
  "history": {
    "guarded_v1_index": "9a7977f0d1bd0152c78394ccff5aa2e2cbad76b5",
    "guarded_v1_workflow": "bf1f058edc5baf67a98e136ffc976979a034da03",
    "guarded_v1_notes": "2ba1e4005d2149496b8173d40fc00ae7e8c16383"
  }
}
