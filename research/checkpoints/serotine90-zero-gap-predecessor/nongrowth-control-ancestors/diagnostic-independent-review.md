{
  "schema": "serotine90-two-inverses-isolated-diagnostic-source-review-v1",
  "status": "SOURCE_ONLY_PASS",
  "driver_git_blob": "c50268c3a3772cc897f6b9f1d70f1b591e1e82a2",
  "workflow_git_blob": "cea28ca4f15392f9743be00418a427f83dee4099",
  "original_helper_git_blob": "b672d6056c8d3305aff4567de84eea52c936f58e",
  "original_two_source_git_blob": "04845735edddd48f77c8e2bd3eda99c70fd376c1",
  "original_two_source_bytes": 15924,
  "controlled_two_source_bytes": 15922,
  "checks": {
    "original_source_bound_to_failed_artifact_and_checkpoint": true,
    "single_invertible_source_replacement": "set_option maxHeartbeats 16000000 -> set_option maxHeartbeats 200000",
    "proof_bodies_unchanged": true,
    "accepted_producer_full_three_module_five_audit_validation_reused": true,
    "original_foundation_authority_validation_reused": true,
    "accepted_imports": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse"
    ],
    "accepted_products_installed": 14,
    "unchanged_accepted_ledger_installed": true,
    "accepted_input_hashes_and_stat_fingerprints_checked": 15,
    "pending_three_products_preserved": 7,
    "pending_three_products_installed": 0,
    "canonical_two_and_three_product_paths_required_absent": 14,
    "compiler_commands": 1,
    "lake_build_commands": 0,
    "official_kernel_replays": 0,
    "imported_endpoint_audits": 0,
    "compiler_output_path": "RUNNER_TEMP evidence directory",
    "full_stdout_stderr_written_before_process_wait": true,
    "wall_limit_seconds": 300,
    "virtual_memory_limit_kib": 8388608,
    "lean_threads": 1,
    "activation_base_guard_before_install_or_download": true,
    "official_acceptance": false
  },
  "failure_pin_metadata": {
    "source_commit": "e7ed0790f45139fff9a6f4822577df4a6ba49b91",
    "run_id": 51692500676,
    "artifact_id": 17811758239,
    "binding_bytes": 22044,
    "binding_sha256": "c7fb10a9df0243f7f379626ea1735f476ff509572611cc4777e2590276b95810",
    "report_bytes": 805753,
    "report_sha256": "1b123b856c35a0ca1fc605ee3bcaa346f26312481c3b0ae45d3596e5c0406560"
  },
  "blocking_findings": [],
  "review_limit": "Source and interface review only. No native execution, donor extraction, proof repair, or ref mutation. Controlled diagnostic output will not establish official acceptance or identify the original timeout cause by itself."
}
