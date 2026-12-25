{
  "schema": "serotine90-state21-cached-next-column-source-review-v1",
  "status": "SOURCE_ONLY_PASS",
  "reviewed_git_blobs": {
    "restorer": "647c223dcac4f222a6683413869385ec9a5ff7a8",
    "checker": "086bb8e5e60b60b970587a0dd3bf4ae7f3be62f3",
    "collector": "a5022e6befa564f4ce7411d42d9a7158babe8da5",
    "manifest": "ddb1a0cfad7bd38d1cadf162bac409e5eda5c589",
    "workflow": "a7ced4f13bc993cc6f967bc73724c8275a81daed"
  },
  "baseline": {
    "restorer": "cccaddad32ecaec2cae4e8768280341aeb6cff12",
    "preflight": "c11a1a3207ee763879a2a3150649530d987fb04a",
    "registry": "950443daef1a1e664dbd2f339633930226a310e6"
  },
  "mathematical_sources": {
    "next_column": "461de314dce4a4146e6821100432f2be61725c3f",
    "repaired_source_neighbours": "1a697e7d6fec2473d9a9340e5da396d29e63c88d"
  },
  "checks": {
    "original_26_helper_bodies_byte_identical": true,
    "original_accepted_module_count": 28,
    "original_accepted_install_map_files": 197,
    "separate_unaccepted_next_column_products": 7,
    "all_original_input_files": 204,
    "failed_source_neighbours_products_consumed": 0,
    "failed_ledger_installed": false,
    "target_ledger_entries_absent_before_run": true,
    "required_first_official_replays": 2,
    "required_endpoint_audits": 4,
    "pending_products_hash_and_stat_fingerprints_checked": true,
    "pending_next_column_rebuild_rejected": true,
    "accepted_input_rebuild_log_rejected": true,
    "old_accepted_source_and_product_bytes_preserved": true,
    "old_ledger_entries_preserved_with_exactly_two_fresh_keys": true,
    "workflow_donor_directories": 7,
    "intake_cli_arguments": 8,
    "resource_limits_unchanged": "300 seconds; 8 GiB; serial",
    "activation_base": null
  },
  "actual_failure_provenance": {
    "commit": "9771033e0caa78fd8c83c2bf20677f4b4bb3cafc",
    "run_id": 51691528935,
    "artifact_id": 17810916914,
    "binding_bytes": 154920,
    "binding_sha256": "d69ba278f76e0cdc038e2fba0e7e9c7510ca087cf18b6a415f7c327d29a6c3ac",
    "report_bytes": 814694,
    "report_sha256": "aece4dc472f315bcfee0f64d622ca83c8c480e215550261d438b27377b1de2f1"
  },
  "limit": "Source-only delta and interface review. No native execution, donor extraction, ref mutation, or new mathematical acceptance. Runtime acceptance still requires the original canonical report, first replays and imported endpoint audits.",
  "blocking_findings": []
}
