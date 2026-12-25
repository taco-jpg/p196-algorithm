{
  "schema": "serotine90-even-boundary-predecessor-controller-notes-v1",
  "status": "COMPLETE_INACTIVE_GUARDED_SOURCE_ONLY",
  "task": "One new incoming-predecessor module; no new mathematical search or source changes",
  "source": {
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor",
    "git_blob": "f406d3189883c30c1caf71ea2e3b80e8d7a7722e",
    "audit": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor.even_boundary_control_has_nongrowth_predecessor",
    "source_review": "64ed191f69cf00c029f34a75cb05718e9bdb3861",
    "full_source_notes": "b9def3270422b7fcfc3d968f0ee81432c88eda50",
    "complete_source_index": "cb238d59a9f9c9bac097b13f88497799115d4bf0",
    "mathematical_body_unchanged": true
  },
  "candidate": {
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-predecessor",
    "project": "Actual196ZeroGapSevenEightEvenBoundaryPredecessor",
    "runtime": "serotine90-seven-eight-even-boundary-predecessor",
    "workflow": ".github/workflows/research-serotine90-seven-eight-even-boundary-predecessor.yml",
    "base_commit": null
  },
  "exact_scope": {
    "fresh_modules": 1,
    "first_official_same_object_replays": 1,
    "audited_endpoints": 1,
    "imported_modules": 2,
    "original_import_products": 14,
    "original_partial_ledgers": 1,
    "total_installed_files": 15,
    "direct_import": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "transitive_import": "P196.Foundations.LychrelDigitSums"
  },
  "provenance": {
    "baseline_intake": "1d33ae303195a72f99353528b511566254451f3b",
    "baseline_manifest_before_base_binding": "212bb3eeef3d8134df0520a06b0e810d818fd59b",
    "unchanged_non_main_helpers": 28,
    "new_helpers": [
      "control_producer_metadata",
      "require_control_producer_acceptance_pins",
      "require_predecessor_target_pins",
      "predecessor_input_path",
      "read_control_producer_packet",
      "validate_control_producer"
    ],
    "original_growth_intake": "bed93da82e58e43c6208898cf28814489dc92173",
    "original_growth_manifest": "1d96a1d98f32f4971fbceea52ca6f1f105e2eeb1",
    "original_minimal_foundation_intake": "6e9783a9f66db692c3d4bb35c8085b0d10a3bb84",
    "validation_chain": [
      "Future successful original Control binding/report/acceptance/intake/source/all7products/replay key",
      "Unchanged read_growth_packet on original/growth",
      "Unchanged validate_growth_packet for complete original2modules/2replays/3audits",
      "Unchanged original Neighbour3modules/3replays/5audits and original92af Foundation authority"
    ],
    "control_candidate_reference": "c8d49502c88190a2303c140be6ecf1bf260d715d",
    "control_candidate_reference_is_acceptance": false,
    "all_future_control_acceptance_pins_unresolved_in_this_revision": true,
    "missing_or_failed_or_partial_control_packet_rejected": true
  },
  "preservation": {
    "installed_sources": false,
    "installed_products": "Only the original seven Foundation products and seven accepted Control products",
    "live_ledger": "Copy the genuine successful Control ledger byte-for-byte; do not insert Foundation or union other ledgers",
    "after_gate_ledger": "Exactly the original Control ledger plus the one freshly replayed predecessor key",
    "old_key_policy": "Control must occur in its successful producer ledger. Foundation may be absent and must stay absent.",
    "protected": [
      "canonical verifier/parser/toolchain/lake files",
      "two original ownership registries",
      "both imported sources",
      "new source/checkpoint/registry/workflow/packet",
      "existing or absent AGENTS.md paths"
    ],
    "product_integrity": "All fourteen original product bytes and inode/mtime/ctime fingerprints must remain identical",
    "no_old_native": "One fresh canonical module and one first replay only; zero accepted-unchanged replays; reject old build log lines",
    "collector": "Complete original Control packet, including all nested raw Growth/Neighbour/Foundation evidence, retained under original/control",
    "failure_preservation": "Collector defaults to empty consumed map if an early FAILED_CLOSED intake lacks used_original_files"
  },
  "guards": {
    "complete_source_modules": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl"
    ],
    "direct_imports": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl"
    ],
    "imported_products": 14,
    "live_original_ledger_files": 1,
    "installed_files": 15,
    "fresh_modules": 1,
    "fresh_replays": 1,
    "fresh_audits": 1,
    "inherited_helper_comparison": {
      "checked": 28,
      "changed": [],
      "newFunctions": [
        "control_producer_metadata",
        "require_control_producer_acceptance_pins",
        "require_predecessor_target_pins",
        "predecessor_input_path",
        "read_control_producer_packet",
        "validate_control_producer",
        "main"
      ]
    },
    "api_references": [
      "AXIOMS",
      "CONTROLS",
      "CONTROL_MODULE",
      "CONTROL_PINS",
      "CONTROL_PRODUCER_ACCEPTANCE",
      "CONTROL_PRODUCER_ENDPOINTS",
      "CONTROL_PRODUCER_FIXED_FILES",
      "CONTROL_PRODUCER_GROWTH_PREFIX",
      "CONTROL_PRODUCER_INTAKE",
      "CONTROL_PRODUCER_KEYS",
      "CONTROL_PRODUCER_METADATA",
      "CONTROL_PRODUCER_MODULES",
      "CONTROL_PRODUCER_PRODUCT_PINS",
      "CONTROL_PRODUCER_REPORT",
      "CONTROL_PRODUCER_SOURCE_PIN",
      "CONTROL_RUNTIME",
      "FOUNDATION",
      "FOUNDATION_KEY",
      "FULL_REPORT",
      "FULL_REPORT_PIN",
      "LEDGER",
      "NEIGHBOUR_PREFIX",
      "PREDECESSOR_ACCEPTED_KEYS",
      "PREDECESSOR_ACCEPTED_MODULES",
      "PREDECESSOR_ACCEPTED_SOURCE_BLOBS",
      "PREDECESSOR_AUDITS",
      "PREDECESSOR_BLOBS",
      "PREDECESSOR_MODULE",
      "PREDECESSOR_MODULES",
      "PREDECESSOR_OWNER_PINS",
      "PREDECESSOR_PACKET",
      "PREDECESSOR_PROJECT",
      "PREDECESSOR_PROVENANCE_ONLY_MODULES",
      "PREDECESSOR_SUCCESS",
      "PREDECESSOR_WORKFLOW",
      "TOOLCHAIN",
      "build_paths",
      "check_pin",
      "check_record",
      "control_producer_metadata",
      "git_blob",
      "installed_file_fingerprint",
      "object_stem",
      "parse_json",
      "predecessor_input_path",
      "record",
      "regular_bytes",
      "replay_key",
      "require_control_producer_acceptance_pins",
      "require_predecessor_target_pins",
      "safe_path",
      "sha",
      "source_path",
      "validate_report"
    ],
    "null_future_producer_fields": [
      "CONTROL_PRODUCER_METADATA.id",
      "CONTROL_PRODUCER_METADATA.run_id",
      "CONTROL_PRODUCER_METADATA.run_attempt",
      "CONTROL_PRODUCER_METADATA.name",
      "CONTROL_PRODUCER_METADATA.source_commit",
      "CONTROL_PRODUCER_METADATA.base_commit",
      "CONTROL_PRODUCER_METADATA.zip_bytes",
      "CONTROL_PRODUCER_METADATA.sha256",
      "CONTROL_PRODUCER_METADATA.binding_count",
      "CONTROL_PRODUCER_METADATA.binding_pin.bytes",
      "CONTROL_PRODUCER_METADATA.binding_pin.sha256",
      "CONTROL_PRODUCER_METADATA.report_pin.bytes",
      "CONTROL_PRODUCER_METADATA.report_pin.sha256",
      "CONTROL_PRODUCER_METADATA.acceptance_pin.bytes",
      "CONTROL_PRODUCER_METADATA.acceptance_pin.sha256",
      "CONTROL_PRODUCER_METADATA.ledger_pin.bytes",
      "CONTROL_PRODUCER_METADATA.ledger_pin.sha256",
      "CONTROL_PRODUCER_METADATA.source_git_blobs.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
      "CONTROL_PRODUCER_METADATA.accepted_replay_keys.P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl"
    ],
    "additional_unresolved_pins": [
      "CONTROL_PRODUCER_FIXED_FILES[CONTROL_PACKET + '/candidate-inputs.json']",
      "CONTROL_PRODUCER_SOURCE_PIN[0:2]",
      "CONTROL_PRODUCER_PRODUCT_PINS[0:7][0:2]",
      "candidate-inputs.json.base_commit"
    ],
    "safeguards": {
      "guards_before_download": true,
      "raw_success_report_required": true,
      "source_key_and_all_products_pinned": true,
      "complete_original_binding_no_missing": true,
      "exact_canonical_first_replay_scope": true,
      "no_old_compiler_or_replay": true,
      "no_ledger_union": true,
      "partial_foundation_key_preserved": true,
      "unchanged14_product_stat_and_byte_checks": true,
      "collector_handles_early_failed_receipt": true,
      "wall_seconds": 300,
      "memory_kib": 8388608,
      "serial": true
    }
  },
  "files": [
    {
      "role": "intake",
      "path": "restore_inputs.py",
      "sha": "a3d395c1593e9fe6ebb4d2da833404e5aa2d097d",
      "bytes": 83155
    },
    {
      "role": "manifest",
      "path": "candidate-inputs.json",
      "sha": "a360a04302428d836595661d83e38e90b1308fc7",
      "bytes": 3403
    },
    {
      "role": "preflight",
      "path": "preflight.py",
      "sha": "d416a84998de12c65d98b47335969ffb41997038",
      "bytes": 5095
    },
    {
      "role": "checker",
      "path": "check_result.py",
      "sha": "6d11359d8bc9606f748c2842c38fd2a44b94a5cf",
      "bytes": 12377
    },
    {
      "role": "collector",
      "path": "collect_evidence.py",
      "sha": "db0ca6277d1e73f875fea543d978e9610b5e61ea",
      "bytes": 4512
    },
    {
      "role": "workflow",
      "path": ".github/workflows/research-serotine90-seven-eight-even-boundary-predecessor.yml",
      "sha": "76393a216fa2ba21c1c7736044cb80a023f17fe0",
      "bytes": 6080
    },
    {
      "role": "registry",
      "path": "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryPredecessor.json",
      "sha": "a57fb823f0abf8ce93a36de46951c4065943391d",
      "bytes": 1192
    }
  ],
  "static_validation": {
    "exact_readbacks": true,
    "inherited_function_body_comparison": {
      "checked": 28,
      "changed": [],
      "newFunctions": [
        "control_producer_metadata",
        "require_control_producer_acceptance_pins",
        "require_predecessor_target_pins",
        "predecessor_input_path",
        "read_control_producer_packet",
        "validate_control_producer",
        "main"
      ]
    },
    "resolved_companion_api_count": 54,
    "python_or_native_execution_performed": false,
    "independent_peer_review": "Requested from verification_route; not asserted complete in this revision"
  },
  "activation_requirements": [
    "Bind every Control producer acceptance identity only from its genuine successful original run",
    "Bind the original complete source and all seven product byte/SHA256 pairs",
    "Bind the exact original successful Control manifest blob",
    "Update the new manifest's duplicated donor and accepted-Control-key fields together",
    "Update manifest.restorer_source_git_blob after the pin-only intake revision",
    "Set a root-approved clean direct base and stage only the fresh predecessor source/registry",
    "Keep all canonical300s/8GiB/serial limits unchanged"
  ],
  "limitations": [
    "This packet is inactive and cannot pass its unresolved producer guards.",
    "Known candidate source/reference wrappers do not substitute for successful producer acceptance.",
    "The source proves one weak predecessor premise; it does not assert actual196 reachability, uniqueness, completeness, or additional ancestry.",
    "No artifact payload was acquired, no native proof executed, and no ref/claim/active source changed."
  ]
}
