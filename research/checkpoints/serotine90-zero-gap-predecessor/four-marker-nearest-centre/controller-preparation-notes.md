{
  "schema": "serotine90-nearest-centre-controller-preparation-v1",
  "status": "INACTIVE_SOURCE_ONLY_DRAFT_PENDING_INDEPENDENT_CONTROLLER_REVIEW",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre",
  "repository": "taco-jpg/p196-algorithm",
  "source": "f11afef218eccdb0213dacfede7bc9963398e47e",
  "source_review": "056d8579d25ce9c203e815ab8b8787cb2fee40ed",
  "target_module": "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
  "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre.physical_four_marker_centre_bound",
  "scope": {
    "new_modules": 1,
    "new_replays": 1,
    "new_audits": 1,
    "accepted_imports": 34,
    "accepted_original_products": 238,
    "installed_products_plus_unchanged_ledger": 239,
    "new_target_outputs_required_absent": 7,
    "new_target_keys_required_absent": 1,
    "native_wall_seconds": 300,
    "address_space_kib": 8388608,
    "lean_threads": 1,
    "kernel_replay_jobs": 1
  },
  "baseline": {
    "intake": "051ea1f856ed5b1cc4b20347b4e82e65c78f0fed",
    "unchanged_non_main_helpers": 38,
    "helper_comparison": [
      {
        "name": "require",
        "exact": true
      },
      {
        "name": "sha",
        "exact": true
      },
      {
        "name": "record",
        "exact": true
      },
      {
        "name": "git_blob",
        "exact": true
      },
      {
        "name": "source_path",
        "exact": true
      },
      {
        "name": "object_stem",
        "exact": true
      },
      {
        "name": "build_paths",
        "exact": true
      },
      {
        "name": "safe_path",
        "exact": true
      },
      {
        "name": "regular_bytes",
        "exact": true
      },
      {
        "name": "check_pin",
        "exact": true
      },
      {
        "name": "check_record",
        "exact": true
      },
      {
        "name": "parse_json",
        "exact": true
      },
      {
        "name": "replay_key",
        "exact": true
      },
      {
        "name": "validate_report",
        "exact": true
      },
      {
        "name": "write_receipt",
        "exact": true
      },
      {
        "name": "install_exact",
        "exact": true
      },
      {
        "name": "require_producer_acceptance_pins",
        "exact": true
      },
      {
        "name": "read_original_packet",
        "exact": true
      },
      {
        "name": "validate_producer",
        "exact": true
      },
      {
        "name": "validate_prior_authorities",
        "exact": true
      },
      {
        "name": "installed_file_fingerprint",
        "exact": true
      },
      {
        "name": "require_structure_acceptance_pins",
        "exact": true
      },
      {
        "name": "require_target_source_pin",
        "exact": true
      },
      {
        "name": "module_input_path",
        "exact": true
      },
      {
        "name": "read_structure_packet",
        "exact": true
      },
      {
        "name": "structure_donor_metadata",
        "exact": true
      },
      {
        "name": "state21_producer_metadata",
        "exact": true
      },
      {
        "name": "validate_structure_producer",
        "exact": true
      },
      {
        "name": "require_alternation_acceptance_pins",
        "exact": true
      },
      {
        "name": "require_fresh_target_pins",
        "exact": true
      },
      {
        "name": "fresh_input_path",
        "exact": true
      },
      {
        "name": "read_alternation_packet",
        "exact": true
      },
      {
        "name": "alternation_donor_metadata",
        "exact": true
      },
      {
        "name": "structure_producer_metadata",
        "exact": true
      },
      {
        "name": "validate_alternation_producer",
        "exact": true
      },
      {
        "name": "require_exit_target_pins",
        "exact": true
      },
      {
        "name": "require_seven_target_pins",
        "exact": true
      },
      {
        "name": "seven_input_path",
        "exact": true
      }
    ],
    "original_ownership_files": 30,
    "canonical_verifier_parser_toolchain": "unchanged"
  },
  "new_helpers": [
    "require_seven_acceptance_pins",
    "seven_donor_metadata",
    "require_nearest_target_pins",
    "nearest_input_path",
    "alternation_producer_metadata",
    "read_seven_packet",
    "validate_seven_producer"
  ],
  "producer": {
    "tag": "seven",
    "id": 17816764950,
    "run_id": 51706234408,
    "run_attempt": 1,
    "name": "serotine90-four-marker-next-seven-eight-evidence-51706234408-1",
    "source_commit": "5b5021902d0d66f16cc10e1fcdb9a464b611c805",
    "base_commit": "853acc10950299500bd816b118e132b8f4a9f2b5",
    "zip_bytes": 96848200,
    "sha256": "9776fff2a6a7ae88fc7d40a67291cde9d3a1c8d2bd3f475d4e3ec6a2278b902d",
    "binding_count": 1402,
    "binding_pin": {
      "bytes": 331875,
      "sha256": "d03803b2f17918452ccc65546e73690a3f35ddd388edc30eae32c9479d36fc7d"
    },
    "report_pin": {
      "bytes": 808844,
      "sha256": "40af98d2614afe7275c759d7526181711cc3c7e06470498e15aeef156330b0b5"
    },
    "acceptance_pin": {
      "bytes": 19221,
      "sha256": "c291b65ccad4fa30142da8dad5798b62fa170b7c708f50ff9d6771adc69ea923"
    },
    "ledger_pin": {
      "bytes": 3570,
      "sha256": "1cd6e6b2f9f5e4eb8a7640dde1c52421276b183a48beec2606bc122c31b92ba3"
    },
    "source_git_blobs": {
      "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d"
    },
    "accepted_replay_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "785e7a56cea62acf9dd34e86d920b3ca234a6765b75126ee2e1a7d9c043c7d3f"
    },
    "expected_fresh_modules": 1,
    "expected_fresh_replays": 1,
    "expected_audited_endpoints": 2
  },
  "producer_evidence": {
    "raw_log": "23b559cb9381dceb4c048c8e471a3aee5e791369",
    "decoded_acceptance": "a32b836c83f0de3d8a7b563dec59282fc519e034",
    "decoded_receipt_is_not_original_byte_authority": true,
    "original_receipt_pins": {
      "artifact-bindings.json": {
        "bytes": 331875,
        "computed_git_blob": "aa74e2179a4290c384d38db58694a202c12ad484",
        "sha256": "d03803b2f17918452ccc65546e73690a3f35ddd388edc30eae32c9479d36fc7d"
      },
      "lean/.lake/kernel-replay-ok.json": {
        "bytes": 3570,
        "computed_git_blob": "473fdd5edbdfb597b7d979defb8550435d77efe0",
        "sha256": "1cd6e6b2f9f5e4eb8a7640dde1c52421276b183a48beec2606bc122c31b92ba3"
      },
      "serotine90-four-marker-next-seven-eight-acceptance.json": {
        "bytes": 19221,
        "computed_git_blob": "9e573c20c31a43c74777ccd723c3a20d6092cfe8",
        "sha256": "c291b65ccad4fa30142da8dad5798b62fa170b7c708f50ff9d6771adc69ea923"
      },
      "serotine90-four-marker-next-seven-eight-verification.json": {
        "bytes": 808844,
        "computed_git_blob": "e6e1fc97d199ebaa0b4fe35da684d3b16f45c4ba",
        "sha256": "40af98d2614afe7275c759d7526181711cc3c7e06470498e15aeef156330b0b5"
      }
    },
    "independent_actual_result_review": "b95500b5d55c62090d7ddd091261a64a3655747e",
    "actual_control_readbacks": [
      {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/restore_inputs.py",
        "expected": "051ea1f856ed5b1cc4b20347b4e82e65c78f0fed",
        "sha": "051ea1f856ed5b1cc4b20347b4e82e65c78f0fed",
        "match": true,
        "isError": false
      },
      {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/preflight.py",
        "expected": "134490c11b5d35f81d9787020e0a8f33ab05328c",
        "sha": "134490c11b5d35f81d9787020e0a8f33ab05328c",
        "match": true,
        "isError": false
      },
      {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/check_result.py",
        "expected": "67eb928bb6cf526759b9bf379b90b5781ef5aee0",
        "sha": "67eb928bb6cf526759b9bf379b90b5781ef5aee0",
        "match": true,
        "isError": false
      },
      {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/collect_evidence.py",
        "expected": "7ef76597bb7b50c47ccd039b53f2d4b7e64b14a6",
        "sha": "7ef76597bb7b50c47ccd039b53f2d4b7e64b14a6",
        "match": true,
        "isError": false
      },
      {
        "path": ".github/workflows/research-serotine90-four-marker-next-seven-eight.yml",
        "expected": "1eeb213c3aa5903604f9b67db2ec97b3f2a29d8b",
        "sha": "1eeb213c3aa5903604f9b67db2ec97b3f2a29d8b",
        "match": true,
        "isError": false
      },
      {
        "path": "lean/registry.d/Actual196ZeroGapFourMarkerNextSevenEight.json",
        "expected": "4547fa251325fee254893909a521935726cf09b3",
        "sha": "4547fa251325fee254893909a521935726cf09b3",
        "match": true,
        "isError": false
      }
    ]
  },
  "input_mapping": {
    "source_alternation_old33": "original/alternation/ + canonical source/product path; checked against both outer Seven binding 和 unchanged original SourceAlternation binding/authority chain",
    "accepted_seven": "canonical root source/product path",
    "root_product_reads": "Only prior28 plus accepted SevenEight. The five SourceAlternation-only provenance modules are never required at the outer root.",
    "ledger": "The unchanged successful SevenEight root ledger, byte pinned; no entries synthesized.",
    "receipt": "producer=current accepted SevenEight1/2; alternation_producer, structure_producer 和 state21_producer retain full genuine predecessor evidence; dependency_original_files uses actual physical archive paths.",
    "collector": "Every consumed physical file retained under original/seven/, including the full original/alternation subtree 和 original nested authority chain."
  },
  "validation": {
    "api_interface": {
      "refs": [
        "AXIOMS",
        "CONTROLS",
        "LEDGER",
        "NEAREST_ACCEPTED_KEYS",
        "NEAREST_ACCEPTED_MODULES",
        "NEAREST_AUDITS",
        "NEAREST_BLOBS",
        "NEAREST_ENDPOINTS",
        "NEAREST_IMPORTS",
        "NEAREST_MODULES",
        "NEAREST_SUCCESS",
        "SEVEN_ACCEPTANCE",
        "SEVEN_AUDITS",
        "SEVEN_BINDING_PIN",
        "SEVEN_EIGHT",
        "SEVEN_FIXED_FILES",
        "SEVEN_INTAKE",
        "SEVEN_LEDGER_PIN",
        "SEVEN_MODULES",
        "SEVEN_PACKET",
        "SEVEN_REPLAY_KEYS",
        "SEVEN_REPORT",
        "SOURCE_ALTERNATION",
        "alternation_producer_metadata",
        "build_paths",
        "check_pin",
        "check_record",
        "git_blob",
        "installed_file_fingerprint",
        "nearest_input_path",
        "object_stem",
        "parse_json",
        "record",
        "regular_bytes",
        "replay_key",
        "require_alternation_acceptance_pins",
        "require_nearest_target_pins",
        "require_producer_acceptance_pins",
        "require_seven_acceptance_pins",
        "require_seven_target_pins",
        "require_structure_acceptance_pins",
        "safe_path",
        "seven_donor_metadata",
        "sha",
        "source_path",
        "state21_producer_metadata",
        "structure_producer_metadata",
        "validate_report"
      ],
      "missing": [],
      "counts": {
        "api": 48,
        "imports": 34,
        "products": 238,
        "installed": 239,
        "targets": 1,
        "audits": 1,
        "replays": 1
      }
    },
    "source_pins_and_base_checked_before_download": true,
    "full_import_closure_checked_before_installation": true,
    "all_original_product_byte_and_stat_identities_checked_after_gate": true,
    "all_actual_first_replay_keys_and_axioms_checked": true,
    "no_original_module_build_or_replay_permitted": true,
    "old_ledger_plus_exactly_one_new_key": true
  },
  "unresolved_fields": {
    "candidate-inputs.json.base_commit": null
  },
  "remaining_action": "Parent binds the clean direct base, obtains independent controller review, then owns any activation. The reviewed source 和 producer pins are fixed. No proof source was edited.",
  "execution": {
    "native": 0,
    "archive_download": 0,
    "workflow_activation": 0,
    "ref_mutation": 0,
    "git_blobs_only": true
  },
  "files": {
    "restore_inputs.py": {
      "git_blob": "6feb9bc30678ac4573484ca277d5835ad61dd8a5",
      "utf8_bytes": 118816,
      "activation_path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/restore_inputs.py"
    },
    "candidate-inputs.json": {
      "git_blob": "a54ca72418c28169fd4a796806cd1fafb5d781dc",
      "utf8_bytes": 14252,
      "activation_path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/candidate-inputs.json"
    },
    "preflight.py": {
      "git_blob": "b0b94609565c78979adfbd7581eb51b2a0b4e1f2",
      "utf8_bytes": 4579,
      "activation_path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/preflight.py"
    },
    "check_result.py": {
      "git_blob": "9d8cc1093f40679771eb83cf9c99f9d02937fd0f",
      "utf8_bytes": 8788,
      "activation_path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/check_result.py"
    },
    "collect_evidence.py": {
      "git_blob": "61e2b219eb756bc99525b591e5ea3843877be169",
      "utf8_bytes": 4987,
      "activation_path": "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/collect_evidence.py"
    },
    "workflow.yml.txt": {
      "git_blob": "2943ab925ffbb7004a9f0bd1ef6802eb21499b9a",
      "utf8_bytes": 5922,
      "activation_path": ".github/workflows/research-serotine90-four-marker-nearest-centre.yml"
    },
    "registry.json": {
      "git_blob": "77bb51b57461ee23ca5207f3d7955657583b95f7",
      "utf8_bytes": 1189,
      "activation_path": "lean/registry.d/Actual196ZeroGapFourMarkerNearestCentre.json"
    },
    "ZeroGapFourMarkerNearestCentre.lean.txt": {
      "git_blob": "f11afef218eccdb0213dacfede7bc9963398e47e",
      "utf8_bytes": 14701,
      "activation_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFourMarkerNearestCentre.lean"
    }
  }
}
