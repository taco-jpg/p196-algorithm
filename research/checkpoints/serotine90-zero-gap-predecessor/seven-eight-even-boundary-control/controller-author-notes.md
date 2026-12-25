{
  "schema": "p196-f8-even-boundary-control-native-packet.author-review.v2",
  "status": "COMPLETE_GUARDED_INACTIVE_PACKET",
  "scope": {
    "fresh_modules": 1,
    "first_official_replays": 1,
    "audited_endpoints": 1,
    "accepted_project_imports": 1,
    "original_build_products": 7,
    "original_live_ledger_files": 1,
    "total_installed_files": 8
  },
  "target": {
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "ordered_audits": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.even_source_boundary_control"
    ],
    "source_pin": null,
    "base_pin": null,
    "sole_import": "P196.Foundations.LychrelDigitSums"
  },
  "source_refinement": {
    "reason": "The actual-history interface retains29<=U. The previously reviewed width26 certificate is preserved as history; this gate must use the forthcoming fully reviewed width30 certificate.",
    "candidate_width30": {
      "git_blob": "c8d49502c88190a2303c140be6ecf1bf260d715d",
      "bytes": 10514,
      "index": "e564851b27fdacd9e6d9a09c69e51ee280208d9a",
      "notes": "f33ff0d35ab18c347ab0de7204d2c4d38ff37abf",
      "bounded_checks": "2e7eef3dc792dfb097161d8061e3ab6efc9bb698",
      "binding_status": "NOT_BOUND; awaiting root review/freeze"
    },
    "historical_width26": {
      "git_blob": "58d94a7cda32b1db6b8f0ba63223987b8ad781a6",
      "peer_review": "8bfd3e4e29ef7f2d4169eaf17e9632dfa27343d5",
      "corrected_author_notes": "a851b68db9b69ec84130862dfbbefd9418af1fb9",
      "native_executions": 0
    },
    "documentation_precision": "The certificate has five total edges: one direct first edge plus four advance_agreement calls."
  },
  "original_custody": {
    "evidence_record": "b0efddec941bc383800b74d48b8bf57bba52beae",
    "raw_receipt_identity_record": "ab3987b58cf3a0d626cab077239e74fcd6660c4b",
    "terminal_metadata": "75e56de905a61300d786a33df1f13a61ca888a58",
    "decoded_acceptance_semantics_only": "3b32d949f4f304500570d6ab51debf8fd45cb98a",
    "original_producer": {
      "tag": "growth",
      "id": 17827590232,
      "run_id": 51730920159,
      "run_attempt": 1,
      "name": "serotine90-seven-eight-growth-nine-strip-evidence-51730920159-1",
      "source_commit": "370deeac633f0bf88b18acb7d4ca673135554e57",
      "base_commit": "38b927c6a13f0637256983c3f3c6329d3d88d83b",
      "zip_bytes": 51713357,
      "sha256": "b15143b3ad4fad2851d3757f8936e66dffb9963500d38fa1f5dacb8635eff1a3",
      "binding_count": 530,
      "binding_pin": {
        "bytes": 116873,
        "sha256": "75b4f6fd7a705d9dd9945aeda464b7d1cd1e3353369a3172d32e2876a21c0c3a"
      },
      "report_pin": {
        "bytes": 811333,
        "sha256": "226d05a737e0b3ec482313d50903850f605f41011f2fd04db2284df9d8c5b110"
      },
      "acceptance_pin": {
        "bytes": 11474,
        "sha256": "3b5f1efda16d7e8870e26f88c67e1576aa60e0cac3632cb829b9be8b8ba7e5a7"
      },
      "ledger_pin": {
        "bytes": 3025,
        "sha256": "9f66363dd1de9ee438b88fe126047d494bef5e3950a61de5d4b76bc5e3af4f39"
      },
      "source_git_blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "5ab04561709f040773e628adc1b136dac55ef259",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "ff8dfdfd7ac4e8658e77909b295de40429252b0e"
      },
      "accepted_replay_keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3"
      },
      "expected_fresh_modules": 2,
      "expected_fresh_replays": 2,
      "expected_audited_endpoints": 3
    },
    "typed_summary_digest_rejected": "b15143b3ad4fad2851d3757f8936e66dffb9963500d38fa1f5dacb8635effe1a3",
    "reason_rejected": "65 characters; the original accepted evidence records the64-character digest ending5eff1a3.",
    "selected_original_digest": "b15143b3ad4fad2851d3757f8936e66dffb9963500d38fa1f5dacb8635eff1a3",
    "archive_payload_acquired_or_rehashed_during_preparation": false
  },
  "minimal_template_review": {
    "original_one_foundation_restorer": "6e9783a9f66db692c3d4bb35c8085b0d10a3bb84",
    "original_one_foundation_manifest": "53634120c28f88fbbb0991a4abe97496909bdbd0",
    "original_growth_restorer": "bed93da82e58e43c6208898cf28814489dc92173",
    "original_growth_manifest": "1d96a1d98f32f4971fbceea52ca6f1f105e2eeb1",
    "reused_helpers": 22,
    "decision": "Use the minimal one-Foundation installation shape, exact Foundation product pins,21 unchanged Growth utility/authority helpers 和 the unchanged minimal-template instruction-snapshot helper. No42-import controller is used."
  },
  "checks": [
    "Exactly one fresh module/audit with sole Foundation import; Foundation imports Std only. Both current source and candidate base remain null.",
    "Original Growth run51730920159/artifact17827590232 is pinned by exact metadata and original raw binding/report/acceptance/ledger identities.",
    "All530 bound original files plus the binding are authenticated; the complete original Growth2/3 acceptance and its two exact source/object/trace identities are retained.",
    "The original Neighbour3/5 and Foundation92af validation bodies remain byte-identical. All retained nested Neighbour files are cross-bound to their original table.",
    "Foundation source218799B and all seven original product byte/digest pins are checked. The accepted source/object/trace key remains24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7.",
    "Original full92af report4009636B is pinned with original6784-module verification scope, source identity and replay-key authority.",
    "Only seven original Foundation products plus the unchanged3025-byte Growth ledger are installed. IncomingCarry and both Growth modules remain direct producer provenance only.",
    "No ledger union is constructed. An absent Foundation entry stays absent; acceptance is established through its original report/object authority.",
    "All seven target products and the new target key are absent before installation. The direct-base preflight requires fresh source and registry paths.",
    "All original product bytes and inode/device/size/mtime/ctime identities must remain unchanged across the fresh canonical run.",
    "The postcheck requires exactly one requested/new module, one first SAME-object replay, zero accepted-unchanged replays, one ordered imported-endpoint audit and standard allowed axioms.",
    "The final live ledger must equal the exact original partial ledger plus only the new Control key. No Foundation build line or Foundation official replay is permitted.",
    "Canonical verifier/parser/toolchain files, old owner registry, source/checkpoint, packet controls and instruction-file snapshots remain protected.",
    "The collector preserves the complete original Growth packet under original/growth, including the original Neighbour and92af chains. It prints raw receipt byte/digest identities separately from decoded stdout.",
    "Early failed intake can omit used_original_files; evidence collection still records the actual files/missing list without fabricating acceptance.",
    "Original300-second/8GiB/serial limits remain; preparation did not run a compiler, Lake command, replay, payload download or ref update."
  ],
  "implementation": {
    "inherited_helpers": 22,
    "new_helpers": 6,
    "new_main": 1,
    "functions_total": 29,
    "companion_api_names": [
      "AXIOMS",
      "CONTROLS",
      "CONTROL_ACCEPTED_KEYS",
      "CONTROL_AUDITS",
      "CONTROL_BLOBS",
      "CONTROL_MODULE",
      "CONTROL_MODULES",
      "CONTROL_PACKET",
      "CONTROL_PINS",
      "CONTROL_PROJECT",
      "CONTROL_PROVENANCE_ONLY_MODULES",
      "CONTROL_SUCCESS",
      "CONTROL_WORKFLOW",
      "FOUNDATION",
      "FOUNDATION_KEY",
      "FOUNDATION_SOURCE_BLOB",
      "FULL_COMMIT",
      "FULL_REPORT",
      "FULL_REPORT_PIN",
      "GROWTH_ACCEPTANCE",
      "GROWTH_ENDPOINTS",
      "GROWTH_FIXED_FILES",
      "GROWTH_IMPORT_KEYS",
      "GROWTH_INTAKE",
      "GROWTH_KEYS",
      "GROWTH_METADATA",
      "GROWTH_MODULES",
      "GROWTH_REPORT",
      "LEDGER",
      "NEIGHBOUR_PREFIX",
      "OWNER_PINS",
      "OWN_BINDING",
      "TOOLCHAIN",
      "build_paths",
      "check_pin",
      "check_record",
      "control_input_path",
      "git_blob",
      "growth_donor_metadata",
      "installed_file_fingerprint",
      "object_stem",
      "parse_json",
      "record",
      "regular_bytes",
      "replay_key",
      "require_control_target_pins",
      "require_growth_producer_pins",
      "safe_path",
      "sha",
      "source_path",
      "validate_report"
    ]
  },
  "static_checks": [
    {
      "check": "21 Growth helper bodies plus minimal Centre agent_snapshots byte-exact",
      "pass": true
    },
    {
      "check": "51 companion APIs resolve against guarded intake",
      "pass": true
    },
    {
      "check": "Source/base remain unbound and guards precede download or installation",
      "pass": true
    },
    {
      "check": "One Foundation import; seven products plus genuine3025-byte ledger",
      "pass": true
    },
    {
      "check": "Original64-character ZIP digest authenticated from exact existing evidence; typed65-character string excluded",
      "pass": true
    },
    {
      "check": "Seven complete controller files read back byte-exact",
      "pass": true
    }
  ],
  "complete_files": [
    {
      "role": "intake",
      "path": "restore_inputs.py",
      "sha": "18aebf3559d7439b7575333efb456b83fd01d0ab",
      "bytes": 57257,
      "exact_readback": true
    },
    {
      "role": "preflight",
      "path": "preflight.py",
      "sha": "98250daf61de2a8d108b44346565d1478aa35bc8",
      "bytes": 4834,
      "exact_readback": true
    },
    {
      "role": "checker",
      "path": "check_result.py",
      "sha": "f208219aa1d9e96e06b6912d78481b480ffbc3d6",
      "bytes": 10762,
      "exact_readback": true
    },
    {
      "role": "collector",
      "path": "collect_evidence.py",
      "sha": "8966b886b3414af8e3a717181302a994b44525b9",
      "bytes": 4412,
      "exact_readback": true
    },
    {
      "role": "workflow",
      "path": ".github/workflows/research-serotine90-seven-eight-even-boundary-control.yml",
      "sha": "256a4567ba72a04479d032de7822f4f736de0cbe",
      "bytes": 5812,
      "exact_readback": true
    },
    {
      "role": "registry",
      "path": "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json",
      "sha": "6d3e33767879b82f668d8a289e7421e581564119",
      "bytes": 1101,
      "exact_readback": true
    },
    {
      "role": "manifest",
      "path": "candidate-inputs.json",
      "sha": "baa2dc616073a4dda5969856e401b5f6e5ec6117",
      "bytes": 3722,
      "exact_readback": true
    }
  ],
  "manifest": {
    "base_commit": null,
    "target_source_git_blob": null,
    "restorer_source_git_blob": "18aebf3559d7439b7575333efb456b83fd01d0ab",
    "accepted_dependencies": {
      "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
    },
    "ownership_file_blobs": {
      "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7"
    }
  },
  "receipt_contract": {
    "accepted_module_keys": "Exactly the original Foundation key.",
    "producer": "Complete original Growth2/3 metadata with validated fresh module/key/audit scope.",
    "original_neighbour_producer": "Exact original Neighbour3/5 producer metadata.",
    "foundation_authority": "Original full92af report, source/object/trace key and own-packet custody binding.",
    "used_original_files": "Flat map of all530 original bound files plus binding.",
    "installed_original_files": "Seven Foundation products plus genuine Growth ledger; equals validated_install_plan.",
    "installed_dependency_fingerprints": "Exactly seven original byte/stat records.",
    "live_ledger": "Growth donor;3025 original bytes; zero synthesized entries.",
    "target_products_absent": "Seven new Control product paths.",
    "target_ledger_entry_absent": true
  },
  "remaining_before_activation": [
    "Root reviews/freezes the width30 source and supplies its exact pin.",
    "Root supplies the clean direct base; root alone assembles/activates the gate."
  ],
  "actions": {
    "native_execution": 0,
    "proof_replays": 0,
    "archive_payload_acquisition": 0,
    "ref_changes": 0,
    "mathematical_source_body_changes": 0
  },
  "peer_controller_review": {
    "git_blob": "b103f09915e7dae0b9e972f63e22f74ac10954b1",
    "bytes": 14131,
    "status": "BOUNDED_SOURCE_INTERFACE_PASS",
    "checks": 28,
    "resolved_apis": 51,
    "native_executions": 0
  },
  "previous_author_notes": "0a2fa97bc669e0370a00a48b8b35bd36c44337d9"
}
