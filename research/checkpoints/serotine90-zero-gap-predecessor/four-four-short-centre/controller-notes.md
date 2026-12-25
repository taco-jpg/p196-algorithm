{
  "schema": "serotine90-short-centre-controller-source-check-v1",
  "status": "COMPLETE_INACTIVE_SOURCE_REVIEWED_CONTROLLER",
  "owner": "verification_route",
  "repository": "taco-jpg/p196-algorithm",
  "source": {
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre",
    "git_blob": "19e296fe824e5500e9030eba2acba593b36d1156",
    "imports": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre",
      "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.short_four_four_centre_residue",
      "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.physical_four_four_centre_bound_mod_eleven"
    ],
    "independent_review": "2d54623d5b09fcdca1e58f72bc2bc232faafbfe3"
  },
  "provider_contract": "93bf182cedc32922b46eac6e697c5e847fb83ec4",
  "restorer": "10f6ed8ed4eb324dd486f1a53ff3e6150b679b07",
  "manifest": "7afbcae43537fd7a494f04c9f061c17c8c9c5b3f",
  "source_checks": {
    "closure36": true,
    "shared33": true,
    "donor35plus1": true,
    "controlExcluded": true,
    "sourceExact": true,
    "importsExact": true,
    "auditsExact": true,
    "ownership30": true,
    "onlyBasePending": true,
    "api54": true,
    "centreRawPins": true,
    "evenRawPins": true
  },
  "inherited_helper_check": {
    "base": "53dd8a5565e5c35a93b568873f23a9f041410656",
    "unchanged": [
      "require",
      "sha",
      "record",
      "git_blob",
      "source_path",
      "object_stem",
      "build_paths",
      "safe_path",
      "regular_bytes",
      "check_pin",
      "check_record",
      "parse_json",
      "replay_key",
      "validate_report",
      "write_receipt",
      "install_exact",
      "require_producer_acceptance_pins",
      "read_original_packet",
      "validate_producer",
      "validate_prior_authorities",
      "installed_file_fingerprint",
      "require_structure_acceptance_pins",
      "require_target_source_pin",
      "module_input_path",
      "read_structure_packet",
      "structure_donor_metadata",
      "state21_producer_metadata",
      "validate_structure_producer",
      "require_alternation_acceptance_pins",
      "require_fresh_target_pins",
      "fresh_input_path",
      "read_alternation_packet",
      "alternation_donor_metadata",
      "structure_producer_metadata",
      "validate_alternation_producer",
      "require_exit_target_pins",
      "require_lift_acceptance_pins",
      "require_centre_target_pins",
      "centre_input_path",
      "lift_donor_metadata",
      "alternation_producer_metadata",
      "read_lift_packet",
      "validate_lift_producer"
    ],
    "differences": [],
    "new_helpers": [
      "centre_donor_metadata",
      "even_donor_metadata",
      "short_donor_metadata",
      "source_exit_producer_metadata",
      "centre_producer_metadata",
      "even_producer_metadata",
      "require_short_producer_pins",
      "require_short_target_pins",
      "short_input_path",
      "read_centre_producer_packet",
      "read_even_producer_packet",
      "validate_centre_producer",
      "validate_even_producer"
    ]
  },
  "interface": {
    "cli": [
      "ORIGINAL_CENTRE_DONOR",
      "EVEN_CENTRE_DONOR",
      "RECEIPT"
    ],
    "working_directory": "repository root",
    "success": "EXACT_ACCEPTED_FOUR_FOUR_SHORT_CENTRE_IMPORTS_READY",
    "runtime_prefix": "serotine90-four-four-short-centre",
    "accepted_modules": 36,
    "old_products": 252,
    "installed_original_files": 253,
    "live_ledger": "OriginalCentre original3712-byte ledger copied verbatim",
    "even_ledger": "Original successful3702-byte ledger preserved as provenance only; never installed or unioned",
    "fresh_scope": {
      "modules": 1,
      "first_same_object_replays": 1,
      "endpoint_audits": 2
    },
    "target_outputs_absent": 7,
    "target_key_absent": true,
    "ownership_pins": 30
  },
  "design": [
    "All43 inherited helpers remain unchanged. The complete original State21, structural, SourceAlternation 和 SourceExit authority chain remains checked by those existing readers/validators.",
    "OriginalCentre ROOT35 source/product sets are authenticated with its original successful1/2 report, raw receipt pins 和 complete retained original/source_exit subtree.",
    "Even ROOT33 old sets 和 both successful target sets are authenticated with the genuine2/3 report. Shared33 source/product sets 和 complete retained SourceAlternation raw payload must match across the successful producers.",
    "Only the35 OriginalCentre sets 和 Even7 are installed. The successful Control target is provenance only. Historical failed-cache metadata remains explicitly unaccepted; current successful ROOT canonical evidence supplies Even acceptance.",
    "The original OriginalCentre ledger is copied unchanged, with Even explicitly absent. Original accepted authority reports 和 exact object/trace keys authenticate old imports independently of optional live-ledger entries.",
    "Source/checkpoint/registry/import closure, target7-output/key absence, original30 ownership pins 和 unchanged canonical controls are checked before installation. All252 old product byte/stat fingerprints remain checked after the single fresh canonical gate."
  ],
  "independent_reviews": {
    "companions": {
      "record": "9a2b0475c31bccd67ab2951c34abcf34e6509626",
      "reviewer": "verification_route",
      "status": "PASS"
    },
    "intake": {
      "reviewer": "zero_gap_review",
      "status": "PASS",
      "record": "85b2c73d72cb20887729d77d35077e5446d755b0"
    }
  },
  "resolved_companion_repairs": [
    {
      "checker": "bd821e560bdff1b12b44ef979481d360c38bf3c3",
      "change": "Original ledger entries are checked for conflicts when present; accepted imported keys need not all be ledger members."
    },
    {
      "collector": "6527817bc79957c83d24db857efbd3815c927efc",
      "change": "A valid early-failure receipt without used_original_files retains the initialized two-tag empty map so evidence collection proceeds."
    }
  ],
  "pending": [
    {
      "field": "base_commit",
      "value": null,
      "meaning": "Root binds the actual next clean serial checkpoint. All guards reject null."
    }
  ],
  "execution": {
    "native_compilations": 0,
    "kernel_replays": 0,
    "payload_downloads": 0,
    "archive_exports": 0,
    "ref_mutations": 0,
    "proof_edits": 0
  },
  "mathematical_status": "Source19e remains uncompiled in this packet. No fresh mathematical acceptance or resolution of P196 is claimed."
}
