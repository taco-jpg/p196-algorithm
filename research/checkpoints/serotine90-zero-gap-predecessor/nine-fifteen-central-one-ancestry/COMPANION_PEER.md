{
  "schema": "serotine90-central-one-four-module-five-companion-independent-review-v1",
  "status": "PASS_SOURCE_ONLY_NATIVE_PENDING",
  "author_packet": "ad68f25d6d42eeea2e520a656bc55cf1da55c6e2",
  "core": "0f40bee05e685f2ddc3513aecbafd06abbf0350a",
  "manifest": "8bb4fa8ad32410f2fbee755fe840ed6ca3e698fc",
  "contract": "a628abd601395486a98edac54ef3d79f61c07217",
  "files": {
    "preflight": "0c36db0401d23bbf840ca96dfb2ee039dceacb08",
    "checker": "4889e05b4ab8a8e39e67d72748d94bea64763d67",
    "collector": "a8f755e81e6b8a512002bfac9b4dceb737aa907d",
    "workflow": "abc654fef6f6477978326b30aa595c3ad6d8ddd4",
    "registry": "525e8fc1362b37e1f3a5053045ca6b52ea554c41",
    "inverse": "38e41fab384b60089c33053e918d9c1d50103fc4"
  },
  "mechanical_record": "bacec574d3b01db06af07f9285e30c082c2fb8fb",
  "checks": [
    {
      "name": "five exact forward and inverse pairs",
      "pass": true,
      "detail": [
        {
          "role": "preflight",
          "stages": 8,
          "occurrences": 8,
          "forward": true,
          "inverse": true,
          "all_intermediate_hashes": true
        },
        {
          "role": "checker",
          "stages": 12,
          "occurrences": 17,
          "forward": true,
          "inverse": true,
          "all_intermediate_hashes": true
        },
        {
          "role": "collector",
          "stages": 3,
          "occurrences": 9,
          "forward": true,
          "inverse": true,
          "all_intermediate_hashes": true
        },
        {
          "role": "workflow",
          "stages": 14,
          "occurrences": 28,
          "forward": true,
          "inverse": true,
          "all_intermediate_hashes": true
        },
        {
          "role": "registry",
          "stages": 1,
          "occurrences": 1,
          "forward": true,
          "inverse": true,
          "all_intermediate_hashes": true
        }
      ]
    },
    {
      "name": "all38 stages and63 original occurrences",
      "pass": true,
      "detail": {
        "stages": 38,
        "occurrences": 63
      }
    },
    {
      "name": "all60 referenced CORE APIs resolve",
      "pass": true,
      "detail": [
        "APPLICATION_ACCEPTANCE_AUTHORITIES",
        "APPLICATION_ACCEPTED_IMPORTS",
        "APPLICATION_ACCEPTED_KEYS",
        "APPLICATION_ACCEPTED_MODULES",
        "APPLICATION_ACCEPTED_SOURCE_BLOBS",
        "APPLICATION_AUDITS",
        "APPLICATION_AUTHORITY_HELPERS",
        "APPLICATION_BLOBS",
        "APPLICATION_ENDPOINTS",
        "APPLICATION_EXPLICIT_ARGUMENT_COUNTS",
        "APPLICATION_IMPORTED_KEYS",
        "APPLICATION_IMPORTED_MODULES",
        "APPLICATION_IMPORTS",
        "APPLICATION_KNOWN_ABSENT_KEYS",
        "APPLICATION_MODULES",
        "APPLICATION_MODULE_DONORS",
        "APPLICATION_OWNER_DONORS",
        "APPLICATION_OWNER_PINS",
        "APPLICATION_PACKET",
        "APPLICATION_PROJECT",
        "APPLICATION_PROVENANCE_ONLY_MODULES",
        "APPLICATION_PUBLIC_TYPES",
        "APPLICATION_RESULT_TYPES",
        "APPLICATION_RETAINED_NOT_IMPORTED_MODULES",
        "APPLICATION_RUNTIME",
        "APPLICATION_SHARED_MODULES",
        "APPLICATION_SOURCE_AUDITS",
        "APPLICATION_SUCCESS",
        "APPLICATION_SUPPORT_FILES",
        "AXIOMS",
        "CONTROLS",
        "CONTROL_PINS",
        "FOUNDATION",
        "LEDGER",
        "PRODUCERS",
        "PRODUCER_TAGS",
        "TOOLCHAIN",
        "application_input_path",
        "build_paths",
        "check_record",
        "declared_audits",
        "expected_manifest",
        "git_blob",
        "installed_file_fingerprint",
        "load_pinned_parser",
        "object_stem",
        "observed_ledger_membership",
        "parse_json",
        "producer_history",
        "producer_metadata",
        "producer_receipt",
        "record",
        "regular_bytes",
        "replay_key",
        "require_application_audit_contract",
        "require_application_target_pins",
        "safe_path",
        "sha",
        "source_path",
        "validate_report"
      ]
    },
    {
      "name": "all38 literal intake fields resolve",
      "pass": true,
      "detail": [
        "absent_accepted_ledger_keys",
        "acceptance_authorities",
        "accepted_module_keys",
        "authority_helpers",
        "candidate_base_commit",
        "candidate_manifest",
        "carrier_commit",
        "complete_source_public_types",
        "dependency_donors",
        "dependency_original_files",
        "explicit_endpoint_argument_counts",
        "foundation_entry_present_in_original_ledger",
        "imported_module_keys",
        "installed_dependency_fingerprints",
        "installed_original_files",
        "known_absent_accepted_ledger_keys",
        "live_ledger",
        "observed_ledger_membership",
        "original_bindings",
        "original_producer_histories",
        "original_raw_receipts",
        "preserved_original_ledgers",
        "producers",
        "protected_absent_agents_files",
        "protected_checkout_files",
        "provenance_only_modules",
        "public_result_types",
        "requested_new_audits",
        "retained_not_imported_modules",
        "schema",
        "separately_accepted_keys_absent_from_live_ledger",
        "shared_original_source_product_sets",
        "status",
        "target_ledger_entry_absent",
        "target_modules",
        "target_products_absent",
        "used_original_files",
        "validated_install_plan"
      ]
    },
    {
      "name": "all32 acceptance fields retained",
      "pass": true,
      "detail": [
        "source_commit",
        "status",
        "fresh_modules",
        "fresh_replay_keys",
        "audited_endpoints",
        "observed_axioms",
        "dependency_identities_unchanged",
        "imported_module_keys",
        "original_dependency_products_and_stat_fingerprints_unchanged",
        "original_dependency_product_count",
        "explicit_endpoint_argument_counts",
        "complete_source_public_types",
        "public_result_types",
        "retained_not_imported_modules",
        "original_producers",
        "original_producer_histories",
        "original_bindings",
        "original_raw_receipts",
        "original_authority_helpers",
        "original_live_ledger",
        "known_absent_accepted_ledger_keys",
        "observed_ledger_membership",
        "absent_accepted_ledger_keys",
        "separately_accepted_keys_absent_from_live_ledger",
        "shared_original_source_product_sets",
        "preserved_original_ledgers",
        "foundation_entry_present_in_original_ledger",
        "fresh_build_products",
        "unexpected_dependency_build_log_lines",
        "provenance_only_modules",
        "evidence_limit",
        "scope_limit"
      ]
    },
    {
      "name": "selected registry has exactly one new owner",
      "pass": true,
      "detail": "Actual196ZeroGapNineFifteenCentralOneAncestry"
    },
    {
      "name": "four roots preserve exact dependency order",
      "pass": true,
      "detail": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne"
      ]
    },
    {
      "name": "four selected full audits only",
      "pass": true,
      "detail": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible"
      ]
    },
    {
      "name": "preflight source prints use exact independent map",
      "pass": true,
      "detail": "Source print counts4/1/1/1; full selected audit counts1/1/1/1."
    },
    {
      "name": "checker source prints use exact independent map",
      "pass": true,
      "detail": "No source print is mistaken for an additional official endpoint audit."
    },
    {
      "name": "full23/17/26/13 types checked without specialization",
      "pass": true,
      "detail": [
        23,
        17,
        26,
        13
      ]
    },
    {
      "name": "fresh canonical build scope4",
      "pass": true,
      "detail": 4
    },
    {
      "name": "four FIRST SAME-object official replays",
      "pass": true,
      "detail": "Every requested key must equal the actual olean/trace key and ledger entry."
    },
    {
      "name": "four full selected endpoint audits",
      "pass": true,
      "detail": "Exact selected names, no partial audit."
    },
    {
      "name": "all28 fresh products absent before and present after",
      "pass": true,
      "detail": 28
    },
    {
      "name": "all210 original products byte and full-stat protected",
      "pass": true,
      "detail": "Both content and filesystem identity enforced."
    },
    {
      "name": "thirty retained identities versus22 imported report sources",
      "pass": true,
      "detail": "All30 authentic; only actual22 required in the new canonical import report."
    },
    {
      "name": "genuine5937 ledger plus exactly four fresh keys",
      "pass": true,
      "detail": "No old accepted keys inserted."
    },
    {
      "name": "original3888 history ledger remains separate",
      "pass": true,
      "detail": "Both raw ledgers preserved; only uniform installed."
    },
    {
      "name": "Foundation absence and dynamic memberships unchanged",
      "pass": true,
      "detail": "Other selected membership facts are observed from original bytes."
    },
    {
      "name": "both complete original2/2/2 validations preserved",
      "pass": true,
      "detail": "No global fresh-count replacement changed original scopes."
    },
    {
      "name": "complete original raw custody and histories retained",
      "pass": true,
      "detail": "Raw report/acceptance/binding identities and compiled-core history remain separate."
    },
    {
      "name": "five authority helper identities enforced",
      "pass": true,
      "detail": "Helper bytes remain unchanged."
    },
    {
      "name": "twenty owner identities and three shared-module products protected",
      "pass": true,
      "detail": "No original ownership/source rewrite."
    },
    {
      "name": "exact-token no-old-build guard unchanged",
      "pass": true,
      "detail": "Built/Rebuilt/Building/Compiling accepted modules rejected without prefix collisions."
    },
    {
      "name": "preflight preserves direct-parent and exact fresh additions",
      "pass": true,
      "detail": "No prior target source or registry admitted."
    },
    {
      "name": "all canonical controls and toolchain protected",
      "pass": true,
      "detail": "Verifier/parser/toolchain/Lake/registry policy remain pinned."
    },
    {
      "name": "failed outcomes preserve both consumed original trees",
      "pass": true,
      "detail": "Both full consumed maps copied and checked."
    },
    {
      "name": "raw pins and existing diagnostic body retained",
      "pass": true,
      "detail": "Computed raw identities distinct from semantic stdout."
    },
    {
      "name": "collector and upload run on failure",
      "pass": true,
      "detail": "No success inference from a partial artifact."
    },
    {
      "name": "reviewed fail-closed installer block byte-exact",
      "pass": true,
      "detail": "Bounded curl saved-script installation and executable checks preserved."
    },
    {
      "name": "restoration300 seconds retained",
      "pass": true,
      "detail": "Only current native CPU/wall budget changes."
    },
    {
      "name": "native900 CPU and wall, job25 minutes",
      "pass": true,
      "detail": "Exact root-authorized three resource-line delta."
    },
    {
      "name": "8GiB and serial1 unchanged",
      "pass": true,
      "detail": {
        "memory_kib": 8388608,
        "serial": 1
      }
    },
    {
      "name": "only two exact original artifact downloads",
      "pass": true,
      "detail": "Original uniform/history IDs are pinned by metadata and full binding."
    },
    {
      "name": "read-only workflow permissions and no exporter",
      "pass": true,
      "detail": "No extra carrier publication or ref operation."
    },
    {
      "name": "canonical verifier and step ordering preserved",
      "pass": true,
      "detail": "Restore, canonical verification, check, failure-capable collection."
    },
    {
      "name": "inactive review scope only",
      "pass": true,
      "detail": "Static source/inverse review; no Python/controller/native/provider/ref execution."
    }
  ],
  "check_count": 38,
  "corrections": [],
  "scope": {
    "fresh": 4,
    "first_replays": 4,
    "full_audits": 4,
    "arguments": [
      23,
      17,
      26,
      13
    ],
    "source_print_counts": [
      4,
      1,
      1,
      1
    ],
    "imports": 22,
    "restored": 30,
    "products": 210,
    "files": 211,
    "owners": 20,
    "live_ledger_original_bytes": 5937,
    "history_ledger_original_bytes": 3888
  },
  "independence": "The reviewer authored CORE and did not author the five companion adaptations; Strip independently reviews CORE.",
  "limits": "This verdict covers exact source, inverse, interfaces and custody controls. It does not claim native compilation, runtime fit or accepted mathematical results.",
  "operation_scope": {
    "native": 0,
    "controller_execution": 0,
    "original_log_or_payload_acquisition": 0,
    "ref_mutation": 0
  },
  "base_commit": null
}
