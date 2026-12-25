{
  "status": "DRAFT_COMPANIONS_SAVED_SOURCE_ONLY",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre",
  "registry": "Actual196ZeroGapMarkerState21EvenCentre",
  "runtime_prefix": "serotine90-state21-even-centre",
  "intake_git_blob": "bba38f7cd93c5ffd61a21d53de1db0efac7e1718",
  "manifest_git_blob": "20de6829f43ec94a0b3fac17a623d3ad353b51e5",
  "companions": [
    {
      "file": "preflight.py",
      "sha": "c4ecd8f5feec6d409448105144f94c8d97876c2c",
      "bytes": 4494
    },
    {
      "file": "check_result.py",
      "sha": "94a3e8edcf05478f37e734a0e569a09bb24524e4",
      "bytes": 8656
    },
    {
      "file": "collect_evidence.py",
      "sha": "dba39cf7d63160216c6d188b720fe293290b11b6",
      "bytes": 4932
    },
    {
      "file": "workflow.yml.txt",
      "sha": "00d6a648bffd8cc64c292db66285db4060ee84c4",
      "bytes": 5798
    },
    {
      "file": "registry.json.txt",
      "sha": "b3b64936b746af3ed329d04f0001d1119054239a",
      "bytes": 2036
    }
  ],
  "static_interface_checks": {
    "source_only": true,
    "native_invocations": 0,
    "api_reference_count": 44,
    "missing_api_references": [],
    "registry_modules_match": true,
    "registry_endpoints_match": true,
    "accepted_dependencies": 33,
    "original_products": 231,
    "installed_with_ledger": 232,
    "fresh_modules": 2,
    "audits": 3,
    "ordered_targets": [
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre",
        "blob": "75306eeac42b7d9a5d56099e008722fa9884cabf"
      },
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl",
        "blob": "9f1da2e047817cf376796dde335ca45470e686fe"
      }
    ],
    "activation_base_pending": true,
    "canonical_invocations": 1
  },
  "original_authority": {
    "source_commit": "5da59ff2c96ce85b8b4fc77bcfd03453156941a0",
    "run_id": 51698192459,
    "artifact_id": 17813303563,
    "fresh_modules": 1,
    "endpoint_audits": 2
  },
  "preserved": {
    "accepted_import_modules": 33,
    "original_build_products": 231,
    "original_products_plus_ledger": 232,
    "original_product_stat_fingerprints": true,
    "source_bytes_and_canonical_controls": true,
    "complete_authority_archive_prefix": "original/alternation/",
    "earlier_structure_and_state21_evidence": true
  },
  "new_scope": {
    "modules": 2,
    "first_official_replays": 2,
    "endpoint_audits": 3
  },
  "unresolved_fields": [
    "candidate-inputs.json.base_commit"
  ],
  "native_compiler_invocations": 0,
  "branch_or_ref_mutations": 0,
  "limitation": "These are controller sources, not a new Lean acceptance. Independent companion review and the root-owned canonical gate remain required."
}
