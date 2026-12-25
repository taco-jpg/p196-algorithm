{
  "status": "SOURCE_ONLY_RETRY_COMPANIONS_SAVED",
  "packet": "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre",
  "intake_git_blob": "03773c5fdd936886387fe107e8e1c6acdc2746e5",
  "manifest_git_blob": "b30eaf52b956abe6c9bba8c90da465d5e6e9125c",
  "companions": [
    {
      "file": "check_result.py",
      "sha": "deace11612e30f854e2551a10b4091abc72c4ebf",
      "bytes": 12140
    },
    {
      "file": "preflight.py",
      "sha": "2784cff2dea928ba90c85eefcd1bf23a4e16bfbe",
      "bytes": 4743
    },
    {
      "file": "collect_evidence.py",
      "sha": "810a357ca34c30a3f23bab57b7a6eb506bce2cfe",
      "bytes": 6608
    },
    {
      "file": "workflow.yml.txt",
      "sha": "663892542b9a4dc5a0c67d8c0d6c23ad58825207",
      "bytes": 6091
    },
    {
      "file": "registry.json.txt",
      "sha": "b3b64936b746af3ed329d04f0001d1119054239a",
      "bytes": 2036,
      "unchanged": true
    }
  ],
  "static_checks": {
    "native_invocations": 0,
    "referenced_api_count": 55,
    "missing_api_references": [],
    "target_count": 2,
    "audit_count": 3,
    "registry_unchanged": true,
    "registry_order_matches": true,
    "base": "15b6fff313427a4341008edfe5c130108895da47",
    "sources": [
      "75306eeac42b7d9a5d56099e008722fa9884cabf",
      "580266315617fa67a0153ca01d7f2026b12fb07d"
    ],
    "accepted_inputs": 232,
    "pending_even_products": 7,
    "total_original_files": 239,
    "single_download": 1,
    "single_canonical_call": 1,
    "transport_artifact": 17814920377,
    "pending_not_accepted": true
  },
  "provenance": {
    "downloaded_failed_artifact_id": 17814920377,
    "accepted_authority_subdirectory": "original/alternation",
    "accepted_authority_artifact_id": 17813303563,
    "compiled_even_centre_official_acceptance": false,
    "failed_control_partial_output_installed": false
  },
  "preserved_guards": [
    "Both targets require first official replays and all three endpoint audits.",
    "All 231 accepted dependency products retain original bytes and filesystem fingerprints.",
    "All seven pending EvenCentre products retain original bytes and filesystem fingerprints.",
    "The live ledger is the original accepted ledger plus exactly the two new replay keys.",
    "Any accepted-import or EvenCentre rebuild log line rejects the result.",
    "Complete accepted and failed-packet consumed files are archived separately."
  ],
  "source_repair_review_blob": "a4d359aa48c6e9832d53e0eec63840f4518f0e1d",
  "native_invocations": 0,
  "branch_ref_mutations": 0,
  "limitation": "Controller source preparation only; independent review and the actual canonical retry remain required."
}
