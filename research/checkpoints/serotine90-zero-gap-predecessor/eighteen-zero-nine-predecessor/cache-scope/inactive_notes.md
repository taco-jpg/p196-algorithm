{
  "schema": "p196-r90-neutral-original-cache-data-wrapper-author-notes-v1",
  "status": "COMPLETE_INACTIVE_PREPARATION_PEER_REVIEW_PENDING",
  "task": "Isolated data-only recovery of three already accepted N152 source/object dependencies; no new proof work.",
  "source_custody_handoff": "dce8400bbfc584268e0f5e2b24983ebf1e31020e",
  "files": {
    "driver": "04239de69417b9628da27d565e3bc67ae98358d9",
    "plan": "f32b61999e249826c4463d4169a2c4999b97b8d7",
    "workflow": "6b75a54fa677884fcc6209e48e43b9d83546b80c",
    "inventory": "a3197a8b8c24e750bccd554bb41d0f379f6f8a68",
    "custody_handoff": "dce8400bbfc584268e0f5e2b24983ebf1e31020e"
  },
  "exact_readbacks": true,
  "original_source_object_limit": "PrefixLift gives genuine exact accepted source/.olean pairs. Its949-member table has zero traces and lacks18 other Lake products for these modules. This recovery does not relabel that acceptance or invent missing hashes.",
  "candidate_cache": {
    "key": "lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-bda1a0c169131c1970327fdbf53c553123af75a8-51654400414-1",
    "path": "lean/.lake",
    "original_run": 51654400414,
    "original_job": 159668072712,
    "observed_bytes": 58213161,
    "availability": "UNOBSERVED",
    "branch_access": "UNOBSERVED",
    "original_log": "3018f2beb57853d05812bc58667d58100b67cc18",
    "original_workflow": "7b619f52a597679f045c5282d7b4c51fbbc82254"
  },
  "action_semantics": {
    "primary_docs": [
      "https://api.github.com/repos/actions/cache/contents/restore/action.yml?ref=v4",
      "https://api.github.com/repos/actions/cache/contents/README.md?ref=v4"
    ],
    "observed_outputs": [
      "cache-hit",
      "cache-primary-key",
      "cache-matched-key"
    ],
    "requirement": "The cache-hit output must be literal true, both keys must equal the full recorded key, and the restore action outcome must be success.",
    "scope_limit": "Official v4 documentation states cache matching depends on key, version and branch. The source save was on another research branch; checkout of its source commit does not change the recovery job's branch context. A miss is therefore a real possibility and remains a failure. No alternate branch/ref or cache transport is silently used.",
    "restore_path": "The exact original lean/.lake path is retained for cache version compatibility. This is an isolated temporary data job with no compiler/checker; there is no downstream active proof installation.",
    "no_fallback": "No restore-keys, save action or combined cache action is present. Any partial/other match is rejected before inventory."
  },
  "workflow_sequence": [
    "Checkout only the future isolated controller commit.",
    "Require a bound clean direct parent, exact isolated branch, only data-packet/workflow changes, absent cache/historical-checkout paths, exact inventory/driver/custody pins.",
    "Checkout the fixed historical bda1a0c source commit separately and check all three exact source bytes/Git blobs.",
    "Request the one original cache through actions/cache/restore@v4.",
    "Always preserve raw restore outputs; reject missing, partial, failed or mismatched transports.",
    "Run unchanged a319 inventory with full stdout/stderr capture and300s/8GiB limits.",
    "Always preserve packet, raw records, selected inventory, all observed original source/product bytes and optional ledger, including failure/mismatch cases.",
    "Upload the actual data-only artifact; no cache-save post action exists."
  ],
  "failure_preservation": "The finalizer preserves all21 observed paths and three sources independently even when the original inventory stops at a source/object mismatch. Raw outcomes, guard errors, partial inventory and full inventory stdout/stderr remain in the artifact. Missing files are explicit. A cache miss never becomes a complete inventory or proof acceptance.",
  "identity_guards": "The three sources must match the pinned source SHA256/Git blobs, and all three oleans must match existing accepted object SHA256 values. All other product hashes are newly observed original-data identities, not invented historical pins. Before/after byte/stat checks protect source/product reads; the optional original ledger is copied unchanged with absent entries retained.",
  "data_only_limits": {
    "compiler": 0,
    "Lake": 0,
    "Lean": 0,
    "official_checker": 0,
    "official_replay": 0,
    "cache_save": 0,
    "ledger_insertions": 0,
    "new_mathematical_acceptance": 0
  },
  "author_checks": [
    {
      "name": "inventory_unchanged",
      "pass": true
    },
    {
      "name": "guarded_base",
      "pass": true
    },
    {
      "name": "exact_branch",
      "pass": true
    },
    {
      "name": "single_restore",
      "pass": true
    },
    {
      "name": "no_save_action",
      "pass": true
    },
    {
      "name": "no_restore_keys",
      "pass": true
    },
    {
      "name": "same_cache_path",
      "pass": true
    },
    {
      "name": "literal_observed_key",
      "pass": true
    },
    {
      "name": "exact_action_outputs",
      "pass": true
    },
    {
      "name": "four_driver_modes",
      "pass": true
    },
    {
      "name": "historical_source_commit",
      "pass": true
    },
    {
      "name": "full_inventory_output",
      "pass": true
    },
    {
      "name": "always_raw_restore_and_evidence",
      "pass": true
    },
    {
      "name": "no_proof_command",
      "pass": true
    },
    {
      "name": "driver_only_git_subprocess",
      "pass": true
    },
    {
      "name": "no_driver_network",
      "pass": true
    },
    {
      "name": "three_modules_twenty_one_products",
      "pass": true
    },
    {
      "name": "no_ledger_synthesis",
      "pass": true
    },
    {
      "name": "proof_acceptance_false",
      "pass": true
    },
    {
      "name": "inventory_context_independent",
      "pass": true
    },
    {
      "name": "zero_execution",
      "pass": true
    }
  ],
  "remaining_binding": {
    "base_commit": null,
    "root_actions": "Review this complete inactive packet with a peer; bind only the clean parent in recovery-plan.json, inspect other existing workflow triggers for the isolated branch, and verify the exact tree before any activation.",
    "no_activation_performed": true
  },
  "output_statuses": [
    "ORIGINAL_INPUT_DATA_RECOVERED_NOT_ACCEPTANCE",
    "DATA_RECOVERY_FAILED_NOT_ACCEPTANCE"
  ],
  "next_use_limit": "Recovered raw product/trace/ledger data requires a separate reviewed accepted-input custody decision. This wrapper makes no canonical theorem-acceptance claim.",
  "nonactions": {
    "controller_execution": 0,
    "cache_lookup": 0,
    "cache_restore": 0,
    "payload_download": 0,
    "workflow_creation_in_tree": 0,
    "branch_creation": 0,
    "ref_mutations": 0
  }
}
