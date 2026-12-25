{
  "status": "SOURCE_ONLY_REPAIR_REVIEW_PASS",
  "task": "EvenCentre fixed-control syntax repair",
  "original_source_git_blob": "9f1da2e047817cf376796dde335ca45470e686fe",
  "repaired_source_git_blob": "580266315617fa67a0153ca01d7f2026b12fb07d",
  "exact_comparison": {
    "exact_one_character_repair": true,
    "reverse_recovers_original": true,
    "old_bytes": 3017,
    "new_bytes": 3016
  },
  "actual_diagnostic_context": {
    "run_id": 51699665230,
    "artifact_id": 17814920377,
    "reported_control_error_location": "53:61",
    "scope": "Parser rejected declaration doc-comment placed before scoped set_option. No target official replay or audit occurred."
  },
  "change": "Only the opening '/-- The first non-nine e coefficient' becomes '/- The first non-nine e coefficient'.",
  "preserved": "All Lean commands, imports, options, finite certificate statements/proofs, public theorem and audit command are byte-identical.",
  "verification_status": "Source-only review. Canonical retry remains required; cached EvenCentre build products are unaccepted until their first official replay and audits.",
  "compiler_invocations": 0,
  "ref_mutations": 0
}
