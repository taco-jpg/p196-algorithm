{
  "schema": "serotine90-state21-nine-strip-alias-repair-v1",
  "status": "SOURCE_ONLY_PENDING_CANONICAL_RETRY",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
  "original_source_git_blob": "0cc7a036dda6ec49aaf2334f5046138446a44c71",
  "repaired_source_git_blob": "292603a7227de020e7034a8bfc683f8b91bd63c1",
  "repaired_source_bytes": 12830,
  "actual_failure": {
    "source_commit": "f71190472b69cf867a2d6e1bab59b77545603237",
    "run_id": 51694848288,
    "job_id": 159801889439,
    "raw_log_git_blob": "a4edb723756445f4d20537782a8eb43594a28e21",
    "lines": [
      69,
      133
    ],
    "observed": "Both haK proofs retained the nextWidth conditional on carry h N because hc1 had the syntactically expanded nextColumns e N form.",
    "accepted_inputs": 29,
    "new_target_acceptance": false,
    "centre_exit_attempted": false
  },
  "exact_replacement": {
    "before": "  have haK : Admissible N k := by\n    simpa only [nextWidth, hc1, if_true] using\n      NormalizationBridge.admissible_next h N haH",
    "after": "  have haK : Admissible N k := by\n    have hcH : carry h N = 0 := hc1\n    simpa only [nextWidth, hcH, if_true] using\n      NormalizationBridge.admissible_next h N haH",
    "changedOccurrences": 2,
    "unchangedAliasNormalizedOccurrence": 1
  },
  "preserved": {
    "public_statements": true,
    "imports": true,
    "options": true,
    "finite_tables": true,
    "three_ordered_audits": true,
    "all_other_proof_sites": true
  },
  "third_matching_text_site": {
    "original_line": 265,
    "changed": false,
    "reason": "The original change at248 and intro at251 already give hc1 the literal carry h N=0 type."
  },
  "centre_exit_check": {
    "source_git_blob": "01ce71e70cd09dab227668c3253b01eb58025773",
    "changed": false,
    "identical_alias_site_found": false,
    "actual_site": "Its sole admissible_next conversion at169-171 applies to e with literal hc0: carry e N=0. No haK conversion occurs."
  },
  "byte_identity_check": "Reversing the two replacements reproduces original0cc7 byte-for-byte.",
  "review": "Independent narrow source review requested from zero_gap_review.",
  "native_invocations": 0,
  "ref_mutations": 0,
  "new_mathematical_results": 0
}
