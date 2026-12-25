{
  "schema": "serotine90-two-inverses-successor-width-repair-v1",
  "status": "SOURCE_ONLY_PENDING_CANONICAL_RETRY",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses",
  "original_source_git_blob": "04845735edddd48f77c8e2bd3eda99c70fd376c1",
  "repaired_source_git_blob": "1e61d605459decad89e9b922461df5e1fe1f64f1",
  "repaired_source_bytes": 16188,
  "production_timeout": {
    "source_commit": "e7ed0790f45139fff9a6f4822577df4a6ba49b91",
    "run_id": 51692500676,
    "job_id": 159794091346,
    "raw_log_git_blob": "b1df36ae166079b2dd40b98767a1c42d994c4660",
    "exit_code": 124,
    "wall_cap_seconds": 300,
    "original_report_status": "incomplete"
  },
  "isolated_diagnostic": {
    "source_commit": "788a73008ab4a907f60e391b2a1aa2ddfd9cdbf6",
    "run_id": 51694276191,
    "job_id": 159800042487,
    "record_git_blob": "f0af44a8d280b278d2260a5a044b27ce89fb26d2",
    "stdout_git_blob": "97544b586bba7d7da25c12db3433ef1380dc39b0",
    "stdout_bytes": 963870,
    "stdout_sha256": "aec598063d6bf4509426edc7e9f2b4ced7d76a05dc03fcebecbb97073d6416a4",
    "raw_log_git_blob": "479853c0e4d8a4f44cca8e43a12e50e56c496cbc",
    "compiler_invocations": 1,
    "elapsed_seconds": 20.808,
    "diagnostic_heartbeat_limit": 200000,
    "first_error": "Original line295:4: deterministic timeout at whnf while changing the concrete eighth iterate's width.",
    "later_errors": "Enclosing theorem at203:32 exhausted the same heartbeat budget; missing declaration at363 was a cascade.",
    "finite_certificates": "The four closed finite certificates elaborated before the first error.",
    "accepted_dependencies": "All15 original accepted files retained their bytes/stat fingerprints; no old build or replay.",
    "acceptance": false
  },
  "bounded_prior_api_check": {
    "foundation_source_git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "one_inverse_source_git_blob": "e5e0b5e6feeaf444e3a1381efe4fa5b43afe89f0",
    "finding": "The inspected imported source provides the iterPairs successor tuple definition but no separate public successor-width theorem."
  },
  "private_helper_added": "private theorem iterPairs_width_succ_of_zero\n    (q : Nat → Nat) (L t : Nat)\n    (hc : carry (iterPairs q L t).2 (iterPairs q L t).1 = 0) :\n    (iterPairs q L (t+1)).1 = (iterPairs q L t).1 := by\n  change nextWidth (iterPairs q L t).2 (iterPairs q L t).1 =\n    (iterPairs q L t).1\n  simp only [nextWidth, hc, if_true]\n\n",
  "exact_public_proof_replacement": {
    "before": "    change nextWidth (iterPairs p 32 7).2 (iterPairs p 32 7).1 = 34\n    simpa only [nextWidth, hc7, if_true] using hW7",
    "after": "    exact (iterPairs_width_succ_of_zero p 32 7 hc7).trans hW7"
  },
  "preserved": {
    "public_statement": true,
    "imports": true,
    "global_options": true,
    "maxHeartbeats": 16000000,
    "finite_tables_and_decide_proofs": true,
    "same_numeric_seed_and_pair_history": true,
    "ordered_public_audits": [
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses.fixed_controls_have_two_nongrowth_ancestors"
    ]
  },
  "source_identity_check": "Removing the private helper and reversing the one two-line replacement reproduces original04845735 byte-for-byte.",
  "review": "Independent narrow source review by zero_gap_review: PASS. The symbolic successor equation matches original Foundation.iterPairs and nextWidth; hc7 specializes to the same p/history, and Eq.trans with hW7 yields width8=34. Inverse patch recovers04845735 byte-for-byte. Public header/imports/options/tables/audit unchanged. Native/ref0; actual performance remains for canonical retry.",
  "repair_native_invocations": 0,
  "repair_ref_mutations": 0,
  "new_mathematical_results": 0,
  "limits": "No limit increase, enumeration, public statement weakening, or extra endpoint. Native acceptance remains pending."
}
