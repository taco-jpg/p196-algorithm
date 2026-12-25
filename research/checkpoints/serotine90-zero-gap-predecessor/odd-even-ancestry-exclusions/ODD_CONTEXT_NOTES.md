{
  "status": "SOURCE_ONLY_REPAIRED_PENDING_INDEPENDENT_FINAL_REVIEW",
  "source_git_blob": "0251e125cfc3f3ce34c1f70c93e7a07984e5451a",
  "preceding_source_git_blob": "32feaa3946ab2d5fbcd6dd42c73102d7b96c7554",
  "original_failed_source_git_blob": "8e33aa3306f724c8005ef6962661250c3017ff09",
  "issue": "Variable-name subst may select an earlier quotient equality instead of the intended literal branch equality.",
  "correction": "Select the equality hypothesis explicitly: hb0, hb1, hc1.",
  "exact_change_count": 5,
  "changed_declarations": [
    "growth_five_five_nine_delay",
    "growth_one_six_seven_delay"
  ],
  "preserved": "Every other byte of 32fe, including all public types, arithmetic cases, the five isolated helpers, the physical wrapper, complete downstream suffix, audit, imports, local maxHeartbeats 2000000.",
  "minimal_delta_git_blob": "fc1756b8699ca350ab588d7792910f978301b78d",
  "preceding_complete_delta_git_blob": "c8daf92e0f595db74ebb467a3a76b7f92b9ab364",
  "preceding_mathematical_notes_git_blob": "e9b557426d67e334a51c4882e9e01a3dd02d24ee",
  "original_timeout_review_git_blob": "46004ebd42639dca264adff602bcd4ebe3708976",
  "provenance": "Correction requested by independent current_gaps source review, which inspected Lean v4.19 Meta.subst hypothesis-name support.",
  "verification": {
    "source_readback_exact": true,
    "delta_readback_exact": true,
    "complete_inverse_exact": true,
    "nonlisted_bytes_unchanged": true,
    "native_invocations": 0,
    "ref_mutations": 0,
    "artifact_payload_acquisitions": 0
  },
  "limitation": "The timeout remains unlocalized. No runtime improvement or acceptance is asserted."
}
