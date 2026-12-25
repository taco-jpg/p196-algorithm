{
  "status": "SOURCE_API_REVIEW_PASS",
  "source_blob": "01ce71e70cd09dab227668c3253b01eb58025773",
  "source_bytes": 7896,
  "source_module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
  "sole_import": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
  "import_source_blob": "0cc7a036dda6ec49aaf2334f5046138446a44c71",
  "reviewer": "/root/zero_gap_review",
  "endpoints": [
    "physical_state21_first_non_nine_before_centre",
    "physical_state21_centre_exit",
    "physical_state21_odd_centre_exit_is_eighteen"
  ],
  "checked_obligations": {
    "interval_selection": "Induction on d selects the first non-nine in [u,u+d), or proves the whole interval nine; the successor bound is definitionally u+d+1.",
    "centre_cut": "For positive N and 2*u<=N, the cut c=(N+1)/2 is reachable from u and satisfies c<=N. If N is even, N-c=c; if odd, N/2 belongs to the candidate interval.",
    "even_contradiction": "The inclusive endpoint ports at c force the same carry e c to equal both zero and one.",
    "odd_contradiction": "An all-nine interval includes the unique central coefficient; Admissible centre parity excludes nine.",
    "witness_bound": "v<(N+1)/2 implies 2*v<N, and consequently v<N. This is strict before the even centre cut and permits the odd central column.",
    "physical_composition": "The second endpoint passes the same witness and open nine strip to physical_state21_first_non_nine, preserving all six ports and all three successor-nine rows.",
    "odd_centre_label": "The source centre is even, excluding 9 and17. A centre14 with e-low0 emits h-centre8; h-low0 then gives reflected outgoing carry0, contradicting its actual high port1. The retained label is18.",
    "tuple_and_aliases": "State21Ports projections, hmirror orientations, literal successor h, and all source/inlet indices agree with the imported APIs.",
    "resource_scope": "All new geometry arithmetic is confined to small Nat-only helper contexts; no new graph census or original-dependency proof replay."
  },
  "actionable_source_issues": [],
  "native_compiler_invocations": 0,
  "ref_mutations": 0,
  "canonical_acceptance": "PENDING",
  "production_gate_success_inferred": false
}
