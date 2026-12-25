{
  "status": "SOURCE_ONLY_REVIEW_PASS",
  "source_git_blob": "75306eeac42b7d9a5d56099e008722fa9884cabf",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre",
  "imported_source_git_blob": "904e2e5ffb164039fa4b1c02b33fdda66544d053",
  "source_bytes": 9658,
  "endpoints": [
    "physical_state21_even_centre_pair_is_seventeen",
    "physical_four_marker_source_strict_centre_exit"
  ],
  "exact_checks": {
    "strictHeaderIsOnlyNameAndBoundChange": true,
    "soleImport": [
      "import P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation"
    ],
    "audits": [
      "#print axioms physical_state21_even_centre_pair_is_seventeen",
      "#print axioms physical_four_marker_source_strict_centre_exit"
    ],
    "bytes": 9658,
    "forbiddenTokens": false
  },
  "source_review": [
    "The even-centre reflected inlet N-1-v=v+1 is the outgoing low carry of the same physical row.",
    "The generic theorem applies the existing NineStrip label restriction to the same e/h/k/m history.",
    "Label 14 forces h_v=9 and contradicts its outer high carry one; label 18 yields h_v=17,k_v=15,m_v=11.",
    "The strict source theorem retains the same witness and every previous strip/port conclusion from SourceAlternation.",
    "If L=2*v, the first-growth width is 2*v+1. Its retained endpoint ports force g_v=7, contradicting the original admissibility parity condition.",
    "No actionable alias, tuple, index or API mismatch found."
  ],
  "compiler_invocations": 0,
  "kernel_replays": 0,
  "axiom_audits": 0,
  "limitation": "Canonical compilation, same-object replay and endpoint audits remain required. Source review alone is not Lean acceptance."
}
