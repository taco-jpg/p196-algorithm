{
  "task": "p196-r90-state21-first-exit-source-lift",
  "claim": "Serotine5798/fence1",
  "status": "BOUNDED_SOURCE_API_AND_MATHEMATICAL_REVIEW",
  "accepted_sources_reviewed": [
    {
      "module": "ZeroGapMarkerState21SourceAlternation",
      "source_git_blob": "904e2e5ffb164039fa4b1c02b33fdda66544d053",
      "accepted_commit": "5da59ff2c96ce85b8b4fc77bcfd03453156941a0"
    },
    {
      "module": "ZeroGapMarkerState21SourceNeighbours",
      "source_git_blob": "1a697e7d6fec2473d9a9340e5da396d29e63c88d"
    },
    {
      "module": "P196.Foundations.IncomingCarry",
      "source_git_blob": "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8"
    },
    {
      "module": "P196.Foundations.LychrelDigitSums",
      "source_git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2"
    }
  ],
  "overlap_findings": [
    "SourceAlternation has private growth_current_data: GrowthBoundary implies g_i<=9 and e_i+10*c_g(i+1)=g_i+10.",
    "The public SourceAlternation endpoints retain the preceding g-nine, closed g low-one/high-zero cut, and source alternation, but not a general exit-column source-lift conclusion.",
    "The public SourceNeighbours scalar theorem applies to the original e-next-four slice and gives a union of output labels; its earlier-output-four premise is not valid after arbitrary emitted nines.",
    "No duplicate public arbitrary-position boundary lift was found in this bounded set. This is not a repository-wide absence claim."
  ],
  "direct_public_apis": [
    "FoldedDecimal.folded_carry_transition",
    "FoldedDecimal.next_column_overflow_interior",
    "FoldedDecimal.carry_bounded",
    "IncomingCarry.column_transfer_ne_iff",
    "ZeroGapMarkerState21SourceAlternation.physical_four_marker_source_centre_exit",
    "ZeroGapMarkerSecondGrowth.first_marker_two_step_output"
  ],
  "boundary_specification": {
    "history": "q width L -> g width W=L+1 -> e width N=L+2, at the SAME accepted exit v",
    "phase": "r is the residue 4 or 5 of q_(v-1)",
    "actual_ports": "a=c_q(v)=c_q(L-v+1), b=c_q(L-v), d=c_q(v+1)",
    "source_relation": "g_v+10*d=q_v+r+b",
    "growth_relation": "e_v+10*c_g(v+1)=g_v+10",
    "growth_bound": "g_v<=9 follows from actual high-zero at W-v",
    "corrected_output": "e_v=14,17,18 forces g_v=4,7,8 respectively and c_g(v+1)=0; g_v=14 is impossible",
    "required_indices": [
      "v>=j+2 and 2*v<=L give v<L",
      "(v-1)+1=v",
      "L-(v-1)=L-v+1"
    ]
  },
  "pending_verification": "The new SourceExitLift Lean module is being authored separately. No new theorem acceptance is asserted by this review.",
  "native_compiler_invocations": 0,
  "repository_ref_mutations": 0,
  "graph_or_transition_census": false
}
