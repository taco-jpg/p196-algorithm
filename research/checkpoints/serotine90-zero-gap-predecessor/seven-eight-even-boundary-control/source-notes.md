{
  "schema": "p196-r90-f8-even-boundary-width30-source-handoff-v1",
  "status": "COMPLETE_LEAN_SOURCE_UNCOMPILED",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
  "source": {
    "git_blob": "c8d49502c88190a2303c140be6ecf1bf260d715d",
    "bytes": 10514,
    "lines": 244,
    "readback_exact": true
  },
  "imports": [
    "P196.Foundations.LychrelDigitSums"
  ],
  "ordered_audits": [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.even_source_boundary_control"
  ],
  "native_scope": {
    "new_modules": 1,
    "first_official_replays": 1,
    "audits": 1,
    "performed_here": 0
  },
  "provenance": {
    "original_width26_source": "58d94a7cda32b1db6b8f0ba63223987b8ad781a6",
    "original_width26_preserved": true,
    "new_supplied_six_rows": "d85760ec807884500c354a1ef080d9d3c176f283"
  },
  "mathematical_parameters": {
    "j": 8,
    "u": 10,
    "v": 15,
    "L": 30,
    "W": 31,
    "N": 32,
    "widths": [
      30,
      31,
      32,
      32,
      32,
      32
    ],
    "terminal_carries": [
      1,
      1,
      0,
      0,
      0
    ]
  },
  "public_claims": [
    "Admissible30q with full source prefix[9,9,10,9,9,9,9,9,4,8,7].",
    "q_i=9 for4<=i<8.",
    "SAME rowsq,g,E,H,K,M are defined by literal nextColumns; every actual nextWidth and terminal carry is proved.",
    "Every actual output agrees with the corresponding complete literal row throughout its full actual width.",
    "E9=8,E10=9,allE_i9 for10<=i<15,and(E15,H15,K15,M15)=(10,1,3,7).",
    "At each closed cut10<=i<=15, actual(E,H,K)low=(0,1,1) and reflectedhigh=(1,0,0), with reflection32-i.",
    "Every one of32 finalM coefficients<=9.",
    "Complete source value1000999994876032339578500000099 has residue8mod9, residue2mod3, residue0mod11; public endpoint states nondivisibility by3.",
    "Public geometry states8<30-4,8+2<15,2*15<32,30=2*15,and explicitly29<=30."
  ],
  "source_design": [
    "All six rows are generated from the exact supplied width30 arrays, not global numeric substitution of the width26 source.",
    "Prefix positions6 and7 are now neutral9; the marker/next labels move to8/9/10 while the residue8 and coefficient8 remain8.",
    "Finite collar domain isFin8; first-exit strip domainFin15 with lower10; closed-port domainFin16 with lower10; final boundFin32.",
    "The generic advance_agreement helper is byte-identical to58d94.",
    "The exact bounded checked_transitions theorem is byte-identical to58d94; its current literal rows and widths select the new finite certificates.",
    "First edge is obtained directly from checked_transitions; four sequential advance_agreement calls transport the remaining four edges.",
    "No nested five-step literal decide, sorry, admit, custom axiom, native_decide, or new import.",
    "Private initial/admissibility/prefix/collar/transition/port/value certificates use ordinary decide. Source annotations and public geometry are explicit.",
    "Exactly one #print axioms endpoint. Global options retained unchanged; the two existing local synthInstance.maxSize4096 settings retained."
  ],
  "validation": {
    "bounded_fixed_word_checks": 23,
    "all_passed": true,
    "source_readback_exact": true,
    "native_compilation": "PENDING_ROOT_CANONICAL_GATE"
  },
  "limitation": "This meets the explicit existing width lower bound29<=L. It asserts neither t>=110 nor canonical orbit196 identity, a numeric seed, first-hit age, or an earlier predecessor. Actual age compatibility is not inferred from a width inequality.",
  "actions": {
    "native_runs": 0,
    "ref_mutations": 0,
    "new_claims": 0,
    "new_census": 0,
    "artifact_downloads": 0
  }
}
