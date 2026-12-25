{
  "schema": "p196.fixed-complete-even-boundary-control.author-record.v2",
  "status": "COMPLETE_SOURCE_AND_PEER_SOURCE_REVIEW_PASS; LEAN_UNCOMPILED",
  "repository": "taco-jpg/p196-algorithm",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
  "source": {
    "git_blob": "58d94a7cda32b1db6b8f0ba63223987b8ad781a6",
    "utf8_bytes": 10247,
    "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryControl.lean"
  },
  "evidence": {
    "git_blob": "7b3ea87f89b69168ab23a49ea6945c0fcc018aa2",
    "utf8_bytes": 10893
  },
  "reproducer": {
    "git_blob": "9a169e21276b8dcee63ef2d1e0025a28f5fb0aa7",
    "utf8_bytes": 3517
  },
  "exact_readbacks": true,
  "assigned_scope": "One supplied complete F8 word, j=6,v=13,L=26. No additional word enumeration, uniform transfer search, or actual196 reachability claim.",
  "source_shape": {
    "project_imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "public_audits": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.even_source_boundary_control"
    ],
    "literal_rows": 6,
    "literal_edges": 5,
    "new_theorem_modules": 1
  },
  "independent_numeric_result": {
    "j": 6,
    "u": 8,
    "v": 13,
    "L": 26,
    "W": 27,
    "N": 28,
    "widths": [
      26,
      27,
      28,
      28,
      28,
      28
    ],
    "terminal_clock": [
      1,
      1,
      0,
      0,
      0
    ],
    "source_value": "100099948760323395785000099",
    "source_mod9": 8,
    "source_mod3": 2,
    "source_mod11": 0,
    "first_e_non_nine_from8": 13,
    "centre_e_h_k_m": [
      10,
      1,
      3,
      7
    ],
    "all_five_complete_edges_match": true,
    "final_all_28_coefficients_le_nine": true,
    "closed_ports_range": [
      8,
      13
    ],
    "closed_low_e_h_k": [
      0,
      1,
      1
    ],
    "closed_high_e_h_k": [
      1,
      0,
      0
    ]
  },
  "implementation": {
    "representation": "Every q/g/E/H/K/M row is explicit. The public theorem defines the SAME actual forward rows at their proved actual widths.",
    "certificates": "A finite Fin5 certificate checks all five independent literal edges; each dependent Fin successor-width domain covers its entire row.",
    "transport": "The direct q-to-g certificate proves the first edge. Four sequential advance_agreement applications prove the remaining edges, for five total physical edges. No closed finite certificate evaluates a nested five-step term.",
    "value": "The complete26-coefficient DecimalDigits.value is computed directly; no truncation, neutral-shell approximation, or inferred orbit invariant is used.",
    "ports": "All six actual ports are retained on the closed interval8..13, including the exit boundary.",
    "exposure": "The certificate publishes literal data definitions plus one theorem; its other proof helpers are private."
  },
  "checks": [
    {
      "id": 1,
      "name": "Exact rows",
      "result": "Six literal arrays match the assigned q/g/E/H/K/M words, including every reflected coefficient.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 2,
      "name": "Complete finite domains",
      "result": "Initial properties cover Fin26; transition k covers Fin(controlWidth(k+1)); the final bound covers Fin28.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 3,
      "name": "Actual carry clock",
      "result": "Each of the five literal transitions computes its own entire carry recursion. The terminal clock is 1,1,0,0,0.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 4,
      "name": "Actual widths",
      "result": "Every fixed width in the public actual-history lets is separately identified with nextWidth of that SAME actual row.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 5,
      "name": "Physical history transport",
      "result": "The public proof establishes g, then E, then H, then K, then M by bounded congruence. It never substitutes independently chosen inlets.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 6,
      "name": "First marker",
      "result": "q0..5 are 9,9,10,9,9,9, q6=4, q7=8, q8=7. The complete collar 4<=i<6 is retained.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 7,
      "name": "First E exit",
      "result": "E7=8, E8=9, every E_i=9 for8<=i<13, E13=10. Thus the first non9 after index8 is exactly13.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 8,
      "name": "Closed physical ports",
      "result": "For every8<=i<=13 the E/H/K low carries are0/1/1, with reflected carries at28-i equal1/0/0.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 9,
      "name": "Centre profile",
      "result": "At index13 the SAME E/H/K/M coefficients are10/1/3/7.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 10,
      "name": "Global final condition",
      "result": "Every one of the28 actual M coefficients is <=9.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 11,
      "name": "Complete value",
      "result": "The whole source word has value100099948760323395785000099; residues mod9/mod3/mod11 are8/2/0.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 12,
      "name": "Geometry",
      "result": "j=6,v=13,L=26,N=28; j<L-4,u=j+2=8<v,2v<N, L=2v.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 13,
      "name": "Foundation interfaces",
      "result": "Admissible, carry_congr_upto, output_congr_upto, extended_congr_upto, nextColumns, nextWidth, columnSum, reflected were checked against exact accepted Foundation source8a865176625283648a8a20dd2411ed77670eb0a2.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 14,
      "name": "Transport provenance",
      "result": "Only the necessary private advance_agreement proof is reused byte-exact from accepted six-control source6b382f320f878f7d81129d8164208adb7ccd4358. No iterPairs, canonical realization, numeric-seed, or orbit transport infrastructure was copied.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 15,
      "name": "Bounded computation",
      "result": "Ordinary kernel decide is used only on closed literal finite properties. Two local synthInstance.maxSize4096 scopes support finite typeclass synthesis; all proof bodies remain checked by Lean.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 16,
      "name": "No prohibited proof shortcuts",
      "result": "Source contains no sorry, admit, axiom declaration, native_decide, or unsafe command.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 17,
      "name": "Fresh audit scope",
      "result": "One public theorem audit: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.even_source_boundary_control.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    },
    {
      "id": 18,
      "name": "Import scope",
      "result": "Sole project import is P196.Foundations.LychrelDigitSums.",
      "status": "AUTHOR_SOURCE_OR_FIXED_ARITHMETIC_PASS"
    }
  ],
  "interpretation": {
    "exact_consequence": "The complete generic two-growth/three-nongrowth, global final-small, F8 nine-strip hypotheses together with nondivisibility by3 allow the even source boundary L=2v.",
    "nonconsequences": [
      "No claim that this q occurs on the orbit of196.",
      "No sufficiency classification for arbitrary source words.",
      "No uniform all-length transfer theorem.",
      "No contradiction of the proved shorter-boundary exclusions: herev-j=7."
    ],
    "formal_status": "The Lean source is complete 和 has independent bounded source/API review. No Lean elaboration, kernel replay, completed axiom audit, or official acceptance is claimed."
  },
  "actions": {
    "bounded_js_fixed_word_checks": true,
    "github_blob_creates": true,
    "github_exact_blob_readbacks": true,
    "native_lean": false,
    "lake": false,
    "ref_changes": false,
    "active_source_changes": false,
    "artifact_payload_acquisition": false,
    "additional_census": false
  },
  "peer_source_review": {
    "git_blob": "8bfd3e4e29ef7f2d4169eaf17e9632dfa27343d5",
    "utf8_bytes": 7695,
    "status": "SOURCE_API_PASS",
    "native_executions": 0
  },
  "documentation_delta": {
    "previous_notes_git_blob": "c0bd5543f4988186e3423aa587795a4faa07b588",
    "source_git_blob_unchanged": "58d94a7cda32b1db6b8f0ba63223987b8ad781a6",
    "correction": "Five edges consist of one direct edge plus four advance_agreement calls."
  }
}
