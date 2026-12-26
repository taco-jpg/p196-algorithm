{
  "schema": "p196-ten-fourteen-zero-incoming-return-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "purpose": "Exact constrained four-step return for target paired prefixes10/14/0/9 和10/14/0/18.",
  "ownership": {
    "root_issue": 505,
    "root_comment": 8070813629,
    "author": "/root/current_gaps",
    "scope": "Disjoint bounded prefix research; no current native gate modification."
  },
  "complete_statement": {
    "physical": "Given four SAME admissible rows v,c,b,a, their three full joins/width equalities, actual nextColumns a target width at least4, 和 output prefix10/14/0/(9 or18), derive vG,cNG,bNG,aNG, exact widths, all four row profiles/cuts, 和 the correlated return.",
    "numeric": "For positive n and the caller's canonical digits d of orbit n4, derive four actual canonical predecessors plus all four complete joins; apply the physical theorem.",
    "actual": "For the caller's canonical digits of orbit196 k with explicit4<=k, use n=orbit196(k-4). The exact orbit_add identity supplies the four incoming steps without an ancestor-existence hypothesis.",
    "selected_arguments": [
      23,
      10,
      10
    ],
    "total_explicit_arguments": 43,
    "full_types": "0aacb8d0736db2f212e3101ed5bd163a2ef5f225"
  },
  "correlated_profiles": [
    {
      "target": [
        10,
        14,
        0,
        9
      ],
      "one_before": [
        5,
        7,
        0,
        4
      ],
      "two_before": [
        2,
        13,
        9,
        11
      ],
      "three_before": [
        1,
        6,
        14,
        15
      ],
      "four_before": [
        [
          10,
          5,
          9,
          6
        ],
        [
          10,
          5,
          18,
          6
        ],
        [
          10,
          5,
          18,
          15
        ],
        [
          10,
          14,
          18,
          6
        ],
        [
          10,
          14,
          18,
          15
        ]
      ]
    },
    {
      "target": [
        10,
        14,
        0,
        18
      ],
      "one_before": [
        5,
        7,
        0,
        9
      ],
      "two_before": [
        2,
        13,
        9,
        14
      ],
      "three_before": [
        1,
        6,
        14,
        16
      ],
      "four_before": [
        [
          10,
          5,
          9,
          7
        ],
        [
          10,
          5,
          18,
          7
        ],
        [
          10,
          5,
          18,
          16
        ],
        [
          10,
          14,
          18,
          7
        ],
        [
          10,
          14,
          18,
          16
        ]
      ]
    }
  ],
  "mathematical_findings": [
    "Both first nongrowing implications in the root scratch are correct; the output9/18 branches remain correlated at every preceding row.",
    "An incoming growing row cannot emit5/7/0: its head14 permits the next coefficient2 or11, both giving a strictly positive delayed contribution to column2.",
    "An incoming growing row cannot emit2/13: its head11 makes the delayed column1 contribution at most2, so the total is at most11.",
    "The next nongrowing row initially has third coefficient9 or14. A genuine additional incoming row must grow because its output head is1 and an admissible nongrowing row cannot emit1.",
    "In the growing branch emitting1/6, source head10 has BOTH reflected-cut1 values. The next coefficient is5 or14 accordingly; it is not valid to fix that cut.",
    "If its output third coefficient were9, the source third coefficient would be4 or13. The next emitted coefficient is then at most14, contradicting the required15 or17. This removes both apparent third-coefficient9 alternatives.",
    "For the surviving output third coefficient14, the source third coefficient is9 or18. The9 arm requires second coefficient5 and the lower fourth value. The18 arm retains both fourth values with exact low4/reflected3 correlations.",
    "The growing source-width3 boundary is treated by actual nextColumns symmetry in target width4. It is not silently discarded by adding a source-width4 input assumption."
  ],
  "carry_reading": {
    "first_row": "FirstProfile retains low cuts1..4=0; reflected cutsL-1..L-3=0; reflected L-4 is1 for target9 and0 for target18.",
    "second_row": "SecondProfile retains low cuts1..4=0,1,1,1; reflected cutsL-1..L-3=1; reflected L-4 is1 for first-row fourth4 and0 for fourth9.",
    "third_row": "ThirdProfile retains the complete four local alternatives and their cuts. The full four-edge theorem additionally forces third coefficient14, leaving15/cut4=0 or16/cut4=1 according to the original target branch.",
    "oldest_row": "GrowingReturn retains low1=1. Second coefficient5 has low2=0/reflected1=0; second coefficient14 has low2=1/reflected1=1. Third coefficient9 has low3=0/reflected2=0 and only the lower fourth value with low4=reflected3=0. Third coefficient18 has low3=reflected2=1; the lower fourth value has low4=reflected3=0, the upper has both1. The next reflected cut is not spuriously fixed."
  },
  "boundary_of_result": {
    "no_contradiction": "The theorem is a necessary constrained return, not an unconditional prefix exclusion.",
    "no_survival_claim": "The bounded local cases do not supply full admissible words or canonical numerical controls.",
    "existing_exclusions": "No returned10/5/9 prefix ends18; no returned10/14 prefix has third9. Therefore the existing f3ff two-incoming10/5/9/18 and283af10/14/9/18 exclusions do not close these cases.",
    "actual_age": "The actual endpoint explicitly requires4<=k. No claim that this bound has been derived solely from the prefix is made.",
    "original196": "No occurrence, palindrome-avoidance result or overall P196 conclusion is asserted."
  },
  "proof_provenance": {
    "accepted_foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "pending_imported_prefix": "f04e9e2f4765d95b7999527cb6730768a964c6d7",
    "existing_f3ff_private_transport_body": "f3ffcd12f2ee68bd88bb64eb96cdd6c20bc2d5a6",
    "copied_transport_body_identity": "be6c29d40d38af24ab2f91a806cd079f44372afc",
    "exact_existing_api_reuse": [
      "growing_outer_ten_eight_prefix_restriction",
      "folded_carry_transition",
      "folded_emission_no_overflow",
      "folded_emission_overflow",
      "folded_delay_update",
      "next_column_overflow_outer",
      "canonical_exists",
      "canonical_admissible",
      "representation_next",
      "decimalLength_of_canonical",
      "same_width_step_eq_iff_pair_sums",
      "orbit_positive",
      "LychrelCertificates.orbit_add"
    ]
  },
  "verification": {
    "author_checks": 45,
    "full_creation_inverse": "6b506bcb80887f885539c484eb502c7322d0fbf5",
    "mechanical": "5b1b6805fce4551aa2b9826f0a9aa6747a907e52",
    "verifier": "c69c4522d43d3a6d96912b4152038aa54878d8e1",
    "complete_input": "5b80737ad07568ef252b11713dde858c84f37cea",
    "local_scalar_queries": 18,
    "local_candidate_positions": 3688,
    "max_columns": 4,
    "finite_graph_or_census_runs": 0,
    "lean_or_controller_execution": 0,
    "provider_acquisition": 0,
    "ref_actions": 0,
    "performance_or_native_fit_claim": false
  }
}
