{
  "schema": "P196_Q_CANONICAL_IMAGE_CHOICES_RESEARCH_NOTE_V1",
  "status": "MANUAL_SYMBOLIC_DERIVATION_INDEPENDENT_CHECK_AND_FORMALIZATION_PENDING",
  "original_Q_family": {
    "blob": "8dcdbcf41c2c36c3607d9af646f5e5b2a9ffb7f5",
    "sha256": "1cd666c3a445da786ddc8ead6e508c0fc82f32e87a007e937015c4609a4b1ad4",
    "bytes": 34551
  },
  "selected_realization_obstruction_source": {
    "blob": "a5e6a091136c5d0a9b827cf26cd7eb194a857969",
    "sha256": "bd458b4a070571a7faf56983af353a5fabf424d142874f58fe93af3cbb5a0f42",
    "bytes": 37628
  },
  "selected_obstruction_provenance": {
    "blob": "b4a32880638c3b0a9f55e53f69078167e71baf16",
    "sha256": "5f96f188b0393955107a77fff6a9799ac783ef3c459c58e137557492c41f732d",
    "bytes": 7042
  },
  "question": "Can another canonical digit decomposition of the same symmetric Q be a genuine reverse-and-add image?",
  "result_scope": "A candidate full-word inverse lift is displayed for every repetition parameter k. This is one additional backward lift of a symbolic-width family; arbitrary-depth closure and actual196 ancestry are not established.",
  "accepted_transition_API": {
    "source_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "names": [
      "FoldedDecimal.folded_carry_transition",
      "FoldedDecimal.folded_emission_no_overflow",
      "FoldedDecimal.odd_center_carry",
      "FoldedDecimal.odd_center_input",
      "FoldedDecimal.forward_trace_unique",
      "FoldedDecimal.backward_trace_unique"
    ]
  },
  "paired_state_convention": "State (a,b)=(c_i,c_(L-i)); next state(d,e)=(c_(i+1),c_(L-1-i)). Both actual quotients are required, not only the sum balance.",
  "local_formula": {
    "non_nine": "For target coefficient r !=9, d=b and e=(r+a)%2; input coefficient q=(r+20*b-a-e)/2, subject to the actual quotient bounds.",
    "exception": "At target9, unequal outgoing quotient choices occur only at input coefficient9 with unequal incoming bits. This is the branch used below."
  },
  "target_half_blocks": {
    "P": [
      2,
      13,
      11,
      14
    ],
    "A": [
      5,
      9,
      12,
      3,
      2,
      4
    ],
    "B": [
      16,
      4,
      2,
      3,
      12,
      4
    ],
    "C": [
      6,
      4,
      12,
      3,
      2,
      4
    ],
    "H": "P ++ A ++ (B ++ C)^k ++ B",
    "Q": "H ++ [6] ++ reverse(H)"
  },
  "inverse_half_blocks": {
    "P1": [
      1,
      6,
      15,
      16
    ],
    "A1": [
      12,
      9,
      5,
      11,
      10,
      11
    ],
    "B1": [
      17,
      11,
      10,
      11,
      5,
      12
    ],
    "C1": [
      2,
      12,
      5,
      11,
      10,
      11
    ],
    "H1": "P1 ++ A1 ++ (B1 ++ C1)^k ++ B1",
    "Q1": "H1 ++ [2] ++ reverse(H1)"
  },
  "actual_inverse_carry_states": {
    "P": "00 ->11",
    "A_high_nine_choice": "11 ->11",
    "B": "11 ->10",
    "C": "10 ->11",
    "center": "State10 at center coefficient2 emits3 and exits0.",
    "alternative_low_nine_choice": "A can instead end01, then finalB ends00; center would require odd coefficient3 and cannot be an odd genuine source center."
  },
  "explicit_canonical_preimage_halves": {
    "left_prefix": [
      0,
      0,
      6,
      7
    ],
    "right_prefix": [
      1,
      6,
      9,
      9
    ],
    "left_A": [
      3,
      0,
      0,
      2,
      1,
      2
    ],
    "right_A": [
      9,
      9,
      5,
      9,
      9,
      9
    ],
    "left_B": [
      8,
      2,
      1,
      2,
      0,
      3
    ],
    "right_B": [
      9,
      9,
      9,
      9,
      5,
      9
    ],
    "left_C": [
      0,
      3,
      0,
      2,
      1,
      2
    ],
    "right_C": [
      2,
      9,
      5,
      9,
      9,
      9
    ],
    "center_digit": 1,
    "assembly": "Each half uses prefix ++ A ++ (B ++ C)^k ++ B. Full digits are left ++ [1] ++ reverse(right)."
  },
  "candidate_actual_image_halves": {
    "left_prefix": [
      1,
      6,
      5,
      7
    ],
    "right_prefix": [
      1,
      7,
      6,
      7
    ],
    "left_A": [
      3,
      0,
      6,
      1,
      1,
      2
    ],
    "right_A": [
      2,
      9,
      6,
      2,
      1,
      2
    ],
    "left_B": [
      8,
      2,
      1,
      2,
      6,
      2
    ],
    "right_B": [
      8,
      2,
      1,
      1,
      6,
      2
    ],
    "left_C": [
      3,
      2,
      6,
      1,
      1,
      2
    ],
    "right_C": [
      3,
      2,
      6,
      2,
      1,
      2
    ],
    "center_digit": 3,
    "assembly": "The same repetition pattern. Pairwise sums recover P,A,B,C and center6 exactly.",
    "normalization_contract": "Normalizing Q1 from incoming0 gives this full image word and final carry0. The image is a different canonical decomposition of the same Q.",
    "nonpalindrome": "Image outer digits are1/1 but the next mirrored digits are6/7."
  },
  "residue_calculation": {
    "inverse_half_sum": "162+117*k",
    "inverse_full_coefficient_sum": "326+234*k",
    "inverse_canonical_digit_sum": "163+117*k",
    "inverse_half_alternating_sum": "-12-19*k",
    "inverse_full_alternating_sum": "-22-38*k",
    "specialization": "k=11*u gives inverse number0 mod11 and1 mod9, hence55 mod99. The Q image remains11 mod99.",
    "temporal_alignment": "55,11,22,44,88,77 matches the original seed residue phase at times8 through13, not the transient time2."
  },
  "next_uniform_obstacle": "Q1 begins with coefficient1. Any further predecessor of the same width would have outer coefficient0, incompatible with a positive canonical source. A further inverse, if any, must use the shorter overflow branch and its shifted high-digit matching. That branch has not been constructed or ruled out.",
  "not_claimed": [
    "A proof that this manually displayed lift type-checks",
    "Arbitrary predecessor depth",
    "Actual orbit196 membership",
    "A globally closed safety invariant"
  ],
  "execution": {
    "native": 0,
    "Lean": 0,
    "query": 0,
    "enumeration": 0,
    "workflow": 0
  }
}
