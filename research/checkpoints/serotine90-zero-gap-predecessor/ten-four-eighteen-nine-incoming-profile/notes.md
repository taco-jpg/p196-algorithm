{
  "schema": "p196-ten-four-eighteen-nine-profile-mathematical-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "theorem": "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile.ten_four_eighteen_nine_incoming_profile",
  "full_explicit_inputs": [
    "q",
    "L",
    "hq",
    "hW",
    "h0",
    "h1",
    "h2",
    "h3"
  ],
  "proof": {
    "clock_split": "Admissibility gives carry q L ≤ 1. Both clocks refer to the SAME supplied row.",
    "growth_boundary": "The target width premise gives L ≥ 3 in the growth case. Only source columns 0, 1, 2 are used, including L = 3.",
    "growth_profile": "Output 10 gives q0 = 9, low1 = 0, reflected1 = 1. Output 4 then forces q1 = 14, low2 = 1.",
    "growth_obstruction": "The forward third digit is at most 9. The delayed reflected digit (14 + reflected2) % 10 is at most 5, because reflected2 ≤ 1. The sum cannot equal 18.",
    "nongrowth_profile": "NG gives L ≥ 4. At each of the four columns, the incoming reflected carry is zero, so q_i + h_next < 10. With low_i = 0 the emission is 2*q_i + h_next. The output parity fixes h_next, then q_i.",
    "nongrowth_exact_cells": [
      {
        "i": 0,
        "output": 10,
        "q": 5,
        "low_in": 0,
        "reflected_in": 0,
        "reflected_out": 0,
        "low_out": 0
      },
      {
        "i": 1,
        "output": 4,
        "q": 2,
        "low_in": 0,
        "reflected_in": 0,
        "reflected_out": 0,
        "low_out": 0
      },
      {
        "i": 2,
        "output": 18,
        "q": 9,
        "low_in": 0,
        "reflected_in": 0,
        "reflected_out": 0,
        "low_out": 0
      },
      {
        "i": 3,
        "output": 9,
        "q": 4,
        "low_in": 0,
        "reflected_in": 0,
        "reflected_out": 1,
        "low_out": 0
      }
    ],
    "width_nine": "If 4 ≤ L ≤ 8 then L−4 is 0, 1, 2, 3 or 4. The same carry function vanishes at each of those low cuts, contradicting carry q (L−4) = 1. Hence 9 ≤ L."
  },
  "constructor_binding": [
    {
      "index": 1,
      "field": "source_width_four",
      "type": "4 ≤ L",
      "binding": "hL"
    },
    {
      "index": 2,
      "field": "source_width_nine",
      "type": "9 ≤ L",
      "binding": "hL9"
    },
    {
      "index": 3,
      "field": "nongrowth",
      "type": "carry q L = 0",
      "binding": "hNG"
    },
    {
      "index": 4,
      "field": "coefficient_zero",
      "type": "q 0 = 5",
      "binding": "hq0"
    },
    {
      "index": 5,
      "field": "coefficient_one",
      "type": "q 1 = 2",
      "binding": "hq1"
    },
    {
      "index": 6,
      "field": "coefficient_two",
      "type": "q 2 = 9",
      "binding": "hq2"
    },
    {
      "index": 7,
      "field": "coefficient_three",
      "type": "q 3 = 4",
      "binding": "hq3"
    },
    {
      "index": 8,
      "field": "low_one",
      "type": "carry q 1 = 0",
      "binding": "hl1"
    },
    {
      "index": 9,
      "field": "low_two",
      "type": "carry q 2 = 0",
      "binding": "hl2"
    },
    {
      "index": 10,
      "field": "low_three",
      "type": "carry q 3 = 0",
      "binding": "hl3"
    },
    {
      "index": 11,
      "field": "low_four",
      "type": "carry q 4 = 0",
      "binding": "hl4"
    },
    {
      "index": 12,
      "field": "reflected_one",
      "type": "carry q (L - 1) = 0",
      "binding": "hh1eq"
    },
    {
      "index": 13,
      "field": "reflected_two",
      "type": "carry q (L - 2) = 0",
      "binding": "hh2eq"
    },
    {
      "index": 14,
      "field": "reflected_three",
      "type": "carry q (L - 3) = 0",
      "binding": "hh3eq"
    },
    {
      "index": 15,
      "field": "reflected_four",
      "type": "carry q (L - 4) = 1",
      "binding": "hh4eq"
    }
  ],
  "scope_limits": [
    "No orbit occurrence or predecessor existence is asserted.",
    "The source-width lower bounds are conclusions, not extra premises.",
    "No private imported API or elaborator adapter.",
    "No enumeration, graph, census, native execution or resource increase."
  ],
  "references": {
    "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "accepted_application_shapes": "f04e9e2f4765d95b7999527cb6730768a964c6d7"
  }
}
