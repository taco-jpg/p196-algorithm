#!/usr/bin/env python3
"""Exact-nine scope; accepted267 and nested FiveTwoG are read-only inputs."""
import json
_DATA = json.loads(r'''{
  "APPLICATION_PACKET": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native",
  "APPLICATION_RUNTIME": "serotine90-exact-nine-five-source-native",
  "APPLICATION_PROJECT": "serotine90_exact_nine_five_source_native",
  "APPLICATION_WORKFLOW": ".github/workflows/serotine90-exact-nine-five-source-native.yml",
  "APPLICATION_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "APPLICATION_BLOBS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": "6f88809f4c761d124fe950c89da05fae7a67d188",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": "d74b60f151829f8ce075ea309273dfcc72361f08",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d"
  },
  "APPLICATION_AUDITS": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine"
  ],
  "APPLICATION_SOURCE_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/sources/ZeroGapGrowingNineCutForcesLowOutputCut.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.lean",
      "git_blob": "6f88809f4c761d124fe950c89da05fae7a67d188",
      "bytes": 4144
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/sources/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean",
      "git_blob": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
      "bytes": 4769
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/sources/FiveTwoSevenIncomingProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.lean",
      "git_blob": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
      "bytes": 8430
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/sources/ZeroGapActualFiveTwoSevenNineFifthProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.lean",
      "git_blob": "d74b60f151829f8ce075ea309273dfcc72361f08",
      "bytes": 5280
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/sources/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean",
      "git_blob": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d",
      "bytes": 3785
    }
  ],
  "APPLICATION_IMPORTED_AUDIT_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/audits/Audit0.lean.txt",
      "git_blob": "02b232677a4c4de426dab155bfb10c95502ebb6f",
      "bytes": 805,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (v q : Nat → Nat) (V Q : Nat)\n    (hv : Admissible V v) (hq : Admissible Q q)\n    (hvG : carry v V = 1) (hWidth : V+1 = Q)\n    (hvq : ∀ i, i < Q → nextColumns v V i = q i)\n    (hV : 5 ≤ V)\n    (hv4 : v 4 = 9)\n    (hLow5 : carry v 5 = 0)\n    (hHigh5 : carry v (V-5) = 1) :\n    carry q (Q-5) = 0"
      ],
      "proof_delimiters": [
        " := by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/audits/Audit1.lean.txt",
      "git_blob": "1680e29d6bbec63152ee26b330af09ae0c9d221d",
      "bytes": 2961,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine"
      ],
      "explicit_arguments": [
        10
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 2)\n    (h1 : columnSum d L 1 = 11)\n    (h2 : columnSum d L 2 = 3)\n    (h3 : columnSum d L 3 = 4)\n    (hHigh : carry (columnSum d L) (L-4) = 1) :\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ L ∧ 9 ≤ k ∧\n      Canonical (orbit 196 (k-1)) q L ∧\n      Canonical (orbit 196 (k-2)) v V ∧\n      Admissible L (columnSum q L) ∧ Admissible V (columnSum v V) ∧\n      V+1 = L ∧\n      nextWidth (columnSum q L) L = L ∧\n      nextWidth (columnSum v V) V = L ∧\n      (∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i) ∧\n      (∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q L) V L ∧\n      [columnSum q L 0, columnSum q L 1, columnSum q L 2, columnSum q L 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q L) 0, carry (columnSum q L) 1, carry (columnSum q L) 2,\n        carry (columnSum q L) 3, carry (columnSum q L) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q L) L, carry (columnSum q L) (L-1), carry (columnSum q L) (L-2),\n        carry (columnSum q L) (L-3), carry (columnSum q L) (L-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ L ∧ 11 ≤ k ∧\n      columnSum q L 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q L) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧\n        columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e) ∧\n      12 ≤ L ∧ 17 ≤ k ∧\n      carry (columnSum q L) (L-5) = 0 ∧\n      columnSum d L 4 = 9 ∧ carry (columnSum d L) 5 = 0"
      ],
      "proof_delimiters": [
        " := by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/audits/Audit2.lean.txt",
      "git_blob": "b7cd65f46dd17a4d8668dc736ab6f0b23716e77d",
      "bytes": 1771,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile"
      ],
      "explicit_arguments": [
        12
      ],
      "full_example_headers": [
        "example\n    (k W r : Nat) (d : Nat → Nat)\n    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)\n    (hr : r = 10 ∨ r = 9 ∨ r = 14)\n    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = r) :\n    ∃ a : Nat → Nat, ∃ z h : Nat,\n      Canonical (orbit 196 (k-1)) a W ∧\n      Admissible W (columnSum a W) ∧\n      carry (columnSum a W) W = 0 ∧\n      nextWidth (columnSum a W) W = W ∧\n      (∀ i : Nat, i < W →\n        nextColumns (columnSum a W) W i = columnSum d W i) ∧\n      h ≤ 1 ∧\n      [(columnSum a W) 0, (columnSum a W) 1,\n        (columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z] ∧\n      [carry (columnSum a W) 0, carry (columnSum a W) 1,\n        carry (columnSum a W) 2, carry (columnSum a W) 3,\n        carry (columnSum a W) 4] = [0, 0, 1, 0, 0] ∧\n      [carry (columnSum a W) W, carry (columnSum a W) (W-1),\n        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),\n        carry (columnSum a W) (W-4)] = [0, 1, 0, 0, h] ∧\n      ((r = 10 ∧ z = 5 ∧ h = 0) ∨\n       (r = 9 ∧ z = 4 ∧ h = 1) ∨\n       (r = 14 ∧ z = 7 ∧ h = 0))"
      ],
      "proof_delimiters": [
        " :="
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/audits/Audit3.lean.txt",
      "git_blob": "fee09f442a309d373925cf69e6492431896a6f4c",
      "bytes": 1780,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f))"
      ],
      "proof_delimiters": [
        " := by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/exact-nine-five-source-native/audits/Audit4.lean.txt",
      "git_blob": "6d0905d11f4bc7eeb58b15493e45d90df02f134e",
      "bytes": 1846,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9"
      ],
      "proof_delimiters": [
        " := by"
      ]
    }
  ],
  "APPLICATION_ENDPOINTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine"
    ],
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": [
      "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine"
    ]
  },
  "APPLICATION_PUBLIC_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut": "theorem growing_nine_fifth_cut_forces_low_output_cut\n    (v q : Nat → Nat) (V Q : Nat)\n    (hv : Admissible V v) (hq : Admissible Q q)\n    (hvG : carry v V = 1) (hWidth : V+1 = Q)\n    (hvq : ∀ i, i < Q → nextColumns v V i = q i)\n    (hV : 5 ≤ V)\n    (hv4 : v 4 = 9)\n    (hLow5 : carry v 5 = 0)\n    (hHigh5 : carry v (V-5) = 1) :\n    carry q (Q-5) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine": "theorem actual196_two_eleven_three_four_high_cut_fifth_exact_nine\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 2)\n    (h1 : columnSum d L 1 = 11)\n    (h2 : columnSum d L 2 = 3)\n    (h3 : columnSum d L 3 = 4)\n    (hHigh : carry (columnSum d L) (L-4) = 1) :\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ L ∧ 9 ≤ k ∧\n      Canonical (orbit 196 (k-1)) q L ∧\n      Canonical (orbit 196 (k-2)) v V ∧\n      Admissible L (columnSum q L) ∧ Admissible V (columnSum v V) ∧\n      V+1 = L ∧\n      nextWidth (columnSum q L) L = L ∧\n      nextWidth (columnSum v V) V = L ∧\n      (∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i) ∧\n      (∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q L) V L ∧\n      [columnSum q L 0, columnSum q L 1, columnSum q L 2, columnSum q L 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q L) 0, carry (columnSum q L) 1, carry (columnSum q L) 2,\n        carry (columnSum q L) 3, carry (columnSum q L) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q L) L, carry (columnSum q L) (L-1), carry (columnSum q L) (L-2),\n        carry (columnSum q L) (L-3), carry (columnSum q L) (L-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ L ∧ 11 ≤ k ∧\n      columnSum q L 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q L) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧\n        columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e) ∧\n      12 ≤ L ∧ 17 ≤ k ∧\n      carry (columnSum q L) (L-5) = 0 ∧\n      columnSum d L 4 = 9 ∧ carry (columnSum d L) 5 = 0",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile": "theorem actual196_five_two_seven_incoming_profile\n    (k W r : Nat) (d : Nat → Nat)\n    (hk : 0 < k) (hc : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)\n    (hr : r = 10 ∨ r = 9 ∨ r = 14)\n    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = r) :\n    ∃ a : Nat → Nat, ∃ z h : Nat,\n      Canonical (orbit 196 (k-1)) a W ∧\n      Admissible W (columnSum a W) ∧\n      carry (columnSum a W) W = 0 ∧\n      nextWidth (columnSum a W) W = W ∧\n      (∀ i : Nat, i < W →\n        nextColumns (columnSum a W) W i = columnSum d W i) ∧\n      h ≤ 1 ∧\n      [(columnSum a W) 0, (columnSum a W) 1,\n        (columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z] ∧\n      [carry (columnSum a W) 0, carry (columnSum a W) 1,\n        carry (columnSum a W) 2, carry (columnSum a W) 3,\n        carry (columnSum a W) 4] = [0, 0, 1, 0, 0] ∧\n      [carry (columnSum a W) W, carry (columnSum a W) (W-1),\n        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),\n        carry (columnSum a W) (W-4)] = [0, 1, 0, 0, h] ∧\n      ((r = 10 ∧ z = 5 ∧ h = 0) ∨\n       (r = 9 ∧ z = 4 ∧ h = 1) ∨\n       (r = 14 ∧ z = 7 ∧ h = 0))",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile": "theorem actual196_five_two_seven_nine_fifth_profile\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f))",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine": "theorem actual196_five_two_seven_nine_fifth_exact_nine\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9"
  },
  "APPLICATION_RESULT_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut": "carry q (Q-5) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine": "∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ L ∧ 9 ≤ k ∧\n      Canonical (orbit 196 (k-1)) q L ∧\n      Canonical (orbit 196 (k-2)) v V ∧\n      Admissible L (columnSum q L) ∧ Admissible V (columnSum v V) ∧\n      V+1 = L ∧\n      nextWidth (columnSum q L) L = L ∧\n      nextWidth (columnSum v V) V = L ∧\n      (∀ i, i < L → nextColumns (columnSum q L) L i = columnSum d L i) ∧\n      (∀ i, i < L → nextColumns (columnSum v V) V i = columnSum q L i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q L) V L ∧\n      [columnSum q L 0, columnSum q L 1, columnSum q L 2, columnSum q L 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q L) 0, carry (columnSum q L) 1, carry (columnSum q L) 2,\n        carry (columnSum q L) 3, carry (columnSum q L) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q L) L, carry (columnSum q L) (L-1), carry (columnSum q L) (L-2),\n        carry (columnSum q L) (L-3), carry (columnSum q L) (L-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ L ∧ 11 ≤ k ∧\n      columnSum q L 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q L) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q L) (L-5) = e ∧\n        columnSum d L 4 = 9+e ∧ carry (columnSum d L) 5 = e) ∧\n      12 ≤ L ∧ 17 ≤ k ∧\n      carry (columnSum q L) (L-5) = 0 ∧\n      columnSum d L 4 = 9 ∧ carry (columnSum d L) 5 = 0",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile": "∃ a : Nat → Nat, ∃ z h : Nat,\n      Canonical (orbit 196 (k-1)) a W ∧\n      Admissible W (columnSum a W) ∧\n      carry (columnSum a W) W = 0 ∧\n      nextWidth (columnSum a W) W = W ∧\n      (∀ i : Nat, i < W →\n        nextColumns (columnSum a W) W i = columnSum d W i) ∧\n      h ≤ 1 ∧\n      [(columnSum a W) 0, (columnSum a W) 1,\n        (columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z] ∧\n      [carry (columnSum a W) 0, carry (columnSum a W) 1,\n        carry (columnSum a W) 2, carry (columnSum a W) 3,\n        carry (columnSum a W) 4] = [0, 0, 1, 0, 0] ∧\n      [carry (columnSum a W) W, carry (columnSum a W) (W-1),\n        carry (columnSum a W) (W-2), carry (columnSum a W) (W-3),\n        carry (columnSum a W) (W-4)] = [0, 1, 0, 0, h] ∧\n      ((r = 10 ∧ z = 5 ∧ h = 0) ∨\n       (r = 9 ∧ z = 4 ∧ h = 1) ∨\n       (r = 14 ∧ z = 7 ∧ h = 0))",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f))",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9"
  },
  "APPLICATION_EXPLICIT_ARGUMENT_COUNTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine": 10,
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile": 12,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine": 9
  },
  "APPLICATION_SOURCE_AUDITS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine"
    ],
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": [
      "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine"
    ]
  },
  "APPLICATION_STANDARD_IMPORTS": [],
  "APPLICATION_IMPORTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
  ],
  "APPLICATION_IMPORTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut"
    ],
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": [
      "P196.Foundations.LychrelDigitSums",
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": [
      "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine"
    ]
  },
  "APPLICATION_FRESH_DEPENDENCIES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut"
    ],
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": [
      "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine"
    ]
  },
  "APPLICATION_SOURCE_GRAPH": [
    {
      "module": "P196.Foundations.LychrelDigitSums",
      "path": "lean/P196/Foundations/LychrelDigitSums.lean",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "bytes": 218799,
      "imports": [
        "Std"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "5cd13eac750431f537675684831466c226b25506",
      "bytes": 22061,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "210ae1c68db4f26908094d3a831105f7bab9fb85",
      "bytes": 6847,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
      "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
      "bytes": 10242,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "679145c7099c9b240474804fc64104377522ada9",
      "bytes": 7186,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "44dd4841e51b088711318cb973336a81a4c92500",
      "bytes": 7546,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.lean",
      "git_blob": "91c21b6357253517894d4d87632ff4f4421277b5",
      "bytes": 3872,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "87c5369a17899b931720095896f35c74d5315b80",
      "bytes": 6896,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
      "bytes": 6139,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
      "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
      "bytes": 1535,
      "sha256": "3185d5eae3c46d1374181ffa3f5c8f2bd129f30d6f3dc5f6cb3d1c98c7012a1c",
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.lean",
      "git_blob": "6f88809f4c761d124fe950c89da05fae7a67d188",
      "bytes": 4144,
      "sha256": "d30c4423b6ee7efd6210828531ea593dda6d9376b30c1175cea473639858d448",
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean",
      "git_blob": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
      "bytes": 4769,
      "sha256": "aebe53379852f5c97521b563185abdfa4577a7888adce550fb2282a0b1b582cb",
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.lean",
      "git_blob": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
      "bytes": 8430,
      "sha256": "13a5b20778d753334950ee6f3e82f9fc3e2b8ede635be96f26f531ab9d19446f",
      "imports": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.lean",
      "git_blob": "d74b60f151829f8ce075ea309273dfcc72361f08",
      "bytes": 5280,
      "sha256": "0b68e1f652b0cec9d979b18b28b5ef2da4e69e946cab150423aa715484d9fd17",
      "imports": [
        "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean",
      "git_blob": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d",
      "bytes": 3785,
      "sha256": "7b33d292caf36c233218df139973f01b89b38585f600712849b4fde45e18da7d",
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine"
      ]
    }
  ],
  "APPLICATION_COMPILE_CLOSURE": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "APPLICATION_SUPPORT_LITERALS": [
    {
      "name": "TwoElevenIncomingClockProfile",
      "full_literal": "def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=\n  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧\n  q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n  carry q (Q-1) = 0 ∧ carry q (Q-2) = 1 ∧\n  v 0 = 10 ∧ carry v 1 = 1 ∧\n  ((v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨\n   (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ]
    }
  ],
  "APPLICATION_ACCEPTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
  ],
  "APPLICATION_ACCEPTED_KEYS": {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": "6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": "2204f77fd869d3b7b6965e6cfee4a1e1b06717c031b11f45067078a9e22b7903",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": "4bf5a76b1a424150b83459369d4a74fabef797672af854e0bb5c54b2751ab6f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": "f1a930a94e6180ac6644a507ddc23301e324d4239f41f4feb6c9ab72156ab475",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": "c245cad12f8912053604f3520f38c5818aa73cf0a3245ca8efb6dc2502a8e0ff",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": "b4ccf9f5a6f0ba2d3f6cab9e8fa23577a385b6e4e0b15cd8b71b2c10117e0700",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020"
  },
  "APPLICATION_ACCEPTED_SOURCES": {
    "P196.Foundations.LychrelDigitSums": {
      "path": "lean/P196/Foundations/LychrelDigitSums.lean",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "bytes": 218799,
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "5cd13eac750431f537675684831466c226b25506",
      "bytes": 22061,
      "sha256": "5c5a516f9e79d86f48d08f5db9624128a17d3bfb057893046c381317c38e348a"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "210ae1c68db4f26908094d3a831105f7bab9fb85",
      "bytes": 6847,
      "sha256": "3de84cf33d4b91f4408214a448781d98bcdc1a4f469a4933abb472553151937a"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
      "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
      "bytes": 10242,
      "sha256": "41b586c46347b0a66a2c0f2988c4e5a6656ebec53701ca0c29abfdb50478499f"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "679145c7099c9b240474804fc64104377522ada9",
      "bytes": 7186,
      "sha256": "b9340b3f6ecfe95afd39bd18d5231657cf2df67734283783a3097205fe9182ba"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "44dd4841e51b088711318cb973336a81a4c92500",
      "bytes": 7546,
      "sha256": "751a2adcde164e6c5e63f21e8490c547c70c6c27fd701500aa165c5cfb242cd9"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.lean",
      "git_blob": "91c21b6357253517894d4d87632ff4f4421277b5",
      "bytes": 3872,
      "sha256": "f94e2060564e77571265dc768575e9bdf49a93786e0e57e7df204922355cb8f7"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "87c5369a17899b931720095896f35c74d5315b80",
      "bytes": 6896,
      "sha256": "deaebac653866acd779b7540e5a3a0e450af87daee053eed7be3e313647b3590"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
      "bytes": 6139,
      "sha256": "07fba128893adc15fe809495ca4fb1b8c9b99a8f6c88fb639d9053c46ab9159a"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
      "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
      "bytes": 1535,
      "sha256": "3185d5eae3c46d1374181ffa3f5c8f2bd129f30d6f3dc5f6cb3d1c98c7012a1c"
    }
  },
  "APPLICATION_OWNER_PINS": [
    {
      "path": "lean/registry.json",
      "git_blob": "47438c0ba613448b9180b9e8dd20017d7324a369",
      "project": "Orbit196Basics",
      "modules": [
        "P196.Foundations.LychrelDigitSums"
      ],
      "central": true
    },
    {
      "path": "lean/registry.d/serotine90_ten_thirteen_fourteen_eighteen_native2.json",
      "git_blob": "764502f9d41f6621a22b6f146e16fc0d7b91c5ff",
      "project": "serotine90_ten_thirteen_fourteen_eighteen_native2",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json",
      "git_blob": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
      "project": "serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_two_eleven_three_four_native5.json",
      "git_blob": "97d054a02faf542981006c0c73fc2328d3ffbca0",
      "project": "serotine90_two_eleven_three_four_native5",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json",
      "git_blob": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2",
      "project": "serotine90_actual_incoming_prefix_exclusions",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
      ],
      "central": false
    }
  ],
  "FOUNDATION": "P196.Foundations.LychrelDigitSums",
  "FOUNDATION_SOURCE": {
    "path": "lean/P196/Foundations/LychrelDigitSums.lean",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
  },
  "FOUNDATION_PRODUCTS": [
    {
      "path": "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
      "bytes": 531975,
      "sha256": "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"
    },
    {
      "path": "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
      "bytes": 20,
      "sha256": "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
      "bytes": 197148,
      "sha256": "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
      "bytes": 19,
      "sha256": "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
      "bytes": 13922984,
      "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
      "bytes": 19,
      "sha256": "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
      "bytes": 24198,
      "sha256": "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
    }
  ],
  "FOUNDATION_KEY": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
  "FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER": true,
  "CLOCK": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
  "CLOCK_SOURCE": {
    "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
    "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
    "bytes": 10242,
    "sha256": "41b586c46347b0a66a2c0f2988c4e5a6656ebec53701ca0c29abfdb50478499f"
  },
  "CLOCK_PRODUCTS": [
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
      "bytes": 1311,
      "sha256": "f9e0bb93a9c68e1c1e69098d1ce0660ffca5d6e79f48893dbdba8bb4b134d68f"
    },
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
      "bytes": 19,
      "sha256": "f8779640e93d4890e36eb230bcf6d017796075da53527da95abf1cd37fb25c5e"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
      "bytes": 50751,
      "sha256": "349fc4ab6f5fbfbfa091ae1c17ea5aeca465fb4c33fb050f592f7fa8ca23e9d3"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
      "bytes": 19,
      "sha256": "dd7fc741581b232f05e8353491680dff9679290ebef3df9733ee527cbbad2bf8"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
      "bytes": 941624,
      "sha256": "b595a711b5757bd703fe8456b10359c912ac94c2b504aba7b101596c4dfb8af3"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
      "bytes": 20,
      "sha256": "5a10b8bac05741e56f0083cc8f3c7603f3ebc229185bf8f860b283ac905ad007"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
      "bytes": 1116,
      "sha256": "a37ffdf3cca74c5b05a654567d046299e30e79973c5752ecf9ba975a3b354de1"
    }
  ],
  "CLOCK_KEY": "6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9",
  "NATIVE2_RETAINED_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion"
  ],
  "NATIVE2_RETAINED_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2"
  },
  "ORIGINAL239_LEDGER": {
    "bytes": 10148,
    "computed_git_blob": "f96ff5093e88ba8a05c919b83bb1702bd4e8c43c",
    "sha256": "58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3"
  },
  "ORIGINAL257_LEDGER": {
    "bytes": 10474,
    "computed_git_blob": "cc449b5bd54d248bc7df4c6f8381be1e27768321",
    "sha256": "a08c96e7d9a0d732719e3f118c2045590b77bf2e3997ce5dc8040bba38331fd1"
  },
  "TOOLCHAIN": "leanprover/lean4:v4.19.0",
  "COMPILER_VERSION": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
  "AXIOMS": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "LEDGER": "lean/.lake/kernel-replay-ok.json",
  "CONTROLS": [
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "tools/verify.py",
    "tools/lean_source.py"
  ],
  "CONTROL_PINS": {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
  },
  "CANONICAL_VERIFIER": {
    "path": "tools/verify.py",
    "git_blob": "10fbd2b28ebef21370adac7f9a18f0a91632b5d3"
  },
  "SOURCE_VALIDATOR": {
    "path": "tools/lean_source.py",
    "git_blob": "e5be91155c1263d12742047dee17bfc1a831b411"
  },
  "RESOURCE_LIMITS": {
    "restore_wall_seconds": 300,
    "native_wall_seconds": 1800,
    "native_cpu_seconds": 1800,
    "virtual_memory_kib": 8388608,
    "imported_audit_wall_seconds": 900,
    "audit_file_wall_seconds": 60,
    "lean_num_threads": 1
  },
  "SOURCE_ASSEMBLY_INDEXES": [
    "56cc5bfa38cd836e4534e8bc4ee7c906579715d3",
    "cadc1a251dff68b9b588f2b891a36a303120de98"
  ],
  "SOURCE_PEER_INDEXES": [
    "359da42ad8260f2e6c7fa1a62b5ca8eb65c699a0",
    "ba7c5a3c56d25dff979db673753b1bf53305cd6d",
    "3a38a23d848df35bf009aa66f1e59d330cf59a07",
    "84e4d90481b1cef2e3c2d43e8b8f3477c583e4d0"
  ],
  "APPLICATION_FRESH_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash"
  ],
  "APPLICATION_RETAINED_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash"
  ],
  "REGISTRY_BLOB": "a0b334e611962c2394c7625cdd9a61847e1580fa",
  "APPLICATION_AUDIT_DELIMITERS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut.growing_nine_fifth_cut_forces_low_output_cut": " := by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine.actual196_two_eleven_three_four_high_cut_fifth_exact_nine": " := by",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile.actual196_five_two_seven_incoming_profile": " :=",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile.actual196_five_two_seven_nine_fifth_profile": " := by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine.actual196_five_two_seven_nine_fifth_exact_nine": " := by"
  },
  "ORIGINAL267_ACCEPTANCE_PEER": "8b5c3845186af4462f2f7bc3f265719566d5b1f0",
  "ORIGINAL267_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
  ],
  "ORIGINAL267_NEW_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
  ],
  "ORIGINAL267_NEW_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": "2204f77fd869d3b7b6965e6cfee4a1e1b06717c031b11f45067078a9e22b7903",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": "4bf5a76b1a424150b83459369d4a74fabef797672af854e0bb5c54b2751ab6f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": "f1a930a94e6180ac6644a507ddc23301e324d4239f41f4feb6c9ab72156ab475",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": "c245cad12f8912053604f3520f38c5818aa73cf0a3245ca8efb6dc2502a8e0ff",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": "b4ccf9f5a6f0ba2d3f6cab9e8fa23577a385b6e4e0b15cd8b71b2c10117e0700"
  },
  "ORIGINAL267_LEDGER": {
    "bytes": 11217,
    "computed_git_blob": "be5210a179040ecfaf90095d291ab8bba233b685",
    "sha256": "f85e4ffc81d6fa16f15f68d79fb5e425eb7efb6dfc135ca26fbff776157357c0"
  },
  "FIVE_TWO": "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
  "FIVE_TWO_SOURCE": {
    "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
    "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
    "bytes": 1535,
    "sha256": "3185d5eae3c46d1374181ffa3f5c8f2bd129f30d6f3dc5f6cb3d1c98c7012a1c"
  },
  "FIVE_TWO_KEY": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
  "FIVE_TWO_PRODUCTS": [
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
      "bytes": 1309,
      "sha256": "0508c7b5940e8f26d6aa5e93193096e357a87a20bd548035c7118064980d07da"
    },
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
      "bytes": 20,
      "sha256": "68a68a4181e4796af33ee51ea935d1189bb4758d52d319d2d835933402541569"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
      "bytes": 8488,
      "sha256": "ece07be12e8e189094eff2bfb5e3eecf213ebe0474899eae3f3a5d2a6a5b5fd4"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
      "bytes": 20,
      "sha256": "fcd96a73d9e0ec5ff628baf54011d8076f2a63447a1fc998755274f6270af196"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
      "bytes": 154608,
      "sha256": "430b123961e93ae5bf6d121b2db31f2037916ddeb1b6555ff4c8e57d1938d49b"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
      "bytes": 19,
      "sha256": "22b4a7c6b759ff03803ab186af892b06a0cf4ab1b4d42724d256902d4a435e10"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
      "bytes": 818,
      "sha256": "f4dd91220f88e514918a083fb36153c44e3ca8b77d49fe40fad68cbbc4d037dc"
    }
  ],
  "FIVE_TWO_OWNER": {
    "path": "lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json",
    "git_blob": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2",
    "project": "serotine90_actual_incoming_prefix_exclusions",
    "modules": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "central": false
  }
}''')
globals().update(_DATA)
