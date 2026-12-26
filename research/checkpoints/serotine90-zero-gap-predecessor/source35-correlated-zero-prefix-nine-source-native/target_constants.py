#!/usr/bin/env python3
"""INACTIVE draft: fixed next9 source contract;37-parent acceptance remains unbound."""
import json
_DATA = json.loads(r'''{
  "APPLICATION_PACKET": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-native",
  "APPLICATION_RUNTIME": "serotine90-source35-correlated-zero-prefix-nine-source-native",
  "APPLICATION_PROJECT": "serotine90_source35_correlated_zero_prefix_nine",
  "APPLICATION_WORKFLOW": ".github/workflows/serotine90-source35-correlated-zero-prefix-nine-source-native.yml",
  "APPLICATION_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes"
  ],
  "APPLICATION_BLOBS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix": "6ce1f4f24b532198c08452c62a8664f44a19a1b3",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix": "0b3806d290e42b661de3668edf421c6704ef0d56",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile": "10102deab9f004a6190d347ad555435690cf748c",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile": "e9d4f613be377899f24cf0cb8601e6a83b0759f7",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile": "d3c10a3032ef6c3151a2f6227cf1d9a62dba0195",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile": "d55f8bacb8eb35ae9e2da5fe90e3431a17259c74",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport": "d5d4cc1663377a22aee4c07ff1a657e694c089bc",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix": "e5de27624368c473481a2e5418f554f9a138598d",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes": "639d97fb46fb7359d7810f0d76f0133c521c16e0"
  },
  "APPLICATION_AUDITS": [
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes"
  ],
  "APPLICATION_SOURCE_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapSource35SuccessorZeroPrefix.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.lean",
      "git_blob": "6ce1f4f24b532198c08452c62a8664f44a19a1b3",
      "bytes": 5024
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapActualSource35SuccessorZeroPrefix.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.lean",
      "git_blob": "0b3806d290e42b661de3668edf421c6704ef0d56",
      "bytes": 15226
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapMirrorSevenNextCorrelatedProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.lean",
      "git_blob": "10102deab9f004a6190d347ad555435690cf748c",
      "bytes": 9350
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.lean",
      "git_blob": "e9d4f613be377899f24cf0cb8601e6a83b0759f7",
      "bytes": 10487
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapMirrorEightNextCorrelatedProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.lean",
      "git_blob": "d3c10a3032ef6c3151a2f6227cf1d9a62dba0195",
      "bytes": 10924
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.lean",
      "git_blob": "d55f8bacb8eb35ae9e2da5fe90e3431a17259c74",
      "bytes": 10273
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapNongrowingZeroIntervalTransport.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.lean",
      "git_blob": "d5d4cc1663377a22aee4c07ff1a657e694c089bc",
      "bytes": 2111
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapActualSource35FollowingZeroPrefix.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.lean",
      "git_blob": "e5de27624368c473481a2e5418f554f9a138598d",
      "bytes": 15760
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/sources/ZeroGapActualSource35TwoFurtherZeroPrefixes.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.lean",
      "git_blob": "639d97fb46fb7359d7810f0d76f0133c521c16e0",
      "bytes": 21485
    }
  ],
  "APPLICATION_IMPORTED_AUDIT_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapSource35SuccessorZeroPrefix.FullAudit.lean.txt",
      "git_blob": "b7e598a658f2b1095c31690fa3fec7be7738182a",
      "bytes": 1268,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile"
      ],
      "explicit_arguments": [
        10,
        9
      ],
      "full_example_headers": [
        "example\n    (r : Nat → Nat) (W i : Nat)\n    (hr : Admissible W r) (hG : carry r W = 1)\n    (hi4 : 4 ≤ i) (hiW : i < W)\n    (hNines : ∀ s, 3 ≤ s → s < i → r s = 9)\n    (hLow : carry r i = 1) (hHigh : carry r (W-i) = 1) :\n    (∀ j, 4 ≤ j → j < i → nextColumns r W j = 0) ∧\n      (r i = 9 → nextColumns r W i = 0) ",
        "example\n    (x : Nat → Nat) (L i : Nat)\n    (hx : Admissible L x) (hNG : carry x L = 0)\n    (hi0 : 0 < i) (hiL : i < L)\n    (hPrevious : x (i-1) = 0)\n    (hSmall : 1 ≤ x i ∧ x i ≤ 6) :\n    carry x i = 0 ∧ carry x (i+1) = 0 ∧\n      carry x (L-i) = 0 ∧ carry x (L-(i+1)) ≤ 1 ∧\n      nextColumns x L i = 2*x i+carry x (L-(i+1)) ∧\n      2 ≤ nextColumns x L i ∧ nextColumns x L i ≤ 13 "
      ],
      "proof_delimiters": [
        ":= by",
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapActualSource35SuccessorZeroPrefix.FullAudit.lean.txt",
      "git_blob": "b59704b495bba9e52e56c55672d5a066d735368a",
      "bytes": 7946,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i))))) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapMirrorSevenNextCorrelatedProfile.FullAudit.lean.txt",
      "git_blob": "ea34849e19fa5bd5a24e65cd376f41a3d47eb960",
      "bytes": 1236,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile"
      ],
      "explicit_arguments": [
        24
      ],
      "full_example_headers": [
        "example\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hSeven : v i = 7) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    d (i+1) ≠ 9 ∧ MirrorSevenNextCorrelatedProfile v q p d r V W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.FullAudit.lean.txt",
      "git_blob": "830022d4899a8833be6787e3ac1a4729ac2a3898",
      "bytes": 7025,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 →\n          MirrorSevenNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapMirrorEightNextCorrelatedProfile.FullAudit.lean.txt",
      "git_blob": "d8245a192fef62fd5c31058766fb118d42b3a52b",
      "bytes": 1242,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile"
      ],
      "explicit_arguments": [
        24
      ],
      "full_example_headers": [
        "example\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hEight : v i = 8) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    MirrorEightNextCorrelatedProfile v q p d r V W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.FullAudit.lean.txt",
      "git_blob": "d63c1b16e4ab473e80262fee8c0a76fe5466fb1e",
      "bytes": 6711,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 8 →\n          MirrorEightNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapNongrowingZeroIntervalTransport.FullAudit.lean.txt",
      "git_blob": "d84d2f053dda90448b9075e84f0207f3c908d061",
      "bytes": 828,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries"
      ],
      "explicit_arguments": [
        11
      ],
      "full_example_headers": [
        "example\n    (x : Nat → Nat) (L a b : Nat)\n    (hx : Admissible L x) (hNG : carry x L = 0)\n    (ha : 0 < a) (hb : b < L)\n    (hBefore : x (a-1) ≤ 8) (hAfter : x b ≤ 8)\n    (hZeros : ∀ j, a ≤ j → j < b → x j = 0) :\n    ∀ j, a ≤ j → j < b → nextColumns x L j = 0 "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapActualSource35FollowingZeroPrefix.FullAudit.lean.txt",
      "git_blob": "0dc6b955339abad7902b3c48bc11226015d90ad2",
      "bytes": 9951,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0)) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-scope/audits/ZeroGapActualSource35TwoFurtherZeroPrefixes.FullAudit.lean.txt",
      "git_blob": "7a51f2fa53bdacf62c955aa160bded4df13f71ec",
      "bytes": 12637,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))\n        ∧ (∃ (x y z u : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0) ∧\n          columnSum y (W+1) 0 ≤ 3 ∧\n          carry (columnSum y (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧\n          Canonical (orbit 196 (k+4)) z (W+1) ∧\n          Admissible (W+1) (columnSum z (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum y (W+1)) (W+1) s =\n              columnSum z (W+1) s) ∧\n          columnSum z (W+1) 0 ≤ 7 ∧\n          carry (columnSum z (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum z (W+1)) (W+1) = W+1 ∧\n          (∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0) ∧\n          Canonical (orbit 196 (k+5)) u (W+1) ∧\n          Admissible (W+1) (columnSum u (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum z (W+1)) (W+1) s =\n              columnSum u (W+1) s) ∧\n          (∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0)) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    }
  ],
  "APPLICATION_ENDPOINTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport": [
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes"
    ]
  },
  "APPLICATION_PUBLIC_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output": "theorem source35_nine_prefix_gives_zero_output\n    (r : Nat → Nat) (W i : Nat)\n    (hr : Admissible W r) (hG : carry r W = 1)\n    (hi4 : 4 ≤ i) (hiW : i < W)\n    (hNines : ∀ s, 3 ≤ s → s < i → r s = 9)\n    (hLow : carry r i = 1) (hHigh : carry r (W-i) = 1) :\n    (∀ j, 4 ≤ j → j < i → nextColumns r W j = 0) ∧\n      (r i = 9 → nextColumns r W i = 0) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile": "theorem small_column_after_zero_next_profile\n    (x : Nat → Nat) (L i : Nat)\n    (hx : Admissible L x) (hNG : carry x L = 0)\n    (hi0 : 0 < i) (hiL : i < L)\n    (hPrevious : x (i-1) = 0)\n    (hSmall : 1 ≤ x i ∧ x i ≤ 6) :\n    carry x i = 0 ∧ carry x (i+1) = 0 ∧\n      carry x (L-i) = 0 ∧ carry x (L-(i+1)) ≤ 1 ∧\n      nextColumns x L i = 2*x i+carry x (L-(i+1)) ∧\n      2 ≤ nextColumns x L i ∧ nextColumns x L i ≤ 13 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix": "theorem actual196_source35_successor_zero_prefix\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i))))) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile": "theorem mirror_seven_next_correlated_profile\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hSeven : v i = 7) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    d (i+1) ≠ 9 ∧ MirrorSevenNextCorrelatedProfile v q p d r V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile": "theorem actual196_five_two_seven_nine_mirror_seven_next_correlated_profile\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 →\n          MirrorSevenNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile": "theorem mirror_eight_next_correlated_profile\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hEight : v i = 8) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    MirrorEightNextCorrelatedProfile v q p d r V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile": "theorem actual196_five_two_seven_nine_mirror_eight_next_correlated_profile\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 8 →\n          MirrorEightNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries": "theorem nongrowing_zero_interval_of_small_boundaries\n    (x : Nat → Nat) (L a b : Nat)\n    (hx : Admissible L x) (hNG : carry x L = 0)\n    (ha : 0 < a) (hb : b < L)\n    (hBefore : x (a-1) ≤ 8) (hAfter : x b ≤ 8)\n    (hZeros : ∀ j, a ≤ j → j < b → x j = 0) :\n    ∀ j, a ≤ j → j < b → nextColumns x L j = 0 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix": "theorem actual196_source35_following_zero_prefix\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0)) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes": "theorem actual196_source35_two_further_zero_prefixes\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))\n        ∧ (∃ (x y z u : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0) ∧\n          columnSum y (W+1) 0 ≤ 3 ∧\n          carry (columnSum y (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧\n          Canonical (orbit 196 (k+4)) z (W+1) ∧\n          Admissible (W+1) (columnSum z (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum y (W+1)) (W+1) s =\n              columnSum z (W+1) s) ∧\n          columnSum z (W+1) 0 ≤ 7 ∧\n          carry (columnSum z (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum z (W+1)) (W+1) = W+1 ∧\n          (∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0) ∧\n          Canonical (orbit 196 (k+5)) u (W+1) ∧\n          Admissible (W+1) (columnSum u (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum z (W+1)) (W+1) s =\n              columnSum u (W+1) s) ∧\n          (∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0)) "
  },
  "APPLICATION_RESULT_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output": "\n    (∀ j, 4 ≤ j → j < i → nextColumns r W j = 0) ∧\n      (r i = 9 → nextColumns r W i = 0) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile": "\n    carry x i = 0 ∧ carry x (i+1) = 0 ∧\n      carry x (L-i) = 0 ∧ carry x (L-(i+1)) ≤ 1 ∧\n      nextColumns x L i = 2*x i+carry x (L-(i+1)) ∧\n      2 ≤ nextColumns x L i ∧ nextColumns x L i ≤ 13 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix": "\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i))))) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile": "\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    d (i+1) ≠ 9 ∧ MirrorSevenNextCorrelatedProfile v q p d r V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile": "\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 →\n          MirrorSevenNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile": "\n    MirrorForwardDepartureProfile v q p d r V W i ∧\n    MirrorEightNextCorrelatedProfile v q p d r V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile": "\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 8 →\n          MirrorEightNextCorrelatedProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries": "\n    ∀ j, a ≤ j → j < b → nextColumns x L j = 0 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix": "\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0)) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes": "\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ∧\n        (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))))\n        ∧ (∃ (x y : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0))\n        ∧ (∃ (x y z u : Nat → Nat),\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          Canonical (orbit 196 (k+3)) y (W+1) ∧\n          Admissible (W+1) (columnSum y (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum x (W+1) 0 = 1 ∧\n          carry (columnSum x (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum x (W+1)) (W+1) = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum x (W+1)) (W+1) s =\n              columnSum y (W+1) s) ∧\n          (∀ s, 4 ≤ s → s < i → columnSum x (W+1) s = 0) ∧\n          (columnSum v V i = 14 → columnSum x (W+1) i = 0) ∧\n          (columnSum v V i = 18 →\n            carry (columnSum x (W+1)) i = 0 ∧\n            carry (columnSum x (W+1)) (i+1) = 0 ∧\n            carry (columnSum x (W+1)) ((W+1)-i) = 0 ∧\n            carry (columnSum x (W+1)) (W-i) ≤ 1 ∧\n            columnSum y (W+1) i = 2*columnSum x (W+1) i +\n              carry (columnSum x (W+1)) (W-i) ∧\n            2 ≤ columnSum y (W+1) i ∧ columnSum y (W+1) i ≤ 13 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum y (W+1) i = 2+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 16 ∧\n                columnSum y (W+1) i = 6+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)) ∨\n             (columnSum d W i = 17 ∧\n                columnSum y (W+1) i = 10+2*carry (columnSum d W) (W-(i+1))+\n                  carry (columnSum x (W+1)) (W-i)))) ∧\n          columnSum x (W+1) 3 = 6 ∧\n          (∀ j, 4 ≤ j → j < i → columnSum y (W+1) j = 0) ∧\n          columnSum y (W+1) 0 ≤ 3 ∧\n          carry (columnSum y (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum y (W+1)) (W+1) = W+1 ∧\n          Canonical (orbit 196 (k+4)) z (W+1) ∧\n          Admissible (W+1) (columnSum z (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum y (W+1)) (W+1) s =\n              columnSum z (W+1) s) ∧\n          columnSum z (W+1) 0 ≤ 7 ∧\n          carry (columnSum z (W+1)) (W+1) = 0 ∧\n          nextWidth (columnSum z (W+1)) (W+1) = W+1 ∧\n          (∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0) ∧\n          Canonical (orbit 196 (k+5)) u (W+1) ∧\n          Admissible (W+1) (columnSum u (W+1)) ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum z (W+1)) (W+1) s =\n              columnSum u (W+1) s) ∧\n          (∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0)) "
  },
  "APPLICATION_EXPLICIT_ARGUMENT_COUNTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries": 11,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes": 13
  },
  "APPLICATION_SOURCE_DELIMITERS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes": ":= by"
  },
  "APPLICATION_AUDIT_DELIMITERS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes": ":= by"
  },
  "APPLICATION_SOURCE_AUDITS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.source35_nine_prefix_gives_zero_output",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix.small_column_after_zero_next_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix.actual196_source35_successor_zero_prefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile.mirror_seven_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_seven_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile.mirror_eight_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.actual196_five_two_seven_nine_mirror_eight_next_correlated_profile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport": [
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport.nongrowing_zero_interval_of_small_boundaries"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix.actual196_source35_following_zero_prefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes.actual196_source35_two_further_zero_prefixes"
    ]
  },
  "APPLICATION_STANDARD_IMPORTS": [],
  "APPLICATION_IMPORTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "APPLICATION_IMPORTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
    ]
  },
  "APPLICATION_FRESH_DEPENDENCIES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
      "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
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
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.lean",
      "git_blob": "0fe57aee29e7423938d8b60a2af8adb9fea6de10",
      "bytes": 11429,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.lean",
      "git_blob": "643057d6a4f06490c09a3438864e093ece3d9320",
      "bytes": 8794,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.lean",
      "git_blob": "50aea3e723c81869faf7758b1f6447c1acac1270",
      "bytes": 3537,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean",
      "git_blob": "b93ebaf5d90d95da12aae09b7411fe9e10455ccc",
      "bytes": 6857,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean",
      "git_blob": "f27964987062a5d989ad7db8163a71ed46d4eb87",
      "bytes": 10888,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.lean",
      "git_blob": "d4eae666d9f8719a5a9077cfe6d4769f6e12f769",
      "bytes": 8008,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.lean",
      "git_blob": "bd61465447976ca08b85d59c4fddc560e0a98f8f",
      "bytes": 8654,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.lean",
      "git_blob": "b07936a74528e567586536d967627390a55c33ea",
      "bytes": 10157,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean",
      "git_blob": "32f999dd4fd116deecc83315763c5e621a2666ed",
      "bytes": 6960,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.lean",
      "git_blob": "e1afccc2911805d9f5d9401f5c75ad8c7afc9c81",
      "bytes": 9495,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean",
      "git_blob": "4b366d86b4ca1320c788607e02ed26341ce9b906",
      "bytes": 8600,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.lean",
      "git_blob": "c76a1c50ce7429a4db18aac48aa4a74e439d9063",
      "bytes": 3125,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean",
      "git_blob": "b698b629b2b1284013695a299a5df6935b26d2c0",
      "bytes": 6932,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.lean",
      "git_blob": "2c399ec02dad05f5b9f517e1357cb39e7523aa12",
      "bytes": 8354,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.lean",
      "git_blob": "8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
      "bytes": 1397,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.lean",
      "git_blob": "d109976d9f33b38c40453a4758911400c616c729",
      "bytes": 19155,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.lean",
      "git_blob": "4ac8bb6ee1dce19ee907317c24367d67a2f95e32",
      "bytes": 6151,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean",
      "git_blob": "eee7f58c361377bb4fb68506eb17bc15199b3552",
      "bytes": 8248,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.lean",
      "git_blob": "507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",
      "bytes": 9899,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean",
      "git_blob": "2a800f2dfb4351ba1818896e875a3693774a6ab4",
      "bytes": 11261,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.lean",
      "git_blob": "ba24e15d988e2222866c565ea7793ad3ce259420",
      "bytes": 3929,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.lean",
      "git_blob": "e949074bf0695e95b6683608d690fe76c57c7708",
      "bytes": 9046,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.lean",
      "git_blob": "6ce1f4f24b532198c08452c62a8664f44a19a1b3",
      "bytes": 5024,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.lean",
      "git_blob": "0b3806d290e42b661de3668edf421c6704ef0d56",
      "bytes": 15226,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.lean",
      "git_blob": "10102deab9f004a6190d347ad555435690cf748c",
      "bytes": 9350,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.lean",
      "git_blob": "e9d4f613be377899f24cf0cb8601e6a83b0759f7",
      "bytes": 10487,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.lean",
      "git_blob": "d3c10a3032ef6c3151a2f6227cf1d9a62dba0195",
      "bytes": 10924,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.lean",
      "git_blob": "d55f8bacb8eb35ae9e2da5fe90e3431a17259c74",
      "bytes": 10273,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.lean",
      "git_blob": "d5d4cc1663377a22aee4c07ff1a657e694c089bc",
      "bytes": 2111,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.lean",
      "git_blob": "e5de27624368c473481a2e5418f554f9a138598d",
      "bytes": 15760,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
        "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.lean",
      "git_blob": "639d97fb46fb7359d7810f0d76f0133c521c16e0",
      "bytes": 21485,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
        "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport"
      ]
    }
  ],
  "APPLICATION_COMPILE_CLOSURE": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35SuccessorZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35SuccessorZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes"
  ],
  "APPLICATION_SUPPORT_LITERALS": [
    {
      "name": "TwoElevenIncomingClockProfile",
      "full_literal": "def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=\n  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧\n  q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n  carry q (Q-1) = 0 ∧ carry q (Q-2) = 1 ∧\n  v 0 = 10 ∧ carry v 1 = 1 ∧\n  ((v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨\n   (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ]
    },
    {
      "name": "NineCorridorState",
      "full_literal": "def NineCorridorState (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  v (i-1) = 9 ∧\n  carry v i = 0 ∧ carry v (V-i) = 1 ∧\n  carry q i = 1 ∧ carry q (W-i) = 0 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "NineCorridorColumn",
      "full_literal": "def NineCorridorColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  NineCorridorState v q p V W i ∧\n  NineCorridorState v q p V W (i+1)\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "FirstDepartureProfile",
      "full_literal": "def FirstDepartureProfile (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let γ := carry v (V-(i+1))\n  14 ≤ v i ∧ v i ≤ 18 ∧\n  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧\n  carry v (i+1) = 1 ∧ carry q (i+1) = 0 ∧\n  q i + 10 = v i ∧ p i + 19 = 2*v i + α ∧\n  d i + 10*(carry p (i+1)+1) = 2*p i + β ∧\n  ((v i = 14 ∧ q i = 4 ∧\n      ((α = 0 ∧ p i = 9 ∧ carry p (i+1) = 0 ∧ β = 1 ∧ d i = 9) ∨\n       (α = 1 ∧ p i = 10 ∧ carry p (i+1) = 1 ∧ d i = β))) ∨\n   (v i = 15 ∧ q i = 5 ∧ p i = 11+α ∧ carry p (i+1) = 1 ∧\n      d i = 2+2*α+β) ∨\n   (v i = 16 ∧ q i = 6 ∧ p i = 13+α ∧ carry p (i+1) = 1 ∧\n      d i = 6+2*α+β) ∨\n   (v i = 17 ∧ q i = 7 ∧ p i = 15+α ∧ carry p (i+1) = 1 ∧\n      d i = 10+2*α+β) ∨\n   (v i = 18 ∧ q i = 8 ∧ p i = 17+α ∧ carry p (i+1) = 1 ∧\n      d i = 14+2*α+β))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "ForwardFifteenDepartureProfile",
      "full_literal": "def ForwardFifteenDepartureProfile\n    (v q p d r : Nat → Nat) (W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let δ := carry d (W-(i+1))\n  carry d i = 0 ∧ carry d (W-i) = 1 ∧ carry r (W-i) = 1 ∧\n  (v i = 14 ∨ v i = 18) ∧\n  (v i = 14 → q i = 4 ∧ p i = 9 ∧ α = 0 ∧ β = 1 ∧\n    d i = 9 ∧ r i = 9) ∧\n  (v i = 18 → q i = 8 ∧ p i = 17+α ∧ d i = 14+2*α+β ∧\n    r i = 8+4*α+2*β+δ ∧ 9 ≤ r i ∧ r i ≤ 15)\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
      ]
    },
    {
      "name": "MirrorNineState",
      "full_literal": "def MirrorNineState (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  v (i-1) = 9 ∧\n  carry v i = 1 ∧ carry v (V-i) = 0 ∧\n  carry q i = 0 ∧ carry q (W-i) = 1 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "MirrorNineColumn",
      "full_literal": "def MirrorNineColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  MirrorNineState v q p V W i ∧\n  MirrorNineState v q p V W (i+1)\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "FourteenSilentNextProfile",
      "full_literal": "def FourteenSilentNextProfile\n    (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  let γ := carry v (V-(i+1))\n  let δ := carry v (V-(i+2))\n  carry v (i+1) = 1 ∧\n  carry q (i+1) = 0 ∧ carry q (W-(i+1)) = 0 ∧\n  carry p (i+1) = 0 ∧ carry p (W-(i+1)) = 1 ∧\n  δ ≤ 1 ∧ carry q (i+2) = 0 ∧ carry p (W-(i+2)) = 1 ∧\n  ((v (i+1) = 9 ∧ q (i+1) = 4 ∧ p (i+1) = 9 ∧ γ = 0 ∧\n      carry v (i+2) = 1 ∧ δ = 0 ∧\n      carry q (W-(i+2)) = 1 ∧ carry p (i+2) = 0 ∧\n      MirrorNineState v q p V W (i+2)) ∨\n   (v (i+1) = 2 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 0 ∧\n      carry v (i+2) = 0 ∧ carry q (W-(i+2)) = 0 ∧\n      carry p (i+2) = 1) ∨\n   (v (i+1) = 11 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 1 ∧\n      carry v (i+2) = 1 ∧ carry q (W-(i+2)) = 0 ∧\n      carry p (i+2) = 1))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "MirrorFirstDepartureProfile",
      "full_literal": "def MirrorFirstDepartureProfile\n    (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let γ := carry v (V-(i+1))\n  i+1 < V ∧ 4 ≤ v i ∧ v i ≤ 8 ∧\n  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧\n  carry v (i+1) = 0 ∧ carry q (i+1) = 1 ∧\n  q i = v i+10 ∧ p i = 2*v i+α ∧\n  d i+10*(carry p (i+1)+1) = 2*p i+β ∧\n  ((v i = 4 ∧ α = 1 ∧ β = 1 ∧ p i = 9 ∧\n      carry p (i+1) = 0 ∧ d i = 9) ∨\n   (v i = 5 ∧ p i = 10+α ∧ carry p (i+1) = 1 ∧ d i = 2*α+β) ∨\n   (v i = 6 ∧ p i = 12+α ∧ carry p (i+1) = 1 ∧ d i = 4+2*α+β) ∨\n   (v i = 7 ∧ p i = 14+α ∧ carry p (i+1) = 1 ∧ d i = 8+2*α+β) ∨\n   (v i = 8 ∧ p i = 16+α ∧ carry p (i+1) = 1 ∧ d i = 12+2*α+β))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "MirrorForwardDepartureProfile",
      "full_literal": "def MirrorForwardDepartureProfile\n    (v q p d r : Nat → Nat) (V W j : Nat) : Prop :=\n  let α := carry q (W-(j+1))\n  let β := carry p (W-(j+1))\n  let δ := carry d (W-(j+1))\n  MirrorFirstDepartureProfile v q p d V W j ∧\n  carry d j = 0 ∧ carry d (W-j) = 1 ∧ carry r (W-j) = 1 ∧\n  δ ≤ 1 ∧\n  ((v j = 4 ∧ α = 1 ∧ β = 1 ∧ q j = 14 ∧ p j = 9 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1) ∨\n   (v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1) ∨\n   (v j = 8 ∧ α = 1 ∧ q j = 18 ∧ p j = 17 ∧\n      d j = 14+β ∧ r j = 8+2*β+δ ∧ carry d (j+1) = 1 ∧\n      9 ≤ r j ∧ r j ≤ 11))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
      ]
    },
    {
      "name": "MirrorSevenNextCorrelatedProfile",
      "full_literal": "def MirrorSevenNextCorrelatedProfile\n    (v q p d r : Nat → Nat) (V W i : Nat) : Prop :=\n  let γ := carry v (V-(i+1))\n  let η := carry q (W-(i+2))\n  let θ := carry p (W-(i+2))\n  let ε := carry d (W-(i+2))\n  γ ≤ 1 ∧ η ≤ 1 ∧ θ ≤ 1 ∧ ε ≤ 1 ∧\n  carry q (i+2) = 0 ∧ carry p (i+2) = 1 ∧ carry d (i+2) = 1 ∧\n  ((v (i+1) = 0 ∧ q (i+1) = 7 ∧ p (i+1) = 16 ∧\n      d (i+1) = 14 ∧ r (i+1) = 9 ∧\n      γ = 0 ∧ η = 1 ∧ θ = 1 ∧ ε = 1) ∨\n   (q (i+1) = 8 ∧ p (i+1) = 17+η ∧\n      d (i+1) = 15+2*η+θ ∧ r (i+1) = 10+4*η+2*θ+ε ∧\n      ((v (i+1) = 1 ∧ γ = 0) ∨ (v (i+1) = 10 ∧ γ = 1))))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextCorrelatedProfile"
      ]
    },
    {
      "name": "MirrorEightNextCorrelatedProfile",
      "full_literal": "def MirrorEightNextCorrelatedProfile\n    (v q p d r : Nat → Nat) (V W i : Nat) : Prop :=\n  let β := carry p (W-(i+1))\n  let δ := carry d (W-(i+1))\n  let γ := carry v (V-(i+1))\n  let η := carry q (W-(i+2))\n  let θ := carry p (W-(i+2))\n  let ε := carry d (W-(i+2))\n  γ ≤ 1 ∧ η ≤ 1 ∧ θ ≤ 1 ∧ ε ≤ 1 ∧ carry q (i+2) = 1 ∧\n  (β = 0 →\n    δ = 1 ∧ carry r (W-(i+1)) = 1 ∧\n    carry p (i+2) = 0 ∧ carry d (i+2) = 1 ∧ 14 ≤ d (i+1) ∧\n    ((q (i+1) = 12 ∧ η = 1 ∧ θ = 1 ∧ p (i+1) = 6 ∧\n        d (i+1) = 14 ∧ r (i+1) = 9+ε) ∨\n     (q (i+1) = 13 ∧ p (i+1) = 7+η ∧\n        d (i+1) = 15+2*η+θ ∧ r (i+1) = 11+4*η+2*θ+ε))) ∧\n  (d (i+1) = 9 →\n    β = 1 ∧ η = 1 ∧ θ = 0 ∧ ε = δ ∧\n    i+2 < V ∧ q (i+1) = 16 ∧ p (i+1) = 14 ∧\n    carry p (i+2) = 1 ∧ carry d (i+2) = 1 ∧ r i = 10+δ ∧\n    ((δ = 0 ∧ r (i+1) = 9) ∨ (δ = 1 ∧ r (i+1) = 0)) ∧\n    ((γ = 0 ∧ v (i+1) = 8 ∧ i+2 < V) ∨\n     (γ = 1 ∧ v (i+1) = 17)))\n",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile"
      ]
    }
  ],
  "EXPECTED_PARENT_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "EXPECTED_PARENT_SOURCE_PINS": {
    "P196.Foundations.LychrelDigitSums": {
      "path": "lean/P196/Foundations/LychrelDigitSums.lean",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "bytes": 218799
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "5cd13eac750431f537675684831466c226b25506",
      "bytes": 22061
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "210ae1c68db4f26908094d3a831105f7bab9fb85",
      "bytes": 6847
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
      "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
      "bytes": 10242
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "679145c7099c9b240474804fc64104377522ada9",
      "bytes": 7186
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "44dd4841e51b088711318cb973336a81a4c92500",
      "bytes": 7546
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.lean",
      "git_blob": "91c21b6357253517894d4d87632ff4f4421277b5",
      "bytes": 3872
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "87c5369a17899b931720095896f35c74d5315b80",
      "bytes": 6896
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
      "bytes": 6139
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
      "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
      "bytes": 1535
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.lean",
      "git_blob": "6f88809f4c761d124fe950c89da05fae7a67d188",
      "bytes": 4144
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean",
      "git_blob": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
      "bytes": 4769
    },
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.lean",
      "git_blob": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
      "bytes": 8430
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.lean",
      "git_blob": "d74b60f151829f8ce075ea309273dfcc72361f08",
      "bytes": 5280
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean",
      "git_blob": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d",
      "bytes": 3785
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.lean",
      "git_blob": "0fe57aee29e7423938d8b60a2af8adb9fea6de10",
      "bytes": 11429
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.lean",
      "git_blob": "643057d6a4f06490c09a3438864e093ece3d9320",
      "bytes": 8794
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.lean",
      "git_blob": "50aea3e723c81869faf7758b1f6447c1acac1270",
      "bytes": 3537
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean",
      "git_blob": "b93ebaf5d90d95da12aae09b7411fe9e10455ccc",
      "bytes": 6857
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean",
      "git_blob": "f27964987062a5d989ad7db8163a71ed46d4eb87",
      "bytes": 10888
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.lean",
      "git_blob": "d4eae666d9f8719a5a9077cfe6d4769f6e12f769",
      "bytes": 8008
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.lean",
      "git_blob": "bd61465447976ca08b85d59c4fddc560e0a98f8f",
      "bytes": 8654
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.lean",
      "git_blob": "b07936a74528e567586536d967627390a55c33ea",
      "bytes": 10157
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean",
      "git_blob": "32f999dd4fd116deecc83315763c5e621a2666ed",
      "bytes": 6960
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.lean",
      "git_blob": "e1afccc2911805d9f5d9401f5c75ad8c7afc9c81",
      "bytes": 9495
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean",
      "git_blob": "4b366d86b4ca1320c788607e02ed26341ce9b906",
      "bytes": 8600
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.lean",
      "git_blob": "c76a1c50ce7429a4db18aac48aa4a74e439d9063",
      "bytes": 3125
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean",
      "git_blob": "b698b629b2b1284013695a299a5df6935b26d2c0",
      "bytes": 6932
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.lean",
      "git_blob": "2c399ec02dad05f5b9f517e1357cb39e7523aa12",
      "bytes": 8354
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.lean",
      "git_blob": "8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
      "bytes": 1397
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.lean",
      "git_blob": "d109976d9f33b38c40453a4758911400c616c729",
      "bytes": 19155
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.lean",
      "git_blob": "4ac8bb6ee1dce19ee907317c24367d67a2f95e32",
      "bytes": 6151
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean",
      "git_blob": "eee7f58c361377bb4fb68506eb17bc15199b3552",
      "bytes": 8248
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.lean",
      "git_blob": "507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",
      "bytes": 9899
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean",
      "git_blob": "2a800f2dfb4351ba1818896e875a3693774a6ab4",
      "bytes": 11261
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.lean",
      "git_blob": "ba24e15d988e2222866c565ea7793ad3ce259420",
      "bytes": 3929
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.lean",
      "git_blob": "e949074bf0695e95b6683608d690fe76c57c7708",
      "bytes": 9046
    }
  },
  "EXPECTED_PARENT_OWNER_PINS": [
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
    },
    {
      "path": "lean/registry.d/serotine90_exact_nine_five_source_native.json",
      "git_blob": "a0b334e611962c2394c7625cdd9a61847e1580fa",
      "project": "serotine90_exact_nine_five_source_native",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
        "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_source35_corridor_twenty_two.json",
      "git_blob": "70794ade0c79891d5177c8f703eba0b1626d659f",
      "project": "serotine90_source35_corridor_twenty_two",
      "central": false,
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
      ]
    }
  ],
  "HISTORICAL_ACCEPTED15_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": "2204f77fd869d3b7b6965e6cfee4a1e1b06717c031b11f45067078a9e22b7903",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": "4bf5a76b1a424150b83459369d4a74fabef797672af854e0bb5c54b2751ab6f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": "f1a930a94e6180ac6644a507ddc23301e324d4239f41f4feb6c9ab72156ab475",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": "6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": "c245cad12f8912053604f3520f38c5818aa73cf0a3245ca8efb6dc2502a8e0ff",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": "b4ccf9f5a6f0ba2d3f6cab9e8fa23577a385b6e4e0b15cd8b71b2c10117e0700",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": "5fdf17987ec8420c18b8ad0964ceb5520ea31006bbef4d85c837ce9cf8f055b4",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": "45c725421895ea1d285955176d4f0a82bb33d8f91149f775450be0f224cf5744",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": "26c2cbdac48146f4be97e97e0bcf2f3ba6c2af09114ae6f5596f350d6b37b16b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": "005c8096e8aa265fbd971a91a8e29f98c62a703ff7c1d090164468aa799358ec",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": "d22c99b2d5e8478c757c4cd6cf7e3d03dace4d74b974fcc844071768d2314265"
  },
  "PARENT_ACCEPTANCE_STATUS": "UNBOUND_REQUIRE_ACTUAL_SUCCESSFUL_RECOVERY_OUTPUT",
  "PARENT_ACCEPTED_KEYS": null,
  "PARENT_GENUINE_LEDGER": null,
  "PARENT_PRODUCT_RECORDS": null,
  "EXPECTED_PARENT_PRODUCTS": [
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c.hash"
  ],
  "APPLICATION_FRESH_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.c.hash"
  ],
  "EXPECTED_FINAL_PRODUCT_PATHS": [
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35SuccessorZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35SuccessorZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorEightNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNongrowingZeroIntervalTransport.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FollowingZeroPrefix.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35TwoFurtherZeroPrefixes.c.hash"
  ],
  "FOUNDATION": "P196.Foundations.LychrelDigitSums",
  "FOUNDATION_SOURCE": {
    "path": "lean/P196/Foundations/LychrelDigitSums.lean",
    "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "bytes": 218799,
    "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
  },
  "FOUNDATION_KEY": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
  "FOUNDATION_LEDGER_KEY_MUST_REMAIN_ABSENT": true,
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
  "REGISTRY_BLOB": "019b1f96b13ce4671b88523ecc26ab6ddb6d2f0a",
  "SOURCE_ASSEMBLY_INDEX": "f968d8276f33f3b24c5d2714b9e5c46087d7cb08",
  "SOURCE_ASSEMBLY_PEER": "b5e1cc24cf991ddc2987d5bb337967eb0c4a7835",
  "SOURCE_PEER_INDEXES": [
    {
      "family": "zero_prefix",
      "index": "e7dbeccb3c40b27559d56791d5d8715bb71db5fb",
      "source_pins": [
        "6ce1f4f24b532198c08452c62a8664f44a19a1b3",
        "0b3806d290e42b661de3668edf421c6704ef0d56"
      ]
    },
    {
      "family": "mirror7",
      "index": "3f2edcaf5c8da638d08c558963569322dbd6ac8a",
      "source_pins": [
        "10102deab9f004a6190d347ad555435690cf748c",
        "e9d4f613be377899f24cf0cb8601e6a83b0759f7"
      ]
    },
    {
      "family": "mirror8",
      "index": "fede9a604593f83637e11457353c76335a49b0c7",
      "source_pins": [
        "d3c10a3032ef6c3151a2f6227cf1d9a62dba0195",
        "d55f8bacb8eb35ae9e2da5fe90e3431a17259c74"
      ]
    },
    {
      "family": "same_y",
      "index": "843c8d968eb85a5ab7b226eeb7a59337d25d12c9",
      "source_pins": [
        "d5d4cc1663377a22aee4c07ff1a657e694c089bc",
        "e5de27624368c473481a2e5418f554f9a138598d"
      ]
    },
    {
      "family": "two_further",
      "index": "1680b9091517830f5a0e4e3f0c83fed4854689cf",
      "source_pins": [
        "639d97fb46fb7359d7810f0d76f0133c521c16e0"
      ]
    }
  ],
  "SOURCE_SUPPLIER_OVERLAY": "33919aabbe838df9ebf4587e8c2bc39e4e359255",
  "SCOPE": {
    "fresh_modules": 9,
    "fresh_builds": 9,
    "first_replays": 9,
    "full_endpoints": 10,
    "explicit_arguments": 143,
    "imported_files": 9,
    "expected_parent_modules": 37,
    "expected_parent_products": 259,
    "installed_files_including_genuine_ledger": 260,
    "fresh_products": 63,
    "final_modules": 46,
    "final_products": 322,
    "mathematical_source_nodes": 39,
    "mathematical_import_edges": 57,
    "mathematical_parent_dependencies": 30,
    "custody_source_nodes": 46
  },
  "CURRENT_BASE_COMMIT": null,
  "CURRENT_SOURCE_COMMIT": null,
  "CURRENT_RUN": null,
  "CURRENT_ARTIFACT": null
}''')
globals().update(_DATA)
