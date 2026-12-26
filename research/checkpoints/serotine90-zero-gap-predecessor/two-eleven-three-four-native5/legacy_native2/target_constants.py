#!/usr/bin/env python3
"""Exact two-source template constants; future carrier and native acceptance remain unbound."""
import json
_DATA = json.loads(r'''{
  "APPLICATION_PACKET": "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2",
  "APPLICATION_RUNTIME": "serotine90-ten-thirteen-fourteen-eighteen-native2",
  "APPLICATION_PROJECT": "serotine90_ten_thirteen_fourteen_eighteen_native2",
  "APPLICATION_WORKFLOW": ".github/workflows/research-serotine90-ten-thirteen-fourteen-eighteen-native2.yml",
  "APPLICATION_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion"
  ],
  "APPLICATION_BLOBS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "5cd13eac750431f537675684831466c226b25506",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "210ae1c68db4f26908094d3a831105f7bab9fb85"
  },
  "APPLICATION_AUDITS": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible"
  ],
  "APPLICATION_SOURCE_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2/sources/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "5cd13eac750431f537675684831466c226b25506",
      "bytes": 22061
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2/sources/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "210ae1c68db4f26908094d3a831105f7bab9fb85",
      "bytes": 6847
    }
  ],
  "APPLICATION_IMPORTED_AUDIT_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2/audits/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt",
      "git_blob": "c516394faa122d194ea823348983dbf1c1e1089b",
      "bytes": 2548,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible"
      ],
      "explicit_arguments": [
        8,
        8,
        8,
        8
      ],
      "full_example_headers": [
        "example\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 10)\n    (h1 : nextColumns a K 1 = 13)\n    (h2 : nextColumns a K 2 = 14)\n    (h3 : nextColumns a K 3 = 18) :\n    NongrowingFiveSixSeventeenEight a K",
        "example\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 5)\n    (h1 : nextColumns a K 1 = 6)\n    (h2 : nextColumns a K 2 = 17)\n    (h3 : nextColumns a K 3 = 8) :\n    NongrowingTwoThirteenEightFour a K",
        "example\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 2)\n    (h1 : nextColumns a K 1 = 13)\n    (h2 : nextColumns a K 2 = 8)\n    (h3 : nextColumns a K 3 = 4) :\n    NongrowingOneSixFourteenOne a K",
        "example\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 1)\n    (h1 : nextColumns a K 1 = 6)\n    (h2 : nextColumns a K 2 = 14)\n    (h3 : nextColumns a K 3 = 1) : False"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/ten-thirteen-fourteen-eighteen-native2/audits/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean.txt",
      "git_blob": "5c23b6becba0e4efdbbb785af320d54cd3211ebb",
      "bytes": 1516,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible"
      ],
      "explicit_arguments": [
        10,
        9
      ],
      "full_example_headers": [
        "example\n    (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10)\n    (h1 : columnSum d L 1 = 13)\n    (h2 : columnSum d L 2 = 14)\n    (h3 : columnSum d L 3 = 18) : False",
        "example\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10)\n    (h1 : columnSum d L 1 = 13)\n    (h2 : columnSum d L 2 = 14)\n    (h3 : columnSum d L 3 = 18) : False"
      ]
    }
  ],
  "APPLICATION_ENDPOINTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible"
    ]
  },
  "APPLICATION_PUBLIC_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing": "theorem ten_thirteen_fourteen_eighteen_forces_nongrowing\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 10)\n    (h1 : nextColumns a K 1 = 13)\n    (h2 : nextColumns a K 2 = 14)\n    (h3 : nextColumns a K 3 = 18) :\n    NongrowingFiveSixSeventeenEight a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing": "theorem five_six_seventeen_eight_forces_nongrowing\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 5)\n    (h1 : nextColumns a K 1 = 6)\n    (h2 : nextColumns a K 2 = 17)\n    (h3 : nextColumns a K 3 = 8) :\n    NongrowingTwoThirteenEightFour a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing": "theorem two_thirteen_eight_four_forces_nongrowing\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 2)\n    (h1 : nextColumns a K 1 = 13)\n    (h2 : nextColumns a K 2 = 8)\n    (h3 : nextColumns a K 3 = 4) :\n    NongrowingOneSixFourteenOne a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible": "theorem one_six_fourteen_one_incoming_impossible\n    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)\n    (h0 : nextColumns a K 0 = 1)\n    (h1 : nextColumns a K 1 = 6)\n    (h2 : nextColumns a K 2 = 14)\n    (h3 : nextColumns a K 3 = 1) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible": "theorem four_reverse_add_ten_thirteen_fourteen_eighteen_impossible\n    (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hn : 0 < n) (hd : Canonical (orbit n 4) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10)\n    (h1 : columnSum d L 1 = 13)\n    (h2 : columnSum d L 2 = 14)\n    (h3 : columnSum d L 3 = 18) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible": "theorem actual196_ten_thirteen_fourteen_eighteen_impossible\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10)\n    (h1 : columnSum d L 1 = 13)\n    (h2 : columnSum d L 2 = 14)\n    (h3 : columnSum d L 3 = 18) : False"
  },
  "APPLICATION_RESULT_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing": "NongrowingFiveSixSeventeenEight a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing": "NongrowingTwoThirteenEightFour a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing": "NongrowingOneSixFourteenOne a K",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible": "False"
  },
  "APPLICATION_EXPLICIT_ARGUMENT_COUNTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible": 9
  },
  "APPLICATION_SOURCE_AUDITS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ten_thirteen_fourteen_eighteen_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.five_six_seventeen_eight_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.two_thirteen_eight_four_forces_nongrowing",
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.one_six_fourteen_one_incoming_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.four_reverse_add_ten_thirteen_fourteen_eighteen_impossible",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.actual196_ten_thirteen_fourteen_eighteen_impossible"
    ]
  },
  "APPLICATION_STANDARD_IMPORTS": [],
  "APPLICATION_IMPORTED_MODULES": [
    "P196.Foundations.LychrelDigitSums"
  ],
  "APPLICATION_IMPORTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
    ]
  },
  "APPLICATION_FRESH_DEPENDENCIES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": [
      "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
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
    }
  ],
  "APPLICATION_SUPPORT_LITERALS": [
    {
      "name": "NongrowingFiveSixSeventeenEight",
      "full_literal": "def NongrowingFiveSixSeventeenEight (a : Nat → Nat) (K : Nat) : Prop :=\n  carry a K = 0 ∧\n  a 0 = 5 ∧\n  a 1 = 6 ∧\n  a 2 = 17 ∧\n  a 3 = 8 ∧\n  carry a 1 = 0 ∧\n  carry a 2 = 0 ∧\n  carry a 3 = 1 ∧\n  carry a 4 = 0 ∧\n  carry a (K-1) = 0 ∧\n  carry a (K-2) = 1 ∧\n  carry a (K-3) = 0 ∧\n  carry a (K-4) = 1",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
      ]
    },
    {
      "name": "NongrowingTwoThirteenEightFour",
      "full_literal": "def NongrowingTwoThirteenEightFour (a : Nat → Nat) (K : Nat) : Prop :=\n  carry a K = 0 ∧\n  a 0 = 2 ∧\n  a 1 = 13 ∧\n  a 2 = 8 ∧\n  a 3 = 4 ∧\n  carry a 1 = 0 ∧\n  carry a 2 = 1 ∧\n  carry a 3 = 0 ∧\n  carry a 4 = 0 ∧\n  carry a (K-1) = 1 ∧\n  carry a (K-2) = 0 ∧\n  carry a (K-3) = 0 ∧\n  carry a (K-4) = 0",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
      ]
    },
    {
      "name": "NongrowingOneSixFourteenOne",
      "full_literal": "def NongrowingOneSixFourteenOne (a : Nat → Nat) (K : Nat) : Prop :=\n  carry a K = 0 ∧\n  a 0 = 1 ∧\n  a 1 = 6 ∧\n  a 2 = 14 ∧\n  a 3 = 1 ∧\n  carry a 1 = 0 ∧\n  carry a 2 = 0 ∧\n  carry a 3 = 1 ∧\n  carry a 4 = 0 ∧\n  carry a (K-1) = 0 ∧\n  carry a (K-2) = 1 ∧\n  carry a (K-3) = 0 ∧\n  carry a (K-4) = 1",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion"
      ]
    }
  ],
  "APPLICATION_ACCEPTED_MODULES": [
    "P196.Foundations.LychrelDigitSums"
  ],
  "APPLICATION_ACCEPTED_KEYS": {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
  },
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
  "ORIGINAL239_LEDGER": {
    "bytes": 10148,
    "computed_git_blob": "f96ff5093e88ba8a05c919b83bb1702bd4e8c43c",
    "sha256": "58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3"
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
  "SOURCE_ASSEMBLY_INDEX": "802c8ce71843dc32766bcc299efa096d972a2906",
  "SOURCE_PEER_INDEX": "18e69b41697869c489cee263d7c9111d908a5546",
  "APPLICATION_FRESH_PRODUCT_PATHS": [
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c.hash"
  ],
  "APPLICATION_RETAINED_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash"
  ],
  "REGISTRY_BLOB": "764502f9d41f6621a22b6f146e16fc0d7b91c5ff"
}''')
globals().update(_DATA)
