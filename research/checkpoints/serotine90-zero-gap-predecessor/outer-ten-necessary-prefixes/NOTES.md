{
  "schema": "p196-actual-outer-ten-necessary-prefixes-notes-v1",
  "status": "COMPLETE_SOURCE_AUTHOR_24_PASS_INDEPENDENT_PEER_AND_NATIVE_PENDING",
  "source": {
    "git_blob": "0897aaa8c8b0ebebfdc68400856b01e532ce9f82",
    "utf8_bytes": 3696,
    "sha256": "5d9753a37f7c2d484d705c43a9d54566343acd2c38e9dd6142f52814925dab6e",
    "exact_readback": true
  },
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualOuterTenNecessaryPrefixes",
  "endpoint": "actual196_outer_ten_necessary_prefix_cases",
  "full_arguments": 10,
  "mathematical_statement": "For the SAME canonical digits d of orbit196(k), with k>=4, L>=4, paired outer coefficient10 and the stated choices at columns1,2,3, exactly the five listed triples remain as necessary alternatives. Under the additional result-side guard L>=5 and the triple5,0,9, paired column4 is nonzero.",
  "necessary_triples": [
    [
      5,
      0,
      9
    ],
    [
      5,
      9,
      9
    ],
    [
      14,
      0,
      9
    ],
    [
      14,
      0,
      18
    ],
    [
      14,
      9,
      9
    ]
  ],
  "proof_argument": [
    {
      "case": [
        5,
        0,
        18
      ],
      "reason": "The new four-incoming actual theorem applies directly at hk:4<=k, preserving d and L."
    },
    {
      "case": [
        5,
        9,
        18
      ],
      "reason": "The existing two-incoming actual theorem applies after deriving hk2:2<=k from hk."
    },
    {
      "case": [
        14,
        9,
        18
      ],
      "reason": "The existing one-incoming actual theorem applies after deriving hk1:1<=k from hk."
    },
    {
      "remaining": "The five other disjunction branches are returned in the requested order using ordinary Or/And constructors."
    },
    {
      "conditional_fifth": "Assuming column4=0 under width5 and prefix10,5,0,9 invokes the existing two-step105090 actual theorem. The contradiction proves the requested nonzero conclusion."
    }
  ],
  "exact_caller_preservation": {
    "names": [
      "k",
      "d",
      "L",
      "hk",
      "hd",
      "hL",
      "h0",
      "h1",
      "h2",
      "h3"
    ],
    "canonical_target": "Canonical (orbit 196 k) d L",
    "caller_minimum_width": 4,
    "caller_minimum_time": 4,
    "extra_age_premise": false,
    "extra_ancestor_premise": false,
    "stronger_width_premise": false,
    "result_side_fifth_guard": "5 ≤ L"
  },
  "reused_public_results": [
    {
      "source": "283af19b1ba86c026d60653ea7338b9a14a1f2cc",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapOuterTenFourteenNineEighteenNumeric.actual196_ten_fourteen_nine_eighteen_impossible",
      "full_type": "theorem actual196_ten_fourteen_nine_eighteen_impossible\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hk : 1 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 14)\n    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) : False"
    },
    {
      "source": "f3ffcd12f2ee68bd88bb64eb96cdd6c20bc2d5a6",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming.actual196_ten_five_nine_eighteen_impossible",
      "full_type": "theorem actual196_ten_five_nine_eighteen_impossible\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)\n    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) :\n    False"
    },
    {
      "source": "da81bfe3a0f3da19ba5e3c6ec7bf92eca7ca900f",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapFiveColumnIncomingNumeric.actual196_ten_five_zero_nine_zero_impossible",
      "full_type": "theorem actual196_ten_five_zero_nine_zero_impossible\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 5 ≤ L)\n    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)\n    (h2 : columnSum d L 2 = 0) (h3 : columnSum d L 3 = 9)\n    (h4 : columnSum d L 4 = 0) : False"
    },
    {
      "source": "9f87614632bc8d92eb42c34ba2ae7f8ddbfca8bb",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveZeroEighteenFourIncoming.actual196_ten_five_zero_eighteen_impossible",
      "full_type": "theorem actual196_ten_five_zero_eighteen_impossible\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hk : 4 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)\n    (h0 : columnSum d L 0 = 10)\n    (h1 : columnSum d L 1 = 5)\n    (h2 : columnSum d L 2 = 0)\n    (h3 : columnSum d L 3 = 18) : False"
    }
  ],
  "dependency_scope": {
    "direct_imports": 4,
    "recursive_project_dependencies": 10,
    "Foundation": 1,
    "original202_sources": 7,
    "pending105018_sources": 2,
    "large_third_growth_cone_included": false,
    "object_or_key_authentication_invented": false,
    "attribution": "The original202 native status is reported by root. No original object, provider log or archive was acquired for this composition."
  },
  "source_review": {
    "static_checks": 24,
    "mechanical": {
      "git_blob": "761c4bbe5a665da824737bfdbcf71e63740b5117",
      "utf8_bytes": 5825,
      "sha256": "934d6fb560203843e222e6215bfd86cb927cab7b1be68b61e9170d44731d2f32",
      "exact_readback": true
    },
    "verifier": {
      "git_blob": "21ff60c18bfeb846d37a10fad303c221ec6e8cf5",
      "utf8_bytes": 6303,
      "sha256": "afe6e169d4e34b8cd7e143f83bad3fa060a722376bb7bb6a91eb44f8ee36448f",
      "exact_readback": true
    },
    "exact_input": {
      "git_blob": "1ed7e03dbfcdbd2ad51031131eee8f0d4f623cb0",
      "utf8_bytes": 101273,
      "sha256": "e62ec77368e097803f78d0e0964246997ce6b78defecb1e79040c08f2e042b76",
      "exact_readback": true
    },
    "full_four_file_creation_inverse": {
      "git_blob": "f092d5a52971e1f0aaf9da4386f2f7286bbbea2a",
      "utf8_bytes": 45445,
      "sha256": "b1df76f23de24a1f013fa0f10b4b36766d4e04d53354e2d13b26bd39daadc8b6",
      "exact_readback": true
    },
    "proof_branches_checked": "Five retained Or-constructor positions, three exact false branches, and one guarded fifth-column contradiction.",
    "native_Lean_execution": false,
    "new_arithmetic_or_graph_census": false,
    "existing_theorem_proofs_reconstructed": false
  },
  "formalization_limits": [
    "The composition is complete ordinary Lean source but has not been compiled or kernel replayed.",
    "The new105018 source dependencies remain native pending.",
    "The five alternatives are necessary restrictions under the supplied prefix cover; no occurrence, realization, unrestricted orbit cover or P196 resolution is asserted."
  ],
  "coordination": {
    "issue": 505,
    "root_announcement": 8837,
    "ownership": "strip_states_review is the sole composition author; root/CG supply the independent peer."
  },
  "existing_sources_changed": 0,
  "native_actions": 0,
  "provider_actions": 0,
  "ref_actions": 0
}
