{
  "schema": "p196-older-zero-fifth-research-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "statement": "Under the unchanged parent contracts, L≥5, theta0 和 SAME E4=0 force F4+epsilon=10, lowF5=1 和 backF5=epsilon.",
  "cases": [
    {
      "epsilon": 0,
      "F_prefix": [
        6,
        9,
        3,
        1,
        10
      ],
      "lowF5": 1,
      "backF5": 0
    },
    {
      "epsilon": 1,
      "F_prefix": [
        6,
        9,
        7,
        11,
        9
      ],
      "lowF5": 1,
      "backF5": 1
    }
  ],
  "modules": [
    {
      "module": "P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw",
      "theorem": "twelve_eighteen_zero_fifth_inverse",
      "inputs": 12,
      "source": {
        "bytes": 3570,
        "computed_git_blob": "dcb0ac632e227f4412521a86945147bbf1a9e6f9",
        "sha256": "6739ece76f50040a7f5764e50982b4be31a0685cab530f0de75ac90dd34cda01",
        "git_blob": "dcb0ac632e227f4412521a86945147bbf1a9e6f9",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 1224,
        "computed_git_blob": "cb780ef52535171985b121385b1d0c51acae6221",
        "sha256": "03680ce76ff8764d1fa0265f953b1748734f2d8ae44ffe675353e908f26623fe",
        "git_blob": "cb780ef52535171985b121385b1d0c51acae6221",
        "readback": "EXACT"
      },
      "imports": [
        "P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw"
      ]
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000OlderZeroFifthActual",
      "theorem": "actual196_twelve_eighteen_zero_fifth_predecessors",
      "inputs": 13,
      "source": {
        "bytes": 4944,
        "computed_git_blob": "c0b5ef97b711f89f45e9b2216579bd61639bab01",
        "sha256": "070bbb203fc78e16e9c7fb67b32c139e10e906250504cc2e097a72212d06b34a",
        "git_blob": "c0b5ef97b711f89f45e9b2216579bd61639bab01",
        "readback": "EXACT"
      },
      "audit": {
        "bytes": 3465,
        "computed_git_blob": "f5c24ababa242c37dea4f2c9cf87b43f2194da85",
        "sha256": "44a127e7015b2a7b60a66511ffcee0997d37aabdd2245d9823d8d15ed8ded4b9",
        "git_blob": "f5c24ababa242c37dea4f2c9cf87b43f2194da85",
        "readback": "EXACT"
      },
      "imports": [
        "P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw",
        "P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenActual"
      ]
    }
  ],
  "dependencies": {
    "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "raw_parent_source": "74e95153a0c2c97f1d9fa957ee2dcf9b55a120b2",
    "raw_parent_audit": "a96f186910f57635813e4e1ddc948d305ce2ec59",
    "actual_parent_source": "46b000650770f73baa5ebc586811d84d3540c10d",
    "actual_parent_audit": "1c2fca02c03b9bac3d0a9945a586a3723fa6bf5a",
    "parent_peer": "d2c584f55f301d3cbe2b3369a60904fd7b9dae5b",
    "qualification": "Foundation previously accepted. Parent pair source-reviewed; no native acceptance claim here."
  },
  "proof_evidence": [
    "The parent gives flat F→E, lowF4=epsilon 和 backF4=1-theta. Theta0 fixes the actual reflected fourth carry1.",
    "Reuse DecimalZeroGap.next_zero_no_overflow 和 simultaneous_zero_carries at active index4. These existing theorems give both zero output digits 和 exchange the SAME carry boundaries: lowF5=1, backF5=epsilon.",
    "Reuse FoldedDecimal.column_equation to obtain F4+epsilon=10. The new private linear lemma uses epsilon≤1 和 retains both cases. No generic inverse is reproved or enumerated.",
    "The actual proof uses hOld.2.2, preserves the complete f/K/p/J witness before destructuring, 和 uses original hMapF at0..4 with K=L. No independently chosen carry bit or new actual input is introduced."
  ],
  "preservation": {
    "raw_full12_inputs": true,
    "raw_whole14_clause_parent": true,
    "actual_full13_inputs": true,
    "actual_whole_parent_characters": 1134,
    "actual_whole_witness_characters": 1093,
    "actual_witness_fields": 16
  },
  "coordination": {
    "root_approved": true,
    "owner": "incoming_review",
    "native_route_lane": "theta1 obstruction 和 older growing G→F correlations",
    "canonical_lane": "B15 R/C fifth-to-sixth tail",
    "pending_S12_consumer": {
      "packet": "577805486b028958125302f71d22bd5a6193a690",
      "source": "9315b822c3ec53af179a5742d78fd61ae0287787",
      "audit": "1674822e3406e94c1d47ae82defd3a88117fe503",
      "imported_here": false
    }
  },
  "incomplete_work": "Independent peer 和 compile/replay/full-audit gates remain pending. No source failure or Lean error has been observed because no Lean process was run.",
  "first": {
    "bytes": 8282,
    "computed_git_blob": "ea4374db61e355d5518e84aaaee281f6d54ba839",
    "sha256": "f90743b3c1c6b5bb7f7a61d33d1f738775ca116b4f0946e95763e35b1cb565b6",
    "git_blob": "ea4374db61e355d5518e84aaaee281f6d54ba839",
    "readback": "EXACT"
  },
  "native_invocations": 0,
  "lean_parser_invocations": 0,
  "enumeration_runs": 0,
  "branch_or_ref_mutations": 0
}
