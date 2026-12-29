{
  "schema": "P196.SOURCE_HANDOFF.v1",
  "logical_root": "semantic_pending/phase56_six_sixteen_sixteen_two_eight_closed",
  "status": "SOURCE_ONLY_UNINVOKED_OUTSIDE_FROZEN_NATIVE37",
  "index": {
    "git_blob": "a1f5e7555b90f0fd281ad4b1555ede2b903b242b",
    "bytes": 4954,
    "sha256": "553fb05293d64d0445971b46f5ac992b6ba268a6f668bf1268e6574b197c7f6b",
    "path": "semantic_pending/phase56_six_sixteen_sixteen_two_eight_closed/packet/INDEX.json",
    "remote_full_readback": true
  },
  "sources": [
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "path": "semantic_pending/phase56_six_sixteen_sixteen_two_eight_closed/source/P196/W20ScalarT240/Terminal56SixSixteenSixteenTwoEightClosedActual.lean",
      "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
      "bytes": 4346,
      "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01",
      "status": "SOURCE_ONLY_UNINVOKED_OUTSIDE_FROZEN_NATIVE37",
      "audits": [
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.joint_without_eight",
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.residual_values",
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_profile_excluded",
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_eight_excluded",
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_remaining_profile",
        "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_remaining_values"
      ]
    }
  ],
  "api": {
    "git_blob": "1866c63a18569a7cc3920c2d31c3401baf61fb72",
    "bytes": 6038883,
    "sha256": "fe6fc9258fe43efa0233527d690f46ee92c600bc78cbff63bd7aafc372edb203",
    "full_readback": true
  },
  "comparison": {
    "git_blob": "fb76a6aa637b1a4545b83feeb3e729dac94d85c3",
    "bytes": 1670072,
    "sha256": "5e25425170006c2d1617b1c25da74eeab0ef490b0db896d9fad11b460e5564aa",
    "full_readback": true
  },
  "scope": {
    "git_blob": "5028f81ed30f1fd9e997044cd7bf1156e0f3874b",
    "bytes": 5276,
    "sha256": "94f3ac584c3e438438162b525fea8bc9b259bd7a34d653ed14d5e1037a84d153",
    "full_readback": true
  },
  "public_theorem_contracts": [
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.joint_without_eight",
      "type": "theorem joint_without_eight (r a c z : Nat)\n    (prior : Terminal56SixSixteenSixteenTwoJoint.Joint r a c z)\n    (notEight : r≠8) : Residual r a c z",
      "type_pin": {
        "git_blob": "5c5502e44204e3ea6ea8d4d9ae098f3fc38e1377",
        "bytes": 149,
        "sha256": "4c4031b820133735546ed9f1fb4b94036735aac5a06b1de922776d1fc2ba9f30"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.residual_values",
      "type": "theorem residual_values (r a c z : Nat) (selected : Residual r a c z) :\n    (r=1 ∨ r=7) ∧ (z=6 ∨ z=7)",
      "type_pin": {
        "git_blob": "d3f7cd47f75ef61d89892f9d09ecf34c88ffd497",
        "bytes": 107,
        "sha256": "d600a9ce2a49a85698889083d47538fdf5a9ba961c2f05f4803cf6f7c1604c8c"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_profile_excluded",
      "type": "theorem caps_profile_excluded\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)\n    (p : Terminal56SixSixteenSixteenTwoEightSixtyNine.OriginalProfile width rows base) :\n    False",
      "type_pin": {
        "git_blob": "0d723e72d98cb8d63ab5ffa05915f2165f7331c0",
        "bytes": 256,
        "sha256": "8980f7ad79da385477849435a2d3f51eece17a201a728097527cf13adc909134"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_eight_excluded",
      "type": "theorem caps_phase56_six_sixteen_sixteen_two_eight_excluded\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)\n    (h56 : (Q rows base 56).take 3=[14,12,6])\n    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)\n    (hTwo : X rows base 55 6=2) (hEight : X rows base 61 5=8) : False",
      "type_pin": {
        "git_blob": "5a9325a9a0ffa3e74584daaf4b49cd8782e8dcb9",
        "bytes": 368,
        "sha256": "814499fb729c9bc9a84b2d55bc93304474a633ae0af32912035deba43fb1b233"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_remaining_profile",
      "type": "theorem caps_phase56_six_sixteen_sixteen_two_remaining_profile\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)\n    (h56 : (Q rows base 56).take 3=[14,12,6])\n    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)\n    (hTwo : X rows base 55 6=2) :\n    OriginalProfile width rows base",
      "type_pin": {
        "git_blob": "f72e541c18f920389dce1ed931d33c80797b9688",
        "bytes": 371,
        "sha256": "04070ddc2afabed056abe8db524dd334bcb27c0922d554db7845a79c86c8cead"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosedActual",
      "name": "W20ScalarT240.Terminal56SixSixteenSixteenTwoEightClosed.caps_phase56_six_sixteen_sixteen_two_remaining_values",
      "type": "theorem caps_phase56_six_sixteen_sixteen_two_remaining_values\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)\n    (h56 : (Q rows base 56).take 3=[14,12,6])\n    (h16 : X rows base 56 4=16) (hSixteen : X rows base 56 5=16)\n    (hTwo : X rows base 55 6=2) :\n    Residual (X rows base 61 5) (H rows base 61 6)\n      (H rows base 63 6) (X rows base 65 4) ∧\n      (X rows base 61 5=1 ∨ X rows base 61 5=7) ∧\n      (X rows base 65 4=6 ∨ X rows base 65 4=7)",
      "type_pin": {
        "git_blob": "9ae851feca317992c3e083dfed1c8e2a8df695b5",
        "bytes": 537,
        "sha256": "aee63181f5b2f0dd68a5561eada66f09b867f66aa0bb4e8eeae64431e2c4238e"
      },
      "source": {
        "git_blob": "825e13beb61c561b4f6d2fa2b25aa33ff9293f31",
        "bytes": 4346,
        "sha256": "7dd24d30a672030888f9dc3b4ef9cf73efbc0dc16bc6625babd31b66dc5a7c01"
      }
    }
  ],
  "caller": [
    {
      "theorem": "caps_phase56_six_sixteen_sixteen_two_eight_excluded",
      "hypotheses": [
        "original caps/base",
        "actual56.take3=[14,12,6]",
        "actual56 fifth16/sixth16",
        "actual55 seventh2",
        "actual61 sixth8"
      ],
      "conclusion": "False, through the same actual69 prefix and generic69 exclusion.",
      "no_extra_width_or_carry_premise": true
    },
    {
      "theorem": "caps_phase56_six_sixteen_sixteen_two_remaining_profile",
      "hypotheses": [
        "original caps/base",
        "actual56.take3=[14,12,6]",
        "actual56 fifth16/sixth16",
        "actual55 seventh2"
      ],
      "conclusion": "Full TwoJoint prior plus residual(r61,H61cut6,H63cut6,fifth65) in[(1,0,0,6),(1,0,1,7),(7,1,1,6)].",
      "no_extra_width_or_carry_premise": true
    }
  ],
  "carry_scope": [
    "The contradiction passes SixtyNine.OriginalProfile.q69 unchanged to the generic69 endpoint.",
    "This wrapper introduces no new65/69 carry.",
    "The residual retains complete TwoJoint history and its distinct actual61cut6/63cut6 witnesses.",
    "Only the two r61eight tuples are removed; r61one retains fifth65six/seven, and r61seven retains fifth65six.",
    "Generic69 retains distinct current-base and wrapped next-base rows."
  ],
  "mathematical_qualification": [
    "The SixtyNine producer returns exactly actual69.take5=[12,10,1,0,9] under the original local16/p55two/explicit61sixth8 hypotheses.",
    "Runtime's generic69 endpoint uses the same original caps/base and exact-prefix caller, with width5 internal; the wrapper supplies no extra carry or domain assumption.",
    "The explicit61sixth8 branch is source-only closed conditional on the pending dependency chain.",
    "The unchanged p55two caller obtains the full TwoJoint profile; its r61eight cases are removed structurally.",
    "Residual tuples are exactly(1,0,0,6),(1,0,1,7),(7,1,1,6) at(r61,H61cut6,H63cut6,fifth65), with all earlier history retained.",
    "No dependency on the later Seventh65, Tenth57, or held Eleventh53 refinements."
  ],
  "dependencies": [
    {
      "api": "cba37d8e3ba1172e483702f28459c2244d9f2f68",
      "index": "462121997e50b46dc69415c134ee78390d1bf09c",
      "actual": "d93749a1267e2bfaa5c2656fdcb9e111231a6b35",
      "status": "SOURCE_ONLY_UNINVOKED_OUTSIDE_FROZEN_NATIVE37",
      "retention": "Full original16 EightSixtyNine history and exact actual69.take5=[12,10,1,0,9]."
    },
    {
      "api": "65716b6696f5d84cec5cb8fcce390b31758df5b9",
      "index": "548cd3aa7afa20625bfffc9d1510fa1b7a48da7f",
      "pure": "140ef7d5e6af40c466575d2e6089e0627fbc4ce8",
      "actual": "7cfe480ae6f583f42635eac0c27bf8eb8f6b2a4c",
      "status": "SOURCE_ONLY_UNINVOKED_OUTSIDE_FROZEN_NATIVE37",
      "retention": "Full generic69/73 histories, eleven distinct actual carries; next-base row remains separate."
    },
    {
      "api": "885fccc0fa4fb5e7e9c75af4ce6a8bf55a0db3f7",
      "index": "c7ac8d25fe1f31193f14398a9e859dda91db77b3",
      "pure": "448be55d6032bf404de7f5273636a2689e085381",
      "actual": "6dbd2af54b4ff61ab4b9fefb5cfba6ecf64cf7eb",
      "status": "PENDING_FROZEN_NATIVE37_NO_OUTCOME_ADOPTED",
      "retention": "Full TwoJoint/TwoNineClosed/TwoSixth incoming and late witnesses."
    }
  ],
  "controls": {
    "lean": "4.19",
    "maxHeartbeats": 8000000,
    "maxRecDepth": 100000,
    "jobs": 1,
    "wall_seconds": 1200,
    "address_space_bytes": 6442450944,
    "no_author_native": true,
    "no_accepted_replay": true,
    "no_numerical_diagnostic": true
  },
  "verification": {
    "static_checks": 1638,
    "findings": 0,
    "counts": {
      "own": 8,
      "called": 1111,
      "whole": 155,
      "copied": 0,
      "prints": 6,
      "accepted_imports": 311
    },
    "remote_full_readback": true,
    "native": false,
    "numerical_query": false
  },
  "qualification": "Thin source-only composition and structural residual projection, outside frozen Native37. No new finite classifier, numerical query, native call, accepted replay, or raw object export. Generic69 and generic73 full closures remain pending; no whole P196 or OriginalN12 conclusion."
}
