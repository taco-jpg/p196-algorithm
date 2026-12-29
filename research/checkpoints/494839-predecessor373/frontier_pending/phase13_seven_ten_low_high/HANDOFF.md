{
  "schema": "p196.source-handoff.v1",
  "task": "Original low13 fifth7/sixth10, conditional H13cut6zero/H15cut6one seventh profile",
  "logical_root": "frontier_pending/phase13_seven_ten_low_high",
  "status": "SOURCE_ONLY_UNINVOKED",
  "source_subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenLowHighAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenLowHighAlgebra.lean",
      "git_blob": "cb823759dde4b030b4bce638de25d86a578854a5",
      "bytes": 5415,
      "sha256": "f08a557668ea5e043a84448a689ea18a302e3dc758fd82fb50b09073c1ea7d83",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms early_certificate",
        "#print axioms early_small",
        "#print axioms source_when_five",
        "#print axioms eighth_reduced_ports",
        "#print axioms late_certificate"
      ]
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenLowHighActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenLowHighActual.lean",
      "git_blob": "0cb90b067eebeaf055d6eda373819a4be8300c2c",
      "bytes": 29334,
      "sha256": "fc2fb3e0cc2afca42402a33bf5c2fe414edee2ade26f68300823ac6c4ed7271e",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_low_high_profile",
        "#print axioms caps_low11_phase13_seven_ten_low_high_ports",
        "#print axioms caps_low11_phase13_seven_ten_low_high_fifth_values"
      ]
    }
  ],
  "complete_api": {
    "git_blob": "02af8fb3c48e6325a8698239627134fddd2d27c0",
    "bytes": 453382,
    "sha256": "77e487dbfc35c94213196ba435f2262abe144a2f3a98437857c0077bf8d135c6"
  },
  "scope": {
    "git_blob": "830228df1a0b9c1e4c8a22b9d0adfae7ff47a74e",
    "bytes": 18324,
    "sha256": "659351805e29c58279b1bf10f1f2ee2b822f59dbdfff49800e53097746fa06c6"
  },
  "static_review": {
    "git_blob": "804bd45e566dd44e951ecee400797d838a50e71c",
    "bytes": 26617,
    "sha256": "6d365d80e5687662d6a6eb0f6639ebbb15160246e1d141919a38e899e54db87b"
  },
  "index": {
    "git_blob": "80755a442f0743d88ff53e2ec84bbd7e8a9d247b",
    "bytes": 8013,
    "sha256": "6f27c46057e8ab16be2289a22f94b52500af348ab88060f08da25a084feb85a0"
  },
  "readme": {
    "git_blob": "60d93305a36d5663218bd0aa06708257e36bd61e",
    "bytes": 2797,
    "sha256": "cf40edba2e391860bb50d4468fe8f99ae724491323791fcc7c190359312fa5fa"
  },
  "source_owner": "/root/frontier_audit",
  "native_owner": "/root",
  "ordered_new_source_count": 2,
  "pending_parent_count": 4,
  "accepted_cone_count": 229,
  "combined_pending_cone_count": 235,
  "ordered_audit_counts": [
    5,
    3
  ],
  "combined_pending_audits": 27,
  "original_caller": "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)\n    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])\n    (hfifth : (rows.getD (base+13) []).getD 4 0=7)\n    (hsixth : (rows.getD (base+13) []).getD 5 0=10)",
  "conditional_arm": "SAME actual H13cut6=0 and H15cut6=1; original-only ports theorem returns the explicit implication.",
  "result": "Source13 seventh/cut7 is8/1 or9/0 with full new SourceCases; Q17sixth5/H17cut6zero; Q21fifth=9+H19cut6, H21cut5+H19cut6=1, H23cut5zero,H24cut5one. Full old/new actual histories and carries retained.",
  "pending_parent_packets": [
    {
      "handoff": {
        "git_blob": "4e137967dfc7ad17dc77be4d33747f4170d960be",
        "bytes": 3837,
        "sha256": "a2dfea77246791cc179cd55075b51fc918f7645a32724bfd709aeeb9f3273ad8"
      },
      "index": {
        "git_blob": "92873a76ceee3850108b68a6c0da65d86c07fe49",
        "bytes": 8943,
        "sha256": "a752425f7f0c26fee71ccd7102f5645fd5c1df665e3008cddc5b3e77b40b0eb3"
      },
      "api": {
        "git_blob": "4ca0a158d59f88aa538c829625b123350a305cdb",
        "bytes": 388963,
        "sha256": "6f5e4c9d46c772bc7d9cf095b690b8fc3715a1654e40473e1e5431ff6e5346f1"
      }
    },
    {
      "handoff": {
        "git_blob": "a35d841dd30a3fb80b27aad6ed252357fc23d2b4",
        "bytes": 3456,
        "sha256": "3130c2d01d12c12e5aa8cb3317b9c55291c2c9ecf868af6d3b1acd1d9c93e517"
      },
      "index": {
        "git_blob": "ddacc941e7e0562cc4fae46e4d3db35d342f82b8",
        "bytes": 5307,
        "sha256": "0d9419b7da72d99d0d278f105776236da779e04f7475258637ad63513b250fe7"
      },
      "api": {
        "git_blob": "3a0d8e4c7a42f0e6a4bac8e263ff63bae8b4cd34",
        "bytes": 214857,
        "sha256": "4cca0766fa6f4f891f95de7056dc3fb733f07ec9203149a56bce347548aae8e5"
      }
    }
  ],
  "independent_hand_check": {
    "agent": "/root/semantic_review",
    "scope": "Local source inverse and actual shifted14/cut7 ports only; later TailSelected join not reviewed.",
    "result": "No concrete defect",
    "text": "With SAME (y+A)/10=0 and y>=5, y<=9. For y<=8, V=2*y-8+A<=9; quotient-one fixes y8/A1/V9/C1. For y9,A0, U9 and V9+B give exactly the two B cases. B1/C1 has low14cut7zero, high14cut7one, previous highDigit index6zero, target15cut7one; shifted14 removes it. T17sixth4/5 remains.",
    "no_query_or_native": true
  },
  "acceptance": "None; two current subjects and all four exact parent subjects remain uninvoked in this snapshot.",
  "sources_or_tests_replayed": 0
}
