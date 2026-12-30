{
  "schema": "p196.source-handoff.v1",
  "task": "Original low13 fifth7/sixth10: high/high seventh restriction and unconditional five-port refinement",
  "logical_root": "frontier_pending/phase13_seven_ten_high_high",
  "status": "SOURCE_ONLY_UNINVOKED",
  "source_subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenHighHighAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenHighHighAlgebra.lean",
      "git_blob": "679ec2aafdbecdacc01d492ee4e436c6466ea157",
      "bytes": 4815,
      "sha256": "c79343956d8041a5e482f5fdd1c274976bdfc1993bff919af70e217659efa32a",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms row15_scalar",
        "#print axioms source_certificate",
        "#print axioms early_certificate",
        "#print axioms remove_shifted_dead",
        "#print axioms source_bounds",
        "#print axioms nineteen_high",
        "#print axioms ports_refine"
      ]
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenHighHighActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenHighHighActual.lean",
      "git_blob": "64b736181dd21e4afa431e874cbb3c584def3325",
      "bytes": 22300,
      "sha256": "eef9ddf146b55c30e78f88f3daa53a1aa6ad29e9e4b14e1072d034192f63b0b0",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_high_high_profile",
        "#print axioms caps_low11_phase13_seven_ten_high_high_carry",
        "#print axioms caps_low11_phase13_seven_ten_high_high_seventh_values",
        "#print axioms caps_low11_phase13_seven_ten_refined_ports"
      ]
    }
  ],
  "complete_api": {
    "git_blob": "3e9a1751b49d9ba0d6767860f5058c794977813b",
    "bytes": 394746,
    "sha256": "54cd71c24c7827d3c6638128837aa1dd3aa44a20b81cb4e22d2922e8f02ff512"
  },
  "scope": {
    "git_blob": "beaee584249c99e5dd1092e933f95ccf5255496e",
    "bytes": 19371,
    "sha256": "ae649f37d322d3787b7584f1406976124a4f65965c89b603fe6463bd1f869cc5"
  },
  "static_review": {
    "git_blob": "bdb20f9de6253086550a94d491e56bdf7d753bcd",
    "bytes": 21889,
    "sha256": "70553794bcd6628a4d2b3bf9404e68dedb369f164eda85eef0e895b5b4c5c205"
  },
  "index": {
    "git_blob": "ded5652880432667121941abc8393d7194dcb295",
    "bytes": 7308,
    "sha256": "2c88bdb2c976cb61184f7fe60fc4dcca97a9dcda4aa80c4e45a8bece5de174d9"
  },
  "readme": {
    "git_blob": "822bebaa49747daac88c97b32677fd1a0b6a7d2f",
    "bytes": 2652,
    "sha256": "7d08504d15d3a6876d5a55fb4625a25d5ed3a5123f4adda2dec5476a44135200"
  },
  "source_owner": "/root/frontier_audit",
  "native_owner": "/root",
  "ordered_new_source_count": 2,
  "pending_parent_count": 5,
  "accepted_cone_count": 229,
  "this_complete_cone_count": 236,
  "combined_four_pair_count": 237,
  "ordered_audit_counts": [
    7,
    4
  ],
  "combined_four_pair_audits": 38,
  "original_caller": "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)\n    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])\n    (hfifth : (rows.getD (base+13) []).getD 4 0=7)\n    (hsixth : (rows.getD (base+13) []).getD 5 0=10)",
  "result": "The original six-port profile loses its H13cut6one/H15cut6one/H19cut5zero/Q21fourth7 tuple. In that high/high arm, source13seventh13/14, same shifted14 low-dead exclusion, and actual17sixth6..9 force H19cut5one and Q21fourth8/H21cut4one. Both prior histories and every fresh actual inlet are retained.",
  "unconditional_endpoint": "W20ScalarT240.Terminal13SevenTenHighHigh.caps_low11_phase13_seven_ten_refined_ports",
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
    },
    {
      "handoff": {
        "git_blob": "f41ba1147b609de67169255a908dad95302a9641",
        "bytes": 5408,
        "sha256": "c9ca185f3a8c64d21517ad8c8fe212e6172cb87270695dac0f5637ef4878ab45"
      },
      "index": {
        "git_blob": "80755a442f0743d88ff53e2ec84bbd7e8a9d247b",
        "bytes": 8013,
        "sha256": "6f27c46057e8ab16be2289a22f94b52500af348ab88060f08da25a084feb85a0"
      },
      "api": {
        "git_blob": "02af8fb3c48e6325a8698239627134fddd2d27c0",
        "bytes": 453382,
        "sha256": "77e487dbfc35c94213196ba435f2262abe144a2f3a98437857c0077bf8d135c6"
      },
      "imported_subject": "PURE only; Actual appears solely as an exact helper-copy reference"
    }
  ],
  "acceptance": "None; all new and pending parent subjects remain source-only in this snapshot.",
  "sources_or_tests_replayed": 0
}
