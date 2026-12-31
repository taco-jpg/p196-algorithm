"""Read-only intake of four completed source/API reviews. No review script, Lean,
checker, native controller, provider build, replay, or restoration is executed.
Frozen source plans remain literal; current parent acceptance belongs to the
separate provider-authority adapter.
"""
import json
import re
from pathlib import PurePosixPath

SPECS = json.loads(r'''[
  {
    "short": "59514selected",
    "module": "P196.Direct196Overflow.BFiveNineFiveFourteenSelectedReturn",
    "pins": {
      "map": {
        "bytes": 3543,
        "sha256": "433a5a360f96b925955bb7f534be90bd3514dd7231a1b7cad416f3001e406058",
        "git_blob": "77c08ddb3f99d45e9183e9d32c25c18199a7fa9f"
      },
      "report": {
        "bytes": 9199,
        "sha256": "9730958cca2d78364c54b79c5a166290fa1c675ec78d8f2e6af016a47aca32ea",
        "git_blob": "cb545cc35fb679c9ba65008b137eb7448b4b88dc"
      },
      "source": {
        "bytes": 6724,
        "sha256": "a304a7ca2d9922c56927be5c300bf2ebacea240cd962a70df1d8b80bfa0c126a",
        "git_blob": "27f777cc26d2bf72ba828ab3bb679113d2a327f4"
      },
      "audit": {
        "bytes": 3279,
        "sha256": "95be17b268d478917b58128d01a9b126e840b6d7d479f43c2c469fd067febe60",
        "git_blob": "75b7059b87b4954eee67459138b05eacf13669b6"
      },
      "plan": {
        "bytes": 192218,
        "sha256": "322aca4ff8978239777b247561e2f6e278a70b9b041c0cb320a556ba22e500da",
        "git_blob": "afc3238ad9b206df24270cc572fa21d4c540fa67"
      }
    },
    "peer_files": [
      "review.json",
      "checks.json",
      "assessments.json",
      "review_contracts.json",
      "review_inputs.json",
      "check_review.js",
      "README.md"
    ],
    "report_file": "review.json",
    "map_schema": "p196.independent-selected-source-review.transport.v1",
    "report_schema": "p196.independent-selected-source-review.v1",
    "status": "PASS_SOURCE_API_MATHEMATICS_REVIEW_PENDING_ROOT_NATIVE",
    "plan_status": "SOURCE_ONLY_UNCOMPILED_PENDING_59514",
    "full": 3,
    "predicates": 1,
    "accepted_count": 124,
    "pending_count": 1,
    "node_count": 126,
    "contract": {
      "module": "P196.Direct196Overflow.BFiveNineFiveFourteenSelectedReturn",
      "headers": {
        "actual_two_nine_twelve_sixteen_impossible": "\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[2,9,12,16]) : False",
        "refine_five_nine_five_fourteen_history": "\n    (t n : Nat) (d : Nat → Nat)\n    (history : FiveNineFiveFourteenEarlierAt t n d) :\n    FiveNineFiveFourteenSelectedAt t n d",
        "previous_five_nine_five_fourteen_selected": "\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) :\n    FiveNineFiveFourteenSelectedAt t n d"
      },
      "predicates": {
        "FiveNineFiveFourteenSelectedAt": "  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,14] ∧\n  7≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),\n    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧\n    7≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧\n    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧\n    carry (columnSum r R) R=0 ∧ a<2 ∧\n    wordPrefix (columnSum r R) 4=[2,9+5*a,12,16-10*a] ∧\n    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧\n    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=1 ∧\n    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-a ∧\n    carry (columnSum r R) 4=1-a ∧ carry (columnSum r R) (R-4)=1 ∧\n    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧\n    actualState R (columnSum r R) 2=⟨0,a,1,-1,true⟩ ∧\n    actualState R (columnSum r R) 3=⟨0,1,1-a,-1,true⟩ ∧\n    actualState R (columnSum r R) 4=⟨0,1-a,1,-1,true⟩ ∧\n    NoOverflow [5,9,5,14] (wordPrefix (columnSum r R) 4) 0 0) ∧ a=1"
      }
    },
    "endpoints": [
      "Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.actual_two_nine_twelve_sixteen_impossible",
      "Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.refine_five_nine_five_fourteen_history",
      "Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.previous_five_nine_five_fourteen_selected",
      "Direct196Overflow.BFiveNineFiveFourteenSelectedReturn.FiveNineFiveFourteenSelectedAt"
    ],
    "roles": {
      "reviewer": "issue_frontier",
      "source_author": "Root"
    },
    "source_packet": null,
    "check_count": 373,
    "assessment_count": 20,
    "map_assertions": [
      [
        "source_author",
        "Root"
      ],
      [
        "reviewer",
        "issue_frontier"
      ],
      [
        "passed",
        373
      ],
      [
        "failed",
        0
      ],
      [
        "assessment_count",
        20
      ],
      [
        "unresolved_findings",
        0
      ],
      [
        "provider_count",
        124
      ],
      [
        "pending_at_freeze_provider_count",
        1
      ],
      [
        "graph_count",
        126
      ],
      [
        "full_theorem_assertions",
        3
      ],
      [
        "definition_signatures",
        1
      ],
      [
        "definition_body_assertions",
        1
      ],
      [
        "axiom_print_endpoints",
        4
      ],
      [
        "reviewer_participation_disclosed",
        true
      ],
      [
        "native_actions",
        0
      ],
      [
        "candidate_edits",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ],
      [
        "original_transition_queries",
        0
      ],
      [
        "source_status",
        "Frozen source-only labels retained; this review is not a native receipt."
      ]
    ],
    "report_assertions": [
      [
        "reviewer",
        "issue_frontier"
      ],
      [
        "source_author",
        "Root"
      ],
      [
        "independence_disclosure",
        "Reviewer authored reused BTenEighteenZeroNineReturn utilities 和 the separate1018119 source; previously reviewed6263/110111. Root authored the current selected module. This is an independent review of that new module, with prior supplier participation disclosed."
      ],
      [
        "native_actions",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ],
      [
        "source_changes",
        0
      ],
      [
        "audit_changes",
        0
      ],
      [
        "kernel_checker_actions",
        0
      ],
      [
        "transition_queries",
        0
      ]
    ]
  },
  {
    "short": "1018119",
    "module": "P196.Direct196Overflow.BTenEighteenElevenNineReturn",
    "pins": {
      "map": {
        "bytes": 1549,
        "sha256": "8d2455d02170d436fcfc74bdf1505ccd62c7b192001e062eed1107f0cd5e6852",
        "git_blob": "70612f26643b48a44022a93a79cd54b1469ded74"
      },
      "report": {
        "bytes": 23218,
        "sha256": "0d5866f7248930cb2bfd0b9d90767470280aad86ccf862f22a6e15a3b31a32f7",
        "git_blob": "3d1ca4e77dd3ad060fbe0411378d110842382f5a"
      },
      "source": {
        "bytes": 6692,
        "sha256": "561ff067e19796bb80bb7da90934b9b6a4f66080f4563bdf6ce3508963d01ff2",
        "git_blob": "b1e13f72bda4e9191874ae26100a989f54c6678c"
      },
      "audit": {
        "bytes": 2326,
        "sha256": "5e2516da223d36aeea6670c32492cc1d1ea31e06c3fd8c09a0947811f380c583",
        "git_blob": "6710339e56f03a3268585f709789b872cc89ff08"
      },
      "plan": {
        "bytes": 190170,
        "sha256": "0e302f83953d4425014687032f53e60348b092eaaef5512a964176a337d8e273",
        "git_blob": "f122685048b1197f1b3c75e0335baf4870a8c1d1"
      }
    },
    "peer_files": [
      "README.md",
      "check_peer.py",
      "peer_inputs.json",
      "peer_report.json"
    ],
    "report_file": "peer_report.json",
    "map_schema": "p196.1018119.distinct-peer-publication.v1",
    "report_schema": "p196.1018119.distinct-peer.v1",
    "status": "SOURCE_API_PASS_NATIVE_PENDING",
    "plan_status": "SOURCE_ONLY_UNCOMPILED",
    "full": 1,
    "predicates": 1,
    "accepted_count": 124,
    "pending_count": 0,
    "node_count": 125,
    "contract": {
      "module": "P196.Direct196Overflow.BTenEighteenElevenNineReturn",
      "headers": {
        "previous_ten_eighteen_eleven_nine": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[10,18,11,9]) :\n    TenEighteenElevenNineEarlierAt t n d"
      },
      "predicates": {
        "TenEighteenElevenNineEarlierAt": "  Canonical (orbit 196 t) d n ∧\n  wordPrefix (columnSum d n) 4=[10,18,11,9] ∧\n  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a : Nat),\n    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧\n    R=n ∧ 8≤R ∧ 3≤t-1 ∧ a<2 ∧\n    nextWidth (columnSum r R) R=n ∧\n    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧\n    carry (columnSum r R) R=0 ∧\n    NoOverflow [10,18,11,9] (wordPrefix (columnSum r R) 4) 0 0 ∧\n    wordPrefix (columnSum r R) 4=[5,9,5,9+5*a] ∧\n    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧\n    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧\n    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=1 ∧\n    carry (columnSum r R) 4=a ∧ carry (columnSum r R) (R-4)=1 ∧\n    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 3=⟨0,0,1,-1,true⟩ ∧\n    actualState R (columnSum r R) 4=⟨0,a,1,-1,true⟩ ∧\n    (a=0 → 9≤R)"
      }
    },
    "endpoints": [
      "Direct196Overflow.BTenEighteenElevenNineReturn.previous_ten_eighteen_eleven_nine",
      "Direct196Overflow.BTenEighteenElevenNineReturn.TenEighteenElevenNineEarlierAt"
    ],
    "roles": {
      "reviewer": "root",
      "source_author": "issue_frontier"
    },
    "source_packet": null,
    "check_count": 51,
    "assessment_count": 15,
    "map_assertions": [
      [
        "reviewer",
        "root"
      ],
      [
        "source_author",
        "issue_frontier"
      ],
      [
        "outline_contributor",
        "root"
      ],
      [
        "passed",
        51
      ],
      [
        "failed",
        0
      ],
      [
        "assessments",
        15
      ],
      [
        "native_actions",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ]
    ],
    "report_assertions": [
      [
        "reviewer",
        "root"
      ],
      [
        "source_author",
        "issue_frontier"
      ],
      [
        "outline_contributor",
        "root"
      ],
      [
        "native_actions",
        0
      ],
      [
        "accepted_supplier_rebuilds",
        0
      ],
      [
        "accepted_supplier_replays",
        0
      ]
    ]
  },
  {
    "short": "6263",
    "module": "P196.Direct196Overflow.BSixTwoSixThreeObstruction",
    "pins": {
      "map": {
        "bytes": 4069,
        "sha256": "a8938c3f6e9596e379ffd64a4213d23a83c6d86de4aced9819f7886e2a7c9df6",
        "git_blob": "a83b45e73cae5cc1daac15a072e152e52c8d27af"
      },
      "report": {
        "bytes": 7143,
        "sha256": "a7e4541732b17482516246895f851beb5882404bd09d372a2122169b702f48ef",
        "git_blob": "3c6463cc77d8566b60016f90c046be224477911d"
      },
      "source": {
        "bytes": 8080,
        "sha256": "2c3b54abaeea5e97872d4b3789f089e3f82ac51cc3deb33633fd46ec57c8d10f",
        "git_blob": "a361becbaab65affb9eac7b483f1287bb3507254"
      },
      "audit": {
        "bytes": 1813,
        "sha256": "018ad9285cfb4bdbc92194cdfb15f8306594c4eba3d6d8dfca26ccb71759021e",
        "git_blob": "6928ea96ace3bd735bc8bb7e9db8222b36bdb0c6"
      },
      "plan": {
        "bytes": 191247,
        "sha256": "61c44721a1e7b587ed4c35f94a74b29cd1f808ec004aa81a5dc5c23d302fd048",
        "git_blob": "410c3399b5d029350393251cb0514588d0bb259a"
      }
    },
    "peer_files": [
      "README.md",
      "review.json",
      "checks.json",
      "mathematical_assessments.json",
      "check_review.js",
      "review_inputs.json",
      "supplier_contracts.json"
    ],
    "report_file": "review.json",
    "map_schema": "p196.6263.independent-review.transport.v1",
    "report_schema": "p196.6263.independent-source-review.v1",
    "status": "PASS_SOURCE_REVIEW_PENDING_621_TERMINAL_AND_TARGET_NATIVE",
    "plan_status": "SOURCE_ONLY_UNCOMPILED_PENDING_621",
    "full": 3,
    "predicates": 0,
    "accepted_count": 124,
    "pending_count": 1,
    "node_count": 126,
    "contract": {
      "module": "P196.Direct196Overflow.BSixTwoSixThreeObstruction",
      "headers": {
        "actual_one_ten_eleven_zero_impossible": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[1,10,11,0]) : False",
        "actual_three_one_three_one_impossible": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[3,1,3,1]) : False",
        "actual_six_two_six_three_impossible": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[6,2,6,3]) : False"
      },
      "predicates": {}
    },
    "endpoints": [
      "Direct196Overflow.BSixTwoSixThreeObstruction.actual_one_ten_eleven_zero_impossible",
      "Direct196Overflow.BSixTwoSixThreeObstruction.actual_three_one_three_one_impossible",
      "Direct196Overflow.BSixTwoSixThreeObstruction.actual_six_two_six_three_impossible"
    ],
    "roles": {
      "reviewer": "issue_frontier",
      "source_author": "Root"
    },
    "source_packet": {
      "bytes": 2449,
      "sha256": "7a0e59adf2d923b9d6c033766803bfd771dc411fef2a365623c545776e33762d",
      "git_blob": "431f1e87ebd1eab71f435be6eb494cb96cdb3516"
    },
    "check_count": 352,
    "assessment_count": 20,
    "map_assertions": [
      [
        "candidate_author",
        "Root"
      ],
      [
        "reviewer",
        "issue_frontier"
      ],
      [
        "passed",
        352
      ],
      [
        "failed",
        0
      ],
      [
        "assessment_count",
        20
      ],
      [
        "unresolved_findings",
        0
      ],
      [
        "full_theorem_assertions",
        3
      ],
      [
        "definition_signatures",
        0
      ],
      [
        "definition_body_assertions",
        0
      ],
      [
        "provider_count",
        124
      ],
      [
        "pending_provider_count",
        1
      ],
      [
        "graph_count",
        126
      ],
      [
        "role_disclosure",
        "Reviewer authored the accepted BTenEighteenZeroNineReturn donor earlier. Reviewer did not author this Root 6263 candidate or its audit. The inherited independent supplier review is retained; no new proof or novelty credit is assigned to accepted helpers."
      ],
      [
        "native_actions",
        0
      ],
      [
        "candidate_edits",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ],
      [
        "prior_checker_reexecutions",
        0
      ]
    ],
    "report_assertions": [
      [
        "reviewer",
        "issue_frontier"
      ],
      [
        "candidate_author",
        "Root"
      ],
      [
        "role_disclosure",
        "Reviewer authored the accepted BTenEighteenZeroNineReturn donor earlier. Reviewer did not author this Root 6263 candidate or its audit. The inherited independent supplier review is retained; no new proof or novelty credit is assigned to accepted helpers."
      ],
      [
        "operation_counts",
        {
          "native_actions": 0,
          "accepted_provider_rebuilds": 0,
          "accepted_provider_replays": 0,
          "original_transition_queries": 0,
          "object_bytes_read": 0,
          "candidate_edits": 0,
          "host_probes": 0,
          "host_writes": 0
        }
      ],
      [
        "pending_parent",
        {
          "module": "P196.Direct196Overflow.BSixTwoOneObstruction",
          "source": {
            "bytes": 11058,
            "sha256": "3c7a346cd381e614290371b35cc5771240a5eb9c9f096697306e5b936bf6661c",
            "git_blob": "c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d"
          },
          "audit": {
            "bytes": 1510,
            "sha256": "c786e0af7f1ab187b6950d8f63a67a56fc1493246b870806920f00b1e1a0f394",
            "git_blob": "5c31c07e1630108a2e4803d7d5d40156b11f2a0d"
          },
          "freeze_status": "SOURCE_ONLY_UNCOMPILED_PENDING_621",
          "latest_terminal_status": "UNKNOWN after Root's interrupted original invocation; no acceptance inferred"
        }
      ]
    ]
  },
  {
    "short": "6267",
    "module": "P196.Direct196Overflow.BSixTwoSixSevenReturn",
    "pins": {
      "map": {
        "bytes": 7085,
        "sha256": "a70387356868536bfde812482d7e94c1d3e2c854377f4ba46f617cdf9884ac3f",
        "git_blob": "c66275c58a8a18dccc0c2e46472710091a4546e8"
      },
      "report": {
        "bytes": 106579,
        "sha256": "baa21c3f43572151388ad2857784e80d3e07975288fe97ad5f7c816962374c2a",
        "git_blob": "27744d2c9dd35261e9623f33b1acb0d83c17a19c"
      },
      "source": {
        "bytes": 9901,
        "sha256": "8dfeb10229390b53f548c3e850991de2e79a1c5669ca363f8f9274490edadf34",
        "git_blob": "c02311d9994726381a582e16c8d1807336a109b9"
      },
      "audit": {
        "bytes": 4217,
        "sha256": "f4d48f54f66a174f505cea2a1ad4bf74d32a9efda128309df31e25e1f85ceaa8",
        "git_blob": "557e15b568f8868377367f52d06275210470df3b"
      },
      "plan": {
        "bytes": 193947,
        "sha256": "ea773f430fbbb8a6fc4b46f064a8d467db6d33e803dfbb8c13b45a91017fd23d",
        "git_blob": "169f5c4b7e5770ace2774954fda9c388f2736a9e"
      }
    },
    "peer_files": [
      "review.json",
      "review.mjs",
      "source.lean.txt",
      "full3.audit.lean.txt",
      "dependency_plan.json",
      "source_packet.json",
      "public_contracts.json",
      "author_prepare_packet.py",
      "author_README.md",
      "references/BTenEighteenZeroNineReturn.lean.txt",
      "references/BSixTwoOneObstruction.original.lean.txt",
      "references/BSixTwoOneObstruction.selected.lean.txt",
      "references/BSixTwoOneObstruction.full4.audit.lean.txt",
      "references/621_repair.json",
      "references/BOneTenElevenOneReturn.lean.txt",
      "references/110111_dependency_plan.json",
      "integrity.mjs"
    ],
    "report_file": "review.json",
    "map_schema": "p196.6267.independent-whole-source-api-peer-map.v1",
    "report_schema": "p196.6267.whole-source-api-peer.v1",
    "status": "SOURCE_API_PASS_NATIVE_PENDING",
    "plan_status": "SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_110111",
    "full": 3,
    "predicates": 2,
    "accepted_count": 124,
    "pending_count": 2,
    "node_count": 127,
    "contract": {
      "module": "P196.Direct196Overflow.BSixTwoSixSevenReturn",
      "headers": {
        "previous_three_one_three_three": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[3,1,3,3]) :\n    ThreeOneThreeThreeEarlierAt t n d",
        "previous_six_two_six_seven": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) :\n    SixTwoSixSevenEarlierAt t n d",
        "actual_six_two_six_seven_width": "\n    (t n : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[6,2,6,7]) : 10≤n"
      },
      "predicates": {
        "ThreeOneThreeThreeEarlierAt": "  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[3,1,3,3] ∧\n  10≤n ∧ 5≤t ∧ ∃ (r : Nat → Nat) (R : Nat),\n    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧\n    10≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧\n    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧\n    carry (columnSum r R) R=0 ∧\n    wordPrefix (columnSum r R) 4=[1,10,11,1] ∧\n    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧\n    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧\n    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧\n    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=0 ∧\n    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧\n    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧\n    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 4=⟨0,0,0,-1,true⟩ ∧\n    NoOverflow [3,1,3,3] (wordPrefix (columnSum r R) 4) 0 0 ∧\n    OneTenElevenOneEarlierAt (t-1) R r",
        "SixTwoSixSevenEarlierAt": "  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[6,2,6,7] ∧\n  10≤n ∧ 6≤t ∧ ∃ (r : Nat → Nat) (R : Nat),\n    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧\n    10≤R ∧ 5≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧\n    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧\n    carry (columnSum r R) R=0 ∧\n    wordPrefix (columnSum r R) 4=[3,1,3,3] ∧\n    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧\n    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧\n    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧\n    carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧\n    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧\n    actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ ∧\n    NoOverflow [6,2,6,7] (wordPrefix (columnSum r R) 4) 0 0 ∧\n    ThreeOneThreeThreeEarlierAt (t-1) R r"
      }
    },
    "endpoints": [
      "Direct196Overflow.BSixTwoSixSevenReturn.previous_three_one_three_three",
      "Direct196Overflow.BSixTwoSixSevenReturn.previous_six_two_six_seven",
      "Direct196Overflow.BSixTwoSixSevenReturn.actual_six_two_six_seven_width",
      "Direct196Overflow.BSixTwoSixSevenReturn.ThreeOneThreeThreeEarlierAt",
      "Direct196Overflow.BSixTwoSixSevenReturn.SixTwoSixSevenEarlierAt"
    ],
    "roles": {
      "reviewer": "/root/lean_environment/retained169_scope_check",
      "source_author": "/root"
    },
    "source_packet": {
      "bytes": 2596,
      "sha256": "6ea9e8c01c1e55159d71ee306bdfb38a510c59d319fe776813ef70d71d1defd5",
      "git_blob": "c6f289554d3c083e4a8fbc6eb71d837cd8af715e"
    },
    "check_count": 560,
    "assessment_count": 24,
    "map_assertions": [
      [
        "source_author",
        "/root"
      ],
      [
        "audit_author",
        "/root"
      ],
      [
        "reviewer",
        "/root/lean_environment/retained169_scope_check"
      ],
      [
        "check_count",
        560
      ],
      [
        "failure_count",
        0
      ],
      [
        "assessment_count",
        24
      ],
      [
        "full_theorem_assertions",
        3
      ],
      [
        "definition_signatures",
        2
      ],
      [
        "definition_body_assertions",
        2
      ],
      [
        "axiom_endpoints",
        5
      ],
      [
        "provider_count",
        126
      ],
      [
        "node_count",
        127
      ],
      [
        "accepted_providers",
        124
      ],
      [
        "pending_providers",
        2
      ],
      [
        "native_actions",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ],
      [
        "source_edits",
        0
      ],
      [
        "qualification",
        "Complete unchanged source and full audit reviewed. Whole check arrays are preserved. The frozen621 repair and110111 providers remain unaccepted here; no native or accepted-proof replay occurred. The result preserves6267 as a return, not an exclusion."
      ]
    ],
    "report_assertions": [
      [
        "reviewer",
        "/root/lean_environment/retained169_scope_check"
      ],
      [
        "source_author",
        "/root"
      ],
      [
        "audit_author",
        "/root"
      ],
      [
        "qualification",
        "Whole candidate source/audit/API review plus metadata and finite scalar consistency only. The pending621 and110111 modules have no accepted object inferred here. This result is a return/history construction, not a6267 exclusion."
      ],
      [
        "native_actions",
        0
      ],
      [
        "accepted_provider_rebuilds",
        0
      ],
      [
        "accepted_provider_replays",
        0
      ],
      [
        "source_edits",
        0
      ]
    ]
  }
]''')

def normal(p):
    return dict(bytes=p["bytes"], sha256=p["sha256"],
                git_blob=p.get("git_blob", p.get("blob", p.get("sha"))))

def space(s):
    return " ".join(s.split())

def verify_source_peers(C, W, exact, need):
    need(len(C["targets"]) == 4, "exact four reviewed targets; no unchecked later additions")
    def read(rel, expected):
        q = PurePosixPath(rel)
        need(not q.is_absolute() and ".." not in q.parts,
             "owned source-peer path " + rel)
        b = (W / rel).read_bytes()
        exact(b, expected)
        return b

    for target, spec in zip(C["targets"], SPECS):
        short = spec["short"]
        root = "peers/" + short + "/"
        mp = json.loads(read(root + "path_map.json", spec["pins"]["map"]))
        need(mp["schema"] == spec["map_schema"], short + " exact original peer schema")
        names = [r.get("relative_path", r.get("name")) for r in mp["files"]]
        need(names == spec["peer_files"] and len(names) == len(set(names)),
             short + " complete ordered original payload list")
        bodies = {name: read(root + name, row) for name, row in zip(names, mp["files"])}
        exact(bodies[spec["report_file"]], spec["pins"]["report"])
        report = json.loads(bodies[spec["report_file"]])
        need(report["schema"] == spec["report_schema"] and
             mp["status"] == report["status"] == spec["status"],
             short + " original completed source-review status")
        for k, v in spec["map_assertions"]:
            need(mp[k] == v, short + " original peer field " + k)
        for k, v in spec["report_assertions"]:
            need(report[k] == v, short + " original report field " + k)

        if short == "59514selected":
            checkdoc = json.loads(bodies["checks.json"])
            checks = checkdoc["checks"]
            maths = json.loads(bodies["assessments.json"])
            need(mp["passed"] == report["passed"] == checkdoc["passed"] ==
                 len(checks) == 373, short + " original373 checks")
            need(mp["failed"] == report["failed"] == checkdoc["failed"] == 0 and
                 all(x["pass"] is True for x in checks), short + " original zero failures")
            need(mp["unresolved_findings"] == 0 and report["unresolved_findings"] == [],
                 short + " actual findings schema")
            need(report["mathematical_assessments"] == maths and
                 report["assessment_count"] == len(maths) == 20 and
                 all(x["status"] == "PASS_SOURCE_REVIEW" and x["assessment"] for x in maths),
                 short + " all20 assessment bodies")
            co = json.loads(bodies["review_contracts.json"])
            need(co["candidate_full_headers"] == spec["contract"]["headers"],
                 short + " complete reviewed theorem types")
            need({co["candidate_predicate_name"]: co["candidate_complete_predicate_body"]} ==
                 spec["contract"]["predicates"], short + " complete reviewed predicate")
        elif short == "1018119":
            checks, maths = report["checks"], report["assessments"]
            need(mp["passed"] == report["passed"] == len(checks) == 51 and
                 mp["failed"] == report["failed"] == 0 and
                 all(x["pass"] is True for x in checks), short + " actual51/0 checks")
            need(mp["assessments"] == len(maths) == 15 and
                 all(isinstance(x, str) and x for x in maths), short + " all15 assessments")
            # This report has no invented findings array: its complete51 checks
            # and explicit SOURCE_API_PASS_NATIVE_PENDING status are retained.
            inputs = json.loads(bodies["peer_inputs.json"])
            for name, record in report["inputs"].items():
                exact(inputs["complete_inputs"][name].encode("utf-8"), record)
            co = json.loads(inputs["complete_inputs"]["public_contracts.json"])
            need(co["module"] == spec["module"], short + " embedded reviewed module")
            need({n: h.removeprefix("theorem " + n) for n, h in
                  co["full_public_headers"].items()} == spec["contract"]["headers"],
                 short + " full reviewed header")
            need(co["complete_predicate_body"] ==
                 next(iter(spec["contract"]["predicates"].values())),
                 short + " entire reviewed predicate body")
        elif short == "6263":
            checkdoc = json.loads(bodies["checks.json"])
            checks = checkdoc["checks"]
            md = json.loads(bodies["mathematical_assessments.json"])
            maths = md["assessments"]
            need(mp["passed"] == report["static_checks"]["passed"] ==
                 checkdoc["passed"] == len(checks) == 352,
                 short + " complete352 checks")
            need(mp["failed"] == report["static_checks"]["failed"] ==
                 checkdoc["failed"] == 0 and all(x["pass"] is True for x in checks),
                 short + " original zero failures")
            need(report["findings"] == [] and report["unresolved_findings"] ==
                 mp["unresolved_findings"] == 0, short + " actual findings schema")
            need(mp["assessment_count"] == report["mathematical_assessments"] ==
                 md["count"] == len(maths) == 20 and
                 all(x["result"] == "PASS" and x["analysis"] for x in maths),
                 short + " all20 complete assessments")
        else:
            checks, maths = report["checks"], report["mathematical_api_assessments"]
            need(mp["check_count"] == report["check_count"] == len(checks) == 560 and
                 mp["failure_count"] == report["failure_count"] == 0 and
                 all(x["passed"] is True for x in checks), short + " actual560/0 checks")
            need(mp["findings"] == report["findings"] == [], short + " actual findings list")
            need(mp["assessment_count"] == report["assessment_count"] ==
                 len(maths) == 24 and all(x["conclusion"] == "PASS_SOURCE_API" and
                 x["assessment"] for x in maths), short + " all24 assessment bodies")
            co = json.loads(bodies["public_contracts.json"])
            need(co["full_public_headers"] == spec["contract"]["headers"] and
                 co["complete_predicate_bodies"] == spec["contract"]["predicates"],
                 short + " complete reviewed types and both predicate bodies")

        need(target["module"] == spec["module"], short + " exact ordered target")
        source = read(target["source_path"], spec["pins"]["source"])
        audit = read(target["audit_path"], spec["pins"]["audit"])
        pb = read("input/source_plans/" + short + ".json", spec["pins"]["plan"])
        for kind, b in (("source", source), ("audit", audit)):
            need(normal(target[kind]) == spec["pins"][kind],
                 short + " selected whole " + kind + " pin")
            if short == "1018119":
                need(mp[kind] == spec["pins"][kind]["git_blob"], short + " peer " + kind)
                name = spec["module"].rsplit(".", 1)[1] + (
                    ".lean" if kind == "source" else ".full1.audit.lean")
                need(inputs["complete_inputs"][name].encode("utf-8") == b,
                     short + " whole embedded reviewed " + kind)
            elif short == "6267":
                exact(bodies["source.lean.txt" if kind == "source" else
                             "full3.audit.lean.txt"], spec["pins"][kind])
                need(normal(report[kind]) == spec["pins"][kind],
                     short + " report " + kind + " binding")
            else:
                need(normal(mp[kind]) == normal(report[kind]) == spec["pins"][kind],
                     short + " completed peer " + kind + " binding")
        if short == "1018119":
            need(inputs["complete_inputs"]["dependency_plan.json"].encode("utf-8") == pb and
                 mp["plan"] == spec["pins"]["plan"]["git_blob"],
                 short + " whole original reviewed plan")
        elif short == "6267":
            need(bodies["dependency_plan.json"] == pb, short + " whole reviewed frozen plan")
        else:
            k = "selected_source_plan" if short == "59514selected" else "source_plan"
            need(normal(mp[k]) == normal(report[k]) == spec["pins"]["plan"],
                 short + " reviewed plan binding")

        if spec["source_packet"] is not None:
            spb = read("input/source_packets/" + short + "/path_map.json",
                       spec["source_packet"])
            packet = json.loads(spb)
            rows = packet.get("entries", packet.get("payloads", packet.get("paths", packet.get("files"))))
            need(isinstance(rows, list), short + " original source-packet rows")
            for kind in ("source", "audit", "plan"):
                need(sum(normal(x) == spec["pins"][kind] for x in rows) == 1,
                     short + " original source packet " + kind + " selection")

        plan = json.loads(pb)
        need(plan["status"] == spec["plan_status"], short + " frozen pending labels unchanged")
        accepted = plan.get("accepted_providers", plan.get("providers"))
        pending = plan.get("pending_providers", {})
        need(len(accepted) == plan["accepted_provider_count"] == spec["accepted_count"] and
             len(pending) == plan["pending_provider_count"] == spec["pending_count"],
             short + " literal accepted/pending source-plan counts")
        rows = dict(accepted)
        need(not (set(rows) & set(pending)), short + " disjoint frozen provider roles")
        rows.update(pending)
        graph, order = plan["graph"], plan["topological_order"]
        nodes = set(rows) | {spec["module"]}
        need(plan["node_count"] == len(graph) == len(order) == spec["node_count"] and
             len(set(order)) == len(order) and set(graph) == set(order) == nodes,
             short + " exact frozen graph node set")
        position = {name: i for i, name in enumerate(order)}
        for module, imports in graph.items():
            need(isinstance(imports, list) and len(imports) == len(set(imports)),
                 short + " import list " + module)
            row = plan["target"] if module == spec["module"] else rows[module]
            need(row["imports"] == imports, short + " literal import row " + module)
            for dep in imports:
                need(dep in ("Lean", "Std") or
                     (dep in nodes and position[dep] < position[module]),
                     short + " exact topological dependency " + module + " -> " + dep)
        seen = set()
        def visit(module):
            if module in seen:
                return
            seen.add(module)
            for dep in graph[module]:
                if dep in nodes:
                    visit(dep)
        visit(spec["module"])
        need(seen == nodes, short + " minimal complete original source closure")
        need(plan["target"]["module"] == spec["module"] and
             normal(plan["target"]["source"]) == spec["pins"]["source"] and
             normal(plan["target"]["audit"]) == spec["pins"]["audit"],
             short + " frozen target identity")
        for key, number in (("full_theorem_assertions", spec["full"]),
                            ("definition_signatures", spec["predicates"]),
                            ("definition_body_assertions", spec["predicates"])):
            need(plan["target"][key] == number, short + " full type/body count " + key)
        s, a = source.decode("utf-8"), audit.decode("utf-8")
        headers = dict(re.findall(r"^theorem (\w+)([\s\S]*?) := by", s, re.M))
        predicates = dict(re.findall(
            r"^def (\w+)[^\n]* : Prop :=\n([\s\S]*?)(?=\n\n)", s, re.M))
        need(headers == spec["contract"]["headers"] and
             predicates == spec["contract"]["predicates"],
             short + " complete public source contract remains literal")
        need(re.findall(r"^import (.+)$", s, re.M) == plan["target"]["imports"],
             short + " actual source imports match frozen plan")
        examples = re.findall(r"^example([\s\S]*?) :=", a, re.M)
        need(len(examples) == spec["full"] + spec["predicates"],
             short + " full theorem and predicate equality assertions")
        for actual, expected in zip(examples[:spec["full"]], headers.values()):
            need(space(actual) == space(expected), short + " complete audited theorem type")
        for i, (name, body) in enumerate(predicates.items()):
            expected = " (t n : Nat) (d : Nat → Nat) :\n    " + name + " t n d = (\n" + body + ")"
            need(space(examples[spec["full"] + i]) == space(expected),
                 short + " complete expanded predicate equality " + name)
            need("#check (" + name + " : Nat → Nat → (Nat → Nat) → Prop)" in a,
                 short + " exact predicate signature " + name)
        need(len(re.findall(r"^#check\b", a, re.M)) == spec["predicates"],
             short + " no omitted or added predicate signature")
        need(target["theorem_endpoints"] == spec["endpoints"] and
             re.findall(r"^#print axioms (.+)$", s, re.M) ==
             re.findall(r"^#print axioms (.+)$", a, re.M) == spec["endpoints"],
             short + " all original source/audit axiom endpoints")
    # No current parent acceptance is inferred here. The separate authority
    # verifier joins later accepted bytes to these unchanged frozen source plans.
