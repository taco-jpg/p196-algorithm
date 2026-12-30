{
  "schema": "p196.orbit.c2-one-zero-seventh.helpers.v1",
  "configuration": {
    "schema": "p196.orbit.c2-one-zero-seventh.configuration.v1",
    "sources": [
      {
        "role": "scalar",
        "key": "orbit-c2-bzero-one-zero-seventh-scalar",
        "module": "P196.Actual196C2BZeroOneZeroScalar",
        "source": {
          "blob": "95adfb442721ae2d2d75828a114222b4d485af30",
          "sha256": "2f5964b7f0752eb003a5fd015a1a1ee3ba592aa52f33c57a24f712f2f009573d",
          "bytes": 4284
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroOneZeroScalar.one_zero_seventh_cases"
        ]
      },
      {
        "role": "actual",
        "key": "orbit-c2-bzero-one-zero-seventh-frame",
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "source": {
          "blob": "10a4428dcd9b6b8471858d49f2fe51e75b266abd",
          "sha256": "9738823bbd23e5fc5f3969ca36d1221318584bb250218d6726abdc7e0867f3b0",
          "bytes": 13261
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroOneZeroSevenths.emitted_one_zero_sevenths"
        ]
      },
      {
        "role": "original",
        "key": "orbit-original-c2-bzero-seventh",
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh",
        "source": {
          "blob": "4a9e8a2a50e7ed4e8eb8752012c9375145b76e80",
          "sha256": "29308c8dbc6a06e624cf368a5a57dd3b5144abd017f5c4b9d8d2a600aa5157f5",
          "bytes": 14143
        },
        "ordered_public_endpoints": [
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh.refine_original_c2_bzero_seventh",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh.original_c2_bzero_seventh_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh.incoming_seventeen_c2_bzero_seventh",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh.incoming_seventeen_c2_bzero_seventh_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh.first_hit_k1_c2_bzero_seventh"
        ]
      }
    ],
    "input_pins": {
      "scalar": {
        "blob": "95adfb442721ae2d2d75828a114222b4d485af30",
        "sha256": "2f5964b7f0752eb003a5fd015a1a1ee3ba592aa52f33c57a24f712f2f009573d",
        "bytes": 4284
      },
      "actual": {
        "blob": "10a4428dcd9b6b8471858d49f2fe51e75b266abd",
        "sha256": "9738823bbd23e5fc5f3969ca36d1221318584bb250218d6726abdc7e0867f3b0",
        "bytes": 13261
      },
      "original": {
        "blob": "4a9e8a2a50e7ed4e8eb8752012c9375145b76e80",
        "sha256": "29308c8dbc6a06e624cf368a5a57dd3b5144abd017f5c4b9d8d2a600aa5157f5",
        "bytes": 14143
      },
      "parent_contract": {
        "blob": "81ab58b13059692e89e309f432ba3da7e57951d2",
        "sha256": "d97705813f91662377a6afd924bb591f322f430c6b2ca8e2204bf7cd18702e76",
        "bytes": 1456465
      },
      "dual_source": {
        "blob": "841e35222ac58dcd42e9b53e080800c0d583a00f",
        "sha256": "1075d0754704139f78040686453ec802e9542da54eba785665fc88efcde6381b",
        "bytes": 4584
      }
    },
    "selection": [
      {
        "module": "P196.Foundations.LychrelDigitSums",
        "names": [
          "carry",
          "carry_bounded",
          "Canonical",
          "Admissible",
          "columnSum",
          "nextColumns",
          "canonical_admissible",
          "folded_carry_transition",
          "folded_emission_no_overflow",
          "folded_emission_overflow",
          "folded_delay_update"
        ]
      },
      {
        "module": "P196.Agent104P620Witness.PrefixInverse",
        "names": [
          "carry",
          "lowDigit"
        ]
      },
      {
        "module": "P196.Agent104P620Witness.ActualPrefix",
        "names": [
          "wordPrefix"
        ]
      },
      {
        "module": "P196.GrowingOneReverseNineTailObstruction",
        "names": [
          "growing_one_reverse_nine_tail_impossible"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitNine",
        "names": [
          "FirstHitSegment"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitPreimage",
        "names": [
          "GrowingEarlier"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenRestriction",
        "names": [
          "SeventeenLowHistory"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenBoundary",
        "names": [
          "OneFourEarlier"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion",
        "names": [
          "OriginalLowC2Attachment"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2OuterBit",
        "names": [
          "OriginalC2OuterBitFrame",
          "IncomingSeventeenC2OuterBit"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier",
        "names": [
          "IncomingSeventeenC2BZeroEarlier"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing",
        "names": [
          "IncomingSeventeenC2BZeroForcedGrowing"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroGrowingTerminalRestriction",
        "names": [
          "CoupledGrowingResidual"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled",
        "names": [
          "NineFourteenNineCoupledHistory",
          "BZeroGrowingEarlierCoupled",
          "IncomingSeventeenC2BZeroCoupled"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEmittedNine",
        "names": [
          "EmittedNineFrame",
          "EmittedNineOuterFrame"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedNine",
        "names": [
          "IncomingSeventeenC2BZeroEmittedNine"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "names": [
          "EmittedNineWordFrame"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedWindow",
        "names": [
          "IncomingSeventeenC2BZeroEmittedWindow"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroComplementaryPorts",
        "names": [
          "EmittedComplementaryPortCases"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroComplementaryPorts",
        "names": [
          "IncomingSeventeenC2BZeroComplementary"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "names": [
          "zo_prefix_four",
          "zo_reverse",
          "zo_growing",
          "zo_nongrowing",
          "zo_prefix_six_carry"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero",
        "names": [
          "zo_original_growing",
          "coupled_source_seventh",
          "C2TerminalBZeroOneZeroSource",
          "OriginalC2BZeroOneZeroHistory",
          "IncomingSeventeenC2BZeroOneZero",
          "first_hit_k1_c2_bzero_one_zero"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroScalar",
        "names": [
          "OneZeroSeventhCases",
          "one_zero_seventh_cases"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "names": [
          "OneZeroSeventhFrame",
          "emitted_one_zero_sevenths"
        ]
      }
    ],
    "copies": [
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "original_name": "zo_prefix_four",
        "current_role": "actual",
        "current_name": "oz_prefix_four",
        "replacements": [
          [
            "zo_prefix_four",
            "oz_prefix_four"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "original_name": "zo_reverse",
        "current_role": "actual",
        "current_name": "oz_reverse",
        "replacements": [
          [
            "zo_reverse",
            "oz_reverse"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "original_name": "zo_growing",
        "current_role": "actual",
        "current_name": "oz_growing",
        "replacements": [
          [
            "zo_growing",
            "oz_growing"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "original_name": "zo_nongrowing",
        "current_role": "actual",
        "current_name": "oz_nongrowing",
        "replacements": [
          [
            "zo_nongrowing",
            "oz_nongrowing"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "original_name": "zo_prefix_six_carry",
        "current_role": "actual",
        "current_name": "oz_prefix_six_carry",
        "replacements": [
          [
            "zo_prefix_six_carry",
            "oz_prefix_six_carry"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero",
        "original_name": "zo_original_growing",
        "current_role": "original",
        "current_name": "oz_original_growing",
        "replacements": [
          [
            "zo_original_growing",
            "oz_original_growing"
          ],
          [
            "coupled_source_seventh",
            "coupled_seventh_bound"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero",
        "original_name": "coupled_source_seventh",
        "current_role": "original",
        "current_name": "coupled_seventh_bound",
        "replacements": [
          [
            "zo_original_growing",
            "oz_original_growing"
          ],
          [
            "coupled_source_seventh",
            "coupled_seventh_bound"
          ]
        ],
        "novelty": 0
      }
    ],
    "record_transforms": [
      {
        "kind": "EXACT_OLD_TERMINAL_PLUS_DERIVED_BZERO_SUFFIX",
        "old_name": "C2TerminalBZeroOneZeroSource",
        "new_name": "C2TerminalBZeroSeventhSource",
        "old_source": {
          "blob": "bc7a8a14ea6b8458de26b0449b4c50a15c2b843e",
          "sha256": "ea5c8b738dd4b17c88448a1e49a5cdf3748ceedfeb66229cc2db0b752ffa3d27",
          "bytes": 16173
        },
        "old_complete_text": "def C2TerminalBZeroOneZeroSource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6))) ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1))))",
        "current_complete_text": "def C2TerminalBZeroSeventhSource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6))) ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1)))) ∧\n    (b=0 →\n      OneZeroSeventhFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V)\n        (columnSum u J) (columnSum q J) (columnSum r J))",
        "exact_added_suffix": " ∧\n    (b=0 →\n      OneZeroSeventhFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V)\n        (columnSum u J) (columnSum q J) (columnSum r J))"
      },
      {
        "kind": "EXACT_OLD_HISTORY_WITH_TERMINAL_TYPE_REPLACEMENT",
        "old_name": "OriginalC2BZeroOneZeroHistory",
        "new_name": "OriginalC2BZeroSeventhHistory",
        "old_source": {
          "blob": "bc7a8a14ea6b8458de26b0449b4c50a15c2b843e",
          "sha256": "ea5c8b738dd4b17c88448a1e49a5cdf3748ceedfeb66229cc2db0b752ffa3d27",
          "bytes": 16173
        },
        "old_complete_text": "def OriginalC2BZeroOneZeroHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroOneZeroSource (t-11) V j J L z y b v u q r h arow p erow frow",
        "current_complete_text": "def OriginalC2BZeroSeventhHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroSeventhSource (t-11) V j J L z y b v u q r h arow p erow frow"
      },
      {
        "kind": "EXACT_INCOMING_RECORD_WITH_PREVIOUS_AND_REFINEMENT_TYPE_REPLACEMENT",
        "old_name": "IncomingSeventeenC2BZeroOneZero",
        "new_name": "IncomingSeventeenC2BZeroSeventh",
        "old_source": {
          "blob": "bc7a8a14ea6b8458de26b0449b4c50a15c2b843e",
          "sha256": "ea5c8b738dd4b17c88448a1e49a5cdf3748ceedfeb66229cc2db0b752ffa3d27",
          "bytes": 16173
        },
        "old_complete_text": "structure IncomingSeventeenC2BZeroOneZero\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroComplementary t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroOneZeroHistory (t-2) K V J p e f a h r q u v",
        "current_complete_text": "structure IncomingSeventeenC2BZeroSeventh\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroOneZero t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroSeventhHistory (t-2) K V J p e f a h r q u v"
      }
    ],
    "parent_intake": {
      "blob": "50429ee2426b7795a27648a3caba871fc961c9e3",
      "sha256": "44ff879e57a741192a19c45f7ace80643ffc2c4113f2593544314a62d6cfde81",
      "bytes": 21712
    },
    "parent_index": {
      "blob": "f371eabd321ff74f35e1382edbcfe9b2b4998721",
      "sha256": "79811a66cdef9301316f2e44b3c5824c398f1b4242359574723fa905526bf4e9",
      "bytes": 6098
    },
    "parent_status": "SOURCE_COMPLETE_NATIVE_NEVER_STARTED_PEER_UNASSIGNED",
    "generic_dual": {
      "module": "P196.GrowingOneReverseNineTailObstruction",
      "source": {
        "blob": "841e35222ac58dcd42e9b53e080800c0d583a00f",
        "sha256": "1075d0754704139f78040686453ec802e9542da54eba785665fc88efcde6381b",
        "bytes": 4584
      },
      "owner": "/root/cap_analysis",
      "intake": "318c8e3fb104954dc54d62bc47762ad6f5d482ea",
      "root_peer": "ae5ee45c4c9658d77b1f5d7917a6cc1e01f9d140",
      "native_status": "PENDING_NO_LOCAL_EXECUTION_CLAIM",
      "old_proof_and_peer_repeated": false
    },
    "projection_chain": [
      [
        "IncomingSeventeenC2BZeroOneZero",
        "IncomingSeventeenC2BZeroComplementary"
      ],
      [
        "IncomingSeventeenC2BZeroComplementary",
        "IncomingSeventeenC2BZeroEmittedWindow"
      ],
      [
        "IncomingSeventeenC2BZeroEmittedWindow",
        "IncomingSeventeenC2BZeroEmittedNine"
      ],
      [
        "IncomingSeventeenC2BZeroEmittedNine",
        "IncomingSeventeenC2BZeroCoupled"
      ],
      [
        "IncomingSeventeenC2BZeroCoupled",
        "IncomingSeventeenC2BZeroForcedGrowing"
      ],
      [
        "IncomingSeventeenC2BZeroForcedGrowing",
        "IncomingSeventeenC2BZeroEarlier"
      ],
      [
        "IncomingSeventeenC2BZeroEarlier",
        "IncomingSeventeenC2OuterBit"
      ]
    ],
    "scope": [
      "The complete previous one-zero history, all canonical rows, full maps, original bits and old b0/b1 fields remain literally retained.",
      "The SAME earlier R sixth12 still derives source w seventh<=12; the copied proof and utility have zero new helper credit.",
      "The scalar seventh chain retains all eight next reverse carries and the exact old q/r port disjunction.",
      "The full SAME maps force source w seventh9, source reverse-six1/reverse-seven1 and terminal z seventh18.",
      "The z reverse-seven1 alternative meets every exact generic dual guard at j=7: previous source9, lower0, source reverse1, target reverse1, both admissible words, unchanged width step and whole G map.",
      "The existing Cap generic dual841e is imported unchanged, with its Root source/API peer and pending first-native boundary explicit. No duplicate generic proof is authored or executed.",
      "The surviving seventh chain is w9,z18,y17,bd15,v11,u2; all corresponding next reflected carries in the new record are actual carries of those SAME rows.",
      "The original sixth tuple is thereby (delta,epsilon,kappa,lam)=(1,0,0,1), while the following u/q reverse-seven bits remain independent subject to their exact retained disjunction.",
      "The same q seventh is4+nu and r seventh is8+2*nu+nq; nu=1 or nq=1 remains. No eighth-column exclusion is claimed.",
      "The local width>=8 guard follows from original source K>=9 and exact K+1=V,V+1=J; no original age or width assumption is added.",
      "The final incoming theorem retains SAME p,K and starts only from the original FirstHitSegment.",
      "Seven copied utilities/support proofs are attributed with zero helper novelty. Parent365/180/318/216 and all prior independent reviews are reused without execution.",
      "All three current sources and pending prerequisites remain native-unadmitted. The surviving b0 seventh branch, all b1 alternatives and the whole C2/global obligation remain open."
    ]
  },
  "functions": {
    "identity": "function identity(text) {\n const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));\n const rotl=(x,n)=>(x<<n)|(x>>>(32-n));\n const rotr=(x,n)=>(x>>>n)|(x<<(32-n));\n const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");\n function padded(bytes){const a=bytes.slice(),bits=bytes.length*8;a.push(128);while(a.length%64!==56)a.push(0);for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(bits/2**(i*8))&255:(bits>>>(i*8))&255);return a;}\n function sha1(bytes){const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<80;i++)w[i]=rotl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D;const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;const t=(rotl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rotl(B,30);B=A;A=t;}[A,B,C,D,E].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n function sha256(bytes){const a=padded(bytes),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],w=new Array(64);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const t1=(H+(rotr(E,6)^rotr(E,11)^rotr(E,25))+((E&F)^(~E&G))+k[i]+w[i])|0;const t2=((rotr(A,2)^rotr(A,13)^rotr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}[A,B,C,D,E,F,G,H].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n const bytes=utf8(text);return {blob:sha1(utf8(\"blob \"+bytes.length+\"\\0\").concat(bytes)),sha256:sha256(bytes),bytes:bytes.length};\n}",
    "extract": "function extract(raw,H) {\n const re=/^(private\\s+)?(theorem|def|structure|lemma)\\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm, matches=[...raw.matchAll(re)],ns=raw.match(/^namespace\\s+(\\S+)/m)?.[1]||\"\";\n return matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:raw.length;const cmd=/^(?:#print|end\\b)/m.exec(raw.slice(m.index,end));if(cmd)end=m.index+cmd.index;let text=raw.slice(m.index,end).trimEnd();let n=text.indexOf(\":=\");let boundary=\"explicit :=\";if(n<0&&m[2]===\"structure\"){n=text.indexOf(\"where\");boundary=\"structure where\";}if(n<0){const eq=/\\n\\s*\\|/.exec(text);n=eq?eq.index:text.length;boundary=\"equation declaration\";}const header=text.slice(0,n).trimEnd();return{name:m[3],qualified_name:ns?ns+\".\"+m[3]:m[3],kind:m[2],visibility:m[1]?\"private\":\"public\",start:m.index,end:m.index+text.length,header,header_boundary:boundary,header_pin:H(header),complete_text:text,complete_pin:H(text)};});\n}",
    "build": "function build(raw,helper){\n const H=eval(\"(\"+helper.functions.identity+\")\"),E=eval(\"(\"+helper.functions.extract+\")\"),cfg=helper.configuration;\n const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});\n for(const [role,pin]of Object.entries(cfg.input_pins))check(\"input/\"+role,same(H(raw[role]),pin),pin);\n const parent=JSON.parse(raw.parent_contract);\n const sources=cfg.sources.map(s=>{\n  const text=raw[s.role],decls=E(text,H),namespace=text.match(/^namespace\\s+(\\S+)/m)[1],imports=[...text.matchAll(/^import\\s+(\\S+)/gm)].map(m=>m[1]);\n  const endpoints=decls.filter(d=>d.kind===\"theorem\"&&d.visibility===\"public\").map(d=>d.qualified_name),prints=[...text.matchAll(/^#print axioms\\s+(\\S+)/gm)].map(m=>m[1].includes(\".\")?m[1]:namespace+\".\"+m[1]);\n  check(\"source/\"+s.role+\"/identity\",same(H(text),s.source),s.source);\n  check(\"source/\"+s.role+\"/exports\",same(endpoints,s.ordered_public_endpoints)&&same(prints,endpoints),endpoints);\n  check(\"source/\"+s.role+\"/hygiene\",!/(?<![A-Za-z0-9_])(?:sorry|admit|axiom|native_decide)(?![A-Za-z0-9_])/.test(text),\"No prohibited raw token.\");\n  check(\"source/\"+s.role+\"/strict_policy\",text.includes(\"set_option autoImplicit false\")&&text.includes(\"set_option Elab.async false\")&&!/set_option\\s+(?:linter|warningAsError)/.test(text),\"No strict policy override.\");\n  for(const d of decls){\n   check(\"declaration/\"+s.role+\"/\"+d.name+\"/whole\",text.slice(d.start,d.end)===d.complete_text&&same(H(d.complete_text),d.complete_pin),d.complete_pin);\n   check(\"declaration/\"+s.role+\"/\"+d.name+\"/header\",d.complete_text.startsWith(d.header)&&same(H(d.header),d.header_pin),d.header_pin);\n  }\n  return {key:s.key,module:s.module,namespace,source:s.source,complete_source:text,imports,ordered_public_endpoints:endpoints,declarations:decls,current_source_invocations:0,prior_source_invocation_count:0,native_status:\"NEVER_STARTED\",expected_object:null};\n });\n const dual={module:cfg.generic_dual.module,source:cfg.generic_dual.source,complete_source:raw.dual_source,selected_interfaces:E(raw.dual_source,H)};\n const docs=new Map();\n for(const d of parent.defining_documents.concat(parent.sources.map(s=>({...s,selected_interfaces:s.declarations})),[dual],sources.map(s=>({...s,selected_interfaces:s.declarations})))){\n  const prev=docs.get(d.module);\n  if(prev){\n   if(prev.complete_source!==d.complete_source||!same(prev.source,d.source))throw Error(\"Conflicting complete document \"+d.module);\n   const merged=new Map((prev.selected_interfaces||[]).map(x=>[x.name,x]));\n   for(const x of d.selected_interfaces||[])if(!merged.has(x.name))merged.set(x.name,x);\n   docs.set(d.module,{...prev,selected_interfaces:[...merged.values()]});\n  }else docs.set(d.module,d);\n }\n const old=(module,name)=>{const d=docs.get(module);if(!d)throw Error(\"Missing source \"+module);const x=(d.selected_interfaces||[]).find(x=>x.name===name)||E(d.complete_source,H).find(x=>x.name===name);if(!x)throw Error(\"Missing interface \"+module+\".\"+name);return x;};\n const now=(role,name)=>sources.find(s=>s.module===cfg.sources.find(c=>c.role===role).module).declarations.find(d=>d.name===name);\n const selected=cfg.selection.map(sel=>{\n  const d=docs.get(sel.module);if(!d)throw Error(\"Missing defining text \"+sel.module);\n  check(\"document/\"+sel.module+\"/whole\",same(H(d.complete_source),d.source),d.source);\n  const picked=sel.names.map(name=>{\n   const x=old(sel.module,name),start=d.complete_source.indexOf(x.complete_text);\n   check(\"interface/\"+sel.module+\"/\"+name+\"/whole\",start>=0&&same(H(x.complete_text),x.complete_pin),x.complete_pin);\n   check(\"interface/\"+sel.module+\"/\"+name+\"/header\",x.complete_text.startsWith(x.header)&&same(H(x.header),x.header_pin),x.header_pin);\n   return {...x,module:d.module,source:d.source,exact_start:start,exact_end:start+x.complete_text.length};\n  });\n  const accepted=parent.accepted_provider_closure.find(x=>x.module===sel.module);\n  if(accepted)check(\"document/\"+sel.module+\"/accepted_tuple\",same(accepted.source,d.source),{source:accepted.source,object:accepted.object});\n  return {module:d.module,source:d.source,complete_source:d.complete_source,requested_interfaces:sel.names,selected_interfaces:picked,accepted_binding:accepted||null,status:accepted?\"EXACT_INHERITED_ACCEPTED_TUPLE\":sources.some(x=>x.module===d.module)?\"CURRENT_NATIVE_PENDING\":\"EXISTING_NATIVE_PENDING\"};\n });\n const copies=cfg.copies.map(c=>{\n  const a=old(c.module,c.original_name),b=now(c.current_role,c.current_name),at=a.complete_text.trimEnd(),bt=b.complete_text.trimEnd();\n  let f=at,r=bt;for(const [x,y]of c.replacements)f=f.replaceAll(x,y);for(const [x,y]of c.replacements.slice().reverse())r=r.replaceAll(y,x);\n  check(\"copy/\"+c.current_name+\"/forward\",f===bt,{old:H(at),current:H(bt)});\n  check(\"copy/\"+c.current_name+\"/reverse\",r===at,\"Exact full declaration reverse, with recorded terminal whitespace boundary.\");\n  return {...c,donor_source:docs.get(c.module).source,original:a,current:b,comparison_boundary:\"Exact complete source spans retained; terminal whitespace removed only for full declaration comparison.\",novelty:0};\n });\n const pm=\"P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero\";\n const transforms=cfg.record_transforms.map(r=>{\n  const a=old(pm,r.old_name),b=now(\"original\",r.new_name);\n  check(\"record/\"+r.new_name+\"/old_exact\",a.complete_text.trimEnd()===r.old_complete_text,a.complete_pin);\n  check(\"record/\"+r.new_name+\"/current_exact\",b.complete_text.trimEnd()===r.current_complete_text,b.complete_pin);\n  if(r.kind===\"EXACT_OLD_TERMINAL_PLUS_DERIVED_BZERO_SUFFIX\")\n   check(\"record/\"+r.new_name+\"/all_old_fields\",r.current_complete_text===r.old_complete_text.replaceAll(r.old_name,r.new_name)+r.exact_added_suffix,\"Only appended b0 seventh frame.\");\n  else if(r.kind===\"EXACT_OLD_HISTORY_WITH_TERMINAL_TYPE_REPLACEMENT\")\n   check(\"record/\"+r.new_name+\"/all_witnesses\",r.current_complete_text===r.old_complete_text.replaceAll(r.old_name,r.new_name).replaceAll(\"C2TerminalBZeroOneZeroSource\",\"C2TerminalBZeroSeventhSource\"),\"No existential/map/time/width change.\");\n  else\n   check(\"record/\"+r.new_name+\"/full_previous\",r.current_complete_text===r.old_complete_text.replaceAll(\"IncomingSeventeenC2BZeroOneZero\",\"IncomingSeventeenC2BZeroSeventh\").replaceAll(\"IncomingSeventeenC2BZeroComplementary\",\"IncomingSeventeenC2BZeroOneZero\").replaceAll(\"OriginalC2BZeroOneZeroHistory\",\"OriginalC2BZeroSeventhHistory\"),\"Previous record retained.\");\n  return {...r,old:a,current:b};\n });\n const scalar=now(\"scalar\",\"one_zero_seventh_cases\"),actual=now(\"actual\",\"emitted_one_zero_sevenths\");\n check(\"scalar/eight_next_bits\",[\"nw\",\"nz\",\"ny\",\"nb\",\"nv\",\"nu\",\"nq\",\"nr\"].every(n=>scalar.header.includes(n+\"<2\")),\"All next carries explicit.\");\n check(\"scalar/old_port_disjunction\",scalar.header.includes(\"(hports : (kappa=0 ∧ lam=1) ∨ kappa=1)\"),\"No port branch silently assumed.\");\n check(\"same/growing_dual_exact\",actual.complete_text.includes(\"GrowingOneReverseNineTail.growing_one_reverse_nine_tail_impossible\\n        w z K V 7 hw hz hKV hwz hwg (by decide) (by omega)\\n        hw6 hwc7 hwRev7 hzRev7\"),\"Exact SAME source/target/index7 call.\");\n check(\"same/dual_lower_derived\",actual.complete_text.includes(\"have hwc7 : DecimalDigits.carry w 7=0\")&&actual.complete_text.includes(\"rw [hw6,hwc6]\"),\"Lower carry zero follows from source seventh9 and lower-six0.\");\n check(\"same/seven_full_maps\",[\"hwz\",\"hzy\",\"hybd\",\"hbdv\",\"hvu\",\"huq\",\"hqr\"].every(n=>actual.header.includes(\"(\"+n+\" : ∀ i,\")),\"Complete old maps used.\");\n check(\"same/eight_reverse_transitions\",[\"w K 6\",\"z V 6\",\"y V 6\",\"bd V 6\",\"v V 6\",\"u J 6\",\"q J 6\",\"r J 6\"].every(s=>actual.complete_text.includes(\"oz_reverse \"+s)),\"All seventh reverses at width-7.\");\n const frame=now(\"actual\",\"OneZeroSeventhFrame\");\n check(\"same/next_ports_retained\",frame.complete_text.includes(\"q 6=4+DecimalDigits.carry u (J-7)\")&&frame.complete_text.includes(\"r 6=8+2*DecimalDigits.carry u (J-7)+DecimalDigits.carry q (J-7)\")&&frame.complete_text.includes(\"DecimalDigits.carry u (J-7)=1 ∨ DecimalDigits.carry q (J-7)=1\"),\"No following-port equality is guessed.\");\n const original=now(\"original\",\"refine_original_c2_bzero_seventh\");\n check(\"original/old_modes_preserved\",original.complete_text.includes(\"hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,\\n    honezero,?_⟩\"),\"Every previous mode/history field retained.\");\n check(\"original/same_source_bound\",original.complete_text.includes(\"coupled_seventh_bound ((t-11)-1) K j digits (hcoupled hb0)\"),\"Exact retained source and subtraction.\");\n check(\"original/width_derived\",original.complete_text.includes(\"emitted_one_zero_sevenths K V J (by omega) hKV history.fourth_step\"),\"Original K>=9 supplies width guard.\");\n for(const [from,to]of cfg.projection_chain){\n  const d=selected.flatMap(x=>x.selected_interfaces).find(x=>x.name===from);\n  check(\"projection/\"+from,!!d&&d.complete_text.includes(\"previous : \"+to+\" \"),{from,to});\n }\n const final=now(\"original\",\"first_hit_k1_c2_bzero_seventh\");\n check(\"original/sole_first_hit\",final.header.includes(\"(hseg : FirstHitSegment t W L g d)\")&&final.complete_text.includes(\"⟨p,K,incoming_seventeen_c2_bzero_seventh t W L K g d p h⟩\"),\"SAME p,K with no new entrance.\");\n const pending=parent.pending_source_dependencies.concat(parent.sources.map(s=>({module:s.module,source:s.source,imports:s.imports,status:cfg.parent_status,intake:cfg.parent_intake,index:cfg.parent_index})));\n const known=new Map(parent.accepted_provider_closure.concat(pending,sources).map(x=>[x.module,x]));\n check(\"dual/existing_pending_identity\",same(known.get(cfg.generic_dual.module)?.source,cfg.generic_dual.source),cfg.generic_dual);\n const direct=sources.flatMap(s=>s.imports.map(module=>({from:s.module,module,source:known.get(module)?.source,status:known.get(module)?.status||known.get(module)?.native_status||\"INHERITED_ACCEPTED\"})));\n for(const d of direct)check(\"dependency/\"+d.from+\"->\"+d.module,!!d.source,d.source);\n check(\"dependency/pending_unique\",new Set(pending.map(x=>x.module)).size===pending.length,pending.length);\n const contract={schema:\"p196.orbit.c2-one-zero-seventh.full-source-api.v1\",status:\"SOURCE_COMPLETE_NATIVE_NEVER_STARTED_PEER_PENDING\",sources,defining_documents:selected,selected_interface_count:selected.reduce((n,d)=>n+d.selected_interfaces.length,0),attributed_exact_copies:copies,original_record_transforms:transforms,scope:cfg.scope,accepted_basis:parent.accepted_basis,accepted_ledger:parent.accepted_ledger,accepted_provider_closure:parent.accepted_provider_closure,accepted_closure_qualification:\"Exact inherited185 tuples; no provider rebuild, object codec or accepted proof repetition.\",pending_source_dependencies:pending,direct_import_bindings:direct,external_imports:parent.external_imports,inherited_authorities:{parent_contract:cfg.input_pins.parent_contract,parent_intake:cfg.parent_intake,parent_index:cfg.parent_index,generic_dual:cfg.generic_dual,old_author365_180_318_216:\"REUSED_NOT_RERUN\",old_peers:\"REUSED_NOT_RERUN\"},operations:{native:0,compiler:0,checker:0,imported_audit:0,codec:0,inverse_enumeration:0,old_author_reproduction:0,old_peer_reproduction:0,branch_ref_changes:0}};\n const report={schema:\"p196.orbit.c2-one-zero-seventh.author-static-bindings.v1\",status:rows.every(r=>r.pass)?\"PASS\":\"FAIL\",checks:rows.length,failures:rows.filter(r=>!r.pass),rows,scope:cfg.scope,qualification:\"Current metadata source/API checks only; no Lean, finite predecessor evaluation or native admission.\"};\n const cr=JSON.stringify(contract,null,2)+\"\\n\",rr=JSON.stringify(report,null,2)+\"\\n\";\n const targets={schema:\"p196.orbit.c2-one-zero-seventh.targets.v1\",status:\"SOURCE_ONLY_PEER_UNASSIGNED\",native_owner:\"/root\",source_count:3,public_export_count:7,targets:sources.map(s=>({key:s.key,module:s.module,namespace:s.namespace,source:s.source,imports:s.imports,endpoints:s.ordered_public_endpoints,ordered_public_endpoints:s.ordered_public_endpoints,ordered_audit_endpoints:s.ordered_public_endpoints,current_source_invocations:0,prior_source_invocation_count:0,prior_native_calls:{strict:0,replay:0,audit:0},expected_object:null,native_status:\"NEVER_STARTED\",source_peer_status:\"UNASSIGNED\",current_complete_contract:H(cr),author_metadata_audit:H(rr),required_exact_sources:s.imports.map(m=>({module:m,source:known.get(m).source,status:known.get(m).status||known.get(m).native_status||\"INHERITED_ACCEPTED\"})),technical_target:s.module===cfg.sources[0].module,historical_zero_credit_target:false,attributed_helper_novelty:0})),dependency_order:sources.map(s=>s.module),existing_pending_before_execution:pending,remaining_sixth_port_tuple:[1,0,0,1],remaining_following_ports:\"nu<2, nq<2, nu=1 or nq=1; every other next carry remains as retained by the SAME maps.\",whole_bzero_closed:false,whole_C2_closed:false};\n return {contract,targets,report};\n}",
    "reproduce": "function reproduce(raw,helper){return eval('('+helper.functions.build+')')(raw,helper);}"
  }
}
