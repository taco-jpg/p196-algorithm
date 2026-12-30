{
  "schema": "p196.orbit.c2-eighth-original-exclusion.author-helper.v1",
  "configuration": {
    "schema": "p196.orbit.c2-eighth-original-exclusion.configuration.v1",
    "sources": [
      {
        "role": "scalar",
        "key": "orbit-c2-bzero-eighth-scalar",
        "module": "P196.Actual196C2BZeroEighthScalar",
        "source": {
          "blob": "76bd2b7e6ed1a18e1f2669c3461f645af398418f",
          "sha256": "c60559a0fe0c1ef6160ee4d3bf37ea3460eb8af5d060f1c22a5c45fab135b888",
          "bytes": 3789
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroEighthScalar.eighth_upstream_cases"
        ]
      },
      {
        "role": "actual",
        "key": "orbit-c2-bzero-eighth-obstruction",
        "module": "P196.Actual196C2BZeroEighthObstruction",
        "source": {
          "blob": "824dbc7f90975760b1c62a956a522a271a78713e",
          "sha256": "55b9551703e1808318ebcb476b076647644919780f82f87a35bc5699dae1a6b2",
          "bytes": 21985
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroEighthObstruction.emitted_bzero_eighth_impossible"
        ]
      },
      {
        "role": "original",
        "key": "orbit-original-c2-bzero-excluded",
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded",
        "source": {
          "blob": "5ce72a61cb337f1f6efce94dd21622921908b6df",
          "sha256": "25530a9220ea71829096d025870a6fec74818ca70412fb242b899c870f2eda89",
          "bytes": 17724
        },
        "ordered_public_endpoints": [
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded.refine_original_c2_bzero_excluded",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded.original_c2_bzero_excluded_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded.incoming_seventeen_c2_bzero_excluded",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded.incoming_seventeen_c2_bzero_excluded_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded.first_hit_k1_c2_bzero_excluded"
        ]
      }
    ],
    "input_pins": {
      "scalar": {
        "blob": "76bd2b7e6ed1a18e1f2669c3461f645af398418f",
        "sha256": "c60559a0fe0c1ef6160ee4d3bf37ea3460eb8af5d060f1c22a5c45fab135b888",
        "bytes": 3789
      },
      "actual": {
        "blob": "824dbc7f90975760b1c62a956a522a271a78713e",
        "sha256": "55b9551703e1808318ebcb476b076647644919780f82f87a35bc5699dae1a6b2",
        "bytes": 21985
      },
      "original": {
        "blob": "5ce72a61cb337f1f6efce94dd21622921908b6df",
        "sha256": "25530a9220ea71829096d025870a6fec74818ca70412fb242b899c870f2eda89",
        "bytes": 17724
      },
      "parent_contract": {
        "blob": "c7575941e79ee84f8093e8672d9da50414ba8a44",
        "sha256": "759f77aa022a2ac5c7267d626f55eea386d34f9222b48e31f5b7d0fa1a1835a8",
        "bytes": 969939
      },
      "ancestor_contract": {
        "blob": "81ab58b13059692e89e309f432ba3da7e57951d2",
        "sha256": "d97705813f91662377a6afd924bb591f322f430c6b2ca8e2204bf7cd18702e76",
        "bytes": 1456465
      },
      "wordscalar_repair": {
        "blob": "7c4a0bce9d0bfcc085656a0f597186d3b2a8c8b1",
        "sha256": "560dabd714dd320542e7e32b71b6ef83585b41742da1c710f330a239091b6fa6",
        "bytes": 105803
      },
      "preparation_delta": {
        "blob": "3995e1a32bb8bf331832964946df415b7963fe61",
        "sha256": "6677dfb85d174ea27cd089902d81253cbc64e754b7bff56f02ad0f63675ae678",
        "bytes": 45804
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
          "OriginalLowC2Attachment",
          "OriginalC2NongrowingHistory"
        ]
      },
      {
        "module": "P196.Actual196FourteenSourceEighteenZeroReturnStructure",
        "names": [
          "SameNongrowingFourStep"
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
        "module": "P196.Actual196C2BZeroEmittedWindowScalar",
        "names": [
          "EmittedWordFifthCases"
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
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero",
        "names": [
          "IncomingSeventeenC2BZeroOneZero"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "names": [
          "oz_prefix_four",
          "oz_reverse",
          "oz_growing",
          "oz_nongrowing",
          "oz_prefix_six_carry",
          "OneZeroSeventhFrame"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh",
        "names": [
          "oz_original_growing",
          "C2TerminalBZeroSeventhSource",
          "OriginalC2BZeroSeventhHistory",
          "IncomingSeventeenC2BZeroSeventh",
          "first_hit_k1_c2_bzero_seventh"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEighthScalar",
        "names": [
          "EighthUpstreamCases",
          "eighth_upstream_cases"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEighthObstruction",
        "names": [
          "emitted_bzero_eighth_impossible"
        ]
      }
    ],
    "copies": [
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_prefix_four",
        "current_role": "actual",
        "current_name": "eo_prefix_four",
        "replacements": [
          [
            "oz_prefix_four",
            "eo_prefix_four"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_reverse",
        "current_role": "actual",
        "current_name": "eo_reverse",
        "replacements": [
          [
            "oz_reverse",
            "eo_reverse"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_growing",
        "current_role": "actual",
        "current_name": "eo_growing",
        "replacements": [
          [
            "oz_growing",
            "eo_growing"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_nongrowing",
        "current_role": "actual",
        "current_name": "eo_nongrowing",
        "replacements": [
          [
            "oz_nongrowing",
            "eo_nongrowing"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_prefix_six_carry",
        "current_role": "actual",
        "current_name": "eo_prefix_six_carry",
        "replacements": [
          [
            "oz_prefix_six_carry",
            "eo_prefix_six_carry"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh",
        "original_name": "oz_original_growing",
        "current_role": "original",
        "current_name": "oe_original_growing",
        "replacements": [
          [
            "oz_original_growing",
            "oe_original_growing"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_reverse",
        "current_role": "original",
        "current_name": "oe_reverse",
        "replacements": [
          [
            "oz_reverse",
            "oe_reverse"
          ]
        ],
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroOneZeroSevenths",
        "original_name": "oz_prefix_six_carry",
        "current_role": "original",
        "current_name": "oe_prefix_six_carry",
        "replacements": [
          [
            "oz_prefix_six_carry",
            "oe_prefix_six_carry"
          ]
        ],
        "novelty": 0
      }
    ],
    "record_transforms": [
      {
        "kind": "TERMINAL_APPEND_SAME_BIT_ONE",
        "old_name": "C2TerminalBZeroSeventhSource",
        "new_name": "C2TerminalBZeroExcludedSource",
        "exact_added_suffix": " ∧\n    b=1",
        "old_source": {
          "blob": "4a9e8a2a50e7ed4e8eb8752012c9375145b76e80",
          "sha256": "29308c8dbc6a06e624cf368a5a57dd3b5144abd017f5c4b9d8d2a600aa5157f5",
          "bytes": 14143
        },
        "old_complete_text": "def C2TerminalBZeroSeventhSource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6))) ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1)))) ∧\n    (b=0 →\n      OneZeroSeventhFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V)\n        (columnSum u J) (columnSum q J) (columnSum r J))",
        "current_complete_text": "def C2TerminalBZeroExcludedSource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6))) ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1)))) ∧\n    (b=0 →\n      OneZeroSeventhFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V)\n        (columnSum u J) (columnSum q J) (columnSum r J)) ∧\n    b=1"
      },
      {
        "kind": "HISTORY_TERMINAL_RENAME",
        "old_name": "OriginalC2BZeroSeventhHistory",
        "new_name": "OriginalC2BZeroExcludedHistory",
        "old_source": {
          "blob": "4a9e8a2a50e7ed4e8eb8752012c9375145b76e80",
          "sha256": "29308c8dbc6a06e624cf368a5a57dd3b5144abd017f5c4b9d8d2a600aa5157f5",
          "bytes": 14143
        },
        "old_complete_text": "def OriginalC2BZeroSeventhHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroSeventhSource (t-11) V j J L z y b v u q r h arow p erow frow",
        "current_complete_text": "def OriginalC2BZeroExcludedHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroExcludedSource (t-11) V j J L z y b v u q r h arow p erow frow"
      },
      {
        "kind": "INCOMING_PRESERVED_PREVIOUS",
        "old_name": "IncomingSeventeenC2BZeroSeventh",
        "new_name": "IncomingSeventeenC2BZeroExcluded",
        "old_source": {
          "blob": "4a9e8a2a50e7ed4e8eb8752012c9375145b76e80",
          "sha256": "29308c8dbc6a06e624cf368a5a57dd3b5144abd017f5c4b9d8d2a600aa5157f5",
          "bytes": 14143
        },
        "old_complete_text": "structure IncomingSeventeenC2BZeroSeventh\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroOneZero t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroSeventhHistory (t-2) K V J p e f a h r q u v",
        "current_complete_text": "structure IncomingSeventeenC2BZeroExcluded\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroSeventh t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroExcludedHistory (t-2) K V J p e f a h r q u v"
      }
    ],
    "parent_intake": {
      "blob": "22764872d1618ca23d92abdb9e758ba1c43e45c1",
      "sha256": "8883f979c70e94396b5b5452caa3e656ab8716d5ece593a4151030e35698016d",
      "bytes": 16449
    },
    "parent_index": {
      "blob": "947cbe30b83644721022c449a29a4fb1dacb534f",
      "sha256": "0c41a389a554ce9ac2da66f5ab20d498f1e353bc079ef2da4fced5666ec26b69",
      "bytes": 5553
    },
    "parent_status": "SOURCE_COMPLETE_NATIVE_NEVER_STARTED_PEER_UNASSIGNED",
    "wordscalar_repair_intake": {
      "blob": "98de716d8b7157eb820f6ee8afc2f8f97c718947",
      "sha256": "b79c988998155209e47e0895c9e6465fee1619369ce83130c8ea8029d12a2b4a",
      "bytes": 3963
    },
    "wordscalar_repair_index": {
      "blob": "4daef70efe3fa6c1e87ad52e948bf1226ac4f09b",
      "sha256": "b8023dac081408b38b75f055533e4b0105942256d72b36df77f6d12be99ba6b1",
      "bytes": 2346
    },
    "projection_chain": [
      [
        "IncomingSeventeenC2BZeroSeventh",
        "IncomingSeventeenC2BZeroOneZero"
      ],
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
      "The complete old Seventh original/source records remain literally retained; the SAME supplied terminal bit b=1 is appended. No original witness, time, width, carry, full map or existing b1 alternative is discarded.",
      "The old SAME R sixth12 and growing R-to-S seventh9 equation force R seventh6 or15; its next growing output derives S eighth<=16. The local eighth bound is not a new original premise.",
      "The new scalar consumes all six upstream eighth emissions across seven SAME rows and their original bounded following reflected carries, with the existing seventh following-port disjunction.",
      "The emitted-nine boundary is retained explicitly: the source z eighth9 case is eliminated using its actual reverse equation and subsequent bd carry, not by omitting a source-nine inverse.",
      "The upstream eighth equations force S16,Z6,Y14,bd10,v2,u4,q9, with u reverse-seven0, q reverse-seven1 and q reverse-eight1.",
      "The SAME q/r sixth and seventh frames then force r seventh9/eighth9 and h seventh9/eighth9. The h-to-a growing map retains both h reverse-seven choices.",
      "Both original ordinary-word fifth alternatives remain until the SAME a/f sixth maps force f reverse-five0 and hence e reverse-five1.",
      "The final SAME f-to-e seventh equation bounds e seventh<=8 while reflected e sixth9 forces e reverse-six1; its next reflected bit is bounded, giving the contradiction.",
      "All reflected indices are the widths of the SAME supplied words, including J-8 and L-7. Original K>=9, K+1=V, V+1=J, J+1=L derive every local index guard.",
      "The final theorem has only the original FirstHitSegment as entrance and retains the SAME p,K and every old incoming alternative. It excludes only the original selected C2 b0 source; b1, non-C2 histories and the global orbit obligation remain.",
      "Eight exact renamed private utilities are attributed with zero helper novelty. No inverse enumeration, finite predecessor certificate, old native proof, object codec, provider rebuild or old author/peer reproduction occurs.",
      "All three current sources and prerequisite chain remain unadmitted pending independent source/API review and Root-owned native checks.",
      "Original d870 failed its first075 strict attempt. Current9411 is bound additively by its complete two-hunk repair dossier, with all source types unchanged and current native0; prior immutable packets are not rewritten."
    ],
    "wordscalar_repair_peer": {
      "blob": "b62140a87cd38d9299e3449375fa65a2fee71646",
      "bytes": 7369,
      "status": "ROOT_FOCUSED_INDEPENDENT_DELTA_PEER_CLOSED",
      "old318_and460": "REUSED_NOT_RERUN",
      "native": "PENDING076"
    }
  },
  "functions": {
    "identity": "function identity(text) {\n const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));\n const rotl=(x,n)=>(x<<n)|(x>>>(32-n));\n const rotr=(x,n)=>(x>>>n)|(x<<(32-n));\n const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");\n function padded(bytes){const a=bytes.slice(),bits=bytes.length*8;a.push(128);while(a.length%64!==56)a.push(0);for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(bits/2**(i*8))&255:(bits>>>(i*8))&255);return a;}\n function sha1(bytes){const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<80;i++)w[i]=rotl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D;const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;const t=(rotl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rotl(B,30);B=A;A=t;}[A,B,C,D,E].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n function sha256(bytes){const a=padded(bytes),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],w=new Array(64);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const t1=(H+(rotr(E,6)^rotr(E,11)^rotr(E,25))+((E&F)^(~E&G))+k[i]+w[i])|0;const t2=((rotr(A,2)^rotr(A,13)^rotr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}[A,B,C,D,E,F,G,H].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n const bytes=utf8(text);return {blob:sha1(utf8(\"blob \"+bytes.length+\"\\0\").concat(bytes)),sha256:sha256(bytes),bytes:bytes.length};\n}",
    "extract": "function extract(raw,H) {\n const re=/^(private\\s+)?(theorem|def|structure|lemma)\\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm, matches=[...raw.matchAll(re)],ns=raw.match(/^namespace\\s+(\\S+)/m)?.[1]||\"\";\n return matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:raw.length;const cmd=/^(?:#print|end\\b)/m.exec(raw.slice(m.index,end));if(cmd)end=m.index+cmd.index;let text=raw.slice(m.index,end).trimEnd();let n=text.indexOf(\":=\");let boundary=\"explicit :=\";if(n<0&&m[2]===\"structure\"){n=text.indexOf(\"where\");boundary=\"structure where\";}if(n<0){const eq=/\\n\\s*\\|/.exec(text);n=eq?eq.index:text.length;boundary=\"equation declaration\";}const header=text.slice(0,n).trimEnd();return{name:m[3],qualified_name:ns?ns+\".\"+m[3]:m[3],kind:m[2],visibility:m[1]?\"private\":\"public\",start:m.index,end:m.index+text.length,header,header_boundary:boundary,header_pin:H(header),complete_text:text,complete_pin:H(text)};});\n}",
    "build": "function build(raw,helper) {\n const H=eval(\"(\"+helper.functions.identity+\")\"),E=eval(\"(\"+helper.functions.extract+\")\"),cfg=helper.configuration;\n const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),rows=[],check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});\n for(const [k,v]of Object.entries(cfg.input_pins))check(\"input/\"+k,same(H(raw[k]),v),v);\n const parent=JSON.parse(raw.parent_contract),ancestor=JSON.parse(raw.ancestor_contract),repair=JSON.parse(raw.wordscalar_repair),prep=JSON.parse(raw.preparation_delta);\n const sources=cfg.sources.map(s=>{\n  const text=raw[s.role],decls=E(text,H),namespace=text.match(/^namespace\\s+(\\S+)/m)[1],imports=[...text.matchAll(/^import\\s+(\\S+)/gm)].map(x=>x[1]);\n  const endpoints=decls.filter(d=>d.kind===\"theorem\"&&d.visibility===\"public\").map(d=>d.qualified_name),prints=[...text.matchAll(/^#print axioms\\s+(\\S+)/gm)].map(x=>x[1].includes(\".\")?x[1]:namespace+\".\"+x[1]);\n  check(\"source/\"+s.role+\"/identity\",same(H(text),s.source),s.source);\n  check(\"source/\"+s.role+\"/exports\",same(endpoints,s.ordered_public_endpoints)&&same(prints,endpoints),endpoints);\n  check(\"source/\"+s.role+\"/hygiene\",!/(?<![A-Za-z0-9_])(?:sorry|admit|axiom|native_decide)(?![A-Za-z0-9_])/.test(text)&&text.includes(\"set_option autoImplicit false\")&&text.includes(\"set_option Elab.async false\")&&!/set_option\\s+(?:linter|warningAsError)/.test(text),\"Strict source policy retained.\");\n  for(const d of decls){check(\"declaration/\"+s.role+\"/\"+d.name+\"/whole\",text.slice(d.start,d.end)===d.complete_text&&same(H(d.complete_text),d.complete_pin),d.complete_pin);check(\"declaration/\"+s.role+\"/\"+d.name+\"/header\",d.complete_text.startsWith(d.header)&&same(H(d.header),d.header_pin),d.header_pin);}\n  return {key:s.key,module:s.module,namespace,source:s.source,complete_source:text,imports,ordered_public_endpoints:endpoints,declarations:decls,native_status:\"NEVER_STARTED\",current_source_invocations:0,prior_source_invocation_count:0,expected_object:null};\n });\n const docs=new Map();\n for(const d of [...parent.defining_documents,...parent.sources.map(d=>({...d,selected_interfaces:d.declarations})),...ancestor.defining_documents,...ancestor.sources.map(d=>({...d,selected_interfaces:d.declarations})),...sources.map(d=>({...d,selected_interfaces:d.declarations}))]){\n  const old=docs.get(d.module);\n  if(old){if(old.complete_source!==d.complete_source||!same(old.source,d.source))throw Error(\"Defining source conflict \"+d.module);const x=new Map((old.selected_interfaces||[]).map(v=>[v.name,v]));for(const v of d.selected_interfaces||[])if(!x.has(v.name))x.set(v.name,v);docs.set(d.module,{...old,selected_interfaces:[...x.values()]});}else docs.set(d.module,d);\n }\n check(\"075/old_scalar\",same(docs.get(repair.module)?.source,repair.original_source),repair.original_source);\n check(\"075/current_scalar\",same(H(repair.complete_current_source),repair.current_source),repair.current_source);\n check(\"075/all_headers\",same(E(repair.complete_original_source,H).map(d=>d.header),E(repair.complete_current_source,H).map(d=>d.header)),\"Independent Root repair peer bound additively.\");\n docs.set(repair.module,{module:repair.module,source:repair.current_source,complete_source:repair.complete_current_source,selected_interfaces:repair.current_declarations,status:\"CURRENT075REPAIR_NATIVE0\",superseded_source:repair.original_source});\n const get=(module,name)=>{const d=docs.get(module);if(!d)throw Error(\"Missing full document \"+module);const x=(d.selected_interfaces||[]).find(x=>x.name===name)||E(d.complete_source,H).find(x=>x.name===name);if(!x)throw Error(\"Missing declaration \"+module+\".\"+name);return x;};\n const now=(role,name)=>sources.find(s=>s.module===cfg.sources.find(c=>c.role===role).module).declarations.find(d=>d.name===name);\n const selected=cfg.selection.map(s=>{\n  const d=docs.get(s.module);if(!d)throw Error(\"Missing selected source \"+s.module);\n  check(\"document/\"+s.module+\"/whole\",same(H(d.complete_source),d.source),d.source);\n  const spans=s.names.map(name=>{const x=get(s.module,name),start=d.complete_source.indexOf(x.complete_text);check(\"span/\"+s.module+\"/\"+name+\"/whole\",start>=0&&same(H(x.complete_text),x.complete_pin),x.complete_pin);check(\"span/\"+s.module+\"/\"+name+\"/header\",x.complete_text.startsWith(x.header)&&same(H(x.header),x.header_pin),x.header_pin);return {...x,module:d.module,source:d.source,exact_start:start,exact_end:start+x.complete_text.length};});\n  const accepted=parent.accepted_provider_closure.find(x=>x.module===s.module);if(accepted)check(\"accepted/\"+s.module,same(accepted.source,d.source),{source:accepted.source,object:accepted.object});\n  return {module:d.module,source:d.source,complete_source:d.complete_source,selected_interfaces:spans,accepted_binding:accepted||null,status:accepted?\"EXACT_INHERITED_ACCEPTED_TUPLE\":sources.some(x=>x.module===s.module)?\"CURRENT_NATIVE_PENDING\":\"EXISTING_NATIVE_PENDING\"};\n });\n const copies=cfg.copies.map(c=>{const a=get(c.module,c.original_name),b=now(c.current_role,c.current_name),at=a.complete_text.trimEnd(),bt=b.complete_text.trimEnd();let f=at,r=bt;for(const [x,y]of c.replacements)f=f.replaceAll(x,y);for(const [x,y]of c.replacements.slice().reverse())r=r.replaceAll(y,x);check(\"copy/\"+c.current_name+\"/forward\",f===bt,{old:H(at),current:H(bt)});check(\"copy/\"+c.current_name+\"/reverse\",r===at,\"Zero helper novelty.\");return {...c,donor_source:docs.get(c.module).source,original:a,current:b,comparison_boundary:\"Full spans retained; only terminal whitespace removed for comparison.\"};});\n const transforms=cfg.record_transforms.map(t=>{\n  const a=get(\"P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh\",t.old_name),b=now(\"original\",t.new_name);\n  check(\"record/\"+t.new_name+\"/old\",a.complete_text.trimEnd()===t.old_complete_text,a.complete_pin);check(\"record/\"+t.new_name+\"/current\",b.complete_text.trimEnd()===t.current_complete_text,b.complete_pin);\n  let expected=t.old_complete_text.replaceAll(t.old_name,t.new_name);\n  if(t.kind===\"TERMINAL_APPEND_SAME_BIT_ONE\")expected+=t.exact_added_suffix;\n  else if(t.kind===\"HISTORY_TERMINAL_RENAME\")expected=expected.replaceAll(\"C2TerminalBZeroSeventhSource\",\"C2TerminalBZeroExcludedSource\");\n  else expected=expected.replaceAll(\"IncomingSeventeenC2BZeroOneZero\",\"IncomingSeventeenC2BZeroSeventh\").replaceAll(\"OriginalC2BZeroSeventhHistory\",\"OriginalC2BZeroExcludedHistory\");\n  check(\"record/\"+t.new_name+\"/whole_preservation\",expected===t.current_complete_text,t.kind);return {...t,old:a,current:b};\n });\n const scalar=now(\"scalar\",\"eighth_upstream_cases\"),actual=now(\"actual\",\"emitted_bzero_eighth_impossible\"),bound=now(\"original\",\"coupled_source_eighth\"),attach=now(\"original\",\"refine_original_c2_bzero_excluded\"),last=now(\"original\",\"first_hit_k1_c2_bzero_excluded\");\n check(\"scalar/next_bit_bounds\",[\"hsigma\",\"halpha\",\"hbeta\",\"hnw\",\"hnz\",\"hny\",\"hnb\",\"hnv\",\"hnu\",\"hnq\"].every(n=>scalar.header.includes(\"(\"+n+\" : \")),\"All supplied next reverse carries bounded.\");\n check(\"scalar/source_nine\",scalar.complete_text.includes(\"z≤6 ∨ z=9\")&&scalar.complete_text.includes(\"have hbd0 : bd=0\"),\"Source-nine branch explicitly contradicted.\");\n check(\"actual/full_maps\",[\"hwz\",\"hzy\",\"hybd\",\"hbdv\",\"hvu\",\"huq\",\"hqr\",\"hrh\",\"hha\",\"haf\",\"hfe\"].every(n=>actual.header.includes(\"(\"+n+\" : ∀ i,\")),\"Eleven SAME full maps.\");\n check(\"actual/seventh_frame\",actual.header.includes(\"(seventh : OneZeroSeventhFrame K V J w z y bd v u q r)\"),\"Full prior frame.\");\n check(\"actual/word_frame\",actual.header.includes(\"(word : EmittedNineWordFrame L J p e f a h r q u)\"),\"Original complete-word consequences.\");\n check(\"actual/eighth_indices\",[\"w (K-8)\",\"z (V-8)\",\"y (V-8)\",\"bd (V-8)\",\"v (V-8)\",\"u (J-8)\",\"q (J-8)\"].every(x=>actual.complete_text.includes(\"DecimalDigits.carry \"+x)),\"Exact reflected widths.\");\n check(\"actual/both_fifth_cases\",actual.complete_text.includes(\"rcases word.fifth_cases with hzero | honecase\")&&actual.complete_text.includes(\"rcases hzero.2.2 with hleft | hright\"),\"Both source-nine alternatives retained.\");\n check(\"actual/downstream_conflict\",[\"have hf6 : f 6≤3\",\"have he6 : e 6≤8\",\"have heRev6 : DecimalDigits.carry e (L-6)=1\",\"eo_reverse e L 6\"].every(x=>actual.complete_text.includes(x)),\"Same e reflected upper-one versus eighth-derived bound.\");\n check(\"original/same_R_bound\",bound.header.includes(\"(old : BZeroGrowingEarlierCoupled t L j digits)\")&&bound.header.includes(\"(hs6 : columnSum digits L 6=9)\")&&bound.complete_text.includes(\"hnew.2.2.2.1\"),\"No prefix-only earlier replacement.\");\n check(\"original/both_R_values\",bound.complete_text.includes(\"columnSum earlier K 6=6 ∨ columnSum earlier K 6=15\"),\"Both R seventh cases retained.\");\n check(\"original/derived_eighth_bound\",attach.complete_text.includes(\"((t-11)-1) K j digits (hcoupled hb0) hsev.source_seventh\"),\"Exact original time and source.\");\n check(\"original/no_extra_premise\",attach.header.includes(\"(old : OriginalC2BZeroSeventhHistory\")&&!attach.header.includes(\"hs7\"),\"No new original width, age or eighth premise.\");\n check(\"original/same_bit_append\",attach.complete_text.includes(\"honezero,hseventh,?_⟩\")&&attach.complete_text.includes(\"by_cases hb1 : bits=1\"),\"Only b=1 appended.\");\n check(\"original/sole_first_hit\",last.header.includes(\"(hseg : FirstHitSegment t W L g d)\")&&last.complete_text.includes(\"⟨p,K,incoming_seventeen_c2_bzero_excluded t W L K g d p h⟩\"),\"Same p,K retained.\");\n for(const [from,to]of cfg.projection_chain){const d=selected.flatMap(x=>x.selected_interfaces).find(x=>x.name===from);check(\"projection/\"+from,!!d&&d.complete_text.includes(\"previous : \"+to+\" \"),{from,to});}\n let pf=prep.old,pr=prep.current;for(const x of prep.replacements)pf=pf.replace(x.old,x.current);for(const x of prep.replacements.slice().reverse())pr=pr.replace(x.current,x.old);\n check(\"preparation/forward\",pf===prep.current&&same(H(prep.current),cfg.sources[1].source),H(prep.current));check(\"preparation/reverse\",pr===prep.old,H(prep.old));\n const pending=parent.pending_source_dependencies.concat(parent.sources.map(s=>({module:s.module,source:s.source,imports:s.imports,status:cfg.parent_status,intake:cfg.parent_intake,index:cfg.parent_index}))).map(d=>d.module===repair.module?{...d,source:repair.current_source,status:\"CURRENT075_REPAIR_NATIVE_NEVER_STARTED\",intake:cfg.wordscalar_repair_intake,index:cfg.wordscalar_repair_index,original_source_history:d,original075_history:repair.complete_reversible_delta.original_native_history,repair_contract:cfg.input_pins.wordscalar_repair,repair_peer:cfg.wordscalar_repair_peer}:d);\n const known=new Map(parent.accepted_provider_closure.concat(pending,sources).map(d=>[d.module,d]));\n check(\"pending/unique\",new Set(pending.map(d=>d.module)).size===pending.length,pending.length);\n const direct=sources.flatMap(s=>s.imports.map(module=>({from:s.module,module,source:known.get(module)?.source,status:known.get(module)?.status||known.get(module)?.native_status||\"INHERITED_ACCEPTED\"})));\n for(const d of direct)check(\"dependency/\"+d.from+\"->\"+d.module,!!d.source,d.source);\n const operations={native:0,compiler:0,checker:0,imported_audit:0,codec:0,inverse_enumeration:0,old_author_reproduction:0,old_peer_reproduction:0,branch_ref_changes:0};\n const contract={schema:\"p196.orbit.c2-eighth-original-exclusion.full-source-api.v1\",status:\"SOURCE_COMPLETE_NATIVE_NEVER_STARTED_INDEPENDENT_PEER_PENDING\",sources,defining_documents:selected,selected_interface_count:selected.reduce((n,d)=>n+d.selected_interfaces.length,0),attributed_exact_copies:copies,original_record_transforms:transforms,scope:cfg.scope,source_preparation_history:prep,accepted_basis:parent.accepted_basis,accepted_ledger:parent.accepted_ledger,accepted_provider_closure:parent.accepted_provider_closure,accepted_closure_qualification:\"Exact inherited185 tuples only; no provider rebuild/replay/object codec.\",pending_source_dependencies:pending,direct_import_bindings:direct,external_imports:parent.external_imports,inherited_authorities:{parent_contract:cfg.input_pins.parent_contract,ancestor_contract:cfg.input_pins.ancestor_contract,parent_intake:cfg.parent_intake,parent_index:cfg.parent_index,wordscalar_current_repair:cfg.input_pins.wordscalar_repair,wordscalar_current_peer:cfg.wordscalar_repair_peer,old_author237_365_180_318_216:\"REUSED_NOT_RERUN\",old_peers:\"REUSED_NOT_RERUN\"},operations};\n const report={schema:\"p196.orbit.c2-eighth-original-exclusion.author-bindings.v1\",status:rows.every(r=>r.pass)?\"PASS\":\"FAIL\",checks:rows.length,failures:rows.filter(r=>!r.pass),rows,scope:cfg.scope,qualification:\"Current source/API metadata bindings only; no Lean or native mathematical admission.\",operations};\n const cr=JSON.stringify(contract,null,2)+\"\\n\",rr=JSON.stringify(report,null,2)+\"\\n\";\n const targets={schema:\"p196.orbit.c2-eighth-original-exclusion.targets.v1\",status:\"SOURCE_ONLY_PEER_UNASSIGNED\",native_owner:\"/root\",source_count:3,public_export_count:7,targets:sources.map(s=>({key:s.key,module:s.module,namespace:s.namespace,source:s.source,imports:s.imports,endpoints:s.ordered_public_endpoints,ordered_public_endpoints:s.ordered_public_endpoints,ordered_audit_endpoints:s.ordered_public_endpoints,current_source_invocations:0,prior_source_invocation_count:0,prior_native_calls:{strict:0,replay:0,audit:0},expected_object:null,native_status:\"NEVER_STARTED\",source_peer_status:\"UNASSIGNED\",current_complete_contract:H(cr),author_metadata_audit:H(rr),required_exact_sources:s.imports.map(m=>({module:m,source:known.get(m).source,status:known.get(m).status||known.get(m).native_status||\"INHERITED_ACCEPTED\"})),technical_target:s.module===cfg.sources[0].module,attributed_helper_novelty:0})),dependency_order:sources.map(s=>s.module),existing_pending_before_execution:pending,conditional_original_bzero_source_claim:\"SAME supplied source bit b=1; all complete old history fields retained\",native_bzero_exclusion_admitted:false,whole_C2_closed:false,global_orbit_closed:false};\n return {contract,targets,report};\n}"
  },
  "entrypoint": "eval(functions.build)(raw_inputs, helper)",
  "operations": "Current source/API bindings only; no native, inverse enumeration, old reproduction or codec."
}
