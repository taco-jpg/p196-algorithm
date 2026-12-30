{
  "schema": "p196.orbit.c2-zero-one.helpers.v1",
  "configuration": {
    "schema": "p196.orbit.c2-zero-one.configuration.v1",
    "sources": [
      {
        "role": "scalar",
        "key": "orbit-c2-bzero-zero-one-scalar",
        "module": "P196.Actual196C2BZeroZeroOneScalar",
        "source": {
          "blob": "2bd429649aa754f9a93e0a39a00593257ba783ec",
          "sha256": "81529f591832ef3513efaaa8a9a718fd025cee162d324f3e82213f2fdc163430",
          "bytes": 4721
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroZeroOneScalar.zero_one_seventh_cases",
          "Actual196C2BZeroZeroOneScalar.zero_one_first_seventh_eighth_impossible"
        ]
      },
      {
        "role": "actual",
        "key": "orbit-c2-bzero-zero-one-obstruction",
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "source": {
          "blob": "6badcef3434e45f34dc3c6b94a8d6695742d1c33",
          "sha256": "f83f8555bbb2866204a5a34fa4fbb8c7a7dd5f0fa96aaccee73efd4a87005c40",
          "bytes": 28716
        },
        "ordered_public_endpoints": [
          "Actual196C2BZeroZeroOneObstruction.emitted_zero_one_impossible"
        ]
      },
      {
        "role": "original",
        "key": "orbit-original-c2-bzero-one-zero",
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero",
        "source": {
          "blob": "bc7a8a14ea6b8458de26b0449b4c50a15c2b843e",
          "sha256": "ea5c8b738dd4b17c88448a1e49a5cdf3748ceedfeb66229cc2db0b752ffa3d27",
          "bytes": 16173
        },
        "ordered_public_endpoints": [
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero.refine_original_c2_bzero_one_zero",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero.original_c2_bzero_one_zero_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero.incoming_seventeen_c2_bzero_one_zero",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero.incoming_seventeen_c2_bzero_one_zero_preserves_history",
          "Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero.first_hit_k1_c2_bzero_one_zero"
        ]
      }
    ],
    "input_pins": {
      "scalar": {
        "blob": "2bd429649aa754f9a93e0a39a00593257ba783ec",
        "sha256": "81529f591832ef3513efaaa8a9a718fd025cee162d324f3e82213f2fdc163430",
        "bytes": 4721
      },
      "actual": {
        "blob": "6badcef3434e45f34dc3c6b94a8d6695742d1c33",
        "sha256": "f83f8555bbb2866204a5a34fa4fbb8c7a7dd5f0fa96aaccee73efd4a87005c40",
        "bytes": 28716
      },
      "original": {
        "blob": "bc7a8a14ea6b8458de26b0449b4c50a15c2b843e",
        "sha256": "ea5c8b738dd4b17c88448a1e49a5cdf3748ceedfeb66229cc2db0b752ffa3d27",
        "bytes": 16173
      },
      "parent_contract": {
        "blob": "956d676f46fdba006a1c1985aab0c735ed4043df",
        "sha256": "57da74a0e0e3ce4e330d73789d32e23060afd837a74809311caa7052223ec4b8",
        "bytes": 815919
      },
      "window_contract": {
        "blob": "c77503f8eee81bd228a9a44d78e9564d42eec1fe",
        "sha256": "8cf317f2ba9787fdd842997f8f62978a433d9d0ef959641d92a5ee62ce71a44c",
        "bytes": 1169169
      },
      "emitted_contract": {
        "blob": "cfe33907d4e30be50ad36097bfedf631669b3632",
        "sha256": "731a1f13161d8b6ccb662ebbe9694c35c1e7acf21674a148c90aa57976f58c90",
        "bytes": 912742
      },
      "scalar_static_delta": {
        "blob": "cb932bf30826dc161c4231752cba331de7a1b21b",
        "sha256": "9136a1474b776dc0f8783bffde7d51dded7cad5460431ae43c0bacff61cd7fb2",
        "bytes": 10678
      },
      "actual_static_delta": {
        "blob": "be240698afccc602fa4f06fc1731d217e319014f",
        "sha256": "ca382cc1120cc69bddc603eb6a771d18e6035b6eeb68dbcf40955a6073205771",
        "bytes": 59702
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
        "module": "P196.Actual196OneGrowthFirstHitWord",
        "names": [
          "digitWeight",
          "LowGrowthWord"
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
          "GrowingEarlier",
          "IncomingPredecessor"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitGrowingZero",
        "names": [
          "IncomingWithGrowingNines"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitGrowingNineProfiles",
        "names": [
          "IncomingWithGrowingNineProfiles"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitGrowingWindows",
        "names": [
          "IncomingWithOrdinaryWindows"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitNineEighteen",
        "names": [
          "IncomingWithEighteenHistory"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitEighteenNongrowing",
        "names": [
          "IncomingWithNineNineAncestry"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitNineNinePredecessors",
        "names": [
          "IncomingWithNineNinePredecessors"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitNineZeroExclusion",
        "names": [
          "IncomingWithoutEighteenZeroZero"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenRestriction",
        "names": [
          "SeventeenLowHistory",
          "IncomingSeventeenRestricted"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenHighModes",
        "names": [
          "IncomingSeventeenComplete"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenBoundary",
        "names": [
          "OneFourEarlier",
          "IncomingSeventeenBoundary"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenHighFirstPort",
        "names": [
          "IncomingSeventeenHighFirstPort"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenHighNongrowingExclusion",
        "names": [
          "IncomingSeventeenHighGrowing"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenWordCoupling",
        "names": [
          "IncomingSeventeenWordCoupled"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion",
        "names": [
          "OriginalLowC2Attachment",
          "OriginalC2NongrowingHistory",
          "IncomingSeventeenLargeC2Refined",
          "incoming_seventeen_large_c2_refined"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction",
        "names": [
          "IncomingSeventeenC2SourceRestricted"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction",
        "names": [
          "IncomingSeventeenC2SixthRestricted"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming",
        "names": [
          "BZeroGrowingEarlier",
          "IncomingSeventeenC2BZeroRestricted"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths",
        "names": [
          "BZeroSixthCases",
          "IncomingSeventeenC2BZeroSixths",
          "prefix_four_frame",
          "reverse_frame",
          "growing_emission",
          "nongrowing_emission"
        ]
      },
      {
        "module": "P196.Actual196C2BOneGrowingRestriction",
        "names": [
          "BOneIncomingHistory"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneIncoming",
        "names": [
          "IncomingSeventeenC2BOneIncoming"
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
          "BZeroGrowingEarlierReduced",
          "IncomingSeventeenC2BZeroEarlier"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing",
        "names": [
          "BZeroGrowingEarlierForced",
          "IncomingSeventeenC2BZeroForcedGrowing"
        ]
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled",
        "names": [
          "BZeroGrowingEarlierCoupled",
          "IncomingSeventeenC2BZeroCoupled",
          "NineFourteenNineCoupledHistory"
        ]
      },
      {
        "module": "P196.Actual196FourteenSourceEighteenZeroReturnStructure",
        "names": [
          "SameNongrowingFourStep"
        ]
      },
      {
        "module": "P196.Actual196C2NongrowingSixColumnObstruction",
        "names": [
          "excludedSixthRoots"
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
          "C2TerminalBZeroEmittedNineSource",
          "OriginalC2BZeroEmittedNineHistory",
          "IncomingSeventeenC2BZeroEmittedNine",
          "first_hit_k1_c2_bzero_emitted_nine"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindowScalar",
        "names": [
          "EmittedWordFifthCases",
          "emitted_word_fifth_cases",
          "EmittedOuterPortCases",
          "emitted_outer_port_cases"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "names": [
          "EmittedNineWordFrame",
          "emitted_word_from_outer_and_maps",
          "ew_prefix_four",
          "ew_reverse",
          "ew_growing",
          "ew_nongrowing",
          "ew_prefix_four_of_three"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroGrowingTerminalRestriction",
        "names": [
          "CoupledGrowingResidual"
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
          "C2TerminalBZeroComplementarySource",
          "OriginalC2BZeroComplementaryHistory",
          "IncomingSeventeenC2BZeroComplementary",
          "first_hit_k1_c2_bzero_complementary_ports"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneScalar",
        "names": [
          "ZeroOneSeventhCases",
          "zero_one_seventh_cases",
          "zero_one_first_seventh_eighth_impossible"
        ]
      },
      {
        "module": "P196.Actual196C2BZeroZeroOneObstruction",
        "names": [
          "emitted_zero_one_impossible"
        ]
      }
    ],
    "copies": [
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_prefix_four",
        "current_role": "actual",
        "current_name": "zo_prefix_four",
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_reverse",
        "current_role": "actual",
        "current_name": "zo_reverse",
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_growing",
        "current_role": "actual",
        "current_name": "zo_growing",
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_nongrowing",
        "current_role": "actual",
        "current_name": "zo_nongrowing",
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_prefix_four_of_three",
        "current_role": "actual",
        "current_name": "zo_prefix_four_of_three",
        "novelty": 0
      },
      {
        "module": "P196.Actual196C2BZeroEmittedWindow",
        "original_name": "ew_growing",
        "current_role": "original",
        "current_name": "zo_original_growing",
        "novelty": 0
      }
    ],
    "parent_intake": {
      "blob": "6e8c6b76af5b90c29a798587907c4479a3d5c5b6",
      "sha256": "919afcf6be00a622618f022d3c29175777c13eeb36b6bbc88823f37fdbbe5dbe",
      "bytes": 16215
    },
    "parent_index": {
      "blob": "ed3dce325900ab23952c3bff900a4b8a409b7e73",
      "sha256": "33b445a3620f2b1e9580e6a944115894a9bbfac2d9083d51ac861a5276192e1e",
      "bytes": 2839
    },
    "parent_status": "SOURCE_COMPLETE_NATIVE_NEVER_STARTED_PEER_PENDING",
    "inherited_peer_window": {
      "status": "CLOSED_PASS_CURRENT_SOURCE_API_NATIVE_PENDING",
      "review": {
        "blob": "9ae9f5b250f4ece80f62ae78b00ca5f8af0947a9",
        "bytes": 41745
      },
      "intake": "941eca1d9102cd7814581ef42bc9adb51b30fae7",
      "index": "578629e3861092ca8cb8c7cdd8ae006744271bf0",
      "qualified_targets": "aecfa943fad62a5b77edc36f9dd5ce817439b9c4",
      "count": 460,
      "author318_repeated": false,
      "old293_repeated": false,
      "native_invocations": 0
    },
    "record_transforms": [
      {
        "kind": "EXACT_OLD_TERMINAL_PLUS_DERIVED_BZERO_SUFFIX",
        "old_source": {
          "blob": "b521d0022e9ae290384f11ca049bace84ba7a09f",
          "sha256": "19982e8a1819de4f508110ef6972cb0ba9582c2d16a163db98792ba2b5c458eb",
          "bytes": 10507
        },
        "old_name": "C2TerminalBZeroComplementarySource",
        "new_name": "C2TerminalBZeroOneZeroSource",
        "old_complete_text": "def C2TerminalBZeroComplementarySource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6)))",
        "current_complete_text": "def C2TerminalBZeroOneZeroSource\n    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=\n  ∃ digits K a b c n m,\n    Canonical (orbit 196 (t-1)) digits K ∧\n    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧\n    nextWidth (columnSum digits K) K=V ∧\n    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧\n    DecimalDigits.carry (columnSum digits K) K=1 ∧\n    wordPrefix (columnSum digits K) 5=\n      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧\n    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧\n    DecimalDigits.carry (columnSum digits K) 1=1 ∧\n    DecimalDigits.carry (columnSum digits K) 2=a ∧\n    DecimalDigits.carry (columnSum digits K) 3=b ∧\n    DecimalDigits.carry (columnSum digits K) 4=c ∧\n    DecimalDigits.carry (columnSum digits K) 5=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧\n    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧\n    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧\n    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧\n    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧\n    SevenColumn.carry (columnSum digits K 4) m=n ∧\n    9≤K ∧\n    wordPrefix (columnSum digits K) 6 ∉\n      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧\n    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧\n    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧\n    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧\n    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧\n    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧\n    (b=0 →\n      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)\n        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧\n      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)\n        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧\n    (b=0 →\n      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)\n        (columnSum frow L) (columnSum arow L) (columnSum h J)\n        (columnSum r J) (columnSum q J) (columnSum u J)) ∧\n    (b=0 →\n      EmittedComplementaryPortCases (columnSum u J 5)\n        (DecimalDigits.carry (columnSum u J) (J-6))\n        (DecimalDigits.carry (columnSum q J) (J-6))\n        (DecimalDigits.carry (columnSum r J) (J-6))) ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1))))",
        "exact_added_suffix": " ∧\n    (b=0 →\n      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧\n      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧\n        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨\n       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧\n        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨\n         DecimalDigits.carry (columnSum r J) (J-6)=1))))"
      },
      {
        "kind": "EXACT_OLD_HISTORY_WITH_TERMINAL_TYPE_REPLACEMENT",
        "old_source": {
          "blob": "b521d0022e9ae290384f11ca049bace84ba7a09f",
          "sha256": "19982e8a1819de4f508110ef6972cb0ba9582c2d16a163db98792ba2b5c458eb",
          "bytes": 10507
        },
        "old_name": "OriginalC2BZeroComplementaryHistory",
        "new_name": "OriginalC2BZeroOneZeroHistory",
        "old_complete_text": "def OriginalC2BZeroComplementaryHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroComplementarySource (t-11) V j J L z y b v u q r h arow p erow frow",
        "current_complete_text": "def OriginalC2BZeroOneZeroHistory\n    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=\n  OriginalC2NongrowingHistory (t-8) V v ∧\n  ∃ b y z j, j<2 ∧\n    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧\n    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧\n    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧\n    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧\n    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧\n    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧\n    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧\n    C2TerminalBZeroOneZeroSource (t-11) V j J L z y b v u q r h arow p erow frow"
      },
      {
        "kind": "EXACT_INCOMING_RECORD_WITH_PREVIOUS_AND_REFINEMENT_TYPE_REPLACEMENT",
        "old_source": {
          "blob": "b521d0022e9ae290384f11ca049bace84ba7a09f",
          "sha256": "19982e8a1819de4f508110ef6972cb0ba9582c2d16a163db98792ba2b5c458eb",
          "bytes": 10507
        },
        "old_name": "IncomingSeventeenC2BZeroComplementary",
        "new_name": "IncomingSeventeenC2BZeroOneZero",
        "old_complete_text": "structure IncomingSeventeenC2BZeroComplementary\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroEmittedWindow t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroComplementaryHistory (t-2) K V J p e f a h r q u v",
        "current_complete_text": "structure IncomingSeventeenC2BZeroOneZero\n    (t W L K : Nat) (g d p : Nat → Nat) : Prop where\n  previous : IncomingSeventeenC2BZeroComplementary t W L K g d p\n  original_c2 : GrowingEarlier W K p g →\n    ∀ s J V e f a h r q u v,\n      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →\n      OriginalC2BZeroOneZeroHistory (t-2) K V J p e f a h r q u v"
      }
    ],
    "new_projection_edges": [
      [
        "IncomingSeventeenC2BZeroComplementary",
        "IncomingSeventeenC2BZeroEmittedWindow"
      ],
      [
        "IncomingSeventeenC2BZeroEmittedWindow",
        "IncomingSeventeenC2BZeroEmittedNine"
      ]
    ],
    "scope": [
      "The complete previous complementary history and every chosen actual witness, width, time, full map and original parameter remain.",
      "Only original b=0 is strengthened; every b=1 alternative and all unrelated first-hit modes remain.",
      "The retained SAME growing R predecessor has sixth coefficient12. Its full map gives source w seventh<=12; this is derived, never a new original hypothesis.",
      "The zero-one delta/epsilon case retains kappa=0 and lam=1 from the old word frame.",
      "The SAME original a/f/e/p maps force a sixth14, a reverse-six0, f/e sixth9, p sixth18, and all exact lower/reflected carries used later.",
      "The seventh scalar result has two alternatives, preserving every next reflected carry and the valid emitted-nine boundary.",
      "The first seventh alternative contradicts the SAME following-column w/z/y/bd/v/u maps at index7; no earlier orbit entrance is introduced.",
      "The second seventh alternative gives the original p nextColumns values11 and18 at adjacent indices5,6; their digit weights violate the retained LowGrowthWord ordinary window.",
      "Every seventh/eighth index guard follows from original source K>=9 and the SAME K+1=V, V+1=J, J+1=L steps.",
      "The original language guard is recovered from the existing IncomingPredecessor on the SAME p,K; the existing complete projection chain is reused with the new wrapper edges.",
      "The new terminal suffix retains exactly three original port tuples: (1,0,0,1),(1,0,1,0),(1,0,1,1).",
      "Both complete-record reverse projections retain all old existential witnesses, histories, modes, tails and previous b0/b1 restrictions.",
      "The final endpoint takes only the unchanged FirstHitSegment premise; no extra original age, width, word or shape hypothesis.",
      "Six renamed private utilities have zero helper novelty; original author318/180/216 and closed peers are not repeated.",
      "Both source-preparation binder corrections preserve complete original published bytes and exact reversible full-source deltas; there was no compiler diagnostic or native invocation.",
      "All current sources and pending project prerequisites remain native-unadmitted. No whole b0, C2 or global orbit closure is claimed."
    ]
  },
  "functions": {
    "identity": "function identity(text) {\n const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));\n const rotl=(x,n)=>(x<<n)|(x>>>(32-n));\n const rotr=(x,n)=>(x>>>n)|(x<<(32-n));\n const hex=a=>a.map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");\n function padded(bytes){const a=bytes.slice(),bits=bytes.length*8;a.push(128);while(a.length%64!==56)a.push(0);for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(bits/2**(i*8))&255:(bits>>>(i*8))&255);return a;}\n function sha1(bytes){const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<80;i++)w[i]=rotl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=h;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D;const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;const t=(rotl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rotl(B,30);B=A;A=t;}[A,B,C,D,E].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n function sha256(bytes){const a=padded(bytes),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],w=new Array(64);\n for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const t1=(H+(rotr(E,6)^rotr(E,11)^rotr(E,25))+((E&F)^(~E&G))+k[i]+w[i])|0;const t2=((rotr(A,2)^rotr(A,13)^rotr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}[A,B,C,D,E,F,G,H].forEach((x,i)=>h[i]=(h[i]+x)|0);}return hex(h);}\n const bytes=utf8(text);return {blob:sha1(utf8(\"blob \"+bytes.length+\"\\0\").concat(bytes)),sha256:sha256(bytes),bytes:bytes.length};\n}",
    "extract": "function extract(raw,H) {\n const re=/^(private\\s+)?(theorem|def|structure|lemma)\\s+([A-Za-z_][A-Za-z0-9_'.]*)/gm, matches=[...raw.matchAll(re)],ns=raw.match(/^namespace\\s+(\\S+)/m)?.[1]||\"\";\n return matches.map((m,i)=>{let end=i+1<matches.length?matches[i+1].index:raw.length;const cmd=/^(?:#print|end\\b)/m.exec(raw.slice(m.index,end));if(cmd)end=m.index+cmd.index;let text=raw.slice(m.index,end).trimEnd();let n=text.indexOf(\":=\");let boundary=\"explicit :=\";if(n<0&&m[2]===\"structure\"){n=text.indexOf(\"where\");boundary=\"structure where\";}if(n<0){const eq=/\\n\\s*\\|/.exec(text);n=eq?eq.index:text.length;boundary=\"equation declaration\";}const header=text.slice(0,n).trimEnd();return{name:m[3],qualified_name:ns?ns+\".\"+m[3]:m[3],kind:m[2],visibility:m[1]?\"private\":\"public\",start:m.index,end:m.index+text.length,header,header_boundary:boundary,header_pin:H(header),complete_text:text,complete_pin:H(text)};});\n}",
    "build": "function build(raw,helper){\n const H=eval(\"(\"+helper.functions.identity+\")\"),E=eval(\"(\"+helper.functions.extract+\")\"),cfg=helper.configuration;\n const rows=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});\n for(const [role,pin]of Object.entries(cfg.input_pins))check(\"input/\"+role,same(H(raw[role]),pin),pin);\n const parent=JSON.parse(raw.parent_contract),window=JSON.parse(raw.window_contract),emitted=JSON.parse(raw.emitted_contract);\n const sources=cfg.sources.map(s=>{\n  const text=raw[s.role],decls=E(text,H),namespace=text.match(/^namespace\\s+(\\S+)/m)[1],imports=[...text.matchAll(/^import\\s+(\\S+)/gm)].map(m=>m[1]);\n  const endpoints=decls.filter(d=>d.kind===\"theorem\"&&d.visibility===\"public\").map(d=>d.qualified_name);\n  const prints=[...text.matchAll(/^#print axioms\\s+(\\S+)/gm)].map(m=>m[1].includes(\".\")?m[1]:namespace+\".\"+m[1]);\n  check(\"source/\"+s.role+\"/identity\",same(H(text),s.source),s.source);\n  check(\"source/\"+s.role+\"/exports\",same(endpoints,s.ordered_public_endpoints)&&same(prints,endpoints),endpoints);\n  check(\"source/\"+s.role+\"/hygiene\",!/(?<![A-Za-z0-9_])(?:sorry|admit|axiom|native_decide)(?![A-Za-z0-9_])/.test(text),\"No forbidden raw token.\");\n  check(\"source/\"+s.role+\"/strict_policy\",text.includes(\"set_option autoImplicit false\")&&text.includes(\"set_option Elab.async false\")&&!/set_option\\s+(?:linter|warningAsError)/.test(text),\"No strict-policy override.\");\n  for(const d of decls){\n   check(\"declaration/\"+s.role+\"/\"+d.name+\"/whole\",text.slice(d.start,d.end)===d.complete_text&&same(H(d.complete_text),d.complete_pin),d.complete_pin);\n   check(\"declaration/\"+s.role+\"/\"+d.name+\"/header\",d.complete_text.startsWith(d.header)&&same(H(d.header),d.header_pin),d.header_pin);\n  }\n  return {key:s.key,module:s.module,namespace,source:s.source,complete_source:text,imports,ordered_public_endpoints:endpoints,declarations:decls,current_source_invocations:0,prior_source_invocation_count:0,native_status:\"NEVER_STARTED\",expected_object:null};\n });\n const docs=new Map();\n for(const P of [emitted,window,parent,{sources,defining_documents:[]}]){\n  for(const d of P.defining_documents.concat(P.sources.map(s=>({...s,selected_interfaces:s.declarations})))){\n   const prev=docs.get(d.module);\n   if(prev){\n    if(prev.complete_source!==d.complete_source||!same(prev.source,d.source))throw Error(\"Conflicting complete text \"+d.module);\n    const merged=new Map((prev.selected_interfaces||[]).map(x=>[x.name,x]));\n    for(const x of d.selected_interfaces||[])if(!merged.has(x.name))merged.set(x.name,x);\n    docs.set(d.module,{...prev,selected_interfaces:[...merged.values()]});\n   }else docs.set(d.module,d);\n  }\n }\n const old=(module,name)=>{\n  const d=docs.get(module);if(!d)throw Error(\"Missing defining source \"+module);\n  const x=(d.selected_interfaces||[]).find(x=>x.name===name)||E(d.complete_source,H).find(x=>x.name===name);\n  if(!x)throw Error(\"Missing exact interface \"+module+\".\"+name);return x;\n };\n const now=(role,name)=>sources.find(s=>s.module===cfg.sources.find(c=>c.role===role).module).declarations.find(d=>d.name===name);\n const selected=cfg.selection.map(sel=>{\n  const d=docs.get(sel.module);if(!d)throw Error(\"Missing document \"+sel.module);\n  check(\"document/\"+sel.module+\"/whole\",same(H(d.complete_source),d.source),d.source);\n  const picked=sel.names.map(name=>{\n   const x=old(sel.module,name),start=d.complete_source.indexOf(x.complete_text);\n   check(\"interface/\"+sel.module+\"/\"+name+\"/whole\",start>=0&&same(H(x.complete_text),x.complete_pin),x.complete_pin);\n   check(\"interface/\"+sel.module+\"/\"+name+\"/header\",x.complete_text.startsWith(x.header)&&same(H(x.header),x.header_pin),x.header_pin);\n   return {...x,module:d.module,source:d.source,exact_start:start,exact_end:start+x.complete_text.length};\n  });\n  const accepted=parent.accepted_provider_closure.find(x=>x.module===sel.module);\n  if(accepted)check(\"document/\"+sel.module+\"/accepted_tuple\",same(accepted.source,d.source),{source:accepted.source,object:accepted.object});\n  return {module:d.module,source:d.source,complete_source:d.complete_source,requested_interfaces:sel.names,selected_interfaces:picked,accepted_binding:accepted||null,status:accepted?\"EXACT_INHERITED_ACCEPTED_TUPLE\":sources.some(x=>x.module===d.module)?\"CURRENT_NATIVE_PENDING\":\"EXISTING_NATIVE_PENDING\"};\n });\n const copies=cfg.copies.map(c=>{\n  const a=old(c.module,c.original_name),b=now(c.current_role,c.current_name);\n  const at=a.complete_text.trimEnd(),bt=b.complete_text.trimEnd();\n  check(\"copy/\"+c.current_name+\"/forward\",at.replaceAll(c.original_name,c.current_name)===bt,{old:H(at),current:H(bt)});\n  check(\"copy/\"+c.current_name+\"/reverse\",bt.replaceAll(c.current_name,c.original_name)===at,\"Exact complete declaration after recorded terminal-whitespace boundary.\");\n  return {...c,donor_source:docs.get(c.module).source,original:a,current:b,comparison_boundary:\"Both exact complete source spans are retained; only terminal whitespace is removed for declaration comparison.\",novelty:0};\n });\n const recordTransforms=cfg.record_transforms.map(r=>{\n  const c=now(\"original\",r.new_name),p=old(\"P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroComplementaryPorts\",r.old_name);\n  check(\"record/\"+r.new_name+\"/old_exact\",p.complete_text.trimEnd()===r.old_complete_text,{source:r.old_source,whole:p.complete_pin});\n  check(\"record/\"+r.new_name+\"/current_exact\",c.complete_text.trimEnd()===r.current_complete_text,c.complete_pin);\n  if(r.kind===\"EXACT_OLD_TERMINAL_PLUS_DERIVED_BZERO_SUFFIX\"){\n   check(\"record/\"+r.new_name+\"/prefix_all_old\",r.current_complete_text===r.old_complete_text.replaceAll(r.old_name,r.new_name)+r.exact_added_suffix,\"Exact old fields precede the derived conditional suffix.\");\n  }else if(r.kind===\"EXACT_OLD_HISTORY_WITH_TERMINAL_TYPE_REPLACEMENT\"){\n   check(\"record/\"+r.new_name+\"/all_witnesses\",r.current_complete_text===r.old_complete_text.replaceAll(r.old_name,r.new_name).replaceAll(\"C2TerminalBZeroComplementarySource\",\"C2TerminalBZeroOneZeroSource\"),\"No existential witness/map change.\");\n  }else{\n   check(\"record/\"+r.new_name+\"/same_previous\",r.current_complete_text===r.old_complete_text.replaceAll(\"IncomingSeventeenC2BZeroComplementary\",\"IncomingSeventeenC2BZeroOneZero\").replaceAll(\"IncomingSeventeenC2BZeroEmittedWindow\",\"IncomingSeventeenC2BZeroComplementary\").replaceAll(\"OriginalC2BZeroComplementaryHistory\",\"OriginalC2BZeroOneZeroHistory\"),\"Only the wrapper and conditional result are strengthened.\");\n  }\n  return {...r,old:p,current:c};\n });\n const staticDeltas=[];\n for(const role of [\"scalar\",\"actual\"]){\n  const d=JSON.parse(raw[role+\"_static_delta\"]);\n  let forward=d.original_full_source,reverse=d.current_full_source;\n  for(const [i,r]of d.replacements.entries()){\n   check(\"static_delta/\"+role+\"/\"+i+\"/unique_old\",forward.split(r.before).length===2,H(r.before));\n   forward=forward.replace(r.before,r.after);\n  }\n  for(const r of d.replacements.slice().reverse())reverse=reverse.replace(r.after,r.before);\n  check(\"static_delta/\"+role+\"/forward\",forward===raw[role]&&same(H(forward),d.current_source),d.current_source);\n  check(\"static_delta/\"+role+\"/reverse\",reverse===d.original_full_source&&same(H(reverse),d.original_source),d.original_source);\n  check(\"static_delta/\"+role+\"/all_headers\",same(E(d.original_full_source,H).map(x=>x.header),E(raw[role],H).map(x=>x.header)),\"All declaration headers unchanged.\");\n  check(\"static_delta/\"+role+\"/no_native\",d.native_invocations===0,\"Static preparation only, no compiler diagnostic claimed.\");\n  staticDeltas.push({role,pin:cfg.input_pins[role+\"_static_delta\"],complete_delta:d});\n }\n const scalar=now(\"scalar\",\"zero_one_seventh_cases\");\n check(\"scalar/explicit_source_bound\",scalar.header.includes(\"(hw : w≤12)\"),\"Bound remains an explicit conditional scalar premise.\");\n check(\"scalar/all_next_bits\",[\"nw\",\"nz\",\"ny\",\"nb\",\"nv\",\"nu\",\"nq\",\"nr\",\"nh\",\"na\"].every(n=>scalar.header.includes(n+\"<2\")),\"All ten next reflected carries are bounded.\");\n check(\"scalar/two_cases\",now(\"scalar\",\"ZeroOneSeventhCases\").complete_text.includes(\"(nz=0 ∧ y=15 ∧ ny=1\")&&now(\"scalar\",\"ZeroOneSeventhCases\").complete_text.includes(\"(nz=1 ∧ y=16 ∧ ny=0\"),\"Both complete seventh alternatives retained.\");\n const actual=now(\"actual\",\"emitted_zero_one_impossible\"),original=now(\"original\",\"refine_original_c2_bzero_one_zero\"),bound=now(\"original\",\"coupled_source_seventh\");\n check(\"same_maps/twelve\",[\"hwz\",\"hzy\",\"hybd\",\"hbdv\",\"hvu\",\"huq\",\"hqr\",\"hrh\",\"hha\",\"haf\",\"hfe\",\"hepmap\"].every(n=>actual.header.includes(\"(\"+n+\" : ∀ i,\")),\"Twelve complete consecutive maps remain explicit.\");\n check(\"same_maps/original_word\",actual.header.includes(\"(hword : LowGrowthWord (nextColumns p L) (L+1))\"),\"The original complete-word guard is retained.\");\n check(\"same_maps/eighth_discharge\",actual.complete_text.includes(\"exact zero_one_first_seventh_eighth_impossible\")&&[\"w K 7\",\"z V 7\",\"y V 7\",\"bd V 7\",\"u J 7\"].every(s=>actual.complete_text.includes(\"zo_reverse \"+s)),\"Actual reflected transitions at index7 use width-8.\");\n check(\"same_maps/original_word_window\",actual.complete_text.includes(\"hword.2.1 5\")&&actual.complete_text.includes(\"nextColumns p L 5=11\")&&actual.complete_text.includes(\"nextColumns p L 6=18\"),\"Original adjacent ordinary window, not a bare-prefix word claim.\");\n check(\"source_bound/actual_derived\",bound.complete_text.includes(\"hnew.2.2.2.1\")&&bound.complete_text.includes(\"hcols 6 (by omega),hR5\")&&bound.header.includes(\"columnSum digits L 6≤12\"),\"Same earlier R sixth12 and full growing map.\");\n check(\"source_bound/exact_original_time\",original.complete_text.includes(\"coupled_source_seventh ((t-11)-1) K j digits (hcoupled hb0)\"),\"The exact retained Nat subtraction is used.\");\n check(\"original/widths_derived\",original.complete_text.includes(\"emitted_zero_one_impossible K V J L (by omega) hKV\")&&original.complete_text.includes(\"history.fourth_step history.boundary.width_step\"),\"Original K>=9 discharges all local guards.\");\n check(\"original/only_zero_case\",original.complete_text.includes(\"rcases hcomplementary hb0 with hzero | hone\")&&original.complete_text.includes(\"hword hzero.1\")&&original.complete_text.includes(\"· exact hone\"),\"Only the zero-one disjunct is contradicted.\");\n const incoming=now(\"original\",\"incoming_seventeen_c2_bzero_one_zero\");\n check(\"original/same_word_source\",incoming.complete_text.includes(\"have hemitted := old.previous.previous\")&&incoming.complete_text.includes(\"exact hcurrent.complete_source_language\")&&incoming.complete_text.includes(\"rw [hg.width]\"),\"Exact original p,K and existing language projection.\");\n for(const [from,to]of cfg.new_projection_edges){\n  const x=selected.flatMap(d=>d.selected_interfaces).find(x=>x.name===from);\n  check(\"projection/\"+from,!!x&&x.complete_text.includes(\"previous : \"+to+\" \"),{from,to});\n }\n const final=now(\"original\",\"first_hit_k1_c2_bzero_one_zero\");\n check(\"original/sole_first_hit\",final.header.includes(\"(hseg : FirstHitSegment t W L g d)\")&&final.complete_text.includes(\"⟨p,K,incoming_seventeen_c2_bzero_one_zero t W L K g d p h⟩\"),\"No extra original premise.\");\n const pending=parent.pending_source_dependencies.concat(parent.sources.map(s=>({module:s.module,source:s.source,imports:s.imports,status:cfg.parent_status,intake:cfg.parent_intake,index:cfg.parent_index})));\n const known=new Map(parent.accepted_provider_closure.concat(pending,sources).map(x=>[x.module,x]));\n const direct=sources.flatMap(s=>s.imports.map(module=>({from:s.module,module,source:known.get(module)?.source,status:known.get(module)?.status||known.get(module)?.native_status||\"INHERITED_ACCEPTED\"})));\n for(const d of direct)check(\"dependency/\"+d.from+\"->\"+d.module,!!d.source,d.source);\n check(\"dependency/pending_unique\",new Set(pending.map(x=>x.module)).size===pending.length,pending.length);\n const contract={schema:\"p196.orbit.c2-zero-one.full-source-api.v1\",status:\"SOURCE_COMPLETE_NATIVE_NEVER_STARTED_PEER_PENDING\",sources,defining_documents:selected,selected_interface_count:selected.reduce((n,d)=>n+d.selected_interfaces.length,0),attributed_exact_copies:copies,original_record_transforms:recordTransforms,static_source_preparation_deltas:staticDeltas,original_language_projection_chain:{inherited_complete_chain:window.original_language_projection_chain,new_wrapper_edges:cfg.new_projection_edges,old_peer_repeated:false},scope:cfg.scope,accepted_basis:parent.accepted_basis,accepted_ledger:parent.accepted_ledger,accepted_provider_closure:parent.accepted_provider_closure,accepted_closure_qualification:\"Inherited exact accepted185 provider tuples; no provider/object restoration or old proof execution.\",pending_source_dependencies:pending,direct_import_bindings:direct,external_imports:parent.external_imports,inherited_authorities:{parent_contract:cfg.input_pins.parent_contract,parent_intake:cfg.parent_intake,parent_index:cfg.parent_index,window_contract:cfg.input_pins.window_contract,emitted_contract:cfg.input_pins.emitted_contract,window_peer:cfg.inherited_peer_window,author318_180_216:\"REUSED_NOT_RERUN\",prior_emitted_peer293:\"REUSED_NOT_RERUN\"},operations:{native:0,compiler:0,checker:0,imported_audit:0,codec:0,inverse_enumeration:0,old_author_reproduction:0,old_peer_reproduction:0,branch_ref_changes:0}};\n const report={schema:\"p196.orbit.c2-zero-one.author-static-bindings.v1\",status:rows.every(r=>r.pass)?\"PASS\":\"FAIL\",checks:rows.length,failures:rows.filter(r=>!r.pass),rows,scope:cfg.scope,qualification:\"Current static source/API identity and preservation checks only. No Lean elaboration, native execution or inverse calculation.\"};\n const cr=JSON.stringify(contract,null,2)+\"\\n\",rr=JSON.stringify(report,null,2)+\"\\n\";\n const targets={schema:\"p196.orbit.c2-zero-one.targets.v1\",status:\"SOURCE_ONLY_PEER_PENDING\",native_owner:\"/root\",source_count:3,public_export_count:8,targets:sources.map(s=>({key:s.key,module:s.module,namespace:s.namespace,source:s.source,imports:s.imports,endpoints:s.ordered_public_endpoints,ordered_public_endpoints:s.ordered_public_endpoints,ordered_audit_endpoints:s.ordered_public_endpoints,current_source_invocations:0,prior_source_invocation_count:0,prior_native_calls:{strict:0,replay:0,audit:0},expected_object:null,native_status:\"NEVER_STARTED\",source_peer_status:\"PENDING_INDEPENDENT_FULL_SOURCE_API\",current_complete_contract:H(cr),author_metadata_audit:H(rr),required_exact_sources:s.imports.map(m=>({module:m,source:known.get(m).source,status:known.get(m).status||known.get(m).native_status||\"INHERITED_ACCEPTED\"})),actual_scope:s.module===cfg.sources[0].module?\"CONDITIONAL_SCALAR_NO_ORBIT_ENTRANCE\":s.module===cfg.sources[1].module?\"SAME_WORD_FULL_MAP_ZERO_ONE_CONTRADICTION\":\"ORIGINAL_FIRST_HIT_SAME_RECORD_STRENGTHENING\",technical_target:s.module===cfg.sources[0].module,historical_zero_credit_target:false,attributed_helper_novelty:0})),dependency_order:sources.map(s=>s.module),existing_pending_before_execution:pending,remaining_original_port_tuples:[[1,0,0,1],[1,0,1,0],[1,0,1,1]],whole_bzero_closed:false,whole_C2_closed:false};\n return {contract,targets,report};\n}",
    "reproduce": "function reproduce(raw,helper){return eval('('+helper.functions.build+')')(raw,helper);}"
  }
}
