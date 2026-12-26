#!/usr/bin/env python3
"""Fixed Source35 corridor22 scope; original279 accepted objects are read-only inputs."""
import json
_DATA = json.loads(r'''{
  "APPLICATION_PACKET": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-native",
  "APPLICATION_RUNTIME": "serotine90-source35-corridor-twenty-two-source-native",
  "APPLICATION_PROJECT": "serotine90_source35_corridor_twenty_two",
  "APPLICATION_WORKFLOW": ".github/workflows/serotine90-source35-corridor-twenty-two-source-native.yml",
  "APPLICATION_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "APPLICATION_BLOBS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": "0fe57aee29e7423938d8b60a2af8adb9fea6de10",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": "643057d6a4f06490c09a3438864e093ece3d9320",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": "50aea3e723c81869faf7758b1f6447c1acac1270",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": "b93ebaf5d90d95da12aae09b7411fe9e10455ccc",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": "f27964987062a5d989ad7db8163a71ed46d4eb87",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": "d4eae666d9f8719a5a9077cfe6d4769f6e12f769",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": "bd61465447976ca08b85d59c4fddc560e0a98f8f",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": "b07936a74528e567586536d967627390a55c33ea",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": "32f999dd4fd116deecc83315763c5e621a2666ed",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": "e1afccc2911805d9f5d9401f5c75ad8c7afc9c81",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": "4b366d86b4ca1320c788607e02ed26341ce9b906",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": "c76a1c50ce7429a4db18aac48aa4a74e439d9063",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": "b698b629b2b1284013695a299a5df6935b26d2c0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": "2c399ec02dad05f5b9f517e1357cb39e7523aa12",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": "8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": "d109976d9f33b38c40453a4758911400c616c729",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": "4ac8bb6ee1dce19ee907317c24367d67a2f95e32",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": "eee7f58c361377bb4fb68506eb17bc15199b3552",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": "507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": "2a800f2dfb4351ba1818896e875a3693774a6ab4",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": "ba24e15d988e2222866c565ea7793ad3ce259420",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": "e949074bf0695e95b6683608d690fe76c57c7708"
  },
  "APPLICATION_AUDITS": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine"
  ],
  "APPLICATION_SOURCE_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapGrowingNineCorridorFirstDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.lean",
      "git_blob": "0fe57aee29e7423938d8b60a2af8adb9fea6de10",
      "bytes": 11429
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineFirstDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.lean",
      "git_blob": "643057d6a4f06490c09a3438864e093ece3d9320",
      "bytes": 8794
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapSixteenDepartureNextTargetLow.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.lean",
      "git_blob": "50aea3e723c81869faf7758b1f6447c1acac1270",
      "bytes": 3537
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean",
      "git_blob": "b93ebaf5d90d95da12aae09b7411fe9e10455ccc",
      "bytes": 6857
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean",
      "git_blob": "f27964987062a5d989ad7db8163a71ed46d4eb87",
      "bytes": 10888
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapSource35FirstDepartureRestriction.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.lean",
      "git_blob": "d4eae666d9f8719a5a9077cfe6d4769f6e12f769",
      "bytes": 8008
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualSource35FirstDepartureRestriction.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.lean",
      "git_blob": "bd61465447976ca08b85d59c4fddc560e0a98f8f",
      "bytes": 8654
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapFirstFourteenSilentNineSuccessor.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.lean",
      "git_blob": "b07936a74528e567586536d967627390a55c33ea",
      "bytes": 10157
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean",
      "git_blob": "32f999dd4fd116deecc83315763c5e621a2666ed",
      "bytes": 6960
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapMirrorNineCorridorFirstDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.lean",
      "git_blob": "e1afccc2911805d9f5d9401f5c75ad8c7afc9c81",
      "bytes": 9495
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean",
      "git_blob": "4b366d86b4ca1320c788607e02ed26341ce9b906",
      "bytes": 8600
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapEighteenDepartureReflectedPorts.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.lean",
      "git_blob": "c76a1c50ce7429a4db18aac48aa4a74e439d9063",
      "bytes": 3125
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean",
      "git_blob": "b698b629b2b1284013695a299a5df6935b26d2c0",
      "bytes": 6932
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualSource35FirstDepartureCombinedBounds.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.lean",
      "git_blob": "2c399ec02dad05f5b9f517e1357cb39e7523aa12",
      "bytes": 8354
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapSource35NextGrowingOutput.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.lean",
      "git_blob": "8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
      "bytes": 1397
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-next-growing-output/native285-helper-repair/ZeroGapActualSource35NextGrowingOutput.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.lean",
      "git_blob": "d109976d9f33b38c40453a4758911400c616c729",
      "bytes": 19155
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapMirrorFourSilentNineSuccessor.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.lean",
      "git_blob": "4ac8bb6ee1dce19ee907317c24367d67a2f95e32",
      "bytes": 6151
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean",
      "git_blob": "eee7f58c361377bb4fb68506eb17bc15199b3552",
      "bytes": 8248
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapMirrorNineForwardDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.lean",
      "git_blob": "507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",
      "bytes": 9899
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean",
      "git_blob": "2a800f2dfb4351ba1818896e875a3693774a6ab4",
      "bytes": 11261
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapMirrorSevenNextNonNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.lean",
      "git_blob": "ba24e15d988e2222866c565ea7793ad3ce259420",
      "bytes": 3929
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/sources/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.lean.txt",
      "canonical_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.lean",
      "git_blob": "e949074bf0695e95b6683608d690fe76c57c7708",
      "bytes": 9046
    }
  ],
  "APPLICATION_IMPORTED_AUDIT_INPUTS": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit00.lean.txt",
      "git_blob": "e197e44ec02683a17002f60510ad311ee27cd937",
      "bytes": 1192,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure"
      ],
      "explicit_arguments": [
        24
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hV : 5 ≤ V) (hv4 : v 4 = 9)\n    (hVL5 : carry v 5 = 0) (hVH5 : carry v (V-5) = 1)\n    (hQL5 : carry q 5 = 1) (hQH5 : carry q (W-5) = 0)\n    (hPL5 : carry p 5 = 0) (hPH5 : carry p (W-5) = 1) :\n    ∃ i : Nat, 5 ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      NineCorridorState v q p V W i ∧\n      (∀ j, 5 ≤ j → j < i → NineCorridorColumn v q p d V W j) ∧\n      FirstDepartureProfile v q p d V W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit01.lean.txt",
      "git_blob": "c0b6869c7b534544376e0c0461f1c7b5f5585102",
      "bytes": 4279,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit02.lean.txt",
      "git_blob": "c82ddbeadae69383d156b4aca32be617e5dc8996",
      "bytes": 1130,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low"
      ],
      "explicit_arguments": [
        22
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hSixteen : v i = 16) (hNine : d i = 9) :\n    q (i+1) ≤ 16 ∧ p (i+1) ≤ 13 ∧ d (i+1) ≤ 8 "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit03.lean.txt",
      "git_blob": "659805a3565502012cbdc0768cc8b46247c44b22",
      "bytes": 4664,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 16 → columnSum d W i = 9 →\n          columnSum q W (i+1) ≤ 16 ∧\n          columnSum p W (i+1) ≤ 13 ∧\n          columnSum d W (i+1) ≤ 8 ∧\n          ∀ j, 5 ≤ j → j ≤ i → columnSum d W j = 9) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit04.lean.txt",
      "git_blob": "31eadc480bf0ddb2f57a0f3330d53e127d1bf2de",
      "bytes": 4792,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high"
      ],
      "explicit_arguments": [
        10
      ],
      "full_example_headers": [
        "example\n    (t : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 (t-18)) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = 9)\n    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 ((t-18)-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ (t-18) ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ ((t-18)-1) ∧\n      Canonical (orbit 196 ((t-18)-2)) q W ∧\n      Canonical (orbit 196 ((t-18)-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ ((t-18)-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ ((t-18)-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        36 ≤ t ∧ carry (columnSum d W) W = 0 ∧\n        ¬ Palindrome (orbit 196 (t-17)) ∧\n        ∃ j : Nat, i ≤ j ∧ j < W ∧ 10 ≤ columnSum d W j ∧\n          (∀ r, r < j → columnSum d W r ≤ 9) ∧\n          (j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18) ∧\n          (i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨\n            columnSum v V i = 16) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit05.lean.txt",
      "git_blob": "8d88400020be83264aae80a29538af49caf77dc4",
      "bytes": 1582,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen"
      ],
      "explicit_arguments": [
        30
      ],
      "full_example_headers": [
        "example\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hi5 : 5 ≤ i)\n    (hdLow3 : carry d 3 = 0)\n    (hdHigh3 : carry d (W-3) = 1)\n    (hrHigh3 : carry r (W-3) = 1)\n    (hNines : ∀ j, 3 ≤ j → j < i → d j = 9) :\n    ForwardFifteenDepartureProfile v q p d r W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit06.lean.txt",
      "git_blob": "10099698e4a6bef5dbb733aa5a414be210162eac",
      "bytes": 4950,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit07.lean.txt",
      "git_blob": "1dab27a7dce89adb2034cf81a9be49da0ac36ac5",
      "bytes": 1740,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor",
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer"
      ],
      "explicit_arguments": [
        22,
        20
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hFourteen : v i = 14) (hNine : d i = 9)\n    (hNextNine : d (i+1) = 9) :\n    FourteenSilentNextProfile v q p V W i ",
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hiV : i < V) (hState : MirrorNineState v q p V W i)\n    (hNine : v i = 9) :\n    MirrorNineColumn v q p d V W i "
      ],
      "proof_delimiters": [
        ":= by",
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit08.lean.txt",
      "git_blob": "10f0cdcac17b66464468172429584c53547216e0",
      "bytes": 4589,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit09.lean.txt",
      "git_blob": "9cef00c1e2a1d304fc78789bc013aceaf82564da",
      "bytes": 1838,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile",
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure"
      ],
      "explicit_arguments": [
        20,
        19
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hiV : i < V) (hState : MirrorNineState v q p V W i)\n    (hNotNine : v i ≠ 9) :\n    MirrorFirstDepartureProfile v q p d V W i ",
        "example\n    (v q p d : Nat → Nat) (V W start : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hStart : start ≤ V) (hState : MirrorNineState v q p V W start) :\n    ∃ i : Nat, start ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      MirrorNineState v q p V W i ∧\n      (∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j) ∧\n      MirrorFirstDepartureProfile v q p d V W i "
      ],
      "proof_delimiters": [
        ":= by",
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit10.lean.txt",
      "git_blob": "64d6501c3659d8b1b89e27e053cfb7e0214cd358",
      "bytes": 5235,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit11.lean.txt",
      "git_blob": "c9d1092fe04f63cdece972097fe340520e3922c1",
      "bytes": 1290,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero"
      ],
      "explicit_arguments": [
        21
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hEighteen : v i = 18) :\n    1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧\n    15 ≤ d i ∧ d i ≤ 17 "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit12.lean.txt",
      "git_blob": "db4532b823ea762cd059d93e1b6118e1a5a867f1",
      "bytes": 4858,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 18 →\n          1 ≤ carry (columnSum q W) (W-(i+1)) +\n            carry (columnSum p W) (W-(i+1)) ∧\n          15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit13.lean.txt",
      "git_blob": "7a7c90d26b339ad45e09e7b2a21eb725b497a141",
      "bytes": 5201,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit14.lean.txt",
      "git_blob": "2ce01c9ff7499374183ae5cd266045108efd01ef",
      "bytes": 799,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure"
      ],
      "explicit_arguments": [
        11
      ],
      "full_example_headers": [
        "example\n    (r : Nat → Nat) (W i : Nat)\n    (hr : Admissible W r) (hrG : carry r W = 1)\n    (hi0 : 0 < i) (hiW : i < W)\n    (hPrevious : r (i-1) = 9)\n    (hLow : carry r i = 1)\n    (hHigh : carry r (W-i) = 1)\n    (hRange : 10 ≤ r i ∧ r i ≤ 15) :\n    nextColumns r W i + 9 = r i ∧\n      1 ≤ nextColumns r W i ∧ nextColumns r W i ≤ 6 "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit15.lean.txt",
      "git_blob": "3ae30c13466874cec9561ea5b670835c3e824ac6",
      "bytes": 6261,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit16.lean.txt",
      "git_blob": "13848d0d946c5be07421e85489f382aea87afdb9",
      "bytes": 1052,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor"
      ],
      "explicit_arguments": [
        20
      ],
      "full_example_headers": [
        "example\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hProfile : MirrorFirstDepartureProfile v q p d V W i)\n    (hFour : v i = 4) (hNextNine : d (i+1) = 9) :\n    MirrorFirstDepartureProfile v q p d V W i ∧\n      MirrorFourSilentNextProfile v q p V W i "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit17.lean.txt",
      "git_blob": "e0ed21505486c598014af9b1b9f3eaca9524ec23",
      "bytes": 5633,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine"
      ],
      "explicit_arguments": [
        9
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (∀ j : Nat,\n          MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j →\n          columnSum v V j = 4 → columnSum d W (j+1) = 9 →\n          MirrorFourSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W j) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit18.lean.txt",
      "git_blob": "c8b5fb8163a9a15cd1ff8253c6bf8b9419d3ce54",
      "bytes": 1405,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction"
      ],
      "explicit_arguments": [
        24
      ],
      "full_example_headers": [
        "example\n    (v q p d r : Nat → Nat) (V W i j : Nat)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hdNG : carry d W = 0)\n    (hdr : ∀ s, s < W → nextColumns d W s = r s)\n    (hWidth : V+1 = W) (hi3 : 3 ≤ i)\n    (hBefore : ∀ s, 3 ≤ s → s < i → d s = 9)\n    (hAt : d i = 9) (hNext : d (i+1) = 9)\n    (hjStart : i+2 ≤ j)\n    (hMirrorPrefix : ∀ s, i+2 ≤ s → s < j →\n      MirrorNineColumn v q p d V W s)\n    (hProfile : MirrorFirstDepartureProfile v q p d V W j)\n    (hdLow3 : carry d 3 = 0)\n    (hdHigh3 : carry d (W-3) = 1)\n    (hrHigh3 : carry r (W-3) = 1) :\n    MirrorForwardDepartureProfile v q p d r V W j "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit19.lean.txt",
      "git_blob": "e89d23e7169f92234529ae318897c1add9775927",
      "bytes": 6504,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit20.lean.txt",
      "git_blob": "7ac4c696a8c1cbca8667a6aad2ac6a5341f42904",
      "bytes": 1024,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine"
      ],
      "explicit_arguments": [
        20
      ],
      "full_example_headers": [
        "example\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hSeven : v i = 7) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧ d (i+1) ≠ 9 "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
      "path": "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-scope/audits/Audit21.lean.txt",
      "git_blob": "5c6b12fb2f52d5e739b3a7234d6ce38d87af8fcd",
      "bytes": 6627,
      "endpoints": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine"
      ],
      "explicit_arguments": [
        13
      ],
      "full_example_headers": [
        "example\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9) "
      ],
      "proof_delimiters": [
        ":= by"
      ]
    }
  ],
  "APPLICATION_ENDPOINTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor",
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile",
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine"
    ]
  },
  "APPLICATION_PUBLIC_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure": "theorem growing_nine_corridor_first_departure\n    (v q p d : Nat → Nat) (V W : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hV : 5 ≤ V) (hv4 : v 4 = 9)\n    (hVL5 : carry v 5 = 0) (hVH5 : carry v (V-5) = 1)\n    (hQL5 : carry q 5 = 1) (hQH5 : carry q (W-5) = 0)\n    (hPL5 : carry p 5 = 0) (hPH5 : carry p (W-5) = 1) :\n    ∃ i : Nat, 5 ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      NineCorridorState v q p V W i ∧\n      (∀ j, 5 ≤ j → j < i → NineCorridorColumn v q p d V W j) ∧\n      FirstDepartureProfile v q p d V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure": "theorem actual196_five_two_seven_nine_first_departure\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low": "theorem sixteen_departure_target_nine_next_low\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hSixteen : v i = 16) (hNine : d i = 9) :\n    q (i+1) ≤ 16 ∧ p (i+1) ≤ 13 ∧ d (i+1) ≤ 8 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low": "theorem actual196_five_two_seven_nine_sixteen_next_low\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 16 → columnSum d W i = 9 →\n          columnSum q W (i+1) ≤ 16 ∧\n          columnSum p W (i+1) ≤ 13 ∧\n          columnSum d W (i+1) ≤ 8 ∧\n          ∀ j, 5 ≤ j → j ≤ i → columnSum d W j = 9) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high": "theorem actual196_source35_five_two_seven_nine_first_high\n    (t : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 (t-18)) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7) (h3 : columnSum d W 3 = 9)\n    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 ((t-18)-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ (t-18) ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ ((t-18)-1) ∧\n      Canonical (orbit 196 ((t-18)-2)) q W ∧\n      Canonical (orbit 196 ((t-18)-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ ((t-18)-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ ((t-18)-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        36 ≤ t ∧ carry (columnSum d W) W = 0 ∧\n        ¬ Palindrome (orbit 196 (t-17)) ∧\n        ∃ j : Nat, i ≤ j ∧ j < W ∧ 10 ≤ columnSum d W j ∧\n          (∀ r, r < j → columnSum d W r ≤ 9) ∧\n          (j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18) ∧\n          (i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨\n            columnSum v V i = 16) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen": "theorem source35_first_departure_fourteen_or_eighteen\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0)\n    (hpNG : carry p W = 0) (hdNG : carry d W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hdr : ∀ j, j < W → nextColumns d W j = r j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hi5 : 5 ≤ i)\n    (hdLow3 : carry d 3 = 0)\n    (hdHigh3 : carry d (W-3) = 1)\n    (hrHigh3 : carry r (W-3) = 1)\n    (hNines : ∀ j, 3 ≤ j → j < i → d j = 9) :\n    ForwardFifteenDepartureProfile v q p d r W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen": "theorem actual196_source35_first_departure_fourteen_or_eighteen\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor": "theorem first_fourteen_silent_nine_successor\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hFourteen : v i = 14) (hNine : d i = 9)\n    (hNextNine : d (i+1) = 9) :\n    FourteenSilentNextProfile v q p V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer": "theorem mirror_nine_column_transfer\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hiV : i < V) (hState : MirrorNineState v q p V W i)\n    (hNine : v i = 9) :\n    MirrorNineColumn v q p d V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine": "theorem actual196_five_two_seven_nine_first_fourteen_silent_nine\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile": "theorem mirror_nine_departure_profile\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hiV : i < V) (hState : MirrorNineState v q p V W i)\n    (hNotNine : v i ≠ 9) :\n    MirrorFirstDepartureProfile v q p d V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure": "theorem mirror_nine_corridor_first_departure\n    (v q p d : Nat → Nat) (V W start : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hStart : start ≤ V) (hState : MirrorNineState v q p V W start) :\n    ∃ i : Nat, start ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      MirrorNineState v q p V W i ∧\n      (∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j) ∧\n      MirrorFirstDepartureProfile v q p d V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure": "theorem actual196_five_two_seven_nine_mirror_first_departure\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero": "theorem eighteen_departure_reflected_ports_nonzero\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hRoom : i+1 < V)\n    (hState : NineCorridorState v q p V W i)\n    (hProfile : FirstDepartureProfile v q p d V W i)\n    (hEighteen : v i = 18) :\n    1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧\n    15 ≤ d i ∧ d i ≤ 17 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports": "theorem actual196_five_two_seven_nine_eighteen_reflected_ports\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 18 →\n          1 ≤ carry (columnSum q W) (W-(i+1)) +\n            carry (columnSum p W) (W-(i+1)) ∧\n          15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds": "theorem actual196_source35_first_departure_combined_bounds\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure": "theorem growing_output_after_nine_departure\n    (r : Nat → Nat) (W i : Nat)\n    (hr : Admissible W r) (hrG : carry r W = 1)\n    (hi0 : 0 < i) (hiW : i < W)\n    (hPrevious : r (i-1) = 9)\n    (hLow : carry r i = 1)\n    (hHigh : carry r (W-i) = 1)\n    (hRange : 10 ≤ r i ∧ r i ≤ 15) :\n    nextColumns r W i + 9 = r i ∧\n      1 ≤ nextColumns r W i ∧ nextColumns r W i ≤ 6 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output": "theorem actual196_source35_next_growing_output\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat)\n    (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1)))))) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor": "theorem mirror_four_silent_nine_successor\n    (v q p d : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hProfile : MirrorFirstDepartureProfile v q p d V W i)\n    (hFour : v i = 4) (hNextNine : d (i+1) = 9) :\n    MirrorFirstDepartureProfile v q p d V W i ∧\n      MirrorFourSilentNextProfile v q p V W i ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine": "theorem actual196_five_two_seven_nine_mirror_four_silent_nine\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (∀ j : Nat,\n          MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j →\n          columnSum v V j = 4 → columnSum d W (j+1) = 9 →\n          MirrorFourSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction": "theorem mirror_first_departure_forward_restriction\n    (v q p d r : Nat → Nat) (V W i j : Nat)\n    (hd : Admissible W d) (hr : Admissible W r)\n    (hdNG : carry d W = 0)\n    (hdr : ∀ s, s < W → nextColumns d W s = r s)\n    (hWidth : V+1 = W) (hi3 : 3 ≤ i)\n    (hBefore : ∀ s, 3 ≤ s → s < i → d s = 9)\n    (hAt : d i = 9) (hNext : d (i+1) = 9)\n    (hjStart : i+2 ≤ j)\n    (hMirrorPrefix : ∀ s, i+2 ≤ s → s < j →\n      MirrorNineColumn v q p d V W s)\n    (hProfile : MirrorFirstDepartureProfile v q p d V W j)\n    (hdLow3 : carry d 3 = 0)\n    (hdHigh3 : carry d (W-3) = 1)\n    (hrHigh3 : carry r (W-3) = 1) :\n    MirrorForwardDepartureProfile v q p d r V W j ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure": "theorem actual196_five_two_seven_nine_mirror_forward_departure\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine": "theorem mirror_seven_forces_next_target_non_nine\n    (v q p d r : Nat → Nat) (V W i : Nat)\n    (hv : Admissible V v) (hq : Admissible W q) (hp : Admissible W p)\n    (hvG : carry v V = 1) (hqNG : carry q W = 0) (hpNG : carry p W = 0)\n    (hWidth : V+1 = W)\n    (hvq : ∀ j, j < W → nextColumns v V j = q j)\n    (hqp : ∀ j, j < W → nextColumns q W j = p j)\n    (hpd : ∀ j, j < W → nextColumns p W j = d j)\n    (hProfile : MirrorForwardDepartureProfile v q p d r V W i)\n    (hSeven : v i = 7) :\n    MirrorForwardDepartureProfile v q p d r V W i ∧ d (i+1) ≠ 9 ",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine": "theorem actual196_five_two_seven_nine_mirror_seven_next_non_nine\n    (k : Nat) (d : Nat → Nat) (W : Nat)\n    (hd : Canonical (orbit 196 k) d W) (hW : 4 ≤ W)\n    (h0 : columnSum d W 0 = 5)\n    (h1 : columnSum d W 1 = 2)\n    (h2 : columnSum d W 2 = 7)\n    (h3 : columnSum d W 3 = 9)\n    (r : Nat → Nat) (hr : Canonical (orbit 196 (k+1)) r W)\n    (hr2 : columnSum r W 2 = 15)\n    (hrHigh3 : carry (columnSum r W) (W-3) = 1) :\n    ∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9) "
  },
  "APPLICATION_RESULT_TYPES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure": "∃ i : Nat, 5 ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      NineCorridorState v q p V W i ∧\n      (∀ j, 5 ≤ j → j < i → NineCorridorColumn v q p d V W j) ∧\n      FirstDepartureProfile v q p d V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low": "q (i+1) ≤ 16 ∧ p (i+1) ≤ 13 ∧ d (i+1) ≤ 8",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 16 → columnSum d W i = 9 →\n          columnSum q W (i+1) ≤ 16 ∧\n          columnSum p W (i+1) ≤ 13 ∧\n          columnSum d W (i+1) ≤ 8 ∧\n          ∀ j, 5 ≤ j → j ≤ i → columnSum d W j = 9)",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 ((t-18)-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ (t-18) ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ ((t-18)-1) ∧\n      Canonical (orbit 196 ((t-18)-2)) q W ∧\n      Canonical (orbit 196 ((t-18)-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ ((t-18)-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ ((t-18)-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        36 ≤ t ∧ carry (columnSum d W) W = 0 ∧\n        ¬ Palindrome (orbit 196 (t-17)) ∧\n        ∃ j : Nat, i ≤ j ∧ j < W ∧ 10 ≤ columnSum d W j ∧\n          (∀ r, r < j → columnSum d W r ≤ 9) ∧\n          (j = i ↔ columnSum v V i = 17 ∨ columnSum v V i = 18) ∧\n          (i < j ↔ columnSum v V i = 14 ∨ columnSum v V i = 15 ∨\n            columnSum v V i = 16)",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen": "ForwardFifteenDepartureProfile v q p d r W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor": "FourteenSilentNextProfile v q p V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer": "MirrorNineColumn v q p d V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i)",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile": "MirrorFirstDepartureProfile v q p d V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure": "∃ i : Nat, start ≤ i ∧ i < V ∧ v i ≠ 9 ∧\n      MirrorNineState v q p V W i ∧\n      (∀ j, start ≤ j → j < i → MirrorNineColumn v q p d V W j) ∧\n      MirrorFirstDepartureProfile v q p d V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j)",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero": "1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧\n    15 ≤ d i ∧ d i ≤ 17",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 18 →\n          1 ≤ carry (columnSum q W) (W-(i+1)) +\n            carry (columnSum p W) (W-(i+1)) ∧\n          15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17)",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15))",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure": "nextColumns r W i + 9 = r i ∧\n      1 ≤ nextColumns r W i ∧ nextColumns r W i ≤ 6",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15)) ∧\n        (∃ x : Nat → Nat,\n          Canonical (orbit 196 (k+2)) x (W+1) ∧\n          Admissible (W+1) (columnSum x (W+1)) ∧\n          carry (columnSum r W) W = 1 ∧\n          nextWidth (columnSum r W) W = W+1 ∧\n          (∀ s, s < W+1 →\n            nextColumns (columnSum r W) W s = columnSum x (W+1) s) ∧\n          columnSum r W 0 = 10 ∧\n          carry (columnSum r W) i = 1 ∧\n          carry (columnSum r W) (W-i) = 1 ∧\n          columnSum r W (i-1) = 9 ∧\n          (∀ s, 3 ≤ s → s < i → columnSum r W s = 9) ∧\n          carry (columnSum d W) (W-(i+1)) ≤ 1 ∧\n          (columnSum v V i = 18 →\n            columnSum x (W+1) i + 9 = columnSum r W i ∧\n            1 ≤ columnSum x (W+1) i ∧ columnSum x (W+1) i ≤ 6 ∧\n            ((columnSum d W i = 15 ∧\n                columnSum x (W+1) i = 1+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 16 ∧\n                columnSum x (W+1) i = 3+carry (columnSum d W) (W-(i+1))) ∨\n             (columnSum d W i = 17 ∧\n                columnSum x (W+1) i = 5+carry (columnSum d W) (W-(i+1))))))",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor": "MirrorFirstDepartureProfile v q p d V W i ∧\n      MirrorFourSilentNextProfile v q p V W i",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (∀ j : Nat,\n          MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j →\n          columnSum v V j = 4 → columnSum d W (j+1) = 9 →\n          MirrorFourSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W j)",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction": "MirrorForwardDepartureProfile v q p d r V W j",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j)",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine": "MirrorForwardDepartureProfile v q p d r V W i ∧ d (i+1) ≠ 9",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine": "∃ (p : Nat → Nat) (e f : Nat),\n      Canonical (orbit 196 (k-1)) p W ∧\n      Admissible W (columnSum p W) ∧\n      12 ≤ W ∧ 18 ≤ k ∧\n      carry (columnSum p W) W = 0 ∧\n      nextWidth (columnSum p W) W = W ∧\n      (∀ i, i < W → nextColumns (columnSum p W) W i = columnSum d W i) ∧\n      [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3] =\n        [2, 11, 3, 4] ∧\n      [carry (columnSum p W) 0, carry (columnSum p W) 1,\n        carry (columnSum p W) 2, carry (columnSum p W) 3, carry (columnSum p W) 4] =\n        [0, 0, 1, 0, 0] ∧\n      [carry (columnSum p W) W, carry (columnSum p W) (W-1),\n        carry (columnSum p W) (W-2), carry (columnSum p W) (W-3),\n        carry (columnSum p W) (W-4)] = [0, 1, 0, 0, 1] ∧\n      e ≤ 1 ∧ f ≤ 1 ∧\n      columnSum p W 4 = 9+e ∧\n      carry (columnSum p W) 5 = e ∧\n      carry (columnSum p W) (W-5) = f ∧\n      ((e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9) ∨\n       (e = 1 ∧ columnSum d W 4 = f)) ∧\n      e = 0 ∧ f = 1 ∧ columnSum d W 4 = 9 ∧\n    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      8 ≤ W ∧ 9 ≤ (k-1) ∧\n      Canonical (orbit 196 (k-2)) q W ∧\n      Canonical (orbit 196 (k-3)) v V ∧\n      Admissible W (columnSum q W) ∧ Admissible V (columnSum v V) ∧\n      V+1 = W ∧\n      nextWidth (columnSum q W) W = W ∧\n      nextWidth (columnSum v V) V = W ∧\n      (∀ i, i < W → nextColumns (columnSum q W) W i = columnSum p W i) ∧\n      (∀ i, i < W → nextColumns (columnSum v V) V i = columnSum q W i) ∧\n      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q W) V W ∧\n      [columnSum q W 0, columnSum q W 1, columnSum q W 2, columnSum q W 3] = [1, 5, 11, 11] ∧\n      [carry (columnSum q W) 0, carry (columnSum q W) 1, carry (columnSum q W) 2,\n        carry (columnSum q W) 3, carry (columnSum q W) 4] = [0, 0, 0, 1, 1] ∧\n      [carry (columnSum q W) W, carry (columnSum q W) (W-1), carry (columnSum q W) (W-2),\n        carry (columnSum q W) (W-3), carry (columnSum q W) (W-4)] = [0, 0, 1, 1, 1] ∧\n      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧\n      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =\n        [10, 4+9*a, 7+9*b, 4+9*c] ∧\n      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,\n        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧\n      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),\n        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧\n      9 ≤ W ∧ 11 ≤ (k-1) ∧\n      columnSum q W 4 = 14 ∧\n      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧\n      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧\n      carry (columnSum v V) (V-4) = 1 ∧\n      carry (columnSum v V) (V-5) = 1 ∧\n      carry (columnSum q W) 5 = 1 ∧\n      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q W) (W-5) = e ∧\n        columnSum p W 4 = 9+e ∧ carry (columnSum p W) 5 = e) ∧\n      12 ≤ W ∧ 17 ≤ (k-1) ∧\n      carry (columnSum q W) (W-5) = 0 ∧\n      columnSum p W 4 = 9 ∧ carry (columnSum p W) 5 = 0 ∧\n      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧\n        NineCorridorState (columnSum v V) (columnSum q W) (columnSum p W) V W i ∧\n        (∀ j, 5 ≤ j → j < i →\n          NineCorridorColumn (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) V W j) ∧\n        FirstDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) V W i ∧\n        i+4 < V ∧ 2*i < V ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 →\n          FourteenSilentNextProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) V W i) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ r, i+2 ≤ r → r < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W r) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j) ∧\n        (columnSum v V i = 14 → columnSum d W i = 9 →\n          columnSum d W (i+1) = 9 → columnSum v V (i+1) = 9 →\n          ∃ j : Nat, i+2 ≤ j ∧ j < V ∧ columnSum v V j ≠ 9 ∧\n            MirrorNineState (columnSum v V) (columnSum q W) (columnSum p W) V W j ∧\n            (∀ s, i+2 ≤ s → s < j →\n              MirrorNineColumn (columnSum v V) (columnSum q W)\n                (columnSum p W) (columnSum d W) V W s) ∧\n            MirrorFirstDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) V W j ∧\n            MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n              (columnSum p W) (columnSum d W) (columnSum r W) V W j) ∧\n        (∀ j : Nat,\n          MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)\n            (columnSum p W) (columnSum d W) (columnSum r W) V W j →\n          columnSum v V j = 7 → columnSum d W (j+1) ≠ 9)"
  },
  "APPLICATION_EXPLICIT_ARGUMENT_COUNTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low": 22,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen": 30,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor": 22,
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer": 20,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile": 20,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure": 19,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero": 21,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure": 11,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor": 20,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine": 20,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine": 13
  },
  "APPLICATION_SOURCE_AUDITS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor",
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile",
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine"
    ]
  },
  "APPLICATION_STANDARD_IMPORTS": [],
  "APPLICATION_IMPORTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "APPLICATION_IMPORTS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
    ]
  },
  "APPLICATION_FRESH_DEPENDENCIES": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput": [
      "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine": [
      "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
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
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
      "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
      "bytes": 10242,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "679145c7099c9b240474804fc64104377522ada9",
      "bytes": 7186,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "44dd4841e51b088711318cb973336a81a4c92500",
      "bytes": 7546,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.lean",
      "git_blob": "91c21b6357253517894d4d87632ff4f4421277b5",
      "bytes": 3872,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "87c5369a17899b931720095896f35c74d5315b80",
      "bytes": 6896,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
      "bytes": 6139,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
      "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
      "bytes": 1535,
      "sha256": "3185d5eae3c46d1374181ffa3f5c8f2bd129f30d6f3dc5f6cb3d1c98c7012a1c",
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.lean",
      "git_blob": "6f88809f4c761d124fe950c89da05fae7a67d188",
      "bytes": 4144,
      "sha256": "d30c4423b6ee7efd6210828531ea593dda6d9376b30c1175cea473639858d448",
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean",
      "git_blob": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
      "bytes": 4769,
      "sha256": "aebe53379852f5c97521b563185abdfa4577a7888adce550fb2282a0b1b582cb",
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.lean",
      "git_blob": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
      "bytes": 8430,
      "sha256": "13a5b20778d753334950ee6f3e82f9fc3e2b8ede635be96f26f531ab9d19446f",
      "imports": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.lean",
      "git_blob": "d74b60f151829f8ce075ea309273dfcc72361f08",
      "bytes": 5280,
      "sha256": "0b68e1f652b0cec9d979b18b28b5ef2da4e69e946cab150423aa715484d9fd17",
      "imports": [
        "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean",
      "git_blob": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d",
      "bytes": 3785,
      "sha256": "7b33d292caf36c233218df139973f01b89b38585f600712849b4fde45e18da7d",
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.lean",
      "git_blob": "0fe57aee29e7423938d8b60a2af8adb9fea6de10",
      "bytes": 11429,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.lean",
      "git_blob": "643057d6a4f06490c09a3438864e093ece3d9320",
      "bytes": 8794,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.lean",
      "git_blob": "50aea3e723c81869faf7758b1f6447c1acac1270",
      "bytes": 3537,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.lean",
      "git_blob": "b93ebaf5d90d95da12aae09b7411fe9e10455ccc",
      "bytes": 6857,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.lean",
      "git_blob": "f27964987062a5d989ad7db8163a71ed46d4eb87",
      "bytes": 10888,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.lean",
      "git_blob": "d4eae666d9f8719a5a9077cfe6d4769f6e12f769",
      "bytes": 8008,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.lean",
      "git_blob": "bd61465447976ca08b85d59c4fddc560e0a98f8f",
      "bytes": 8654,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.lean",
      "git_blob": "b07936a74528e567586536d967627390a55c33ea",
      "bytes": 10157,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.lean",
      "git_blob": "32f999dd4fd116deecc83315763c5e621a2666ed",
      "bytes": 6960,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.lean",
      "git_blob": "e1afccc2911805d9f5d9401f5c75ad8c7afc9c81",
      "bytes": 9495,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.lean",
      "git_blob": "4b366d86b4ca1320c788607e02ed26341ce9b906",
      "bytes": 8600,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.lean",
      "git_blob": "c76a1c50ce7429a4db18aac48aa4a74e439d9063",
      "bytes": 3125,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.lean",
      "git_blob": "b698b629b2b1284013695a299a5df6935b26d2c0",
      "bytes": 6932,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.lean",
      "git_blob": "2c399ec02dad05f5b9f517e1357cb39e7523aa12",
      "bytes": 8354,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.lean",
      "git_blob": "8fa8dd9969f81b1e285568e90e2e0f3447a70f9b",
      "bytes": 1397,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.lean",
      "git_blob": "d109976d9f33b38c40453a4758911400c616c729",
      "bytes": 19155,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.lean",
      "git_blob": "4ac8bb6ee1dce19ee907317c24367d67a2f95e32",
      "bytes": 6151,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.lean",
      "git_blob": "eee7f58c361377bb4fb68506eb17bc15199b3552",
      "bytes": 8248,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.lean",
      "git_blob": "507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",
      "bytes": 9899,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean",
      "git_blob": "2a800f2dfb4351ba1818896e875a3693774a6ab4",
      "bytes": 11261,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.lean",
      "git_blob": "ba24e15d988e2222866c565ea7793ad3ce259420",
      "bytes": 3929,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine",
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.lean",
      "git_blob": "e949074bf0695e95b6683608d690fe76c57c7708",
      "bytes": 9046,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture"
      ]
    }
  ],
  "APPLICATION_COMPILE_CLOSURE": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "APPLICATION_SUPPORT_LITERALS": [
    {
      "name": "NineCorridorState",
      "full_literal": "def NineCorridorState (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  v (i-1) = 9 ∧\n  carry v i = 0 ∧ carry v (V-i) = 1 ∧\n  carry q i = 1 ∧ carry q (W-i) = 0 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "NineCorridorColumn",
      "full_literal": "def NineCorridorColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  NineCorridorState v q p V W i ∧\n  NineCorridorState v q p V W (i+1)",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "FirstDepartureProfile",
      "full_literal": "def FirstDepartureProfile (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let γ := carry v (V-(i+1))\n  14 ≤ v i ∧ v i ≤ 18 ∧\n  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧\n  carry v (i+1) = 1 ∧ carry q (i+1) = 0 ∧\n  q i + 10 = v i ∧ p i + 19 = 2*v i + α ∧\n  d i + 10*(carry p (i+1)+1) = 2*p i + β ∧\n  ((v i = 14 ∧ q i = 4 ∧\n      ((α = 0 ∧ p i = 9 ∧ carry p (i+1) = 0 ∧ β = 1 ∧ d i = 9) ∨\n       (α = 1 ∧ p i = 10 ∧ carry p (i+1) = 1 ∧ d i = β))) ∨\n   (v i = 15 ∧ q i = 5 ∧ p i = 11+α ∧ carry p (i+1) = 1 ∧\n      d i = 2+2*α+β) ∨\n   (v i = 16 ∧ q i = 6 ∧ p i = 13+α ∧ carry p (i+1) = 1 ∧\n      d i = 6+2*α+β) ∨\n   (v i = 17 ∧ q i = 7 ∧ p i = 15+α ∧ carry p (i+1) = 1 ∧\n      d i = 10+2*α+β) ∨\n   (v i = 18 ∧ q i = 8 ∧ p i = 17+α ∧ carry p (i+1) = 1 ∧\n      d i = 14+2*α+β))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "MirrorNineState",
      "full_literal": "def MirrorNineState (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  v (i-1) = 9 ∧\n  carry v i = 1 ∧ carry v (V-i) = 0 ∧\n  carry q i = 0 ∧ carry q (W-i) = 1 ∧\n  carry p i = 0 ∧ carry p (W-i) = 1",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "MirrorNineColumn",
      "full_literal": "def MirrorNineColumn (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  v i = 9 ∧ q i = 9 ∧ p i = 9 ∧ d i = 9 ∧\n  MirrorNineState v q p V W i ∧\n  MirrorNineState v q p V W (i+1)",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "FourteenSilentNextProfile",
      "full_literal": "def FourteenSilentNextProfile\n    (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  let γ := carry v (V-(i+1))\n  let δ := carry v (V-(i+2))\n  carry v (i+1) = 1 ∧\n  carry q (i+1) = 0 ∧ carry q (W-(i+1)) = 0 ∧\n  carry p (i+1) = 0 ∧ carry p (W-(i+1)) = 1 ∧\n  δ ≤ 1 ∧ carry q (i+2) = 0 ∧ carry p (W-(i+2)) = 1 ∧\n  ((v (i+1) = 9 ∧ q (i+1) = 4 ∧ p (i+1) = 9 ∧ γ = 0 ∧\n      carry v (i+2) = 1 ∧ δ = 0 ∧\n      carry q (W-(i+2)) = 1 ∧ carry p (i+2) = 0 ∧\n      MirrorNineState v q p V W (i+2)) ∨\n   (v (i+1) = 2 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 0 ∧\n      carry v (i+2) = 0 ∧ carry q (W-(i+2)) = 0 ∧\n      carry p (i+2) = 1) ∨\n   (v (i+1) = 11 ∧ q (i+1) = 7 ∧ p (i+1) = 14 ∧ γ = 1 ∧\n      carry v (i+2) = 1 ∧ carry q (W-(i+2)) = 0 ∧\n      carry p (i+2) = 1))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor"
      ]
    },
    {
      "name": "MirrorFirstDepartureProfile",
      "full_literal": "def MirrorFirstDepartureProfile\n    (v q p d : Nat → Nat) (V W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let γ := carry v (V-(i+1))\n  i+1 < V ∧ 4 ≤ v i ∧ v i ≤ 8 ∧\n  α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧\n  carry v (i+1) = 0 ∧ carry q (i+1) = 1 ∧\n  q i = v i+10 ∧ p i = 2*v i+α ∧\n  d i+10*(carry p (i+1)+1) = 2*p i+β ∧\n  ((v i = 4 ∧ α = 1 ∧ β = 1 ∧ p i = 9 ∧\n      carry p (i+1) = 0 ∧ d i = 9) ∨\n   (v i = 5 ∧ p i = 10+α ∧ carry p (i+1) = 1 ∧ d i = 2*α+β) ∨\n   (v i = 6 ∧ p i = 12+α ∧ carry p (i+1) = 1 ∧ d i = 4+2*α+β) ∨\n   (v i = 7 ∧ p i = 14+α ∧ carry p (i+1) = 1 ∧ d i = 8+2*α+β) ∨\n   (v i = 8 ∧ p i = 16+α ∧ carry p (i+1) = 1 ∧ d i = 12+2*α+β))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture"
      ]
    },
    {
      "name": "MirrorFourSilentNextProfile",
      "full_literal": "def MirrorFourSilentNextProfile\n    (v q p : Nat → Nat) (V W i : Nat) : Prop :=\n  i+2 < V ∧\n  v (i+1) = 9 ∧ q (i+1) = 14 ∧ p (i+1) = 9 ∧\n  carry v (i+1) = 0 ∧ carry v (V-(i+1)) = 1 ∧\n  carry q (i+1) = 1 ∧ carry q (W-(i+1)) = 1 ∧\n  carry p (i+1) = 0 ∧ carry p (W-(i+1)) = 1 ∧\n  carry v (i+2) = 0 ∧ carry v (V-(i+2)) = 1 ∧\n  carry q (i+2) = 1 ∧ carry q (W-(i+2)) = 0 ∧\n  carry p (i+2) = 0 ∧ carry p (W-(i+2)) = 1 ∧\n  NineCorridorState v q p V W (i+2)",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor"
      ]
    },
    {
      "name": "MirrorForwardDepartureProfile",
      "full_literal": "def MirrorForwardDepartureProfile\n    (v q p d r : Nat → Nat) (V W j : Nat) : Prop :=\n  let α := carry q (W-(j+1))\n  let β := carry p (W-(j+1))\n  let δ := carry d (W-(j+1))\n  MirrorFirstDepartureProfile v q p d V W j ∧\n  carry d j = 0 ∧ carry d (W-j) = 1 ∧ carry r (W-j) = 1 ∧\n  δ ≤ 1 ∧\n  ((v j = 4 ∧ α = 1 ∧ β = 1 ∧ q j = 14 ∧ p j = 9 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1) ∨\n   (v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14 ∧\n      d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1 ∧\n      carry r (W-(j+1)) = 1) ∨\n   (v j = 8 ∧ α = 1 ∧ q j = 18 ∧ p j = 17 ∧\n      d j = 14+β ∧ r j = 8+2*β+δ ∧ carry d (j+1) = 1 ∧\n      9 ≤ r j ∧ r j ≤ 11))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture"
      ]
    },
    {
      "name": "ForwardFifteenDepartureProfile",
      "full_literal": "def ForwardFifteenDepartureProfile\n    (v q p d r : Nat → Nat) (W i : Nat) : Prop :=\n  let α := carry q (W-(i+1))\n  let β := carry p (W-(i+1))\n  let δ := carry d (W-(i+1))\n  carry d i = 0 ∧ carry d (W-i) = 1 ∧ carry r (W-i) = 1 ∧\n  (v i = 14 ∨ v i = 18) ∧\n  (v i = 14 → q i = 4 ∧ p i = 9 ∧ α = 0 ∧ β = 1 ∧\n    d i = 9 ∧ r i = 9) ∧\n  (v i = 18 → q i = 8 ∧ p i = 17+α ∧ d i = 14+2*α+β ∧\n    r i = 8+4*α+2*β+δ ∧ 9 ≤ r i ∧ r i ≤ 15)",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"
      ]
    },
    {
      "name": "TwoElevenIncomingClockProfile",
      "full_literal": "def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=\n  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧\n  q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n  carry q (Q-1) = 0 ∧ carry q (Q-2) = 1 ∧\n  v 0 = 10 ∧ carry v 1 = 1 ∧\n  ((v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨\n   (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1))",
      "matching_source_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ]
    }
  ],
  "APPLICATION_ACCEPTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "APPLICATION_ACCEPTED_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": "2204f77fd869d3b7b6965e6cfee4a1e1b06717c031b11f45067078a9e22b7903",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": "4bf5a76b1a424150b83459369d4a74fabef797672af854e0bb5c54b2751ab6f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": "f1a930a94e6180ac6644a507ddc23301e324d4239f41f4feb6c9ab72156ab475",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": "6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": "c245cad12f8912053604f3520f38c5818aa73cf0a3245ca8efb6dc2502a8e0ff",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": "b4ccf9f5a6f0ba2d3f6cab9e8fa23577a385b6e4e0b15cd8b71b2c10117e0700",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": "5fdf17987ec8420c18b8ad0964ceb5520ea31006bbef4d85c837ce9cf8f055b4",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": "45c725421895ea1d285955176d4f0a82bb33d8f91149f775450be0f224cf5744",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": "26c2cbdac48146f4be97e97e0bcf2f3ba6c2af09114ae6f5596f350d6b37b16b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": "005c8096e8aa265fbd971a91a8e29f98c62a703ff7c1d090164468aa799358ec",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": "d22c99b2d5e8478c757c4cd6cf7e3d03dace4d74b974fcc844071768d2314265"
  },
  "APPLICATION_ACCEPTED_SOURCES": {
    "P196.Foundations.LychrelDigitSums": {
      "path": "lean/P196/Foundations/LychrelDigitSums.lean",
      "git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "bytes": 218799
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "5cd13eac750431f537675684831466c226b25506",
      "bytes": 22061
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.lean",
      "git_blob": "210ae1c68db4f26908094d3a831105f7bab9fb85",
      "bytes": 6847
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
      "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
      "bytes": 10242
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "679145c7099c9b240474804fc64104377522ada9",
      "bytes": 7186
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.lean",
      "git_blob": "44dd4841e51b088711318cb973336a81a4c92500",
      "bytes": 7546
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.lean",
      "git_blob": "91c21b6357253517894d4d87632ff4f4421277b5",
      "bytes": 3872
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "87c5369a17899b931720095896f35c74d5315b80",
      "bytes": 6896
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.lean",
      "git_blob": "3753a046b6b026b2977f8872e71f89e8c2dc357c",
      "bytes": 6139
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
      "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
      "bytes": 1535
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.lean",
      "git_blob": "6f88809f4c761d124fe950c89da05fae7a67d188",
      "bytes": 4144
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.lean",
      "git_blob": "184faef08ac69a9995ccfd8463ed41f31edd6ed2",
      "bytes": 4769
    },
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.lean",
      "git_blob": "3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
      "bytes": 8430
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.lean",
      "git_blob": "d74b60f151829f8ce075ea309273dfcc72361f08",
      "bytes": 5280
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": {
      "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.lean",
      "git_blob": "6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d",
      "bytes": 3785
    }
  },
  "APPLICATION_OWNER_PINS": [
    {
      "path": "lean/registry.json",
      "git_blob": "47438c0ba613448b9180b9e8dd20017d7324a369",
      "project": "Orbit196Basics",
      "modules": [
        "P196.Foundations.LychrelDigitSums"
      ],
      "central": true
    },
    {
      "path": "lean/registry.d/serotine90_ten_thirteen_fourteen_eighteen_native2.json",
      "git_blob": "764502f9d41f6621a22b6f146e16fc0d7b91c5ff",
      "project": "serotine90_ten_thirteen_fourteen_eighteen_native2",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement.json",
      "git_blob": "f3084b243543120b45b4df92bf8bffa17a2ccbee",
      "project": "serotine90_ten_five_nine_nine_eighteen_source_incoming_refinement",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_two_eleven_three_four_native5.json",
      "git_blob": "97d054a02faf542981006c0c73fc2328d3ffbca0",
      "project": "serotine90_two_eleven_three_four_native5",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json",
      "git_blob": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2",
      "project": "serotine90_actual_incoming_prefix_exclusions",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
      ],
      "central": false
    },
    {
      "path": "lean/registry.d/serotine90_exact_nine_five_source_native.json",
      "git_blob": "a0b334e611962c2394c7625cdd9a61847e1580fa",
      "project": "serotine90_exact_nine_five_source_native",
      "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
        "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
      ],
      "central": false
    }
  ],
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
  "CLOCK": "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
  "CLOCK_SOURCE": {
    "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.lean",
    "git_blob": "5207a3b59edc247497c92b80195729de356335ed",
    "bytes": 10242,
    "sha256": "41b586c46347b0a66a2c0f2988c4e5a6656ebec53701ca0c29abfdb50478499f"
  },
  "CLOCK_PRODUCTS": [
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
      "bytes": 1311,
      "sha256": "f9e0bb93a9c68e1c1e69098d1ce0660ffca5d6e79f48893dbdba8bb4b134d68f"
    },
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
      "bytes": 19,
      "sha256": "f8779640e93d4890e36eb230bcf6d017796075da53527da95abf1cd37fb25c5e"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
      "bytes": 50751,
      "sha256": "349fc4ab6f5fbfbfa091ae1c17ea5aeca465fb4c33fb050f592f7fa8ca23e9d3"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
      "bytes": 19,
      "sha256": "dd7fc741581b232f05e8353491680dff9679290ebef3df9733ee527cbbad2bf8"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
      "bytes": 941624,
      "sha256": "b595a711b5757bd703fe8456b10359c912ac94c2b504aba7b101596c4dfb8af3"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
      "bytes": 20,
      "sha256": "5a10b8bac05741e56f0083cc8f3c7603f3ebc229185bf8f860b283ac905ad007"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
      "bytes": 1116,
      "sha256": "a37ffdf3cca74c5b05a654567d046299e30e79973c5752ecf9ba975a3b354de1"
    }
  ],
  "CLOCK_KEY": "6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9",
  "NATIVE2_RETAINED_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion"
  ],
  "NATIVE2_RETAINED_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion": "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion": "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2"
  },
  "ORIGINAL239_LEDGER": {
    "bytes": 10148,
    "computed_git_blob": "f96ff5093e88ba8a05c919b83bb1702bd4e8c43c",
    "sha256": "58b940bcd742fb434204e7056219ccaa1d7e52578c743601087868950c8e4dd3"
  },
  "ORIGINAL257_LEDGER": {
    "bytes": 10474,
    "computed_git_blob": "cc449b5bd54d248bc7df4c6f8381be1e27768321",
    "sha256": "a08c96e7d9a0d732719e3f118c2045590b77bf2e3997ce5dc8040bba38331fd1"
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
  "SOURCE_ASSEMBLY_INDEXES": [
    "f24198ad9565e148c9fbc547089f721815c69455"
  ],
  "SOURCE_PEER_INDEXES": [
    "62bb40d49760845805c1e58ee84c8d744da0874d",
    "7bc07feaa551220b39719f894d68e117e14b77d5",
    "cfbcbca7651e84bf33fa7d7ff30dc8cf1f20d5c0",
    "42c16202ff96ce81631d55dc4bd92cd8e4aae162",
    "4911b6186866ab1f20f360aa597071789405b9de",
    "124c3bc05c3c27f100011788aa027c0cf9add40e",
    "18d65ab89bf55a293f70a1e98958ae7c120aeb0b",
    "fa0ef299b9fc50a867182216aa2b513742af0668",
    "12c6f0a9bc193b37de503021748cccf6d9168f45",
    "1b6a942e6f35de5f65935f36f63173c2d8325b9f"
  ],
  "APPLICATION_FRESH_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c.hash"
  ],
  "APPLICATION_RETAINED_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash"
  ],
  "REGISTRY_BLOB": "70794ade0c79891d5177c8f703eba0b1626d659f",
  "APPLICATION_AUDIT_DELIMITERS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine": ":= by"
  },
  "ORIGINAL267_ACCEPTANCE_PEER": "8b5c3845186af4462f2f7bc3f265719566d5b1f0",
  "ORIGINAL267_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
  ],
  "ORIGINAL267_NEW_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile"
  ],
  "ORIGINAL267_NEW_KEYS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut": "2204f77fd869d3b7b6965e6cfee4a1e1b06717c031b11f45067078a9e22b7903",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile": "4bf5a76b1a424150b83459369d4a74fabef797672af854e0bb5c54b2751ab6f2",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile": "f1a930a94e6180ac6644a507ddc23301e324d4239f41f4feb6c9ab72156ab475",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile": "c245cad12f8912053604f3520f38c5818aa73cf0a3245ca8efb6dc2502a8e0ff",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile": "b4ccf9f5a6f0ba2d3f6cab9e8fa23577a385b6e4e0b15cd8b71b2c10117e0700"
  },
  "ORIGINAL267_LEDGER": {
    "bytes": 11217,
    "computed_git_blob": "be5210a179040ecfaf90095d291ab8bba233b685",
    "sha256": "f85e4ffc81d6fa16f15f68d79fb5e425eb7efb6dfc135ca26fbff776157357c0"
  },
  "FIVE_TWO": "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
  "FIVE_TWO_SOURCE": {
    "path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.lean",
    "git_blob": "25137efc804f29b5b1fdb1571764fd975dac8db3",
    "bytes": 1535,
    "sha256": "3185d5eae3c46d1374181ffa3f5c8f2bd129f30d6f3dc5f6cb3d1c98c7012a1c"
  },
  "FIVE_TWO_KEY": "41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020",
  "FIVE_TWO_PRODUCTS": [
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
      "bytes": 1309,
      "sha256": "0508c7b5940e8f26d6aa5e93193096e357a87a20bd548035c7118064980d07da"
    },
    {
      "path": "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
      "bytes": 20,
      "sha256": "68a68a4181e4796af33ee51ea935d1189bb4758d52d319d2d835933402541569"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
      "bytes": 8488,
      "sha256": "ece07be12e8e189094eff2bfb5e3eecf213ebe0474899eae3f3a5d2a6a5b5fd4"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
      "bytes": 20,
      "sha256": "fcd96a73d9e0ec5ff628baf54011d8076f2a63447a1fc998755274f6270af196"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
      "bytes": 154608,
      "sha256": "430b123961e93ae5bf6d121b2db31f2037916ddeb1b6555ff4c8e57d1938d49b"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
      "bytes": 19,
      "sha256": "22b4a7c6b759ff03803ab186af892b06a0cf4ab1b4d42724d256902d4a435e10"
    },
    {
      "path": "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
      "bytes": 818,
      "sha256": "f4dd91220f88e514918a083fb36153c44e3ca8b77d49fe40fad68cbbc4d037dc"
    }
  ],
  "FIVE_TWO_OWNER": {
    "path": "lean/registry.d/serotine90_actual_incoming_prefix_exclusions.json",
    "git_blob": "70433433d7f306f38dd5ef7f7725d09cbdb7dee2",
    "project": "serotine90_actual_incoming_prefix_exclusions",
    "modules": [
      "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"
    ],
    "central": false
  },
  "APPLICATION_SOURCE_DELIMITERS": {
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture.growing_nine_corridor_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture.actual196_five_two_seven_nine_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow.sixteen_departure_target_nine_next_low": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow.actual196_five_two_seven_nine_sixteen_next_low": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.actual196_source35_five_two_seven_nine_first_high": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction.source35_first_departure_fourteen_or_eighteen": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction.actual196_source35_first_departure_fourteen_or_eighteen": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.first_fourteen_silent_nine_successor": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor.mirror_nine_column_transfer": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.actual196_five_two_seven_nine_first_fourteen_silent_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_departure_profile": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture.mirror_nine_corridor_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.actual196_five_two_seven_nine_mirror_first_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts.eighteen_departure_reflected_ports_nonzero": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.actual196_five_two_seven_nine_eighteen_reflected_ports": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds.actual196_source35_first_departure_combined_bounds": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput.growing_output_after_nine_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput.actual196_source35_next_growing_output": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor.mirror_four_silent_nine_successor": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.actual196_five_two_seven_nine_mirror_four_silent_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture.mirror_first_departure_forward_restriction": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.actual196_five_two_seven_nine_mirror_forward_departure": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine.mirror_seven_forces_next_target_non_nine": ":= by",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.actual196_five_two_seven_nine_mirror_seven_next_non_nine": ":= by"
  },
  "ORIGINAL279_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "ORIGINAL279_NEW_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine"
  ],
  "ORIGINAL279_NEW_KEYS": {
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile": "5fdf17987ec8420c18b8ad0964ceb5520ea31006bbef4d85c837ce9cf8f055b4",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine": "45c725421895ea1d285955176d4f0a82bb33d8f91149f775450be0f224cf5744",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile": "26c2cbdac48146f4be97e97e0bcf2f3ba6c2af09114ae6f5596f350d6b37b16b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine": "005c8096e8aa265fbd971a91a8e29f98c62a703ff7c1d090164468aa799358ec",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut": "d22c99b2d5e8478c757c4cd6cf7e3d03dace4d74b974fcc844071768d2314265"
  },
  "ORIGINAL279_LEDGER": {
    "bytes": 11937,
    "computed_git_blob": "d1401645fbccca16fdcdcf471bc17ab906fa9c43",
    "sha256": "e8580bc815c70f07d9a616686e68c52aa3fdf2b217c8c8b695bab443ff08ee77"
  },
  "ORIGINAL279_PRODUCTS": {
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c": {
      "bytes": 1540,
      "computed_git_blob": "b25b98826c6e8c4d1a13042f23796584a7c35eba",
      "sha256": "002deb4806a3b27f0c7439f3e88b8ae9f652e6adccdb1e9f6fbd40205a8974cc"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c.hash": {
      "bytes": 18,
      "computed_git_blob": "b2c1b498c124e25cab66fd74fe6138ee75a08695",
      "sha256": "d58ec776983b53ce93344fe62f4ba26d45f905dcf0657e4765b865a00500fa4c"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c": {
      "bytes": 1467,
      "computed_git_blob": "bd3a508b97500ccddf79838adb8cc1e3622191d6",
      "sha256": "5c9ccdf367db5b69d28b33397afc7107ce5a9a23e2b0e756205c107492f27682"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c.hash": {
      "bytes": 20,
      "computed_git_blob": "20da6e8526979e2f7867a3be37925617f57c057f",
      "sha256": "f8a9017a3d44f598289357a2a7c34c0ba962c552676ba7e4d3b0cfaa8899353f"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c": {
      "bytes": 1869,
      "computed_git_blob": "c682e0d3786302994446c837e957456f4349f19b",
      "sha256": "bda30599bd3ef94bf1ee8368d737097bf71cda84dfd14961a2e7b9f02f381e23"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c.hash": {
      "bytes": 19,
      "computed_git_blob": "494803209f8f10787316f8433b0d83fb383aa125",
      "sha256": "9708716485feecf2c5848f76b2d4f89c96fdf1679f075838049b3d2a90cc9771"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c": {
      "bytes": 1465,
      "computed_git_blob": "72e79961d6e094148513e20d8d32669d2f140885",
      "sha256": "8941ea36116556d8dcbb34d3f8dda4153d73806678ae9cfdb44dc16c7dac19bb"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c.hash": {
      "bytes": 19,
      "computed_git_blob": "43ca597dc6c4ff74fd98bc739b1bc535860d5b14",
      "sha256": "66e1f4160532b544176b3791c0db78ed2aea93dbd499e893bd2bc609c794652b"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c": {
      "bytes": 1309,
      "computed_git_blob": "8e30c3ac0cc7ee2894d4a49e23e9a123b6b5c994",
      "sha256": "0508c7b5940e8f26d6aa5e93193096e357a87a20bd548035c7118064980d07da"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash": {
      "bytes": 20,
      "computed_git_blob": "055d3df4b264441a6eec1078bf790eb9733245de",
      "sha256": "68a68a4181e4796af33ee51ea935d1189bb4758d52d319d2d835933402541569"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.c": {
      "bytes": 1363,
      "computed_git_blob": "484591a3b4b1762cc961f24fb4770e952502a64c",
      "sha256": "026fae832adb73d16cdaee95feb8c865d337dcaf82ed89445d455ea8556c4045"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.c.hash": {
      "bytes": 20,
      "computed_git_blob": "45fd716f4f98fb946eb6e6a044c35b970a0dc232",
      "sha256": "a84c7bac9ea15f4676a6ccf246ce650a0220b06d6928d895843b0ec53cfb9ecc"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c": {
      "bytes": 1311,
      "computed_git_blob": "6d2d2e7100662a5bc9a2236ba1bc2d599cd26c25",
      "sha256": "f9e0bb93a9c68e1c1e69098d1ce0660ffca5d6e79f48893dbdba8bb4b134d68f"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash": {
      "bytes": 19,
      "computed_git_blob": "241e52e9684792611064b3c92a226b55a11ff1e5",
      "sha256": "f8779640e93d4890e36eb230bcf6d017796075da53527da95abf1cd37fb25c5e"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c": {
      "bytes": 1461,
      "computed_git_blob": "58bc0532034f93064bc53fe89c4a7ab8aaf0320c",
      "sha256": "6e05c3b13527f47e60d810126aaa237bff053f8abe257150ffeaef398f74aa3f"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c.hash": {
      "bytes": 20,
      "computed_git_blob": "f6bc962aed146687b9821ec0e8c1990769f32305",
      "sha256": "ef88ee3e1206e806979c7a8298653491f6c3e6d6793eb628116e69a0e7d772fe"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c": {
      "bytes": 1420,
      "computed_git_blob": "fd3f0bd97564d2feb73913d528be22c348dcdf98",
      "sha256": "ed6367c8bda18cb1436c02aea54201846732d1ea5463881479b7d0141c24a50a"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c.hash": {
      "bytes": 19,
      "computed_git_blob": "59f48f53a5051f5232ca42fc4adc9cd9fe064bfd",
      "sha256": "20b361e51b7578d3191ca6594f2a1ed61372d5dfae4b7ee7b8f95580913ce389"
    },
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c": {
      "bytes": 531975,
      "computed_git_blob": "891fd6cdc0068daab7afc383e1537c5d529ae5c4",
      "sha256": "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"
    },
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash": {
      "bytes": 20,
      "computed_git_blob": "45c9e31c711b28d3030343c8e74bb6ee30cbc8c7",
      "sha256": "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.ilean": {
      "bytes": 42735,
      "computed_git_blob": "ea8c7349e77463a3235bd598887efb7b7db9b993",
      "sha256": "7a973bb89b4f1f9213546a96140e8c2ba199e01a08a86bc3d58d5f432e65d723"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "1a6fdcc8b0a367a16f3ca6e29968e986da6376d1",
      "sha256": "f7b6f57378fafc12216fee8d38cb8f95d220045d62b4ec22f822304f6d0f962e"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.olean": {
      "bytes": 579720,
      "computed_git_blob": "b7273a357efc2aefce78601da2c9872ba4eb8300",
      "sha256": "9f7738166976fbf3c7f1a983e9d8233fb5a8ba7dcf84b4887ad1e87c525f14e5"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.olean.hash": {
      "bytes": 18,
      "computed_git_blob": "05b0f41febeb92aeab554442fc7064da58750144",
      "sha256": "94c77fea42d6ff8595ece529884074ce37e83e856ae05b555687ee9fd1750327"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.trace": {
      "bytes": 1437,
      "computed_git_blob": "02b289964079b9a28a177a7a84df87bb38274092",
      "sha256": "7ca8bacaeeaf0c8a0d35c0c8cde2ff60570ddb63a23e6adc31ea663c234cf563"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean": {
      "bytes": 19210,
      "computed_git_blob": "4acebcf383a6502ab0f11f15aaa4228239f73cda",
      "sha256": "17a5b25c5678a114e1296e94da824f6cf7e9a05c6fd1b075d321bcd14e649cae"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean.hash": {
      "bytes": 18,
      "computed_git_blob": "0103612e43583b6b3baa4f326f8ab31510d1af2c",
      "sha256": "aa221729ae924dce71c27f6e09449b4aa8bcb5b24c1368b2c393ec7d00d05750"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean": {
      "bytes": 602320,
      "computed_git_blob": "37bd4bd7df1ace64f7f44c355d719cb9ae097bae",
      "sha256": "e32d198797795ed71f71ec57d958284f03675ee3501f4e8d8907f53efd47abb7"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "f45f6e78af90db6d1d7e22fff8d3f0d6e4df44f5",
      "sha256": "2c2af75806b4ff85a074b33b962db21b9d795d7929c5be21c90c310cc9684506"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.trace": {
      "bytes": 928,
      "computed_git_blob": "2fa26b603fd4f82057574908a9395efc381bc0ea",
      "sha256": "f3de423c98bcc1b81e5c3e956801fd7b1abf4294b788bdcf8735ef479d335371"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean": {
      "bytes": 31162,
      "computed_git_blob": "d7e23f315bae8017c3da34acf2942b591bc8e4a9",
      "sha256": "231d6a31886408ff2e1fbb71f021ebf3f58d3744367d246ef506fd854a0ccad4"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "60793a346470fc86c636dad5d93148aaee1ed389",
      "sha256": "3ff26394c1fd58b5e354c222c83c7644ccdf7e0453cae3782e2adb9dfce5042e"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean": {
      "bytes": 919272,
      "computed_git_blob": "f8472cd6861c69e1bf8bbf16779a67672c26a3ed",
      "sha256": "a09bd7a6cb5b1a007b5b82d3254a825c41997ba0167b5c4de7aa70ab7a4942d6"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "90019542a514b1a061ecd6b2c134dc9af992402d",
      "sha256": "d2f9e093e564b22184dc11376f4b1a906fbd49eb62975a5bbf261657f6f1d463"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.trace": {
      "bytes": 999,
      "computed_git_blob": "110da89c1b8d8f2995695869dc5261b0ead2fcc2",
      "sha256": "237ac49d5075bb9137e8fc7a890a3ffec66c7f696cac9b79423f1d8d6e0ba374"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean": {
      "bytes": 43877,
      "computed_git_blob": "08882502afb903197131c8a4266e2d8fe88a5b4c",
      "sha256": "e817fbdbbe4dfa3c5972192725a4144526e5aa8b8d3057e3ef554c510fab8148"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "ad4ef3e9a94c8d9f79da9fd260c09202147c5cc0",
      "sha256": "c752a4ee6479f17496268afa30cb208b386894593cb08701d59cb88d52d63fbf"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean": {
      "bytes": 937424,
      "computed_git_blob": "0ec5a7e1cd02934064ea4aeb71584c6bc976c5ed",
      "sha256": "5946dfba7f04f1ab2e509c66fc16b39ae30da48109013a0fbcf17922bacba858"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "ec5c58e6147048a66800c6ac4ff4ae13e00d8d25",
      "sha256": "192f0d4c94a5b4632155418d6daea161bcc7912c90483ddd3c8f09fcd2943a7c"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.trace": {
      "bytes": 968,
      "computed_git_blob": "c74a0742bda72f81241494eec09fbe6e4e273f3f",
      "sha256": "29ad378e96700395d6b1342cabab7f38e04b369e7a0c70e601803fc2812fc525"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean": {
      "bytes": 8488,
      "computed_git_blob": "58a308e9efa4dce45b3075cf62cd7c0e6de6829a",
      "sha256": "ece07be12e8e189094eff2bfb5e3eecf213ebe0474899eae3f3a5d2a6a5b5fd4"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "cc6c397ed6aba07b62bc04aea9cff3931e4ba2be",
      "sha256": "fcd96a73d9e0ec5ff628baf54011d8076f2a63447a1fc998755274f6270af196"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean": {
      "bytes": 154608,
      "computed_git_blob": "1bbfbefc903d672ea91b3ccbdcf73a35f54fd354",
      "sha256": "430b123961e93ae5bf6d121b2db31f2037916ddeb1b6555ff4c8e57d1938d49b"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "3b2018af6067542f4e4c33d6fb8e4ebfac83ac74",
      "sha256": "22b4a7c6b759ff03803ab186af892b06a0cf4ab1b4d42724d256902d4a435e10"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace": {
      "bytes": 818,
      "computed_git_blob": "4294c73b1055613acbffe7877d8903d53f24b041",
      "sha256": "f4dd91220f88e514918a083fb36153c44e3ca8b77d49fe40fad68cbbc4d037dc"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ilean": {
      "bytes": 116405,
      "computed_git_blob": "54f5b1b38ecd97b05d454579c2cb2ac517261953",
      "sha256": "c6ac2e5a9742f9c2479fbdcbbd8c625d86a624f9788ce821013f906eb155833f"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "5976abeedb7ee77742443c8229d631e6f6af545e",
      "sha256": "c272868fc5c5ef26897602fa83ec83b0042a6f4f1ae5fe03c3fad9f3970b8315"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.olean": {
      "bytes": 1708456,
      "computed_git_blob": "c3074c10ef7ff2cd500257a0c49e0df0a8d6da26",
      "sha256": "14497ebba28aa4283d8d8c38fa7247b768a4fef043ecdd7502248871d9f351d3"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "ebeec2893a677adea3d5f3d686fb6a7d91d5710f",
      "sha256": "0f9cb6d751a06e20d9b98b6a9dfb2da0fa3265362ac32d0f46bdad9eb91d4d63"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion.trace": {
      "bytes": 2060,
      "computed_git_blob": "5ed51ec0859ae4e7a16ce994085ab3351be16a71",
      "sha256": "648a26ff59a65d66a80ef26588233389ea3b9a05646b9e62151e4aebfa738b64"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean": {
      "bytes": 50751,
      "computed_git_blob": "42e7badf076587b54f6539a43101f25c91326645",
      "sha256": "349fc4ab6f5fbfbfa091ae1c17ea5aeca465fb4c33fb050f592f7fa8ca23e9d3"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "efddde2be4fc97bdf95a87e5b2cfc68232582bc8",
      "sha256": "dd7fc741581b232f05e8353491680dff9679290ebef3df9733ee527cbbad2bf8"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean": {
      "bytes": 941624,
      "computed_git_blob": "87dc779b282f5b7a78249863410da1507b7681fb",
      "sha256": "b595a711b5757bd703fe8456b10359c912ac94c2b504aba7b101596c4dfb8af3"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash": {
      "bytes": 20,
      "computed_git_blob": "f99ab92f96ea5617807c4a7e4d1c012a69cf7f5a",
      "sha256": "5a10b8bac05741e56f0083cc8f3c7603f3ebc229185bf8f860b283ac905ad007"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace": {
      "bytes": 1116,
      "computed_git_blob": "e5ae90b4429b22e2365dd43f8f695412d09ca592",
      "sha256": "a37ffdf3cca74c5b05a654567d046299e30e79973c5752ecf9ba975a3b354de1"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean": {
      "bytes": 32591,
      "computed_git_blob": "315ad5d219a9a579e0cb5a91e899c92427f46804",
      "sha256": "d9f05cbb043fe589a180767c01d07252dcb9500afcb18038a307ad11a119f40e"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "a6e8276f37f90169ef6ddc4a380a5fe06dbe7cdf",
      "sha256": "feefcbdddf79f6251366494b684eae7483813ea1c50495db6b5f1c1075660aaa"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean": {
      "bytes": 1151800,
      "computed_git_blob": "5d30d39efbeca81cb4fed8ee21e0dfd13e1e11fc",
      "sha256": "e259a7b16c367851f6b97bfffe3d8268126fbd681b1fab0c092f18fafce0fed0"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean.hash": {
      "bytes": 20,
      "computed_git_blob": "3ffb5585b2cebce51ee49fea22d2bef5710c93f0",
      "sha256": "15ef622b3b6b87f4c5027ae5d4acadaac35b3493e62b536ee271132e38f4a5ba"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.trace": {
      "bytes": 966,
      "computed_git_blob": "6d6db03a785e18e4f6499730d4112b29c3476a90",
      "sha256": "0b8ce59dcb0448b03f26907df23df1e1de63bf1d04497e64a44286c89461e250"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean": {
      "bytes": 33356,
      "computed_git_blob": "bdcc9b69c1037c6775034e44607187ab70a89d73",
      "sha256": "15f83db076c714607feff15f66bf1c2e8bf7838c48222310c6e1283aabcf7adb"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "67e5ad47a47f6618d6524c83730cf56f9abacda7",
      "sha256": "46eada09b8f019cd8dd9cb31ceffb782289b6a0d5141f500531d74118c482560"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean": {
      "bytes": 1035728,
      "computed_git_blob": "c32dcc19979e07adc2aaac35a318698a194bc57f",
      "sha256": "5c678ce5fee1aa4d3123fd0e0f7c1cf493a5fbc427caef2864b090dd68fa33d0"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "30b3fb54b98a28def9fcc25357c6a23a51570b63",
      "sha256": "6701528f9c48b39e75c6585e8ad76b8f545cff8a828b36397e3d7d8a224419fb"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.trace": {
      "bytes": 1409,
      "computed_git_blob": "f4ee11eb43dc4c52c4b264f71ddc4016881466e3",
      "sha256": "449eda63afcf6ab57ea68e40204f01d5d1d63e3f9c5abec3da1101f4454deb75"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean": {
      "bytes": 197148,
      "computed_git_blob": "2b9c09be7e4e93f2ec15efe01ef1b66dab81e8b4",
      "sha256": "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "444e29ada85bed163587e7fa8de55c8bb2d16aae",
      "sha256": "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean": {
      "bytes": 13922984,
      "computed_git_blob": "63f80c5d3211e3835241337b7622593246519fb3",
      "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "83a59edc24e9f691906cecf20ab1c858167d1921",
      "sha256": "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace": {
      "bytes": 24198,
      "computed_git_blob": "13b62a10abdbdb59c2e643241577588be9d7c70a",
      "sha256": "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c": {
      "bytes": 1661,
      "computed_git_blob": "8763a14d35c26ed0a9ea455e48fe85dd9c6c86d5",
      "sha256": "be94f3dd2836b9d33e25d40f1cdc39bde98b8b80c03434ca9fdd649d718f07ab"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c.hash": {
      "bytes": 19,
      "computed_git_blob": "cbbdf16a0b90029948836116a1208896f7896a18",
      "sha256": "0365deec436c40ba33f83447f067bfbb1aee39d9feb925ad359ada44deeb2083"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c": {
      "bytes": 1867,
      "computed_git_blob": "18b47570cb495c2aa44e4813c701df72b35ada41",
      "sha256": "ecf5da248e0e799bbcf61fcc2dffeffc02c727d84cb47e94943e61c5022176b4"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash": {
      "bytes": 20,
      "computed_git_blob": "3d0f02761dad458c1f902e0accaec6e12d74759a",
      "sha256": "160aa257d64db833d4733675c048dc8ec755b4391791ff0628d1420ea8879480"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c": {
      "bytes": 1836,
      "computed_git_blob": "35a0dd72752b8afeec0a977d489e8c8c0f814103",
      "sha256": "5bc2301f4ffd997c20cef0e45f2ef3e6c67eb7be05838dccbff234b0e592093a"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c.hash": {
      "bytes": 20,
      "computed_git_blob": "2b7ea413f252e1fd6ad82cbc92fa747b6fda701f",
      "sha256": "4afb73b82b3332cc4d7119dc6905eca52c3c49c0dac01fa2ed31edc34fc7404b"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c": {
      "bytes": 1880,
      "computed_git_blob": "d66986aededba24e7ddd48469419054fcb1a9152",
      "sha256": "74f2882fba27c9d176751317567b12deeb745a27a45246857d58447960af60e9"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c.hash": {
      "bytes": 20,
      "computed_git_blob": "c74d332d349231de8536c6375209fe65a9affef1",
      "sha256": "02a0bcf058192bd1e553e91119a631caa06d67de47b4bf6fe83f2e1825f2ab14"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c": {
      "bytes": 1331,
      "computed_git_blob": "5b883f38c190786f13a133529a36194d886e5cce",
      "sha256": "b8fd7ad1bfc1f1fe2d9c003834ab3443bd06f30fa66bcdb9571812b6d5a23408"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c.hash": {
      "bytes": 19,
      "computed_git_blob": "7391141ce0bfa500c48f5cc666c2e7742ec04891",
      "sha256": "3543f63d03d5c23e8c5eb37c8d62339dd285a0ad88d9b73d8ced6d20036155c2"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean": {
      "bytes": 51908,
      "computed_git_blob": "cb9b70504e9cda0f12a6978b6743a14e7d2be9ad",
      "sha256": "7ba9074f3b0b6a724d389e9cc8a6af20ddd0f70a960e11d8cf0d7a9ec751d467"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "e461c3423799e0c43a9c977c8a58395e51b5ee6e",
      "sha256": "b49c2aec127c969ed01e7b23594e821ee3eb5d60c9695bb22d2980bd707dc1ac"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean": {
      "bytes": 763160,
      "computed_git_blob": "6bbf7b7b72542754f2cda2736e9910b90383d3b0",
      "sha256": "a48fcc1d96bce1edfdfc2e88b6719b9d875ad52a31692915aa11f745b0baa7da"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "06b8bfbf691206df9fa46c9465b47eb8d18e277a",
      "sha256": "a4e75c2fb9407b4ce2d9201700e4aadac99d9f7533c5b4c22dbb85df0137e69d"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.trace": {
      "bytes": 2303,
      "computed_git_blob": "88dff3ab50cb9df957bae5a3794459b4ff225e9f",
      "sha256": "587e97c6ef3b9d8b2617f197e7f1dbcf34e88dfd4451caaf612b545ed96be15d"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean": {
      "bytes": 16398,
      "computed_git_blob": "2c6e456b515e5006c899e55794b16ac65eb35e45",
      "sha256": "8bfab85c4729bf533ca76b3808a5d2099bc7e7820e83c5572edc6c5bf99bf86d"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "d7e47d12349bbff79abb5483a5c89832eb37afca",
      "sha256": "66380730f4044ade888ec85fcfa1b4e5f18f157610503d9c34a54d997998cd5d"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean": {
      "bytes": 977320,
      "computed_git_blob": "8f4a368b061a5b9d51a6c73dfbfa9173ad981ed2",
      "sha256": "8c0d1f3393ccf055e4c2e2ac9f9a2209cd72455bb439e9de6879d65f85bea2a1"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "7b44bb9329ee7032618ca8da686e802c150036c2",
      "sha256": "8bdbcb58be8bf5b53b3f0337c74c2a6df73bb950f5e82fb538c7e146c76edac4"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.trace": {
      "bytes": 948,
      "computed_git_blob": "74a43fe92d5c0c8821f1aa26ae4757578bda099b",
      "sha256": "77928f5dc6b6c5e55f5b7e95649cf64689558226fc8a0b81fc6771f3818f3a85"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean": {
      "bytes": 26860,
      "computed_git_blob": "af84b1b1020576134fe616a66fabae85c5a96213",
      "sha256": "3769bed691f3f244d9e9864b0e683f99fe5964d83ef4ab06ef7b2b32e6fed2b5"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "6fb65df6a64c87ee61668c047cdb3e4254ae2fa6",
      "sha256": "d3abe91d47b3e33baf1cc76a24ba385d67d279c01d8ce15c54a972f9e9afd322"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean": {
      "bytes": 1356392,
      "computed_git_blob": "6ce3056c540873bc0bd221712d5315a65041eb9e",
      "sha256": "fdba4c1d3efa625bd02a4df442c4e1532bbe34a942196d573d7f63d58c82b6b6"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean.hash": {
      "bytes": 20,
      "computed_git_blob": "449580c2e816e1bd2aac665bd160f217b6945791",
      "sha256": "fc84045b237b44394f73f8599a3f6ae9232537190c8b49d45d60c47f4e906e64"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.trace": {
      "bytes": 934,
      "computed_git_blob": "a59b55874dabad92a3d2c26b6a86a42f3417da2f",
      "sha256": "54c5891bc953294e4c8263a1ccc0ce31b436b8c6a5c1c19e2d1fc835bac3a348"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean": {
      "bytes": 23504,
      "computed_git_blob": "550a633cf194d98f8fc47e88911ebed6554dd5c7",
      "sha256": "f29fcf11b9739865b8357b09ec7e4fdc9436366d4e5af983151b44515647dcc7"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean.hash": {
      "bytes": 20,
      "computed_git_blob": "b7d9f674f0a746015f8ff20cca5cdcd090511a54",
      "sha256": "e80047a5294e08f0c424508276593bfc471eb804da4209439d8e1d39308a1e57"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean": {
      "bytes": 967048,
      "computed_git_blob": "364ac8494947a6cc2554027e456c9e81f129c632",
      "sha256": "0b05f73a33db2bd6030b59ce7b38e4a31a1cf54f22619f1b36996ef37fbb681e"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean.hash": {
      "bytes": 19,
      "computed_git_blob": "6d38c57a65dc099e926d068a3149736080ac7d8b",
      "sha256": "8dc56dca3415fa3cb81bd928da69108a8b87952c45eea5b74f0d3ea28783d872"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.trace": {
      "bytes": 970,
      "computed_git_blob": "8b0d8f1460694a8c96bae4cef1219f9001ddcd4b",
      "sha256": "2c076a10daf14398322b8f60a1a4fd8d2a9124f38feacf32f3c9de67ebe059e0"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean": {
      "bytes": 15043,
      "computed_git_blob": "4ca61b3f27b838dd45e1cc3a6803351518c8c90a",
      "sha256": "34c5e33862196abbba368e3da20869af2f39ba0a0ec38e218491ad896a5890b9"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean.hash": {
      "bytes": 19,
      "computed_git_blob": "5d2fd459885a0740dfe5da26899707f4a909d889",
      "sha256": "478f08ae2ce12e6262283ca4faa462cefcbfc3db29117ac8178de7e80d8ab35b"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean": {
      "bytes": 603392,
      "computed_git_blob": "b7acde1f1d9daa322c8f348092bac7c85890d03d",
      "sha256": "820501da65da9f9fbc7c9fb97d6e765e0119ffa23ab6c7c98a9848378c5482c1"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean.hash": {
      "bytes": 20,
      "computed_git_blob": "01cfe2f8287b41480de23d26c3bf03436445e17a",
      "sha256": "4ff088de73562e948be68fa03255174b07c617ed880f757ddfea42c0b6c1707a"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.trace": {
      "bytes": 903,
      "computed_git_blob": "4246c22ceabcb8c01852aea772714898384991eb",
      "sha256": "c9dce3fc7114946a98f1318f68f16cddf51d86c385796ee90fa8a713ab66a0df"
    }
  },
  "ORIGINAL279_ACCEPTANCE_RECORD": {
    "bytes": 270528,
    "computed_git_blob": "9cea43a33701ca66d8a976050171c77971deb676",
    "sha256": "93f0115f06736ee826605d68f22ecfc6be07384806ce28f1516c491ba05d0b62"
  },
  "ORIGINAL279_ROOT_CHECKS": {
    "checks": 214,
    "verifier": "62fdf57da1477c701e5d65f1b806e5453b35a275",
    "input": "38dd666ebf86619fab3817454391daedd4c47b2e",
    "result": "e195516e39075071005ba4ce3ae43c60d8e66c92",
    "accepted_index": "302d142cf6259a15500b69c0519dc42356ad54c5",
    "independent_index": "1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c"
  },
  "SOURCE_ASSEMBLY_REVIEW_INDEX": "2c77ae12397cd69a39efc6b57b2e2142f2d0507f",
  "COHORT_INPUT_COUNTS": {
    "fresh_modules": 22,
    "full_endpoints": 24,
    "explicit_arguments": 382,
    "imported_files": 22,
    "mathematical_source_closure": 35,
    "retained_modules": 15,
    "retained_products": 105,
    "installed_files_including_genuine_ledger": 106,
    "fresh_products": 154,
    "final_products": 259,
    "custody_source_graph": 37,
    "actual_imported_accepted_modules": 13
  },
  "APPLICATION_COMPILE_CACHE_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "APPLICATION_NEW_BUILD_MODULES": [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput"
  ],
  "APPLICATION_COMPILE_CACHE_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c.hash"
  ],
  "APPLICATION_NEW_BUILD_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.c.hash"
  ],
  "APPLICATION_PROTECTED_MODULES": [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourFifthExactNine",
    "P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthProfile",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFifthExactNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineSixteenNextLow",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEarlierFirstHigh",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapFirstFourteenSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureCombinedBounds",
    "P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorFourSilentNineSuccessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    "P196.Actual196NongrowthAdjacency.ZeroGapMirrorSevenNextNonNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine"
  ],
  "APPLICATION_PROTECTED_PRODUCT_PATHS": [
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c",
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash",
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
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenIncomingClock.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourHighCutFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFiveTwoIncomingGrowth.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCutForcesLowOutputCut.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualTwoElevenThreeFourFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/FiveTwoSevenIncomingProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthProfile.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFifthExactNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSixteenDepartureNextTargetLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineSixteenNextLow.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEarlierFirstHigh.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureRestriction.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapFirstFourteenSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineFirstFourteenSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineCorridorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFirstDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapEighteenDepartureReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineEighteenReflectedPorts.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35FirstDepartureCombinedBounds.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSource35NextGrowingOutput.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorFourSilentNineSuccessor.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorFourSilentNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorNineForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMirrorSevenNextNonNine.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.trace",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine.c.hash"
  ],
  "SOURCE_REPAIR_INDEX": "62a01d77e8129b60f9d074e60b691e9b818b7de9",
  "SOURCE_REPAIR_PEER_INDEX": "175d907e4d3f6806f2343069c99dc06e1dae8f65",
  "CACHE_REUSE_SCOPE": {
    "accepted_modules": 15,
    "accepted_products": 105,
    "compiled_only_modules": 21,
    "compiled_only_products": 147,
    "protected_modules": 36,
    "protected_products": 252,
    "installed_files_including_genuine_ledger": 253,
    "new_builds": 1,
    "new_build_products": 7,
    "first_replays": 22,
    "full_endpoints": 24,
    "explicit_arguments": 382,
    "final_products": 259,
    "failed_products_admitted": 0
  }
}''')
globals().update(_DATA)
