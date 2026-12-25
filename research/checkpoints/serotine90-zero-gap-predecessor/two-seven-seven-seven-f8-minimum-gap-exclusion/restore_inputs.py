#!/usr/bin/env python3
"""Restore54 exact accepted imports from two original successful producers.

Usage: restore_inputs.py SUFFIX_DONOR CENTRAL_DONOR RECEIPT
The original Suffix and Central authority helpers are loaded byte-exact.
Their main functions are never invoked. One genuine Suffix ledger is retained.
This program performs no compiler or kernel-replay invocation.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

TOOLCHAIN = "leanprover/lean4:v4.19.0"

CONTROLS = [
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "tools/verify.py",
    "tools/lean_source.py",
]

CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}

LEDGER = "lean/.lake/kernel-replay-ok.json"

FOUNDATION = "P196.Foundations.LychrelDigitSums"

F8_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-f8-minimum-gap-exclusion"

F8_RUNTIME = "serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion"

F8_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion"

F8_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion.yml"

F8_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_F8_MINIMUM_GAP_INPUTS_READY"

F8_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion",
]

F8_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion": "168f4af982caf7f03625e61ab1c123976de1e32c",
}

F8_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion",
    ],
}

F8_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion.growth_two_nongrowth_f8_minimum_gap_impossible",
    ],
}

F8_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion.growth_two_nongrowth_f8_minimum_gap_impossible",
]

F8_EXPLICIT_ARGUMENT_COUNTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenF8MinimumGapExclusion.growth_two_nongrowth_f8_minimum_gap_impossible": 40,
}

F8_ACCEPTED_MODULES = [
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Actual196NongrowthAdjacency.Profiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
    "P196.Direct196Nongrowth.Actual",
    "P196.Direct196Nongrowth.ActualFour",
    "P196.Direct196Nongrowth.Double",
    "P196.Direct196Nongrowth.DoubleProfiles",
    "P196.Direct196Nongrowth.Profiles",
    "P196.Direct196Nongrowth.Scalar",
    "P196.Direct196Nongrowth.Triple",
    "P196.Direct196Nongrowth.TripleProduct",
    "P196.Direct196Nongrowth.TripleProductConstraints",
    "P196.Direct196Nongrowth.TripleProductProfiles",
    "P196.Direct196Nongrowth.TripleProfiles",
    "P196.Drafts.Agent3PrefixContraction.PathCounts",
    "P196.Drafts.Agent3TwoHistory.InverseFibers",
    "P196.Drafts.Agent3TwoHistory.WordBridge",
    "P196.Foundations.IncomingCarry",
    "P196.Foundations.LychrelDigitSums",
]

F8_ACCEPTED_KEYS = {
    "P196.Actual196NongrowthAdjacency.Basic": "e7fda91681cd3299b70292eb239b41568b2a5f4a2a48e8184a55a45b096830cd",
    "P196.Actual196NongrowthAdjacency.Profiles": "c82c88fba904c1875d62b6ac0970d52fd01de63d6a3ff06a96e7e6dce1138ddc",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "1130fda0dce7af0289f7d29afaa8411718e271b66b70652a5841d8d5a5668222",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "6f677007b69cd80ed277d649a5fedf719d0ebe3e28e51b71f7a7940570dba574",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "785e7a56cea62acf9dd34e86d920b3ca234a6765b75126ee2e1a7d9c043c7d3f",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "e7b9340b961ee0a771906bb3c1466b506ca9a5016c8ef604e9e946ae594d7c1d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "285ee0eec578893bc4644ed1d279c1f03c75d6d0f527144f8852387111b6e4ef",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "0843c12683b71741b984fdd3d3ad7c484ba930c24036bbe0a7220e77ead7c418",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "f2d3e15322e6743e994eb7cfe5f417c86bb1618ff466a86d939ef9f1c1684ab3",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "fde60d3c47f7e6b9e79f145160f83a26c469f4e528b99a3a16718a2d061bb46e",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "e5f1f021aa6ba1e2d126f9ddb57e2b0e2b6c270b169e271f4413af9d8a91dc53",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "d54d7c232529abf7a0490a4e4e8bd6476c64e58dfec5946e1493ae4249cd2e90",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "1b78dac6135cc5874f156b1d0e60963c211ac5e1922ad2ce090a3cb98894eb51",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "fed10ffa3aebfc6c9e13489de048003e4711ce5c032f2680640ae983955bad4d",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "21cb5e97a9740b613a3f9db0516bd3e559e68adc888d060f6ba8123857d4e38f",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "2407ee30d84bfd0fe5e417a83d216b27b21d9556cfaabae741d01d278389b303",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "0f4c0ecd2e8d054d17928f5c1ce024a75f81b8a09b2f1bdd92e344743e8bde0e",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "bc12ccd935aabbdcc745630b9bfd13c093abeeb26c73b63778c226e126d4c6e2",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "33a968922767263177b7730c03d4d4b1286ddac1faf23c25872a684f62ad4eea",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "a9a3e26b9a07937bb63ffbb2f441352c4f3f71d3c98808b5f3cf98c6d2172747",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "3934d30ada07fa1ecb649aacd346d0d070a590f286ee2b9dac082d03784f943d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "f8b44949dbfd6461a5845320396352ad37c380a3f393b3ac0ba49dc97f9d9dba",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "01a68156577bea9985dd52c448d8a67fc6904c1be6202762757e63e9b4787767",
    "P196.Direct196Nongrowth.Actual": "4dd22a73c146fb2a4644ea44ac76b84080c2a9182a393cef7db9ee261858dd6f",
    "P196.Direct196Nongrowth.ActualFour": "e5b1b1393e30e543c85794312df7e934bda67cfc5d224308bb594df23d90034e",
    "P196.Direct196Nongrowth.Double": "222b227113a1d81670904ac2402b54b529dabc7eef0c83326f080f614e12a827",
    "P196.Direct196Nongrowth.DoubleProfiles": "8f40adf32982b6439d2d642b7cde470637df5cf72ecb7af9e201d5595a13d957",
    "P196.Direct196Nongrowth.Profiles": "6dd1651625ced19684eb15b80a2fab3d8729467a015d682c2d2132ab7a29f579",
    "P196.Direct196Nongrowth.Scalar": "3c0dd4c074b9ed1c7987ec06657e66318df2080e03847d6a8f72e20dfe8737d3",
    "P196.Direct196Nongrowth.Triple": "9bcaee77a4c0b62a6c2ce14aea2e711f5c94c25642e30bdd44db4c2f852cb851",
    "P196.Direct196Nongrowth.TripleProduct": "79080a987315728d588f962750f76d0380f1df57e571e6e99c1e35e445db0631",
    "P196.Direct196Nongrowth.TripleProductConstraints": "e21e2e52c48f686dabbb4931975159e1d84ab7d97ae5982d7160df11daaf1dc4",
    "P196.Direct196Nongrowth.TripleProductProfiles": "912851b5379ca82a533d9e14bd0d382ee85cb379a1b10e6b1f78bbd2a8fde529",
    "P196.Direct196Nongrowth.TripleProfiles": "47fb3cf0c9c8494ca1f2a434760082be025fcf1961b6258928305549d27b3b52",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "da45ffe238c1b6e509aa814aa775f9e649f0bd69fa6083b2569a739a4a4a7c76",
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "7a2b901dfbd375497e83e874fb6eb1d9513467a71e26d349e04ae8145be34f5d",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "b9069b3148d8709f59bc243dd26152a5a74e1675749398920f5a7a23da803ab4",
    "P196.Foundations.IncomingCarry": "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
}

F8_ACCEPTED_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.Basic": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
    "P196.Actual196NongrowthAdjacency.Profiles": "f9cedf58d7cd1875faebee56400506157d48dd77",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "1ca82fbf7a57cf1fe2ce35745ee26b72a8c06d97",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "c15529094cf30ac8e84143c1d015814a6262989e",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "648d1fe6fe8b7b8195d8be2c6c636880fc031bb3",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "bb5953da06f7b2a703d79a582f52a5d52e21e21d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "15278efdca92d513ac7415bfa05472513f1bdc28",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "689bfeda04b761e5f755aa13f869c80d7e8db888",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "18df72bbc008004b433b6c36250a613d4e5b7021",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "1bc7851ebd208b73d0c59f0039e6eaebaa3109b4",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "da26c656778f0fb9840d203bbe777bd7e12ba71f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "01ce71e70cd09dab227668c3253b01eb58025773",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "461de314dce4a4146e6821100432f2be61725c3f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "292603a7227de020e7034a8bfc683f8b91bd63c1",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "904e2e5ffb164039fa4b1c02b33fdda66544d053",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "1a697e7d6fec2473d9a9340e5da396d29e63c88d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "7acd5fac2591327dd94f93697860347c145e62c0",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "108bac9e49fa6aa22a7d59642bb020e2c28b2934",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "cf7e5d6fb63debf293990858f2b09e9c0ead4e2b",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "077037f4d6d6c2dfbbaa93c46765652aa8ac1423",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "a09bc28361e546b631dd8fd51a59c1c588920f37",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "ff8dfdfd7ac4e8658e77909b295de40429252b0e",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "5ab04561709f040773e628adc1b136dac55ef259",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "8597daf757136e093cf55c521ca057d76989a5db",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "82ae7db6e63b459c137e38347717dd87a1437665",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "899f58382edb0ae269da4889b971b6b6f1043d90",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "51bc57c08a2da26ca29ee11d0862baf62add420a",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "5e275844ffce91c2c351afef626d49c78da8f501",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "c5b7dccd5ff67fc08406c82ea87e14fb34dec627",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "2a3718dabc737c2a7ada04efd8f2e63cebfa1254",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "6dd36335a866408eabfbc65241ce4fa68bd6d0cb",
    "P196.Direct196Nongrowth.Actual": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd",
    "P196.Direct196Nongrowth.ActualFour": "ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb",
    "P196.Direct196Nongrowth.Double": "a10df83304707039c299ff7737d31a057e5f1749",
    "P196.Direct196Nongrowth.DoubleProfiles": "accf96a46f17d80fb113dfd74508d932923a4f96",
    "P196.Direct196Nongrowth.Profiles": "f9daf7ce3824a29fc05cf2717100513d73b22a3e",
    "P196.Direct196Nongrowth.Scalar": "2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c",
    "P196.Direct196Nongrowth.Triple": "34773f12a6445a6dbca4e32ff34e6289a29ef374",
    "P196.Direct196Nongrowth.TripleProduct": "a076f9af8b30d61367b1bdf8b9204eb32411865a",
    "P196.Direct196Nongrowth.TripleProductConstraints": "ec6550843e9a40203cebd51c7f16063072a0221a",
    "P196.Direct196Nongrowth.TripleProductProfiles": "e020e8c1cb4cfd2df9b2511d21ab009519edffff",
    "P196.Direct196Nongrowth.TripleProfiles": "90a6e21e54e6f9b26c8bad1bedf72126bef00660",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "c78a085954024374a280d0208e5cbdfc90294ff8",
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "cade8ace6359fe8246a29ec781859e3a39b00e11",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "ffee0ee11a31bd7dd5535b4aa836bf65f2e70e60",
    "P196.Foundations.IncomingCarry": "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
}

F8_ACCEPTED_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.Basic": [
        "P196.Drafts.Agent3TwoHistory.InverseFibers",
    ],
    "P196.Actual196NongrowthAdjacency.Profiles": [
        "P196.Drafts.Agent3TwoHistory.WordBridge",
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.Basic",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
        "P196.Direct196Nongrowth.TripleProductProfiles",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": [
        "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
        "P196.Foundations.IncomingCarry",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": [
        "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": [
        "P196.Direct196Nongrowth.TripleProduct",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": [
        "P196.Foundations.IncomingCarry",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
        "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Direct196Nongrowth.Actual": [
        "P196.Direct196Nongrowth.DoubleProfiles",
    ],
    "P196.Direct196Nongrowth.ActualFour": [
        "P196.Direct196Nongrowth.Actual",
        "P196.Direct196Nongrowth.TripleProfiles",
    ],
    "P196.Direct196Nongrowth.Double": [
        "P196.Direct196Nongrowth.Scalar",
    ],
    "P196.Direct196Nongrowth.DoubleProfiles": [
        "P196.Direct196Nongrowth.Profiles",
        "P196.Direct196Nongrowth.Double",
    ],
    "P196.Direct196Nongrowth.Profiles": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Direct196Nongrowth.Scalar",
    ],
    "P196.Direct196Nongrowth.Scalar": [
        "Std",
    ],
    "P196.Direct196Nongrowth.Triple": [
        "P196.Direct196Nongrowth.Scalar",
    ],
    "P196.Direct196Nongrowth.TripleProduct": [
        "P196.Actual196NongrowthAdjacency.Basic",
        "P196.Drafts.Agent3TwoHistory.WordBridge",
        "P196.Direct196Nongrowth.Triple",
    ],
    "P196.Direct196Nongrowth.TripleProductConstraints": [
        "P196.Direct196Nongrowth.TripleProduct",
    ],
    "P196.Direct196Nongrowth.TripleProductProfiles": [
        "P196.Actual196NongrowthAdjacency.Profiles",
        "P196.Direct196Nongrowth.TripleProfiles",
        "P196.Direct196Nongrowth.TripleProductConstraints",
        "P196.Direct196Nongrowth.ActualFour",
    ],
    "P196.Direct196Nongrowth.TripleProfiles": [
        "P196.Direct196Nongrowth.Profiles",
        "P196.Direct196Nongrowth.Triple",
    ],
    "P196.Drafts.Agent3PrefixContraction.PathCounts": [
        "P196.Drafts.Agent3TwoHistory.InverseFibers",
    ],
    "P196.Drafts.Agent3TwoHistory.InverseFibers": [
        "Std",
    ],
    "P196.Drafts.Agent3TwoHistory.WordBridge": [
        "P196.Drafts.Agent3PrefixContraction.PathCounts",
    ],
    "P196.Foundations.IncomingCarry": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Foundations.LychrelDigitSums": [
        "Std",
    ],
}

F8_IMPORTED_MODULES = [
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Actual196NongrowthAdjacency.Profiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
    "P196.Direct196Nongrowth.Actual",
    "P196.Direct196Nongrowth.ActualFour",
    "P196.Direct196Nongrowth.Double",
    "P196.Direct196Nongrowth.DoubleProfiles",
    "P196.Direct196Nongrowth.Profiles",
    "P196.Direct196Nongrowth.Scalar",
    "P196.Direct196Nongrowth.Triple",
    "P196.Direct196Nongrowth.TripleProduct",
    "P196.Direct196Nongrowth.TripleProductConstraints",
    "P196.Direct196Nongrowth.TripleProductProfiles",
    "P196.Direct196Nongrowth.TripleProfiles",
    "P196.Drafts.Agent3PrefixContraction.PathCounts",
    "P196.Drafts.Agent3TwoHistory.InverseFibers",
    "P196.Drafts.Agent3TwoHistory.WordBridge",
    "P196.Foundations.IncomingCarry",
    "P196.Foundations.LychrelDigitSums",
]

F8_IMPORTED_KEYS = {
    "P196.Actual196NongrowthAdjacency.Basic": "e7fda91681cd3299b70292eb239b41568b2a5f4a2a48e8184a55a45b096830cd",
    "P196.Actual196NongrowthAdjacency.Profiles": "c82c88fba904c1875d62b6ac0970d52fd01de63d6a3ff06a96e7e6dce1138ddc",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "1130fda0dce7af0289f7d29afaa8411718e271b66b70652a5841d8d5a5668222",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "6f677007b69cd80ed277d649a5fedf719d0ebe3e28e51b71f7a7940570dba574",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "785e7a56cea62acf9dd34e86d920b3ca234a6765b75126ee2e1a7d9c043c7d3f",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "e7b9340b961ee0a771906bb3c1466b506ca9a5016c8ef604e9e946ae594d7c1d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "285ee0eec578893bc4644ed1d279c1f03c75d6d0f527144f8852387111b6e4ef",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "0843c12683b71741b984fdd3d3ad7c484ba930c24036bbe0a7220e77ead7c418",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "f2d3e15322e6743e994eb7cfe5f417c86bb1618ff466a86d939ef9f1c1684ab3",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "fde60d3c47f7e6b9e79f145160f83a26c469f4e528b99a3a16718a2d061bb46e",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "e5f1f021aa6ba1e2d126f9ddb57e2b0e2b6c270b169e271f4413af9d8a91dc53",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "d54d7c232529abf7a0490a4e4e8bd6476c64e58dfec5946e1493ae4249cd2e90",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "1b78dac6135cc5874f156b1d0e60963c211ac5e1922ad2ce090a3cb98894eb51",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "fed10ffa3aebfc6c9e13489de048003e4711ce5c032f2680640ae983955bad4d",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "21cb5e97a9740b613a3f9db0516bd3e559e68adc888d060f6ba8123857d4e38f",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "2407ee30d84bfd0fe5e417a83d216b27b21d9556cfaabae741d01d278389b303",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "0f4c0ecd2e8d054d17928f5c1ce024a75f81b8a09b2f1bdd92e344743e8bde0e",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "bc12ccd935aabbdcc745630b9bfd13c093abeeb26c73b63778c226e126d4c6e2",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "33a968922767263177b7730c03d4d4b1286ddac1faf23c25872a684f62ad4eea",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "a9a3e26b9a07937bb63ffbb2f441352c4f3f71d3c98808b5f3cf98c6d2172747",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "3934d30ada07fa1ecb649aacd346d0d070a590f286ee2b9dac082d03784f943d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "f8b44949dbfd6461a5845320396352ad37c380a3f393b3ac0ba49dc97f9d9dba",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "01a68156577bea9985dd52c448d8a67fc6904c1be6202762757e63e9b4787767",
    "P196.Direct196Nongrowth.Actual": "4dd22a73c146fb2a4644ea44ac76b84080c2a9182a393cef7db9ee261858dd6f",
    "P196.Direct196Nongrowth.ActualFour": "e5b1b1393e30e543c85794312df7e934bda67cfc5d224308bb594df23d90034e",
    "P196.Direct196Nongrowth.Double": "222b227113a1d81670904ac2402b54b529dabc7eef0c83326f080f614e12a827",
    "P196.Direct196Nongrowth.DoubleProfiles": "8f40adf32982b6439d2d642b7cde470637df5cf72ecb7af9e201d5595a13d957",
    "P196.Direct196Nongrowth.Profiles": "6dd1651625ced19684eb15b80a2fab3d8729467a015d682c2d2132ab7a29f579",
    "P196.Direct196Nongrowth.Scalar": "3c0dd4c074b9ed1c7987ec06657e66318df2080e03847d6a8f72e20dfe8737d3",
    "P196.Direct196Nongrowth.Triple": "9bcaee77a4c0b62a6c2ce14aea2e711f5c94c25642e30bdd44db4c2f852cb851",
    "P196.Direct196Nongrowth.TripleProduct": "79080a987315728d588f962750f76d0380f1df57e571e6e99c1e35e445db0631",
    "P196.Direct196Nongrowth.TripleProductConstraints": "e21e2e52c48f686dabbb4931975159e1d84ab7d97ae5982d7160df11daaf1dc4",
    "P196.Direct196Nongrowth.TripleProductProfiles": "912851b5379ca82a533d9e14bd0d382ee85cb379a1b10e6b1f78bbd2a8fde529",
    "P196.Direct196Nongrowth.TripleProfiles": "47fb3cf0c9c8494ca1f2a434760082be025fcf1961b6258928305549d27b3b52",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "da45ffe238c1b6e509aa814aa775f9e649f0bd69fa6083b2569a739a4a4a7c76",
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "7a2b901dfbd375497e83e874fb6eb1d9513467a71e26d349e04ae8145be34f5d",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "b9069b3148d8709f59bc243dd26152a5a74e1675749398920f5a7a23da803ab4",
    "P196.Foundations.IncomingCarry": "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
}

F8_MODULE_DONORS = {
    "P196.Actual196NongrowthAdjacency.Basic": "suffix",
    "P196.Actual196NongrowthAdjacency.Profiles": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "suffix",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "central",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "central",
    "P196.Direct196Nongrowth.Actual": "suffix",
    "P196.Direct196Nongrowth.ActualFour": "suffix",
    "P196.Direct196Nongrowth.Double": "suffix",
    "P196.Direct196Nongrowth.DoubleProfiles": "suffix",
    "P196.Direct196Nongrowth.Profiles": "suffix",
    "P196.Direct196Nongrowth.Scalar": "suffix",
    "P196.Direct196Nongrowth.Triple": "suffix",
    "P196.Direct196Nongrowth.TripleProduct": "suffix",
    "P196.Direct196Nongrowth.TripleProductConstraints": "suffix",
    "P196.Direct196Nongrowth.TripleProductProfiles": "suffix",
    "P196.Direct196Nongrowth.TripleProfiles": "suffix",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "suffix",
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "suffix",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "suffix",
    "P196.Foundations.IncomingCarry": "suffix",
    "P196.Foundations.LychrelDigitSums": "suffix",
}

F8_OWNER_PINS = {
    "lean/P196/Actual196NongrowthAdjacency/Basic.lean": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
    "lean/P196/Actual196NongrowthAdjacency/CanonicalSharpness.lean": "5c816bdcd70f6a906ffbf4485941e9d63be9494d",
    "lean/P196/Actual196NongrowthAdjacency/Constraints.lean": "1f2e31ff395342ab7de987cca3f3698935572d16",
    "lean/P196/Actual196NongrowthAdjacency/Incoming1000Prefix.lean": "843046812cf038354ca3f6adf77e3bf4e018ae41",
    "lean/P196/Actual196NongrowthAdjacency/IncomingHighLift.lean": "30d8475ff861f69d0b0225c19148c7ee8db463b1",
    "lean/P196/Actual196NongrowthAdjacency/NeutralSmallSpacers.lean": "312bdf3e161a6d3cfa303a6b6dea14e4f4eeb067",
    "lean/P196/Actual196NongrowthAdjacency/NineRunFactorization.lean": "b7468bd1bf036774795682ee0108bd0dad8ad361",
    "lean/P196/Actual196NongrowthAdjacency/NineRunProfiles.lean": "46904b10b91e3715108614ca39a0685caa7d62e7",
    "lean/P196/Actual196NongrowthAdjacency/NineRuns.lean": "376469d6434e007abae8d4139778dce58acc79da",
    "lean/P196/Actual196NongrowthAdjacency/Paths.lean": "adc860f08afddefd0713ac4051d41ca197f42982",
    "lean/P196/Actual196NongrowthAdjacency/Profiles.lean": "f9cedf58d7cd1875faebee56400506157d48dd77",
    "lean/P196/Actual196NongrowthAdjacency/SmallFlankObstruction.lean": "c47ec3bf548cdbe91bfd157850c4fa256bc76b75",
    "lean/P196/Actual196NongrowthAdjacency/Words.lean": "5d1ee272b967e36d894a2887aaf1ae73ed053397",
    "lean/P196/Direct196Nongrowth/Actual.lean": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd",
    "lean/P196/Direct196Nongrowth/ActualFour.lean": "ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb",
    "lean/P196/Direct196Nongrowth/Double.lean": "a10df83304707039c299ff7737d31a057e5f1749",
    "lean/P196/Direct196Nongrowth/DoubleProfiles.lean": "accf96a46f17d80fb113dfd74508d932923a4f96",
    "lean/P196/Direct196Nongrowth/PostGrowthSecondControls.lean": "66269e917e8745b9d768ef37f722bf18ced0a22a",
    "lean/P196/Direct196Nongrowth/Profiles.lean": "f9daf7ce3824a29fc05cf2717100513d73b22a3e",
    "lean/P196/Direct196Nongrowth/Scalar.lean": "2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c",
    "lean/P196/Direct196Nongrowth/Triple.lean": "34773f12a6445a6dbca4e32ff34e6289a29ef374",
    "lean/P196/Direct196Nongrowth/TripleProduct.lean": "a076f9af8b30d61367b1bdf8b9204eb32411865a",
    "lean/P196/Direct196Nongrowth/TripleProductConstraints.lean": "ec6550843e9a40203cebd51c7f16063072a0221a",
    "lean/P196/Direct196Nongrowth/TripleProductProfiles.lean": "e020e8c1cb4cfd2df9b2511d21ab009519edffff",
    "lean/P196/Direct196Nongrowth/TripleProductSixSeparation.lean": "4480cfe8e3c9e9b8a29f52d0cf1c4d0cf58474e1",
    "lean/P196/Direct196Nongrowth/TripleProductSpacerProfiles.lean": "9907a0ca82939dbccf0129b6509f97e13a3d17bc",
    "lean/P196/Direct196Nongrowth/TripleProductSpacers.lean": "2db7c0dd74a1638e8a0b9d9904abd1298029d076",
    "lean/P196/Direct196Nongrowth/TripleProfiles.lean": "90a6e21e54e6f9b26c8bad1bedf72126bef00660",
    "lean/registry.d/Actual196NongrowthAdjacency.json": "7050594005623554699756a1f01c0eb5c7bd9e38",
    "lean/registry.d/Direct196Nongrowth.json": "e5b1cd8eea033c61fff6a33fcddc212a2f0045e8",
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
    "lean/registry.d/Actual196ZeroGapSevenEightSeventhBoundarySuffix.json": "0ebeb916158738bcd252d010116a539ac73e35f6",
    "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenLookaheadStates.json": "628354e6a64eb5b9183cfd269c9033b9ee3fb927",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenCentralMinimumGap.json": "49c15cce8f85efccdfd4b7cea1c087dc0929aeec",
}

F8_OWNER_DONORS = {
    "lean/P196/Actual196NongrowthAdjacency/Basic.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/CanonicalSharpness.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/Constraints.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/Incoming1000Prefix.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/IncomingHighLift.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/NeutralSmallSpacers.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/NineRunFactorization.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/NineRunProfiles.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/NineRuns.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/Paths.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/Profiles.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/SmallFlankObstruction.lean": "suffix",
    "lean/P196/Actual196NongrowthAdjacency/Words.lean": "suffix",
    "lean/P196/Direct196Nongrowth/Actual.lean": "suffix",
    "lean/P196/Direct196Nongrowth/ActualFour.lean": "suffix",
    "lean/P196/Direct196Nongrowth/Double.lean": "suffix",
    "lean/P196/Direct196Nongrowth/DoubleProfiles.lean": "suffix",
    "lean/P196/Direct196Nongrowth/PostGrowthSecondControls.lean": "suffix",
    "lean/P196/Direct196Nongrowth/Profiles.lean": "suffix",
    "lean/P196/Direct196Nongrowth/Scalar.lean": "suffix",
    "lean/P196/Direct196Nongrowth/Triple.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProduct.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProductConstraints.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProductProfiles.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProductSixSeparation.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProductSpacerProfiles.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProductSpacers.lean": "suffix",
    "lean/P196/Direct196Nongrowth/TripleProfiles.lean": "suffix",
    "lean/registry.d/Actual196NongrowthAdjacency.json": "suffix",
    "lean/registry.d/Direct196Nongrowth.json": "suffix",
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "suffix",
    "lean/registry.d/Actual196ZeroGapSevenEightSeventhBoundarySuffix.json": "suffix",
    "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenLookaheadStates.json": "central",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenCentralMinimumGap.json": "central",
}

F8_SUPPORT_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/growth_authority.py": "63cec09d605563336b9dd36e6d72322af23cd076",
}

F8_KNOWN_ABSENT_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "2407ee30d84bfd0fe5e417a83d216b27b21d9556cfaabae741d01d278389b303",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "a9a3e26b9a07937bb63ffbb2f441352c4f3f71d3c98808b5f3cf98c6d2172747",
}

F8_AUTHORITY_HELPERS = {
    "suffix": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-f8-minimum-gap-exclusion/suffix_authority.py",
        "git_blob": "df856d4ae45734abe268c8b300b901da25f7bbcf",
    },
    "central": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-f8-minimum-gap-exclusion/central_authority.py",
        "git_blob": "d13d7dffade30525b199d8770d62aad5d6f6757f",
    },
}

F8_ACCEPTANCE_AUTHORITIES = {
    "P196.Actual196NongrowthAdjacency.Basic": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/original-basic-report.json",
    },
    "P196.Actual196NongrowthAdjacency.Profiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/original-basic-report.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/forward-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/classification/serotine90-empty-classification-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/serotine90-four-marker-nearest-centre-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/serotine90-four-marker-next-seven-eight-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/marker-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/serotine90-second-growth-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/neighbour/serotine90-marker-neighbours-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/neighbour/serotine90-marker-neighbours-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/strip-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/serotine90-second-growth-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/serotine90-state21-structure-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/serotine90-state21-next-column-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/serotine90-state21-structure-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/serotine90-state21-source-alternation-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/serotine90-state21-next-column-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/collar/serotine90-product-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": {
        "donor": "central",
        "path": "original/lookahead/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": {
        "donor": "central",
        "path": "original/lookahead/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/nonempty/serotine90-nonempty-marker-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/serotine90-seven-eight-even-source-centre-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/serotine90-seven-eight-even-source-centre-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": {
        "donor": "suffix",
        "path": "original/pullback/serotine90-seven-eight-even-source-pullback-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/growth/serotine90-seven-eight-growth-nine-strip-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/growth/serotine90-seven-eight-growth-nine-strip-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/strip/original/next_nine/serotine90-seven-eight-next-nine-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/serotine90-seven-eight-nine-centre-exit-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/strip/serotine90-seven-eight-nine-strip-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/serotine90-seven-eight-even-source-centre-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": {
        "donor": "suffix",
        "path": "serotine90-seven-eight-seventh-boundary-suffix-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/serotine90-seven-eight-source-centre-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/entrance/serotine90-seven-eight-source-entrance-lift-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": {
        "donor": "central",
        "path": "serotine90-two-seven-seven-seven-central-minimum-gap-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": {
        "donor": "central",
        "path": "original/lookahead/original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": {
        "donor": "central",
        "path": "serotine90-two-seven-seven-seven-central-minimum-gap-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": {
        "donor": "central",
        "path": "original/lookahead/original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": {
        "donor": "central",
        "path": "original/lookahead/serotine90-two-seven-seven-seven-lookahead-states-verification.json",
    },
    "P196.Direct196Nongrowth.Actual": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.ActualFour": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.Double": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.DoubleProfiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.Profiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.Scalar": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.Triple": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.TripleProduct": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.TripleProductConstraints": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.TripleProductProfiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Direct196Nongrowth.TripleProfiles": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/product/r1-direct196-verification.json",
    },
    "P196.Drafts.Agent3PrefixContraction.PathCounts": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/92af-active-verification.json",
    },
    "P196.Drafts.Agent3TwoHistory.InverseFibers": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/92af-active-verification.json",
    },
    "P196.Drafts.Agent3TwoHistory.WordBridge": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/92af-active-verification.json",
    },
    "P196.Foundations.IncomingCarry": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/92af-active-verification.json",
    },
    "P196.Foundations.LychrelDigitSums": {
        "donor": "suffix",
        "path": "original/pullback/original/even_source_centre/original/source_centre/original/centre_exit/original/nearest/original/seven/original/alternation/original/structure/original/state21/original/own/original/92af-active-verification.json",
    },
}

F8_PROVENANCE_ONLY_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
]

PRODUCER_TAGS = [
    "suffix",
    "central",
]

PRODUCERS = {
    "suffix": {
        "metadata": {
            "id": 17839936057,
            "run_id": 51762767228,
            "run_attempt": 1,
            "name": "serotine90-seven-eight-seventh-boundary-suffix-evidence-51762767228-1",
            "source_commit": "5bfc348886d2d4307947ab1f7cf0b73f73dc4623",
            "base_commit": "e6bb6abbf1ccd757042dd063ef68a4db67c744ae",
            "zip_bytes": 498373383,
            "sha256": "08b0cda29ae648f25b9bb57b77d86156769500190ea48713a58e4617e7d9ecc4",
            "binding_count": 8204,
            "binding_pin": {
                "bytes": 2618028,
                "sha256": "ccc143cb907a5750fbf576607b742326217d55b736f1c011531409a6f1fc9e16",
            },
            "report_pin": {
                "bytes": 812764,
                "sha256": "7107246d46c9a72c35e6b5f476a5dac3c0395122bbe80236b43f9274fd702e2d",
            },
            "acceptance_pin": {
                "bytes": 57521,
                "sha256": "083b56ea2dde6db7a392983ae1ba85e6acac8c809cb6b45e86f885e3d9ff8b8c",
            },
            "ledger_pin": {
                "bytes": 4671,
                "sha256": "3266753ef2396fff62e1ebf368bf34859deba08795497e9151f728dc8c724a32",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "51bc57c08a2da26ca29ee11d0862baf62add420a",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "33a968922767263177b7730c03d4d4b1286ddac1faf23c25872a684f62ad4eea",
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 2,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "51bc57c08a2da26ca29ee11d0862baf62add420a",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "33a968922767263177b7730c03d4d4b1286ddac1faf23c25872a684f62ad4eea",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_f8_seventh_boundary_suffix",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_four_marker_f8_seventh_boundary_suffix",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_f8_seventh_boundary_suffix",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_four_marker_f8_seventh_boundary_suffix",
        ],
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/ZeroGapSevenEightSeventhBoundarySuffix.lean.txt",
        },
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/restore_inputs.py": "df856d4ae45734abe268c8b300b901da25f7bbcf",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/candidate-inputs.json": "fc09df6d26804a6cad0c771b75264fdcfcad34cb",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/preflight.py": "ca3a3e0a1901787c98d9bdfafe8934d3c5daa2c6",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/check_result.py": "2ef16037121270852944e776b07bceb6f12a9ba6",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix/collect_evidence.py": "53a2b4496b7fe1a39f359259a2aec557e64c19d1",
            ".github/workflows/research-serotine90-seven-eight-seventh-boundary-suffix.yml": "c2d1fad552fe5135c3ec999bc600440261826036",
            "lean/registry.d/Actual196ZeroGapSevenEightSeventhBoundarySuffix.json": "0ebeb916158738bcd252d010116a539ac73e35f6",
        },
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix",
        "project": "Actual196ZeroGapSevenEightSeventhBoundarySuffix",
        "workflow": ".github/workflows/research-serotine90-seven-eight-seventh-boundary-suffix.yml",
        "report": "serotine90-seven-eight-seventh-boundary-suffix-verification.json",
        "acceptance": "serotine90-seven-eight-seventh-boundary-suffix-acceptance.json",
        "intake": "serotine90-seven-eight-seventh-boundary-suffix-intake.json",
        "log": "serotine90-seven-eight-seventh-boundary-suffix-verification.log",
        "nested_tag": "pullback",
        "success": "EXACT_ACCEPTED_SEVEN_EIGHT_SEVENTH_BOUNDARY_SUFFIX_IMPORTS_READY",
        "old_modules": [
            "P196.Drafts.Agent3TwoHistory.InverseFibers",
            "P196.Drafts.Agent3PrefixContraction.PathCounts",
            "P196.Drafts.Agent3TwoHistory.WordBridge",
            "P196.Actual196NongrowthAdjacency.Basic",
            "P196.Direct196Nongrowth.Scalar",
            "P196.Direct196Nongrowth.Triple",
            "P196.Direct196Nongrowth.TripleProduct",
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
            "P196.Actual196NongrowthAdjacency.Profiles",
            "P196.Direct196Nongrowth.Profiles",
            "P196.Direct196Nongrowth.Double",
            "P196.Direct196Nongrowth.DoubleProfiles",
            "P196.Direct196Nongrowth.Actual",
            "P196.Direct196Nongrowth.TripleProfiles",
            "P196.Direct196Nongrowth.ActualFour",
            "P196.Direct196Nongrowth.TripleProductConstraints",
            "P196.Direct196Nongrowth.TripleProductProfiles",
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
            "P196.Foundations.IncomingCarry",
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
        ],
        "old_keys": {
            "P196.Drafts.Agent3TwoHistory.InverseFibers": "7a2b901dfbd375497e83e874fb6eb1d9513467a71e26d349e04ae8145be34f5d",
            "P196.Drafts.Agent3PrefixContraction.PathCounts": "da45ffe238c1b6e509aa814aa775f9e649f0bd69fa6083b2569a739a4a4a7c76",
            "P196.Drafts.Agent3TwoHistory.WordBridge": "b9069b3148d8709f59bc243dd26152a5a74e1675749398920f5a7a23da803ab4",
            "P196.Actual196NongrowthAdjacency.Basic": "e7fda91681cd3299b70292eb239b41568b2a5f4a2a48e8184a55a45b096830cd",
            "P196.Direct196Nongrowth.Scalar": "3c0dd4c074b9ed1c7987ec06657e66318df2080e03847d6a8f72e20dfe8737d3",
            "P196.Direct196Nongrowth.Triple": "9bcaee77a4c0b62a6c2ce14aea2e711f5c94c25642e30bdd44db4c2f852cb851",
            "P196.Direct196Nongrowth.TripleProduct": "79080a987315728d588f962750f76d0380f1df57e571e6e99c1e35e445db0631",
            "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "285ee0eec578893bc4644ed1d279c1f03c75d6d0f527144f8852387111b6e4ef",
            "P196.Actual196NongrowthAdjacency.Profiles": "c82c88fba904c1875d62b6ac0970d52fd01de63d6a3ff06a96e7e6dce1138ddc",
            "P196.Direct196Nongrowth.Profiles": "6dd1651625ced19684eb15b80a2fab3d8729467a015d682c2d2132ab7a29f579",
            "P196.Direct196Nongrowth.Double": "222b227113a1d81670904ac2402b54b529dabc7eef0c83326f080f614e12a827",
            "P196.Direct196Nongrowth.DoubleProfiles": "8f40adf32982b6439d2d642b7cde470637df5cf72ecb7af9e201d5595a13d957",
            "P196.Direct196Nongrowth.Actual": "4dd22a73c146fb2a4644ea44ac76b84080c2a9182a393cef7db9ee261858dd6f",
            "P196.Direct196Nongrowth.TripleProfiles": "47fb3cf0c9c8494ca1f2a434760082be025fcf1961b6258928305549d27b3b52",
            "P196.Direct196Nongrowth.ActualFour": "e5b1b1393e30e543c85794312df7e934bda67cfc5d224308bb594df23d90034e",
            "P196.Direct196Nongrowth.TripleProductConstraints": "e21e2e52c48f686dabbb4931975159e1d84ab7d97ae5982d7160df11daaf1dc4",
            "P196.Direct196Nongrowth.TripleProductProfiles": "912851b5379ca82a533d9e14bd0d382ee85cb379a1b10e6b1f78bbd2a8fde529",
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
            "P196.Foundations.IncomingCarry": "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "e7b9340b961ee0a771906bb3c1466b506ca9a5016c8ef604e9e946ae594d7c1d",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66",
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "1130fda0dce7af0289f7d29afaa8411718e271b66b70652a5841d8d5a5668222",
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "f2d3e15322e6743e994eb7cfe5f417c86bb1618ff466a86d939ef9f1c1684ab3",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "d54d7c232529abf7a0490a4e4e8bd6476c64e58dfec5946e1493ae4249cd2e90",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "fde60d3c47f7e6b9e79f145160f83a26c469f4e528b99a3a16718a2d061bb46e",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "0843c12683b71741b984fdd3d3ad7c484ba930c24036bbe0a7220e77ead7c418",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "e5f1f021aa6ba1e2d126f9ddb57e2b0e2b6c270b169e271f4413af9d8a91dc53",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "785e7a56cea62acf9dd34e86d920b3ca234a6765b75126ee2e1a7d9c043c7d3f",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "6f677007b69cd80ed277d649a5fedf719d0ebe3e28e51b71f7a7940570dba574",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "2407ee30d84bfd0fe5e417a83d216b27b21d9556cfaabae741d01d278389b303",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "0f4c0ecd2e8d054d17928f5c1ce024a75f81b8a09b2f1bdd92e344743e8bde0e",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "a9a3e26b9a07937bb63ffbb2f441352c4f3f71d3c98808b5f3cf98c6d2172747",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "1b78dac6135cc5874f156b1d0e60963c211ac5e1922ad2ce090a3cb98894eb51",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "bc12ccd935aabbdcc745630b9bfd13c093abeeb26c73b63778c226e126d4c6e2",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "fed10ffa3aebfc6c9e13489de048003e4711ce5c032f2680640ae983955bad4d",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "21cb5e97a9740b613a3f9db0516bd3e559e68adc888d060f6ba8123857d4e38f",
        },
        "old_blobs": {
            "P196.Drafts.Agent3TwoHistory.InverseFibers": "cade8ace6359fe8246a29ec781859e3a39b00e11",
            "P196.Drafts.Agent3PrefixContraction.PathCounts": "c78a085954024374a280d0208e5cbdfc90294ff8",
            "P196.Drafts.Agent3TwoHistory.WordBridge": "ffee0ee11a31bd7dd5535b4aa836bf65f2e70e60",
            "P196.Actual196NongrowthAdjacency.Basic": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
            "P196.Direct196Nongrowth.Scalar": "2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c",
            "P196.Direct196Nongrowth.Triple": "34773f12a6445a6dbca4e32ff34e6289a29ef374",
            "P196.Direct196Nongrowth.TripleProduct": "a076f9af8b30d61367b1bdf8b9204eb32411865a",
            "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "15278efdca92d513ac7415bfa05472513f1bdc28",
            "P196.Actual196NongrowthAdjacency.Profiles": "f9cedf58d7cd1875faebee56400506157d48dd77",
            "P196.Direct196Nongrowth.Profiles": "f9daf7ce3824a29fc05cf2717100513d73b22a3e",
            "P196.Direct196Nongrowth.Double": "a10df83304707039c299ff7737d31a057e5f1749",
            "P196.Direct196Nongrowth.DoubleProfiles": "accf96a46f17d80fb113dfd74508d932923a4f96",
            "P196.Direct196Nongrowth.Actual": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd",
            "P196.Direct196Nongrowth.TripleProfiles": "90a6e21e54e6f9b26c8bad1bedf72126bef00660",
            "P196.Direct196Nongrowth.ActualFour": "ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb",
            "P196.Direct196Nongrowth.TripleProductConstraints": "ec6550843e9a40203cebd51c7f16063072a0221a",
            "P196.Direct196Nongrowth.TripleProductProfiles": "e020e8c1cb4cfd2df9b2511d21ab009519edffff",
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "1ca82fbf7a57cf1fe2ce35745ee26b72a8c06d97",
            "P196.Foundations.IncomingCarry": "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "bb5953da06f7b2a703d79a582f52a5d52e21e21d",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "1bc7851ebd208b73d0c59f0039e6eaebaa3109b4",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "da26c656778f0fb9840d203bbe777bd7e12ba71f",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "7acd5fac2591327dd94f93697860347c145e62c0",
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "c15529094cf30ac8e84143c1d015814a6262989e",
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "108bac9e49fa6aa22a7d59642bb020e2c28b2934",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "689bfeda04b761e5f755aa13f869c80d7e8db888",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "18df72bbc008004b433b6c36250a613d4e5b7021",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "461de314dce4a4146e6821100432f2be61725c3f",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "1a697e7d6fec2473d9a9340e5da396d29e63c88d",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "292603a7227de020e7034a8bfc683f8b91bd63c1",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "01ce71e70cd09dab227668c3253b01eb58025773",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "904e2e5ffb164039fa4b1c02b33fdda66544d053",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "648d1fe6fe8b7b8195d8be2c6c636880fc031bb3",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "8597daf757136e093cf55c521ca057d76989a5db",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "82ae7db6e63b459c137e38347717dd87a1437665",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "5e275844ffce91c2c351afef626d49c78da8f501",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "5ab04561709f040773e628adc1b136dac55ef259",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "ff8dfdfd7ac4e8658e77909b295de40429252b0e",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "cf7e5d6fb63debf293990858f2b09e9c0ead4e2b",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "899f58382edb0ae269da4889b971b6b6f1043d90",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "077037f4d6d6c2dfbbaa93c46765652aa8ac1423",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "a09bc28361e546b631dd8fd51a59c1c588920f37",
        },
        "old_imports": {
            "P196.Drafts.Agent3TwoHistory.InverseFibers": [
                "Std",
            ],
            "P196.Drafts.Agent3PrefixContraction.PathCounts": [
                "P196.Drafts.Agent3TwoHistory.InverseFibers",
            ],
            "P196.Drafts.Agent3TwoHistory.WordBridge": [
                "P196.Drafts.Agent3PrefixContraction.PathCounts",
            ],
            "P196.Actual196NongrowthAdjacency.Basic": [
                "P196.Drafts.Agent3TwoHistory.InverseFibers",
            ],
            "P196.Direct196Nongrowth.Scalar": [
                "Std",
            ],
            "P196.Direct196Nongrowth.Triple": [
                "P196.Direct196Nongrowth.Scalar",
            ],
            "P196.Direct196Nongrowth.TripleProduct": [
                "P196.Actual196NongrowthAdjacency.Basic",
                "P196.Drafts.Agent3TwoHistory.WordBridge",
                "P196.Direct196Nongrowth.Triple",
            ],
            "P196.Foundations.LychrelDigitSums": [
                "Std",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.Profiles": [
                "P196.Drafts.Agent3TwoHistory.WordBridge",
                "P196.Foundations.LychrelDigitSums",
                "P196.Actual196NongrowthAdjacency.Basic",
            ],
            "P196.Direct196Nongrowth.Profiles": [
                "P196.Foundations.LychrelDigitSums",
                "P196.Direct196Nongrowth.Scalar",
            ],
            "P196.Direct196Nongrowth.Double": [
                "P196.Direct196Nongrowth.Scalar",
            ],
            "P196.Direct196Nongrowth.DoubleProfiles": [
                "P196.Direct196Nongrowth.Profiles",
                "P196.Direct196Nongrowth.Double",
            ],
            "P196.Direct196Nongrowth.Actual": [
                "P196.Direct196Nongrowth.DoubleProfiles",
            ],
            "P196.Direct196Nongrowth.TripleProfiles": [
                "P196.Direct196Nongrowth.Profiles",
                "P196.Direct196Nongrowth.Triple",
            ],
            "P196.Direct196Nongrowth.ActualFour": [
                "P196.Direct196Nongrowth.Actual",
                "P196.Direct196Nongrowth.TripleProfiles",
            ],
            "P196.Direct196Nongrowth.TripleProductConstraints": [
                "P196.Direct196Nongrowth.TripleProduct",
            ],
            "P196.Direct196Nongrowth.TripleProductProfiles": [
                "P196.Actual196NongrowthAdjacency.Profiles",
                "P196.Direct196Nongrowth.TripleProfiles",
                "P196.Direct196Nongrowth.TripleProductConstraints",
                "P196.Direct196Nongrowth.ActualFour",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Foundations.IncomingCarry": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": [
                "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
                "P196.Foundations.IncomingCarry",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": [
                "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": [
                "P196.Direct196Nongrowth.TripleProduct",
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
                "P196.Direct196Nongrowth.TripleProductProfiles",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": [
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": [
                "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
                "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": [
                "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
                "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": [
                "P196.Foundations.IncomingCarry",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
            ],
        },
        "old_imported_modules": [
            "P196.Drafts.Agent3TwoHistory.InverseFibers",
            "P196.Drafts.Agent3PrefixContraction.PathCounts",
            "P196.Drafts.Agent3TwoHistory.WordBridge",
            "P196.Actual196NongrowthAdjacency.Basic",
            "P196.Direct196Nongrowth.Scalar",
            "P196.Direct196Nongrowth.Triple",
            "P196.Direct196Nongrowth.TripleProduct",
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit",
            "P196.Actual196NongrowthAdjacency.Profiles",
            "P196.Direct196Nongrowth.Profiles",
            "P196.Direct196Nongrowth.Double",
            "P196.Direct196Nongrowth.DoubleProfiles",
            "P196.Direct196Nongrowth.Actual",
            "P196.Direct196Nongrowth.TripleProfiles",
            "P196.Direct196Nongrowth.ActualFour",
            "P196.Direct196Nongrowth.TripleProductConstraints",
            "P196.Direct196Nongrowth.TripleProductProfiles",
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
            "P196.Foundations.IncomingCarry",
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar",
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification",
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight",
            "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback",
        ],
        "old_owner_pins": {
            "lean/P196/Actual196NongrowthAdjacency/Basic.lean": "b790817033e49fc44fb7792bc4dd4ca79a786bcd",
            "lean/P196/Actual196NongrowthAdjacency/CanonicalSharpness.lean": "5c816bdcd70f6a906ffbf4485941e9d63be9494d",
            "lean/P196/Actual196NongrowthAdjacency/Constraints.lean": "1f2e31ff395342ab7de987cca3f3698935572d16",
            "lean/P196/Actual196NongrowthAdjacency/Incoming1000Prefix.lean": "843046812cf038354ca3f6adf77e3bf4e018ae41",
            "lean/P196/Actual196NongrowthAdjacency/IncomingHighLift.lean": "30d8475ff861f69d0b0225c19148c7ee8db463b1",
            "lean/P196/Actual196NongrowthAdjacency/NeutralSmallSpacers.lean": "312bdf3e161a6d3cfa303a6b6dea14e4f4eeb067",
            "lean/P196/Actual196NongrowthAdjacency/NineRunFactorization.lean": "b7468bd1bf036774795682ee0108bd0dad8ad361",
            "lean/P196/Actual196NongrowthAdjacency/NineRunProfiles.lean": "46904b10b91e3715108614ca39a0685caa7d62e7",
            "lean/P196/Actual196NongrowthAdjacency/NineRuns.lean": "376469d6434e007abae8d4139778dce58acc79da",
            "lean/P196/Actual196NongrowthAdjacency/Paths.lean": "adc860f08afddefd0713ac4051d41ca197f42982",
            "lean/P196/Actual196NongrowthAdjacency/Profiles.lean": "f9cedf58d7cd1875faebee56400506157d48dd77",
            "lean/P196/Actual196NongrowthAdjacency/SmallFlankObstruction.lean": "c47ec3bf548cdbe91bfd157850c4fa256bc76b75",
            "lean/P196/Actual196NongrowthAdjacency/Words.lean": "5d1ee272b967e36d894a2887aaf1ae73ed053397",
            "lean/P196/Direct196Nongrowth/Actual.lean": "f22fe956ff1c49f4722807ddcdb9cbf693225bbd",
            "lean/P196/Direct196Nongrowth/ActualFour.lean": "ce9cf915a75e816df6c53d6f1b162cf02d1fa8fb",
            "lean/P196/Direct196Nongrowth/Double.lean": "a10df83304707039c299ff7737d31a057e5f1749",
            "lean/P196/Direct196Nongrowth/DoubleProfiles.lean": "accf96a46f17d80fb113dfd74508d932923a4f96",
            "lean/P196/Direct196Nongrowth/PostGrowthSecondControls.lean": "66269e917e8745b9d768ef37f722bf18ced0a22a",
            "lean/P196/Direct196Nongrowth/Profiles.lean": "f9daf7ce3824a29fc05cf2717100513d73b22a3e",
            "lean/P196/Direct196Nongrowth/Scalar.lean": "2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c",
            "lean/P196/Direct196Nongrowth/Triple.lean": "34773f12a6445a6dbca4e32ff34e6289a29ef374",
            "lean/P196/Direct196Nongrowth/TripleProduct.lean": "a076f9af8b30d61367b1bdf8b9204eb32411865a",
            "lean/P196/Direct196Nongrowth/TripleProductConstraints.lean": "ec6550843e9a40203cebd51c7f16063072a0221a",
            "lean/P196/Direct196Nongrowth/TripleProductProfiles.lean": "e020e8c1cb4cfd2df9b2511d21ab009519edffff",
            "lean/P196/Direct196Nongrowth/TripleProductSixSeparation.lean": "4480cfe8e3c9e9b8a29f52d0cf1c4d0cf58474e1",
            "lean/P196/Direct196Nongrowth/TripleProductSpacerProfiles.lean": "9907a0ca82939dbccf0129b6509f97e13a3d17bc",
            "lean/P196/Direct196Nongrowth/TripleProductSpacers.lean": "2db7c0dd74a1638e8a0b9d9904abd1298029d076",
            "lean/P196/Direct196Nongrowth/TripleProfiles.lean": "90a6e21e54e6f9b26c8bad1bedf72126bef00660",
            "lean/registry.d/Actual196NongrowthAdjacency.json": "7050594005623554699756a1f01c0eb5c7bd9e38",
            "lean/registry.d/Direct196Nongrowth.json": "e5b1cd8eea033c61fff6a33fcddc212a2f0045e8",
            "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
        },
        "old_support_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/growth_authority.py": "63cec09d605563336b9dd36e6d72322af23cd076",
        },
        "old_provenance": [],
        "old_absent": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
        ],
        "raw_receipt_pins": {
            "artifact-bindings.json": {
                "bytes": 2618028,
                "computed_git_blob": "35c568a0c20bc9fa445dddb7cca62c8e28dc388a",
                "sha256": "ccc143cb907a5750fbf576607b742326217d55b736f1c011531409a6f1fc9e16",
            },
            "lean/.lake/kernel-replay-ok.json": {
                "bytes": 4671,
                "computed_git_blob": "13213871a3b61814590e68bd013e148c5c439f22",
                "sha256": "3266753ef2396fff62e1ebf368bf34859deba08795497e9151f728dc8c724a32",
            },
            "serotine90-seven-eight-seventh-boundary-suffix-acceptance.json": {
                "bytes": 57521,
                "computed_git_blob": "493f4f681cc61fd59d24849fa50667743e56f7bc",
                "sha256": "083b56ea2dde6db7a392983ae1ba85e6acac8c809cb6b45e86f885e3d9ff8b8c",
            },
            "serotine90-seven-eight-seventh-boundary-suffix-verification.json": {
                "bytes": 812764,
                "computed_git_blob": "1ea106632f3986c4d894ef47b4e658220512651b",
                "sha256": "7107246d46c9a72c35e6b5f476a5dac3c0395122bbe80236b43f9274fd702e2d",
            },
        },
    },
    "central": {
        "metadata": {
            "id": 17860098247,
            "run_id": 51816391507,
            "run_attempt": 1,
            "name": "serotine90-two-seven-seven-seven-central-minimum-gap-evidence-51816391507-1",
            "source_commit": "2318c18c229662cbbc4eba372dce282215be0e3c",
            "base_commit": "9d3400d835b3a4d28f97fa00b6dbe77523df50c7",
            "zip_bytes": 116415621,
            "sha256": "4b2a03653d74ae140d786107394c1280cbef1c6fc898f8d3069133fd49c36118",
            "binding_count": 1344,
            "binding_pin": {
                "bytes": 408737,
                "sha256": "28583fcadbfbc1ab27907ac71fe320ac8fe95e5e6c734ad4d10f6c4bcd4bf4b6",
            },
            "report_pin": {
                "bytes": 817970,
                "sha256": "bbd7af04b10c8845e59be8c3392c42410533c20524d96298a0ce3fa03c6f24f2",
            },
            "acceptance_pin": {
                "bytes": 40021,
                "sha256": "b0acc304616d0448641df19270528691f7ceaa5d6784d3fa8e653ed8d02cedc0",
            },
            "ledger_pin": {
                "bytes": 5653,
                "sha256": "029894320efdf0e13856919a5a2536705f8cf7131d1f491b69e7430a998849db",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "c5b7dccd5ff67fc08406c82ea87e14fb34dec627",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "2a3718dabc737c2a7ada04efd8f2e63cebfa1254",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "3934d30ada07fa1ecb649aacd346d0d070a590f286ee2b9dac082d03784f943d",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "f8b44949dbfd6461a5845320396352ad37c380a3f393b3ac0ba49dc97f9d9dba",
            },
            "expected_fresh_modules": 2,
            "expected_fresh_replays": 2,
            "expected_audited_endpoints": 3,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "c5b7dccd5ff67fc08406c82ea87e14fb34dec627",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "2a3718dabc737c2a7ada04efd8f2e63cebfa1254",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "3934d30ada07fa1ecb649aacd346d0d070a590f286ee2b9dac082d03784f943d",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "f8b44949dbfd6461a5845320396352ad37c380a3f393b3ac0ba49dc97f9d9dba",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction.physical_central_suffix_impossible",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction.physical_nine_prefix_central_suffix_impossible",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion.growth_two_nongrowth_minimum_gap_impossible",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction.physical_central_suffix_impossible",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction.physical_nine_prefix_central_suffix_impossible",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion.growth_two_nongrowth_minimum_gap_impossible",
        ],
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenCentralSuffixObstruction": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/ZeroGapTwoSevenSevenSevenCentralSuffixObstruction.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenMinimumGapExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/ZeroGapTwoSevenSevenSevenMinimumGapExclusion.lean.txt",
        },
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/restore_inputs.py": "d13d7dffade30525b199d8770d62aad5d6f6757f",
            "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/candidate-inputs.json": "052ffd2b334ad1c31b683618aa87c83e196e2a47",
            "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/preflight.py": "ed7729def94032e5f3b9118ee7a6033177de99db",
            "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/check_result.py": "7ef37a6eb24545c28a19efb67bf491357dd23f8d",
            "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap/collect_evidence.py": "743035df071f9779c7b3681108fcd92ed307e87f",
            ".github/workflows/research-serotine90-two-seven-seven-seven-central-minimum-gap.yml": "9f9753b2001e16ee3082bfa27638a60242545eae",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenCentralMinimumGap.json": "49c15cce8f85efccdfd4b7cea1c087dc0929aeec",
        },
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap",
        "project": "Actual196ZeroGapTwoSevenSevenSevenCentralMinimumGap",
        "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-central-minimum-gap.yml",
        "report": "serotine90-two-seven-seven-seven-central-minimum-gap-verification.json",
        "acceptance": "serotine90-two-seven-seven-seven-central-minimum-gap-acceptance.json",
        "intake": "serotine90-two-seven-seven-seven-central-minimum-gap-intake.json",
        "log": "serotine90-two-seven-seven-seven-central-minimum-gap-verification.log",
        "nested_tag": "lookahead",
        "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_CENTRAL_MINIMUM_GAP_INPUTS_READY",
        "old_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
        ],
        "old_keys": {
            "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "545e929e83a1a7d3cefb01571671e2842123c1653f41217b02f66a3b16d27327",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "d62fb75db517eae0849e4791d4c88fa4b3c5bcf3e2a89a1894d1ee3a63404114",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "29426d9db6e6195a20e25088846ff529ab72351ab4b058ef61e3737d3b8cfa1b",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "90306b4d5992d9857a7db62926f3ce1ddb3e8a48eb4890fd352d294113b229a4",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead": "f8c59ee173cee850b99f8bfcceef016e10d8631e720ebb3b55712cd382341248",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "01a68156577bea9985dd52c448d8a67fc6904c1be6202762757e63e9b4787767",
        },
        "old_blobs": {
            "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead": "dba592177bc37da5bc12cac1373c4cbb05b442e4",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": "6dd36335a866408eabfbc65241ce4fa68bd6d0cb",
        },
        "old_imports": {
            "P196.Foundations.LychrelDigitSums": [
                "Std",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates": [
                "P196.Foundations.LychrelDigitSums",
            ],
        },
        "old_imported_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineStripStates",
        ],
        "old_owner_pins": {
            "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
            "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenLookaheadStates.json": "628354e6a64eb5b9183cfd269c9033b9ee3fb927",
        },
        "old_support_files": {},
        "old_provenance": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
            "P196.Foundations.IncomingCarry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
        ],
        "old_absent": [
            "P196.Foundations.LychrelDigitSums",
        ],
        "raw_receipt_pins": {
            "artifact-bindings.json": {
                "bytes": 408737,
                "computed_git_blob": "619ccdbf3091ef8b458524b8e33683f9fab38653",
                "sha256": "28583fcadbfbc1ab27907ac71fe320ac8fe95e5e6c734ad4d10f6c4bcd4bf4b6",
            },
            "lean/.lake/kernel-replay-ok.json": {
                "bytes": 5653,
                "computed_git_blob": "5b1105e24d3e84abda245ee3d8204c8c286ec45c",
                "sha256": "029894320efdf0e13856919a5a2536705f8cf7131d1f491b69e7430a998849db",
            },
            "serotine90-two-seven-seven-seven-central-minimum-gap-acceptance.json": {
                "bytes": 40021,
                "computed_git_blob": "b5452d62e449cb3db3630352089f77d5033a6a0d",
                "sha256": "b0acc304616d0448641df19270528691f7ceaa5d6784d3fa8e653ed8d02cedc0",
            },
            "serotine90-two-seven-seven-seven-central-minimum-gap-verification.json": {
                "bytes": 817970,
                "computed_git_blob": "6a98cc8257b64169cb85d8d43e9012a189800c4d",
                "sha256": "bbd7af04b10c8845e59be8c3392c42410533c20524d96298a0ce3fa03c6f24f2",
            },
        },
    },
}

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(data):
    return {"bytes": len(data), "sha256": sha(data)}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def object_stem(module):
    return "lean/.lake/build/lib/lean/" + module.replace(".", "/")


def build_paths(module):
    stem = object_stem(module)
    ir = "lean/.lake/build/ir/" + module.replace(".", "/")
    return [stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
                ir + ".c", ir + ".c.hash"]


def safe_path(base, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute(), "Invalid relative path")
    require(".." not in parts, "Parent traversal rejected")
    current = base
    for part in parts:
        current = current / part
        require(not current.is_symlink(), "Symlink rejected: " + relative)
    return current


def regular_bytes(base, relative):
    path = safe_path(base, relative)
    require(path.is_file(), "Missing regular file: " + relative)
    return path.read_bytes()


def check_pin(data, pin, label):
    size, digest = pin
    require(len(data) == size, "Size mismatch: " + label)
    require(sha(data) == digest, "SHA256 mismatch: " + label)


def check_record(data, row, label):
    require(isinstance(row, dict), "Invalid file binding: " + label)
    check_pin(data, (row["bytes"], row["sha256"]), label)


def parse_json(data, label):
    value = json.loads(data)
    require(isinstance(value, dict), "JSON object required: " + label)
    return value


def replay_key(olean, trace):
    return sha(TOOLCHAIN.encode() + olean + trace)


def validate_report(report, commit):
    require(report["schema"] == 1, "Unexpected canonical report schema")
    require(report["source_commit"] == commit, "Canonical source commit mismatch")
    require(report["toolchain"] == TOOLCHAIN, "Canonical toolchain mismatch")
    require(report["status"] == "passed", "Canonical report did not pass")
    require(report["errors"] == [], "Canonical report contains errors")
    require(set(report["allowed_axioms"]) == AXIOMS, "Canonical axiom policy mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"],
            "Canonical verifier hash mismatch")
    require(report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"], "Source parser hash mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = report["phases"][phase]
        require(row["status"] == "passed", "Canonical phase failed: " + phase)
        require(row.get("errors", []) == [], "Canonical phase errors: " + phase)
    require(report["phases"]["build"]["returncode"] == 0, "Canonical build failed")
    require(report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Canonical replay incomplete")


def write_receipt(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".writing")
    require(not temporary.exists() and not temporary.is_symlink(),
            "Receipt temporary path already exists")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(state, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def install_exact(root, relative, data):
    dest = safe_path(root, relative)
    if dest.exists():
        require(dest.is_file() and dest.read_bytes() == data,
                "Different preexisting destination: " + relative)
    else:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
    require(regular_bytes(root, relative) == data, "Installed readback mismatch: " + relative)


def installed_file_fingerprint(root, name):
    path = safe_path(root, name)
    data = regular_bytes(root, name)
    stat = path.stat()
    return {
        **record(data),
        "inode": stat.st_ino,
        "device": stat.st_dev,
        "size": stat.st_size,
        "mtime_ns": stat.st_mtime_ns,
        "ctime_ns": stat.st_ctime_ns,
    }


def producer_metadata(tag):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    return dict(PRODUCERS[tag]["metadata"])


def producer_receipt(tag):
    spec = PRODUCERS[tag]
    return {
        **producer_metadata(tag),
        "validated_fresh_modules": list(spec["modules"]),
        "validated_fresh_keys": dict(spec["keys"]),
        "validated_audited_endpoints": list(spec["audits"]),
        "official_acceptance": True,
    }


def require_producer_pins(tag):
    spec = PRODUCERS[tag]
    metadata = producer_metadata(tag)
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]),
                "Unresolved original producer identity: " + tag + "/" + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(isinstance(metadata[field], int) and metadata[field] > 0,
                "Unresolved original producer numeric identity: " + tag + "/" + field)
    require(metadata["run_attempt"] == 1
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
            "Original attempt or recorded ZIP identity differs: " + tag)
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin["bytes"], int) and pin["bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "Unresolved original raw receipt: " + tag + "/" + field)
    for pin in [*spec["blobs"].values(), *spec["fixed_files"].values()]:
        require(re.fullmatch(r"[0-9a-f]{40}", pin), "Unresolved original Git identity")
    for key in spec["keys"].values():
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved original accepted key")
    expected = (1, 2, 46) if tag == "suffix" else (2, 3, 11)
    require((len(spec["modules"]), len(spec["audits"]), len(spec["old_modules"])) == expected
            and set(spec["old_keys"]) == set(spec["old_blobs"]) == set(spec["old_modules"])
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"]
                == len(spec["modules"])
            and metadata["expected_audited_endpoints"] == len(spec["audits"])
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"],
            "Original producer scope differs: " + tag)


def require_f8_target_pins():
    require(len(F8_MODULES) == len(F8_AUDITS) == 1
            and set(F8_BLOBS) == set(F8_IMPORTS) == set(F8_ENDPOINTS) == set(F8_MODULES)
            and F8_AUDITS == [e for m in F8_MODULES for e in F8_ENDPOINTS[m]]
            and list(F8_EXPLICIT_ARGUMENT_COUNTS.values()) == [40],
            "Fresh F8 scope differs from one complete40-argument endpoint")
    require(len(F8_ACCEPTED_MODULES) == len(set(F8_ACCEPTED_MODULES)) == 54
            and F8_IMPORTED_MODULES == F8_ACCEPTED_MODULES
            and F8_IMPORTED_KEYS == F8_ACCEPTED_KEYS
            and set(F8_ACCEPTED_MODULES) == set(F8_ACCEPTED_KEYS)
                == set(F8_ACCEPTED_SOURCE_BLOBS) == set(F8_ACCEPTED_IMPORTS)
                == set(F8_MODULE_DONORS) == set(F8_ACCEPTANCE_AUTHORITIES),
            "Exact54-input closure coverage differs")
    require(sum(F8_MODULE_DONORS[m] == "suffix" for m in F8_ACCEPTED_MODULES) == 47
            and sum(F8_MODULE_DONORS[m] == "central" for m in F8_ACCEPTED_MODULES) == 7
            and F8_MODULE_DONORS[FOUNDATION] == "suffix"
            and len(F8_OWNER_PINS) == 39
            and sum(name.endswith(".lean") for name in F8_OWNER_PINS) == 28
            and sum(name.endswith(".json") for name in F8_OWNER_PINS) == 11
            and len(F8_SUPPORT_FILES) == 1
            and len(F8_KNOWN_ABSENT_KEYS) == 5,
            "Selected donor/ownership/partial-ledger scope differs")
    for blob in [*F8_BLOBS.values(), *F8_ACCEPTED_SOURCE_BLOBS.values(),
                 *F8_OWNER_PINS.values(), *F8_SUPPORT_FILES.values()]:
        require(re.fullmatch(r"[0-9a-f]{40}", blob), "Unresolved source/ownership Git pin")
    for key in F8_ACCEPTED_KEYS.values():
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved accepted import key")
    for module, key in F8_KNOWN_ABSENT_KEYS.items():
        require(F8_ACCEPTED_KEYS[module] == key, "Known absent accepted key changed")
    for module, imports in {**F8_ACCEPTED_IMPORTS, **F8_IMPORTS}.items():
        require(all(name == "Std" or name in F8_ACCEPTED_MODULES for name in imports),
                "Unresolved recursive input of " + module)
    require(set(F8_MODULES).isdisjoint(F8_ACCEPTED_MODULES)
            and set(F8_PROVENANCE_ONLY_MODULES).isdisjoint(F8_ACCEPTED_MODULES),
            "Fresh/provenance-only roots overlap installed originals")
    for tag in PRODUCER_TAGS:
        require_producer_pins(tag)


def f8_input_path(module, name):
    require(module in F8_ACCEPTED_MODULES
            and name in [source_path(module), *build_paths(module)],
            "Invalid selected original input path")
    return name


def load_authorities(root):
    authorities = {}
    for tag in PRODUCER_TAGS:
        row = F8_AUTHORITY_HELPERS[tag]
        raw = regular_bytes(root, row["path"])
        require(git_blob(raw) == row["git_blob"],
                "Original byte-exact authority helper changed: " + tag)
        spec = importlib.util.spec_from_file_location(
            "serotine90_f8_original_" + tag + "_authority", safe_path(root, row["path"]))
        require(spec is not None and spec.loader is not None, "Original authority loader unavailable")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        require(module.__name__ != "__main__"
                and module.TOOLCHAIN == TOOLCHAIN
                and module.CONTROLS == CONTROLS
                and module.CONTROL_PINS == CONTROL_PINS
                and module.LEDGER == LEDGER and module.AXIOMS == AXIOMS,
                "Original authority/control API mismatch: " + tag)
        authorities[tag] = module
    authorities["suffix"].require_completed_pullback_pins()
    authorities["central"].require_lookahead_producer_pins()
    return authorities


def load_pinned_parser(root):
    for name, pin in CONTROL_PINS.items():
        require(sha(regular_bytes(root, name)) == pin, "Canonical control hash differs: " + name)
    require(regular_bytes(root, "lean/lean-toolchain").decode().strip() == TOOLCHAIN,
            "Pinned toolchain differs")
    spec = importlib.util.spec_from_file_location(
        "serotine90_f8_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
    require(spec is not None and spec.loader is not None, "Pinned source parser unavailable")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    return parser


def original_nested_bundle(tag, directory, root, authority, parser):
    prefix = "original/" + PRODUCERS[tag]["nested_tag"] + "/"
    nested_dir = safe_path(directory, prefix)
    if tag == "suffix":
        payload, binding = authority.read_suffix_original_packet(nested_dir)
        history = authority.read_suffix_predecessor_history(
            nested_dir, root, payload, binding)
        report, acceptance, intake, ledger, paths = authority.validate_suffix_original_producer(
            payload, history)
        return {
            "prefix": prefix, "payload": payload, "binding": binding,
            "report": report, "acceptance": acceptance, "intake": intake,
            "ledger": ledger, "authorities": paths,
        }
    bundle = authority.read_lookahead_producer_packet(nested_dir)
    report, acceptance, intake, ledger = authority.validate_lookahead_producer(bundle, parser)
    return {
        "prefix": prefix, "payload": bundle["payload"], "binding": bundle["binding"],
        "report": report, "acceptance": acceptance, "intake": intake,
        "ledger": ledger, "bundle": bundle,
    }


def read_original_producer(tag, directory, root, authority, parser, state):
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original " + tag + " binding")
    binding = parse_json(raw, "Original " + tag + " binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original producer archive identity/completeness differs: " + tag)
    state["used_original_files"][tag]["artifact-bindings.json"] = record(raw)
    payload = {"artifact-bindings.json": raw}
    for name, identity in sorted(binding["files"].items()):
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original " + tag + " member " + name)
        payload[name] = data
        state["used_original_files"][tag][name] = record(data)
    # Authenticate and record the entire outer archive before nested validation.
    # Failure receipts therefore retain every authenticated original member.
    nested = original_nested_bundle(tag, directory, root, authority, parser)
    prefix = nested["prefix"]
    for name, data in nested["payload"].items():
        require(prefix + name in binding["files"]
                and payload[prefix + name] == data,
                "Outer binding lost original nested authority: " + tag + "/" + name)
        payload[prefix + name] = data
    for field, pin in (("report", "report_pin"), ("acceptance", "acceptance_pin")):
        check_record(payload[spec[field]], metadata[pin], "Original raw " + tag + " " + field)
    check_record(payload[LEDGER], metadata["ledger_pin"], "Original raw " + tag + " ledger")
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original fixed wrapper differs: " + tag + "/" + name)
    for name in CONTROLS:
        require(regular_bytes(root, name) == payload[name] == nested["payload"][name],
                "Original canonical control differs across producer/checkout: " + tag + "/" + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def declared_audits(module, raw):
    names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                       raw.decode(), re.MULTILINE)
    return [name if name.startswith(module + ".") else module + "." + name for name in names]


def observed_ledger_membership(ledger):
    require(isinstance(ledger, dict), "Original replay ledger is not an object")
    result = {}
    for module in F8_ACCEPTED_MODULES:
        present = module in ledger
        require(not present or ledger[module] == F8_ACCEPTED_KEYS[module],
                "Original genuine ledger conflicts with accepted key: " + module)
        result[module] = {"present": present, "accepted_key": F8_ACCEPTED_KEYS[module]}
    for module in F8_KNOWN_ABSENT_KEYS:
        require(module not in ledger, "A proved-absent key was inserted into the original ledger")
    return result


def producer_history(tag, intake, acceptance):
    if tag == "suffix":
        names = ("producer", "pullback_producer", "pullback_original_binding",
                 "pullback_preserved_live_ledger", "source_centre_producer",
                 "even_source_original_binding", "even_source_preserved_live_ledger",
                 "source_centre_producers", "source_centre_original_bindings",
                 "source_centre_preserved_original_ledgers",
                 "source_centre_shared_original_source_product_sets",
                 "nearest_producer", "strip_producer", "next_nine_producer",
                 "seven_eight_producer", "alternation_producer", "structure_producer",
                 "state21_producer", "neighbour_producer", "growth_early_authority_sources")
    else:
        names = ("producer", "original_exit_producer", "original_sixth_producer",
                 "original_continuation_producer", "original_profiles_producer",
                 "original_ng_history_producer", "original_control_producer",
                 "original_growth_producer", "original_neighbour_producer",
                 "original_early_acceptance_authorities", "original_foundation_authority")
    return {
        "intake_history": {name: intake[name] for name in names},
        "acceptance_history": {
            name: value for name, value in acceptance.items() if name.startswith("original_")},
        "original_binding_history": {
            name: intake[name] for name in ("original_binding", "original_bindings") if name in intake},
        "original_live_ledger": intake["live_ledger"],
        "accepted_producer": producer_receipt(tag),
    }


def original_history_expectations(tag, nested, authority):
    previous = nested["intake"]
    payload = nested["payload"]
    if tag == "suffix":
        intake = {
            "producer": authority.suffix_producer_receipt(),
            "pullback_producer": previous["producer"],
            "pullback_original_binding": previous["original_binding"],
            "pullback_preserved_live_ledger": previous["live_ledger"],
        }
        retained = (
            "source_centre_producer", "even_source_original_binding",
            "even_source_preserved_live_ledger", "source_centre_producers",
            "source_centre_original_bindings", "source_centre_preserved_original_ledgers",
            "source_centre_shared_original_source_product_sets", "nearest_producer",
            "strip_producer", "next_nine_producer", "seven_eight_producer",
            "alternation_producer", "structure_producer", "state21_producer",
            "neighbour_producer", "growth_early_authority_sources",
        )
        intake.update({name: previous[name] for name in retained})
        rename = {
            "producer": "original_pullback_producer",
            "pullback_producer": "original_even_source_producer",
            "pullback_original_binding": "original_pullback_original_binding",
            "pullback_preserved_live_ledger": "original_pullback_preserved_live_ledger",
            "source_centre_producer": "original_source_centre_producer",
            "even_source_original_binding": "original_even_source_original_binding",
            "even_source_preserved_live_ledger": "original_even_source_preserved_live_ledger",
            "source_centre_producers": "original_source_centre_producers",
            "source_centre_original_bindings": "original_source_centre_bindings",
            "source_centre_preserved_original_ledgers": "original_source_centre_preserved_ledgers",
            "source_centre_shared_original_source_product_sets":
                "original_source_centre_shared_source_product_sets",
        }
        for name in retained[7:]:
            rename[name] = "original_" + name
        accepted = {rename[name]: value for name, value in intake.items()}
        authorities = nested["authorities"]
        bindings = {"original_binding": record(payload["artifact-bindings.json"])}
        return intake, accepted, bindings, authorities
    intake = {
        "producer": authority.lookahead_producer_receipt(),
        "original_exit_producer": previous["producer"],
    }
    retained = (
        "original_sixth_producer", "original_continuation_producer",
        "original_profiles_producer", "original_ng_history_producer",
        "original_control_producer", "original_growth_producer", "original_neighbour_producer",
        "original_early_acceptance_authorities", "original_foundation_authority",
    )
    intake.update({name: previous[name] for name in retained})
    accepted = {"original_lookahead_producer": intake["producer"]}
    accepted.update({name: value for name, value in intake.items() if name != "producer"})
    prefixes = {"lookahead": ""}
    prefixes["exit"] = "original/exit/"
    prefixes["sixth"] = prefixes["exit"] + "original/sixth/"
    prefixes["continuation"] = prefixes["sixth"] + "original/continuation/"
    prefixes["profiles"] = prefixes["continuation"] + "original/profiles/"
    prefixes["ng_history"] = prefixes["profiles"] + "original/ng_history/"
    prefixes["control"] = prefixes["ng_history"] + "original/control/"
    prefixes["growth"] = prefixes["control"] + authority.CONTROL_PRODUCER_GROWTH_PREFIX
    prefixes["neighbour"] = prefixes["growth"] + authority.NEIGHBOUR_PREFIX
    bindings = {"original_bindings": {
        name: record(payload[prefix + "artifact-bindings.json"])
        for name, prefix in prefixes.items()}}
    authorities = {
        FOUNDATION: prefixes["control"] + authority.CONTROL_PRODUCER_GROWTH_PREFIX
            + authority.NEIGHBOUR_PREFIX + authority.FULL_REPORT,
        authority.NG_FIRST_MODULE: prefixes["ng_history"] + authority.NG_PRODUCER["report"],
        authority.NG_SECOND_MODULE: prefixes["ng_history"] + authority.NG_PRODUCER["report"],
        authority.CONTINUATION_G_MODULE: prefixes["profiles"] + authority.PROFILE_PRODUCER["report"],
        authority.SIXTH_NINE_MODULE: prefixes["continuation"] + authority.CONTINUATION_PRODUCER["report"],
        authority.SIXTH_MODULES[0]: prefixes["sixth"] + authority.SIXTH_PRODUCER["report"],
        authority.SIXTH_MODULES[1]: prefixes["sixth"] + authority.SIXTH_PRODUCER["report"],
        authority.EXIT_MODULES[0]: prefixes["exit"] + authority.EXIT_PRODUCER["report"],
        authority.EXIT_MODULES[1]: prefixes["exit"] + authority.EXIT_PRODUCER["report"],
        authority.LOOKAHEAD_MODULES[0]: authority.LOOKAHEAD_PRODUCER["report"],
        authority.LOOKAHEAD_MODULES[1]: authority.LOOKAHEAD_PRODUCER["report"],
    }
    return intake, accepted, bindings, authorities


def validate_original_producer(tag, bundle, authority, parser):
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    payload, nested = bundle["payload"], bundle["nested"]
    predecessor = nested["payload"]
    modules, old_modules = spec["modules"], spec["old_modules"]
    old_keys = spec["old_keys"]
    count, audit_count = len(modules), len(spec["audits"])
    report = parse_json(payload[spec["report"]], "Original complete report: " + tag)
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == count
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original whole producer build/audit scope differs: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == count
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original producer lacks its exact first SAME-object replay scope: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original ordered complete audits differ: " + tag)
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original producer used a nonstandard axiom: " + tag)
    acceptance = parse_json(payload[spec["acceptance"]], "Original raw acceptance: " + tag)
    intake = parse_json(payload[spec["intake"]], "Original intake: " + tag)
    manifest_name = spec["packet"] + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original manifest: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful live ledger: " + tag)
    old_ledger = nested["ledger"]
    product_names = {name for m in old_modules for name in build_paths(m)}
    fresh_names = {name for m in modules for name in build_paths(m)}
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 7 * len(old_modules)
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["fresh_build_products"] == {
                name: record(payload[name]) for name in fresh_names}
            and acceptance["provenance_only_modules"] == spec["old_provenance"],
            "Original whole producer acceptance differs: " + tag)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == {m: spec["nested_tag"] for m in old_modules}
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count
            and intake["provenance_only_modules"] == spec["old_provenance"],
            "Original first-build/intake scope differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original intake action counter differs: " + tag + "/" + counter)
    expected_history, accepted_history, bindings, authorities = original_history_expectations(
        tag, nested, authority)
    for name, value in expected_history.items():
        require(intake[name] == value, "Original intake lost earlier history: " + tag + "/" + name)
    for name, value in accepted_history.items():
        require(acceptance[name] == value,
                "Original acceptance lost earlier history: " + tag + "/" + name)
    for name, value in bindings.items():
        require(intake[name] == value, "Original binding chain differs: " + tag + "/" + name)
    require(intake["acceptance_authorities"] == authorities
            and set(intake["used_original_files"]) == set(predecessor),
            "Original consumed authority coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(predecessor[name], identity, "Original consumed predecessor: " + tag + "/" + name)
    input_path = authority.suffix_input_path if tag == "suffix" else authority.central_input_path
    require(intake["dependency_original_files"] == {
                m: {name: input_path(m, name) for name in [source_path(m), *build_paths(m)]}
                for m in old_modules}
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 7 * len(old_modules) + 1
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original input install/file/fingerprint plan differs: " + tag)
    for name in product_names:
        require(payload[name] == predecessor[name],
                "Original producer altered an accepted predecessor product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original preserved product " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original fingerprint byte record " + tag + "/" + name)
    check_record(predecessor[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original predecessor ledger install " + tag)
    expected_live = {"donor": spec["nested_tag"], "path": LEDGER,
                     **record(predecessor[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == expected_live
            and all(m not in old_ledger for m in modules)
            and ledger == {**old_ledger, **spec["keys"]}
            and all(m not in ledger for m in spec["old_absent"]),
            "Original genuine partial ledger lineage differs: " + tag)
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["restorer_source_git_blob"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and manifest["registry_key"] == spec["project"]
            and manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and manifest["workflow_path"] == spec["workflow"]
            and manifest["endpoints"] == spec["audits"]
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == count
            and manifest["expected_audited_endpoints"] == audit_count
            and manifest["expected_imported_project_modules"] == len(spec["old_imported_modules"])
            and manifest["accepted_dependencies"] == old_keys
            and manifest["dependency_donors"] == {m: spec["nested_tag"] for m in old_modules}
            and manifest["ownership_file_blobs"] == spec["old_owner_pins"]
            and set(manifest["ownership_files"]) == set(spec["old_owner_pins"])
            and manifest["provenance_only_modules"] == spec["old_provenance"]
            and manifest["live_ledger_donor"] == spec["nested_tag"],
            "Original whole manifest/custody scope differs: " + tag)
    expected_donor = authority.suffix_donor_metadata() if tag == "suffix" else authority.lookahead_producer_metadata()
    require(manifest["donors"] == [expected_donor], "Original donor metadata differs: " + tag)
    targets = [{
        "module": m, "source_path": source_path(m), "source_git_blob": spec["blobs"][m],
        "source_checkpoint_path": spec["source_checkpoints"][m],
        "imports": spec["imports"][m], "endpoints": spec["endpoints"][m],
    } for m in modules]
    require(manifest["targets"] == targets, "Original target source/audit metadata differs: " + tag)
    registry = parse_json(payload[manifest["registry_path"]], "Original registry: " + tag)
    require(list(registry) == [spec["project"]], "Original registry project differs")
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == modules
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                e: m for m in modules for e in spec["endpoints"][m]},
            "Original registry endpoint ownership differs: " + tag)
    for name, blob in {**spec["old_owner_pins"], **spec["old_support_files"]}.items():
        require(git_blob(payload[name]) == blob and payload[name] == predecessor[name],
                "Original ownership/support custody differs: " + tag + "/" + name)
    identities = {}
    for m in old_modules:
        data = payload[source_path(m)]
        require(data == predecessor[source_path(m)]
                and git_blob(data) == spec["old_blobs"][m]
                and parser.imports(data.decode()) == spec["old_imports"][m]
                and replay_key(payload[object_stem(m) + ".olean"],
                               payload[object_stem(m) + ".trace"]) == old_keys[m],
                "Original accepted source/object/import identity differs: " + tag + "/" + m)
        if m in spec["old_imported_modules"]:
            require(report["source_modules_sha256"][m] == sha(data),
                    "Original actually imported source report differs: " + m)
        identities[m] = {
            "source_sha256": sha(data), "accepted_key": old_keys[m], "unchanged_file_count": 8}
        if tag == "suffix":
            identities[m]["donor"] = "pullback"
        require(m not in ledger or ledger[m] == old_keys[m],
                "Original partial ledger conflicts with accepted input: " + m)
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original complete input-identity records differ: " + tag)
    for m in modules:
        data = payload[source_path(m)]
        require(git_blob(data) == spec["blobs"][m]
                and parser.imports(data.decode()) == spec["imports"][m]
                and payload[spec["source_checkpoints"][m]] == data
                and report["source_modules_sha256"][m] == sha(data)
                and declared_audits(m, data) == spec["endpoints"][m]
                and replay_key(payload[object_stem(m) + ".olean"],
                               payload[object_stem(m) + ".trace"]) == spec["keys"][m] == ledger[m],
                "Original fresh source/object/trace/type binding differs: " + tag + "/" + m)
    if tag == "suffix":
        separate = {m: old_keys[m] for m in spec["old_absent"]}
        require(manifest["support_file_blobs"] == spec["old_support_files"]
                and intake["provenance_only_acceptance_authorities"] == {}
                and intake["separately_accepted_keys_absent_from_live_ledger"] == separate
                and acceptance["separately_accepted_keys_absent_from_live_ledger"] == separate
                and acceptance["live_ledger_donor"] == "pullback",
                "Original Suffix five-absence semantics differ")
    else:
        imported = {m: old_keys[m] for m in spec["old_imported_modules"]}
        require(intake["candidate_base_commit"] == metadata["base_commit"]
                and manifest["expected_restored_project_modules"] == len(old_modules)
                and manifest["imported_dependencies"] == intake["imported_module_keys"]
                    == acceptance["imported_module_keys"] == imported
                and manifest["absent_accepted_ledger_keys"] == intake["absent_accepted_ledger_keys"]
                    == acceptance["absent_accepted_ledger_keys"] == [FOUNDATION]
                and intake["foundation_entry_present_in_original_ledger"] is False
                and acceptance["foundation_entry_present_in_original_ledger"] is False
                and acceptance["original_live_ledger"] == expected_live
                and FOUNDATION not in old_ledger and FOUNDATION not in ledger,
                "Original Central imported6/restored11 partial-ledger semantics differ")
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected checkout file: " + tag + "/" + name)
    full_paths = {}
    for m, row in authorities.items():
        path = row["path"] if tag == "suffix" else row
        full_paths[m] = {"donor": tag, "path": nested["prefix"] + path}
    full_paths.update({m: {"donor": tag, "path": spec["report"]} for m in modules})
    return {
        "report": report, "acceptance": acceptance, "intake": intake, "ledger": ledger,
        "authorities": full_paths, "history": producer_history(tag, intake, acceptance),
    }


def expected_manifest(restorer_blob, base_commit):
    return {
        "base_commit": base_commit,
        "targets": [{
            "module": m, "source_path": source_path(m), "source_git_blob": F8_BLOBS[m],
            "source_checkpoint_path": F8_PACKET + "/" + m.rsplit(".", 1)[1] + ".lean.txt",
            "imports": F8_IMPORTS[m], "endpoints": F8_ENDPOINTS[m],
        } for m in F8_MODULES],
        "registry_path": "lean/registry.d/" + F8_PROJECT + ".json",
        "registry_key": F8_PROJECT, "workflow_path": F8_WORKFLOW,
        "endpoints": list(F8_AUDITS),
        "audit_explicit_argument_counts": dict(F8_EXPLICIT_ARGUMENT_COUNTS),
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 1, "expected_imported_project_modules": 54,
        "expected_restored_project_modules": 54,
        "expected_original_product_count": 378, "expected_installed_file_count": 379,
        "accepted_dependencies": dict(F8_ACCEPTED_KEYS),
        "imported_dependencies": dict(F8_IMPORTED_KEYS),
        "dependency_donors": dict(F8_MODULE_DONORS),
        "ownership_files": list(F8_OWNER_PINS), "ownership_file_blobs": dict(F8_OWNER_PINS),
        "ownership_file_donors": dict(F8_OWNER_DONORS),
        "support_file_blobs": dict(F8_SUPPORT_FILES),
        "authority_helper_blobs": {
            row["path"]: row["git_blob"] for row in F8_AUTHORITY_HELPERS.values()},
        "donors": [producer_metadata(tag) for tag in PRODUCER_TAGS],
        "live_ledger_donor": "suffix",
        "known_absent_accepted_ledger_keys": dict(F8_KNOWN_ABSENT_KEYS),
        "additional_ledger_membership": "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
        "provenance_only_modules": list(F8_PROVENANCE_ONLY_MODULES),
        "resource_limits": {"restore_wall_seconds": 300, "native_wall_seconds": 300,
                            "native_cpu_seconds": 300, "virtual_memory_kib": 8388608,
                            "lean_num_threads": 1},
        "restorer_source_git_blob": restorer_blob,
    }


def validate_selected_inputs(bundles, results, parser):
    selected = {}
    for module in F8_ACCEPTED_MODULES:
        tag = F8_MODULE_DONORS[module]
        payload = bundles[tag]["payload"]
        authority = results[tag]["authorities"][module]
        require(authority == F8_ACCEPTANCE_AUTHORITIES[module],
                "Selected original acceptance path differs: " + module)
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == F8_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == F8_ACCEPTED_IMPORTS[module]
                and key == F8_ACCEPTED_KEYS[module],
                "Selected source/object/trace/import identity differs: " + module)
        # The unchanged nested validators already bind each report's original commit.
        # This additional join ties the chosen physical member to that accepted pair.
        original_report = parse_json(payload[authority["path"]],
                                     "Selected original accepted report: " + module)
        require(original_report["status"] == "passed"
                and original_report["source_modules_sha256"][module] == sha(source)
                and original_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key,
                "Selected report does not accept this exact source/object pair: " + module)
        selected[module] = {name: payload[name] for name in [source_path(module), *build_paths(module)]}
    for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]:
        left, right = bundles["suffix"]["payload"][name], bundles["central"]["payload"][name]
        require(left == right, "Two original donors disagree on Foundation source/product: " + name)
        check_record(left, bundles["suffix"]["binding"]["files"][name], "Suffix Foundation member")
        check_record(right, bundles["central"]["binding"]["files"][name], "Central Foundation member")
    return selected


def main():
    require(len(sys.argv) == 4, "Usage: restore_inputs.py SUFFIX_DONOR CENTRAL_DONOR RECEIPT")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == F8_PACKET, "Wrong fixed F8 packet")
    directories = {}
    for tag, argument in zip(PRODUCER_TAGS, sys.argv[1:3]):
        original = Path(argument)
        require(not original.is_symlink(), "Original donor directory is a symlink: " + tag)
        directory = original.resolve(strict=True)
        require(directory.is_dir(), "Extracted original donor required: " + tag)
        directories[tag] = directory
    require(directories["suffix"] != directories["central"], "Original donor directories overlap")
    receipt = Path(sys.argv[3]).absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-two-seven-seven-seven-f8-minimum-gap-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "used_original_files": {tag: {} for tag in PRODUCER_TAGS},
    }
    write_receipt(receipt, state)
    try:
        require_f8_target_pins()
        require(isinstance(state["carrier_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", state["carrier_commit"]),
                "Actual candidate identity is unavailable")
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "F8 candidate manifest")
        base = manifest["base_commit"]
        require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
                "Fresh F8 base remains unresolved")
        runner_raw = regular_bytes(packet, "restore_inputs.py")
        require(manifest == expected_manifest(git_blob(runner_raw), base),
                "Fixed F8 manifest/source/authority/scope differs")
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = base
        state["target_modules"] = list(F8_MODULES)
        state["requested_new_audits"] = list(F8_AUDITS)
        state["explicit_endpoint_argument_counts"] = dict(F8_EXPLICIT_ARGUMENT_COUNTS)
        authorities = load_authorities(root)
        parser = load_pinned_parser(root)
        bundles, results = {}, {}
        for tag in PRODUCER_TAGS:
            bundles[tag] = read_original_producer(
                tag, directories[tag], root, authorities[tag], parser, state)
            results[tag] = validate_original_producer(tag, bundles[tag], authorities[tag], parser)
        selected = validate_selected_inputs(bundles, results, parser)
        original_ledger_raw = bundles["suffix"]["payload"][LEDGER]
        original_ledger = results["suffix"]["ledger"]
        membership = observed_ledger_membership(original_ledger)
        absent = [m for m in F8_ACCEPTED_MODULES if not membership[m]["present"]]
        require(all(m not in original_ledger for m in F8_MODULES),
                "A fresh F8 replay key already exists in the genuine original ledger")
        protected = {name: regular_bytes(root, name) for name in CONTROLS}
        for tag in PRODUCER_TAGS:
            for name in CONTROLS:
                require(protected[name] == bundles[tag]["payload"][name],
                        "Original/current canonical controls differ: " + tag + "/" + name)
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        for module in F8_ACCEPTED_MODULES:
            name = source_path(module)
            data = selected[module][name]
            require(regular_bytes(root, name) == data,
                    "Checkout does not contain the exact accepted source: " + module)
            protected[name] = data
        for name, pin in F8_OWNER_PINS.items():
            data = bundles[F8_OWNER_DONORS[name]]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Original ownership/custody source differs: " + name)
            protected[name] = data
        for name, pin in F8_SUPPORT_FILES.items():
            data = bundles["suffix"]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Unchanged original growth authority helper differs: " + name)
            protected[name] = data
        for row in F8_AUTHORITY_HELPERS.values():
            data = regular_bytes(root, row["path"])
            require(git_blob(data) == row["git_blob"], "Original authority helper changed")
            protected[row["path"]] = data
        for target in manifest["targets"]:
            module = target["module"]
            data = regular_bytes(root, target["source_path"])
            require(git_blob(data) == F8_BLOBS[module]
                    and regular_bytes(root, target["source_checkpoint_path"]) == data
                    and parser.imports(data.decode()) == F8_IMPORTS[module]
                    and declared_audits(module, data) == F8_ENDPOINTS[module],
                    "Fresh F8 source/import/full-endpoint binding differs")
            protected[target["source_path"]] = data
            protected[target["source_checkpoint_path"]] = data
        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Fresh F8 registry")
        require(list(registry) == [F8_PROJECT], "Unexpected fresh registry owner")
        entry = registry[F8_PROJECT]
        require(entry["roots"] == entry["modules"] == F8_MODULES
                and entry["endpoints"] == F8_AUDITS
                and entry["endpoint_modules"] == {
                    e: m for m in F8_MODULES for e in F8_ENDPOINTS[m]},
                "Fresh registry source/endpoint ownership differs")
        protected[registry_name] = registry_raw
        protected[F8_WORKFLOW] = regular_bytes(root, F8_WORKFLOW)
        present_agents, absent_agents = authorities["central"].agent_snapshots(
            root, list(protected))
        protected.update(present_agents)
        target_products = [name for m in F8_MODULES for name in build_paths(m)]
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target product already exists: " + name)
        install = {name: selected[m][name] for m in F8_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(install) == 378, "Wrong original378-product scope")
        install[LEDGER] = original_ledger_raw
        require(len(install) == 379, "Wrong original379-file plan")
        for name, data in install.items():
            destination = safe_path(root, name)
            if destination.exists():
                require(destination.is_file() and regular_bytes(root, name) == data,
                        "Different preexisting original destination: " + name)
        state["accepted_module_keys"] = dict(F8_ACCEPTED_KEYS)
        state["imported_module_keys"] = dict(F8_IMPORTED_KEYS)
        state["dependency_donors"] = dict(F8_MODULE_DONORS)
        state["acceptance_authorities"] = dict(F8_ACCEPTANCE_AUTHORITIES)
        state["producers"] = {tag: producer_receipt(tag) for tag in PRODUCER_TAGS}
        state["original_producer_histories"] = {
            tag: results[tag]["history"] for tag in PRODUCER_TAGS}
        state["original_bindings"] = {
            tag: record(bundles[tag]["payload"]["artifact-bindings.json"]) for tag in PRODUCER_TAGS}
        state["original_raw_receipts"] = {
            tag: {name: record(bundles[tag]["payload"][name])
                  for name in PRODUCERS[tag]["raw_receipt_pins"]} for tag in PRODUCER_TAGS}
        state["authority_helpers"] = {
            tag: {"path": row["path"], "git_blob": row["git_blob"],
                  **record(regular_bytes(root, row["path"]))}
            for tag, row in F8_AUTHORITY_HELPERS.items()}
        state["dependency_original_files"] = {
            m: {name: f8_input_path(m, name) for name in [source_path(m), *build_paths(m)]}
            for m in F8_ACCEPTED_MODULES}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "suffix", "path": LEDGER, **record(original_ledger_raw), "entries_synthesized": 0}
        state["known_absent_accepted_ledger_keys"] = dict(F8_KNOWN_ABSENT_KEYS)
        state["observed_ledger_membership"] = membership
        state["absent_accepted_ledger_keys"] = absent
        state["separately_accepted_keys_absent_from_live_ledger"] = {
            m: F8_ACCEPTED_KEYS[m] for m in absent}
        state["shared_foundation_original_files"] = {
            name: record(bundles["suffix"]["payload"][name])
            for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]}
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(F8_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "Two exact original successful artifact IDs/runs/names and recorded ZIP digests are pinned. "
            "Each original raw binding and every bound member is authenticated. Complete original "
            "Suffix1/1/2 and Central2/2/3, all earlier source/object/trace/report histories, and both "
            "raw acceptance representations are retained. This extracted-directory reader does not "
            "claim to rehash unavailable ZIP bytes. Only the genuine4671-byte Suffix ledger is installed.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Original installed bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Intake created an instruction file: " + name)
        require(regular_bytes(root, LEDGER) == original_ledger_raw
                and parse_json(regular_bytes(root, LEDGER), "Installed genuine ledger") == original_ledger,
                "Original live ledger bytes changed or were supplemented")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for m in F8_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(state["installed_dependency_fingerprints"]) == 378,
                "Wrong original378-product fingerprint coverage")
        state["status"] = F8_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": F8_SUCCESS, "receipt": str(receipt), "target_modules": F8_MODULES,
            "accepted_dependency_modules": 54, "imported_dependency_modules": 54,
            "installed_build_products": 378, "installed_original_files": 379,
            "ownership_files": 39, "registry_files": 11,
            "original_producer_modules": {"suffix": 1, "central": 2},
            "original_producer_audits": {"suffix": 2, "central": 3},
            "known_absent_keys": len(F8_KNOWN_ABSENT_KEYS),
            "observed_absent_selected_keys": len(absent),
            "live_ledger_donor": "suffix",
            "fresh_modules_pending": 1, "fresh_first_replays_pending": 1, "fresh_audits_pending": 1,
            "compiler_invocations": 0, "lake_build_invocations": 0, "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
