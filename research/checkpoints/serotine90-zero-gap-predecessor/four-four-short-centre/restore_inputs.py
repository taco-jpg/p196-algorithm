#!/usr/bin/env python3
"""Restore36 accepted inputs from successful OriginalCentre1/2 和 EvenCentre2/3.

Usage: python3 -B restore_inputs.py ORIGINAL_CENTRE_DONOR EVEN_CENTRE_DONOR RECEIPT

OriginalCentre supplies35 accepted product sets 和 the unchanged genuine live
ledger. Successful EvenCentre supplies one additional accepted set; its full
2-module/3-audit receipt remains independently checked. Its ledger stays
provenance-only. No accepted source, product, ledger entry or proof is invented.
"""

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

NEXT_COLUMN = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn"
SOURCE_NEIGHBOURS = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours"
NINE_STRIP = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip"
CENTRE_EXIT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit"
SOURCE_ALTERNATION = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-source-alternation"
TARGET_PROJECT = "Actual196ZeroGapMarkerState21SourceAlternation"
SUCCESS = "EXACT_ACCEPTED_STATE21_SOURCE_ALTERNATION_IMPORTS_READY"
TARGET_MODULES = [SOURCE_ALTERNATION]
TARGET_BLOBS = {SOURCE_ALTERNATION: "904e2e5ffb164039fa4b1c02b33fdda66544d053"}
TARGET_IMPORTS = {SOURCE_ALTERNATION: [SOURCE_NEIGHBOURS, CENTRE_EXIT]}
TARGET_ENDPOINTS = {SOURCE_ALTERNATION: [
    SOURCE_ALTERNATION + ".physical_four_marker_source_nine_strip",
    SOURCE_ALTERNATION + ".physical_four_marker_source_centre_exit",
]}
ENDPOINTS = [endpoint for module in TARGET_MODULES for endpoint in TARGET_ENDPOINTS[module]]

PRIOR_KEYS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41"
}
PRIOR_SOURCE_BLOBS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "18df72bbc008004b433b6c36250a613d4e5b7021"
}
PRIOR_DONORS = {
    "P196.Actual196NongrowthAdjacency.Basic": "product",
    "P196.Actual196NongrowthAdjacency.Profiles": "product",
    "P196.Direct196Nongrowth.Actual": "product",
    "P196.Direct196Nongrowth.ActualFour": "product",
    "P196.Direct196Nongrowth.Double": "product",
    "P196.Direct196Nongrowth.DoubleProfiles": "product",
    "P196.Direct196Nongrowth.Profiles": "product",
    "P196.Direct196Nongrowth.Scalar": "product",
    "P196.Direct196Nongrowth.Triple": "product",
    "P196.Direct196Nongrowth.TripleProduct": "product",
    "P196.Direct196Nongrowth.TripleProductConstraints": "product",
    "P196.Direct196Nongrowth.TripleProductProfiles": "product",
    "P196.Direct196Nongrowth.TripleProfiles": "product",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "product",
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "product",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "product",
    "P196.Foundations.LychrelDigitSums": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "own",
    "P196.Foundations.IncomingCarry": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "own",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "collar",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "classification",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "nonempty",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "neighbour",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "neighbour"
}
PRIOR_MODULES = list(PRIOR_KEYS)
MODULES = PRIOR_MODULES + [NEXT_COLUMN, SOURCE_NEIGHBOURS, NINE_STRIP, CENTRE_EXIT]

PRODUCER_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours"
]
PRODUCER_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "461de314dce4a4146e6821100432f2be61725c3f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "1a697e7d6fec2473d9a9340e5da396d29e63c88d"
}
PRODUCER_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn"
    ]
}
PRODUCER_ENDPOINTS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn.state21_label_restriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn.physical_four_marker_next_four_next_label",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours.source_two_neighbour_restriction",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours.physical_four_marker_source_two_neighbours"
]
PRODUCER_PROJECT = "Actual196ZeroGapMarkerState21"
PRODUCER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column"
PRODUCER_REPORT = "serotine90-state21-next-column-verification.json"
PRODUCER_ACCEPTANCE = "serotine90-state21-next-column-acceptance.json"
PRODUCER_INTAKE = "serotine90-state21-next-column-intake.json"
PRODUCER_BASE = "5afdb0213d7e49c4b5e34db1c2847ae1605c9a9e"

# Bind only from a successful original State21 2/4 producer; no candidate is authority.
PRODUCER_COMMIT = "f56c810601c74de4d52c3e2c8f47c3ce698a9fb4"
PRODUCER_RUN_ID = 51693581066
PRODUCER_RUN_ATTEMPT = 1
PRODUCER_ARTIFACT_ID = 17812281188
PRODUCER_ARTIFACT_NAME = "serotine90-state21-next-column-evidence-51693581066-1"
PRODUCER_ZIP_BYTES = 70100578
PRODUCER_ZIP_SHA256 = "c7197e3ad3eea3b8727e5cc50b545cfdbe1ce2c4727f55ce4f43ffe3802367bb"
PRODUCER_BINDING_COUNT = 792
PRODUCER_BINDING_PIN = [162800,"b4ee918abed8e4893d34f3077f612e0e2997f682f558d1dedcf9fe370d50e19f"]
PRODUCER_REPORT_PIN = [808152,"af212b2f55afde00aceac1f76221d6ceee31f781f52773fdf9f97e22e2a9f63f"]
PRODUCER_ACCEPTANCE_PIN = [10575,"6ce26fc7c2df3f16aee429f2f4e034c951a2d90de2af0a33cf8bf2a059f4c1b7"]
PRODUCER_LEDGER_PIN = [3023,"2a4cba52367f5fef537d9b64f2be490b88f84fae5b5e59665bfe1af86ffdf209"]
PRODUCER_ACCEPTED_KEYS = {NEXT_COLUMN: "f2d3e15322e6743e994eb7cfe5f417c86bb1618ff466a86d939ef9f1c1684ab3", SOURCE_NEIGHBOURS: "d54d7c232529abf7a0490a4e4e8bd6476c64e58dfec5946e1493ae4249cd2e90"}

TRANSPORT_ROWS = [
    {
        "tag": "product",
        "commit": "7b04f146c9a34d9a8ff13712e7c47e351ca8f54d",
        "run_id": 51659863047,
        "run_attempt": 1,
        "count": 211,
        "missing": [
            "lean/lakefile.lean"
        ],
        "pin": [
            40478,
            "9e7b1a8ce1ceda51e6b867296f0c3c955a4960336f359d3ce5b4a507479cda76"
        ]
    },
    {
        "tag": "own",
        "commit": "931e8cd0ed16957f8d75c3ca447caec9a4abc021",
        "run_id": 51667518395,
        "run_attempt": 1,
        "count": 88,
        "missing": []
    },
    {
        "tag": "collar",
        "commit": "6b52da02f5a26d103f0ab94d2e08d0446b8c6c44",
        "run_id": 51671323850,
        "run_attempt": 1,
        "count": 151,
        "missing": [],
        "pin": [
            28329,
            "26b8ec1f0a1f40a991fd0344b8d098bcaea7a566c2611a08c108b8faf6a54cd1"
        ]
    },
    {
        "tag": "classification",
        "commit": "7f077306469e49a3ccb1157b5e81dcfdb1f955f5",
        "run_id": 51680271334,
        "run_attempt": 1,
        "count": 285,
        "missing": [],
        "pin": [
            54282,
            "e2f110b9e9f6a42bbe935a3d6efcc576c17edee592bb696303cff20c5e487c36"
        ]
    },
    {
        "tag": "nonempty",
        "commit": "c7ee5a75fd246f4dff421f56b6671b66ba5e1af7",
        "run_id": 51680795419,
        "run_attempt": 1,
        "count": 338,
        "missing": [],
        "pin": [
            64660,
            "0e7b4e68702741bf16793d104fb14624ce1fba5b160a68976faea96d521546a9"
        ]
    },
    {
        "tag": "neighbour",
        "commit": "a270318fb077290b1b1790bc223e51af0c8d1291",
        "run_id": 51690396111,
        "run_attempt": 1,
        "count": 640,
        "missing": [],
        "pin": [
            127929,
            "c67289e9eea149c406afb0cabbe9371f9dd319d6ade74aac45677842de5c0c41"
        ]
    }
]
AUTHORITY_ROWS = [
    {
        "path": "original/product/r1-direct196-verification.json",
        "tag": "product",
        "binding_path": "r1-direct196-verification.json",
        "commit": "7b04f146c9a34d9a8ff13712e7c47e351ca8f54d",
        "modules": [
            "P196.Direct196Nongrowth.Scalar",
            "P196.Direct196Nongrowth.Triple",
            "P196.Direct196Nongrowth.TripleProduct",
            "P196.Direct196Nongrowth.Profiles",
            "P196.Direct196Nongrowth.Double",
            "P196.Direct196Nongrowth.DoubleProfiles",
            "P196.Direct196Nongrowth.Actual",
            "P196.Direct196Nongrowth.TripleProfiles",
            "P196.Direct196Nongrowth.ActualFour",
            "P196.Direct196Nongrowth.TripleProductConstraints",
            "P196.Direct196Nongrowth.TripleProductProfiles"
        ],
        "pin": [
            819359,
            "ed64aeeb51b135a5f9151abb4d4907d450c6378882fca75a8a567a8191178840"
        ]
    },
    {
        "path": "original/own/original/92af-active-verification.json",
        "tag": "own",
        "binding_path": "original/92af-active-verification.json",
        "commit": "92af573a93dc23479019fd189ca711318fb086a1",
        "modules": [
            "P196.Drafts.Agent3TwoHistory.InverseFibers",
            "P196.Drafts.Agent3PrefixContraction.PathCounts",
            "P196.Drafts.Agent3TwoHistory.WordBridge",
            "P196.Foundations.LychrelDigitSums",
            "P196.Foundations.IncomingCarry"
        ],
        "pin": [
            4009636,
            "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
        ]
    },
    {
        "path": "original/original-basic-report.json",
        "tag": "collar",
        "binding_path": "research/checkpoints/serotine90-zero-gap-predecessor/product/original-basic-report.json",
        "commit": "f5485ebfc6e8ecd7f4b130b59e216d1836fc45f3",
        "modules": [
            "P196.Actual196NongrowthAdjacency.Basic",
            "P196.Actual196NongrowthAdjacency.Profiles"
        ],
        "pin": [
            837510,
            "633b164deef5d5b8b6475832f3f56497da3dd2301dbeba83ae508977ce57aa8d"
        ]
    },
    {
        "path": "original/own/original/forward-verification.json",
        "tag": "own",
        "binding_path": "original/forward-verification.json",
        "commit": "f46095e3aba623ec68298603cc6c6733c600a839",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
        ]
    },
    {
        "path": "original/own/original/marker-verification.json",
        "tag": "own",
        "binding_path": "original/marker-verification.json",
        "commit": "98237c570a8453cef1f9d6ad6494d9a10a0cc157",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
        ]
    },
    {
        "path": "original/own/original/strip-verification.json",
        "tag": "own",
        "binding_path": "original/strip-verification.json",
        "commit": "9d1b596ed53f8549e58026b1bf60f49b6aadd692",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
        ]
    },
    {
        "path": "original/own/serotine90-second-growth-verification.json",
        "tag": "own",
        "binding_path": "serotine90-second-growth-verification.json",
        "commit": "931e8cd0ed16957f8d75c3ca447caec9a4abc021",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
        ]
    },
    {
        "path": "original/collar/serotine90-product-verification.json",
        "tag": "collar",
        "binding_path": "serotine90-product-verification.json",
        "commit": "6b52da02f5a26d103f0ab94d2e08d0446b8c6c44",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar"
        ],
        "pin": [
            806922,
            "fa86246559074531113bd66b9e01b77b2c49fb1f3cd2f9dad390eccf2cd8d0f2"
        ]
    },
    {
        "path": "original/classification/serotine90-empty-classification-verification.json",
        "tag": "classification",
        "binding_path": "serotine90-empty-classification-verification.json",
        "commit": "7f077306469e49a3ccb1157b5e81dcfdb1f955f5",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification"
        ],
        "pin": [
            806625,
            "5c09df0c68de98b9950f80d76aca55da30e9fd2ed12cb2b2cebfba2eef6efa1d"
        ]
    },
    {
        "path": "original/nonempty/serotine90-nonempty-marker-verification.json",
        "tag": "nonempty",
        "binding_path": "serotine90-nonempty-marker-verification.json",
        "commit": "c7ee5a75fd246f4dff421f56b6671b66ba5e1af7",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven"
        ],
        "pin": [
            807196,
            "6730ccbaa34cd7f251071d362814ced53318a698e570b85fed027a84901c0c5e"
        ]
    },
    {
        "path": "original/neighbour/serotine90-marker-neighbours-verification.json",
        "tag": "neighbour",
        "binding_path": "serotine90-marker-neighbours-verification.json",
        "commit": "a270318fb077290b1b1790bc223e51af0c8d1291",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
        ],
        "pin": [
            808500,
            "c8ee44337fc0b9e18a1a36b7e728a5deda58c661207f6eb40ec87f82a62ffe83"
        ]
    }
]
INHERITED_LEDGER = "original/neighbour/lean/.lake/kernel-replay-ok.json"
INHERITED_LEDGER_PIN = (2747, "9fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f")
TOOLCHAIN = "leanprover/lean4:v4.19.0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
CONTROLS = ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
            "tools/verify.py", "tools/lean_source.py"]
LEDGER = "lean/.lake/kernel-replay-ok.json"


STRUCTURE_MODULES = [NINE_STRIP, CENTRE_EXIT]
STRUCTURE_SOURCE_BLOBS = {
    NINE_STRIP: "292603a7227de020e7034a8bfc683f8b91bd63c1",
    CENTRE_EXIT: "01ce71e70cd09dab227668c3253b01eb58025773",
}
STRUCTURE_IMPORTS = {NINE_STRIP: [NEXT_COLUMN], CENTRE_EXIT: [NINE_STRIP]}
STRUCTURE_ENDPOINTS = [
    NINE_STRIP + ".physical_state21_nine_strip",
    NINE_STRIP + ".physical_state21_first_non_nine",
    NINE_STRIP + ".physical_four_marker_next_four_nine_strip",
    CENTRE_EXIT + ".physical_state21_first_non_nine_before_centre",
    CENTRE_EXIT + ".physical_state21_centre_exit",
    CENTRE_EXIT + ".physical_state21_odd_centre_exit_is_eighteen",
]
STRUCTURE_PROJECT = "Actual196ZeroGapMarkerState21Structure"
STRUCTURE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-structure"
STRUCTURE_REPORT = "serotine90-state21-structure-verification.json"
STRUCTURE_ACCEPTANCE = "serotine90-state21-structure-acceptance.json"
STRUCTURE_INTAKE = "serotine90-state21-structure-intake.json"
STRUCTURE_COMMIT = "65623c03e303c66d49d0596e5a6feadeaca3e470"
STRUCTURE_BASE = "c7db48c430db17bc74d35398f635bd19cf210dfd"
STRUCTURE_RUN_ID = 51696254809
STRUCTURE_RUN_ATTEMPT = 1
STRUCTURE_ARTIFACT_ID = 17812972249
STRUCTURE_ARTIFACT_NAME = "serotine90-state21-structure-evidence-51696254809-1"
STRUCTURE_ZIP_BYTES = 71085072
STRUCTURE_ZIP_SHA256 = "aea6f40192aca684f362f21a69bbe876ea3ff0779ccd32fef995fffd010672da"
STRUCTURE_BINDING_COUNT = 854
STRUCTURE_BINDING_PIN = (
    184879, "c59ed974a1ae85d836ee588584521d19696a8474c82c860342932169ad7f6e19",
)
STRUCTURE_REPORT_PIN = (
    809314, "aa1572efdc7416d96f9a607f9bf6b60ddc74a3a287797625ecfa43fbe6f80693",
)
STRUCTURE_ACCEPTANCE_PIN = (
    16594, "40510954213c043e82b3fb95b52100d0da5c7f2bf6d36d32a924887b7944a312",
)
STRUCTURE_LEDGER_PIN = (
    3292, "3dd1a86219c734ce538b63568217949862ae2aa1e935d6ec92be97c5ccde09fc",
)
STRUCTURE_ACCEPTED_KEYS = {
    NINE_STRIP: "fde60d3c47f7e6b9e79f145160f83a26c469f4e528b99a3a16718a2d061bb46e",
    CENTRE_EXIT: "0843c12683b71741b984fdd3d3ad7c484ba930c24036bbe0a7220e77ead7c418",
}
STRUCTURE_FIXED_FILES = {
    STRUCTURE_PACKET + "/restore_inputs.py": "847129de0cd932499da23f09add6672d4331f03d",
    STRUCTURE_PACKET + "/preflight.py": "2c882619cec33335acd141009933364d9da1dc0e",
    STRUCTURE_PACKET + "/check_result.py": "55bf49a30d6f0fac0a2c5e493b1bf2cd3ba8dad1",
    STRUCTURE_PACKET + "/collect_evidence.py": "4c22f2279e59eac327b504d86a88cfa307ce7103",
    STRUCTURE_PACKET + "/candidate-inputs.json": "f2fdefc6964eb16b2107d8527be43c8f5c77260d",
    ".github/workflows/research-serotine90-state21-structure.yml": "9cba3a6f39a8675d8a0e7dbda03b322df726e99b",
    "lean/registry.d/Actual196ZeroGapMarkerState21Structure.json": "be0db4e515cd542215595dacccb6d99c57da73b4",
}
KEYS = {**PRIOR_KEYS, **PRODUCER_ACCEPTED_KEYS, **STRUCTURE_ACCEPTED_KEYS}
SOURCE_BLOBS = {**PRIOR_SOURCE_BLOBS, **PRODUCER_SOURCE_BLOBS, **STRUCTURE_SOURCE_BLOBS}
STATE21_PREFIX = "original/state21/"



# The preceding constants retain their exact accepted producer scopes.
# New gate imports and targets use separate names to preserve those validators.
EVEN_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre"
ORIGINAL_CENTRE_CONTROL = "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl"
GATE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre"
GATE_PROJECT = "Actual196ZeroGapMarkerState21EvenCentre"
GATE_SUCCESS = "EXACT_ACCEPTED_STATE21_EVEN_CENTRE_IMPORTS_READY"
FRESH_MODULES = [EVEN_CENTRE, ORIGINAL_CENTRE_CONTROL]
FRESH_BLOBS = {
    EVEN_CENTRE: "75306eeac42b7d9a5d56099e008722fa9884cabf",
    ORIGINAL_CENTRE_CONTROL: "9f1da2e047817cf376796dde335ca45470e686fe",
}
FRESH_IMPORTS = {
    EVEN_CENTRE: [SOURCE_ALTERNATION],
    ORIGINAL_CENTRE_CONTROL: ["P196.Foundations.LychrelDigitSums"],
}
FRESH_ENDPOINTS = {
    EVEN_CENTRE: [
        EVEN_CENTRE + ".physical_state21_even_centre_pair_is_seventeen",
        EVEN_CENTRE + ".physical_four_marker_source_strict_centre_exit",
    ],
    ORIGINAL_CENTRE_CONTROL: [
        ORIGINAL_CENTRE_CONTROL + ".original_source_centre_control",
    ],
}
FRESH_AUDITS = [endpoint for module in FRESH_MODULES for endpoint in FRESH_ENDPOINTS[module]]
ALTERNATION_MODULES = list(TARGET_MODULES)
ALTERNATION_SOURCE_BLOBS = dict(TARGET_BLOBS)
ALTERNATION_IMPORTS = dict(TARGET_IMPORTS)
ALTERNATION_ENDPOINTS = list(ENDPOINTS)
ALTERNATION_PROJECT = TARGET_PROJECT
ALTERNATION_PACKET = PACKET
ALTERNATION_REPORT = "serotine90-state21-source-alternation-verification.json"
ALTERNATION_ACCEPTANCE = "serotine90-state21-source-alternation-acceptance.json"
ALTERNATION_INTAKE = "serotine90-state21-source-alternation-intake.json"
ALTERNATION_COMMIT = "5da59ff2c96ce85b8b4fc77bcfd03453156941a0"
ALTERNATION_BASE = "97ed332e5d40946342a650ad4ce4d95207774261"
ALTERNATION_RUN_ID = 51698192459
ALTERNATION_RUN_ATTEMPT = 1
ALTERNATION_ARTIFACT_ID = 17813303563
ALTERNATION_ARTIFACT_NAME = "serotine90-state21-source-alternation-evidence-51698192459-1"
ALTERNATION_ZIP_BYTES = 84548596
ALTERNATION_ZIP_SHA256 = "229c70af704a3d70b25206e00729b4f1af7f232f3424029ccf85b7ae5e8a28ce"
ALTERNATION_BINDING_COUNT = 1143
ALTERNATION_BINDING_PIN = (
    257687, "65f43a0c47220894f3679d4ac4f02c74deea5ce46d220ad83eb128d84129edc6",
)
ALTERNATION_REPORT_PIN = (
    808198, "b2acde4afdd10ef51cf4658e12a138604913d8a18da73a9372d0e35c8c032697",
)
ALTERNATION_ACCEPTANCE_PIN = (
    17903, "45de661bd868d1ff6b752f998a8a3a705fbb299b5cdeeebb0934e1dc05ab52b4",
)
ALTERNATION_LEDGER_PIN = (
    3434, "1f09664b45d4cc8ccc1cf1b003e5b22f39b2ad17c351fc757ae1ec65f57722c6",
)
ALTERNATION_ACCEPTED_KEYS = {
    SOURCE_ALTERNATION: "e5f1f021aa6ba1e2d126f9ddb57e2b0e2b6c270b169e271f4413af9d8a91dc53",
}
ALTERNATION_FIXED_FILES = {
    ALTERNATION_PACKET + "/restore_inputs.py": "4e86ebb2beac22bf413dbcbb66b3e26815bea5bb",
    ALTERNATION_PACKET + "/preflight.py": "0b0c4feefd5171827652730fbf55798bf06769a9",
    ALTERNATION_PACKET + "/check_result.py": "6dd43eeb8ad1a3eef10d07a147a0b8ce599a5ac7",
    ALTERNATION_PACKET + "/collect_evidence.py": "f0601652e91b56028fca42f0ef609ce992525613",
    ALTERNATION_PACKET + "/candidate-inputs.json": "2e8c81ac204278c9a20e5f3323349b73ab3a6760",
    ".github/workflows/research-serotine90-state21-source-alternation.yml": "3c16414f64916e4a83ae86618c68ee418d7b5908",
    "lean/registry.d/Actual196ZeroGapMarkerState21SourceAlternation.json": "6c48ce0501493704657aaa73e88ea54917714252",
}
ACCEPTED_MODULES = MODULES + [SOURCE_ALTERNATION]
ACCEPTED_KEYS = {**KEYS, **ALTERNATION_ACCEPTED_KEYS}
ACCEPTED_SOURCE_BLOBS = {**SOURCE_BLOBS, **ALTERNATION_SOURCE_BLOBS}
STRUCTURE_PREFIX = "original/structure/"




# SourceExitLift uses the same 33 accepted imports, with its own fresh scope.
# Earlier target-scope globals are retained only for unchanged inherited helpers.
SOURCE_EXIT_LIFT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift"
EXIT_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-source-exit-lift"
EXIT_PROJECT = "Actual196ZeroGapMarkerState21SourceExitLift"
EXIT_SUCCESS = "EXACT_ACCEPTED_STATE21_SOURCE_EXIT_LIFT_IMPORTS_READY"
EXIT_MODULES = [SOURCE_EXIT_LIFT]
EXIT_BLOBS = {SOURCE_EXIT_LIFT: "131e77b6c9413127d2de7a864901ee244f9cbb46"}
EXIT_IMPORTS = {SOURCE_EXIT_LIFT: [SOURCE_ALTERNATION]}
EXIT_ENDPOINTS = {SOURCE_EXIT_LIFT: [
    SOURCE_EXIT_LIFT + ".source_exit_lift",
    SOURCE_EXIT_LIFT + ".physical_four_marker_source_exit_lift",
]}
EXIT_AUDITS = [endpoint for module in EXIT_MODULES for endpoint in EXIT_ENDPOINTS[module]]





# OriginalCentre is inactive until the actual SourceExitLift producer is accepted.
ORIGINAL_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre"
CENTRE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre"
CENTRE_PROJECT = "Actual196ZeroGapMarkerState21OriginalCentre"
CENTRE_SUCCESS = "EXACT_ACCEPTED_STATE21_ORIGINAL_CENTRE_IMPORTS_READY"
CENTRE_MODULES = [ORIGINAL_CENTRE]
CENTRE_BLOBS = {ORIGINAL_CENTRE: "afaecfac56e382a67d100466fd340d880ab021dd"}
CENTRE_IMPORTS = {ORIGINAL_CENTRE: [SOURCE_EXIT_LIFT]}
CENTRE_ENDPOINTS = {ORIGINAL_CENTRE: [
    ORIGINAL_CENTRE + ".physical_state21_original_centre_profile",
    ORIGINAL_CENTRE + ".physical_four_marker_original_source_centre_exit",
]}
CENTRE_AUDITS = [endpoint for module in CENTRE_MODULES for endpoint in CENTRE_ENDPOINTS[module]]
LIFT_MODULES = list(EXIT_MODULES)
LIFT_SOURCE_BLOBS = {SOURCE_EXIT_LIFT: "131e77b6c9413127d2de7a864901ee244f9cbb46"}
LIFT_IMPORTS = dict(EXIT_IMPORTS)
LIFT_ENDPOINTS = list(EXIT_AUDITS)
LIFT_PROJECT = EXIT_PROJECT
LIFT_PACKET = EXIT_PACKET
LIFT_REPORT = "serotine90-state21-source-exit-lift-verification.json"
LIFT_ACCEPTANCE = "serotine90-state21-source-exit-lift-acceptance.json"
LIFT_INTAKE = "serotine90-state21-source-exit-lift-intake.json"
LIFT_COMMIT = "f439fcb90c989b4ced206ffcba0e614ba2186615"
LIFT_BASE = "7687cf77870081f19d63a256ffb59c6eda6dd9e3"
LIFT_RUN_ID = 51702678098
LIFT_RUN_ATTEMPT = 1
LIFT_ARTIFACT_ID = 17815886308
LIFT_ARTIFACT_NAME = "serotine90-state21-source-exit-lift-evidence-51702678098-1"
LIFT_ZIP_BYTES = 98573531
LIFT_ZIP_SHA256 = "8c0dbeb01b02f09784f11c05b2fc5d1aa5679c19263222bb677151cf918a6705"
LIFT_BINDING_COUNT = 1444
LIFT_BINDING_PIN = (340802, "cb2a6485ac5ae7cf404edaccb64e2e3392f960041d02645b41f1bd987467ec88")
LIFT_REPORT_PIN = (808545, "cc81ea38ac29bccc68c717584d502ac98f8ed29253a31ae1fa347253bf358b14")
LIFT_ACCEPTANCE_PIN = (20166, "7179f9dc1bad26f916fec433aabf7225fb3366aa1148b100d986fe4d090f513c")
LIFT_LEDGER_PIN = (3573, "8eadebb9b5b24c9161fb0d564427530da7e6f6b0f6b5f84fdc8c03ed49e4e04b")
LIFT_ACCEPTED_KEYS = {SOURCE_EXIT_LIFT: "01de760d317795a787358ae8ed94c1584b94e9f181d17fb37051ac7122a24dc1"}
LIFT_FIXED_FILES = {
    LIFT_PACKET + "/restore_inputs.py": "1fb89a50507ab7cf9470d052dbbfffeae366f3d5",
    LIFT_PACKET + "/preflight.py": "a04726f9ab1a3047b643ce3f34d9a6e6ae117744",
    LIFT_PACKET + "/check_result.py": "77a1f4436d778302a2d8b9aafb6c8184c366840f",
    LIFT_PACKET + "/collect_evidence.py": "1b9c983de375f5a1b51f04d1df37483ccba12d68",
    LIFT_PACKET + "/candidate-inputs.json": "fbcfffc5d4cf5fe895235f363f9213bf2c82d797",
    ".github/workflows/research-serotine90-state21-source-exit-lift.yml": "35408a176b9cdac3f276be6d2139a3fe372d4463",
    "lean/registry.d/Actual196ZeroGapMarkerState21SourceExitLift.json": "d8032490c1e47062fefc8bfc147293fcf3501e93",
}
CENTRE_ACCEPTED_MODULES = ACCEPTED_MODULES + [SOURCE_EXIT_LIFT]
CENTRE_ACCEPTED_KEYS = {**ACCEPTED_KEYS, **LIFT_ACCEPTED_KEYS}
CENTRE_ACCEPTED_SOURCE_BLOBS = {**ACCEPTED_SOURCE_BLOBS, **LIFT_SOURCE_BLOBS}
ALTERNATION_PREFIX = "original/alternation/"




# Successful OriginalCentre1/2 和 EvenCentre2/3 producers.
CENTRE_PRODUCER_COMMIT = "c8d94ef4e4a9ccdc7a19b4e911f7cd067512c7f9"
CENTRE_PRODUCER_BASE = "29e580d4c12ccde97e2768b2987b37b7199e23f7"
CENTRE_PRODUCER_RUN_ID = 51705591954
CENTRE_PRODUCER_RUN_ATTEMPT = 1
CENTRE_PRODUCER_ARTIFACT_ID = 17816023528
CENTRE_PRODUCER_ARTIFACT_NAME = "serotine90-state21-original-centre-evidence-51705591954-1"
CENTRE_PRODUCER_ZIP_BYTES = 112976218
CENTRE_PRODUCER_ZIP_SHA256 = "8963d825d7841884783dbd6dba784e97d046a304fbbe51b06ee6ee17d2a39604"
CENTRE_PRODUCER_BINDING_COUNT = 1761
CENTRE_PRODUCER_BINDING_PIN = (433894, "f140848c5fd7f13ff575715699cfe1d00b322bb401d042eb61fcc901bb8522fe")
CENTRE_PRODUCER_REPORT_PIN = (808758, "01c5103c101d74cdf7623b02f4b8bf12ecdc9b1a3f59117d0e24f1448cdffe55")
CENTRE_PRODUCER_ACCEPTANCE_PIN = (22616, "7aebdf1e92786a685ce061cb61a4401791bc276df699bc941c94cf57bbfab7c5")
CENTRE_PRODUCER_LEDGER_PIN = (3712, "eb16e96a0c7a384473639c9887232f1e65a2d1325054fb510a2de34913bf1409")
CENTRE_PRODUCER_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre"
]
CENTRE_PRODUCER_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": "afaecfac56e382a67d100466fd340d880ab021dd"
}
CENTRE_PRODUCER_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": "47a5db003d4870661c2cd7796a77ec44b7e3cc3eff05d08b11dee54c7f401f9a"
}
CENTRE_PRODUCER_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre.physical_state21_original_centre_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre.physical_four_marker_original_source_centre_exit"
]
CENTRE_PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre/candidate-inputs.json": "fe4bd07a6610b9c30236e4c01cff4185442da61b",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre/check_result.py": "e5cf6a674389c1a98ad0ef4e88eedbf528b51db3",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre/collect_evidence.py": "9d977e9af502e1cfce60f44d9ed7446ac6c7e831",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre/preflight.py": "f1ba0020051cf0667dc13d8d4cccf7393a50437c",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre/restore_inputs.py": "53dd8a5565e5c35a93b568873f23a9f041410656",
    ".github/workflows/research-serotine90-state21-original-centre.yml": "936eeb3ffae8e3a5af3f2803b5ac7076ef7b9931",
    "lean/registry.d/Actual196ZeroGapMarkerState21OriginalCentre.json": "61590ee947bd01e3e0ab2c344e1672a673ae3f6a"
}
CENTRE_PRODUCER_REPORT = "serotine90-state21-original-centre-verification.json"
CENTRE_PRODUCER_ACCEPTANCE = "serotine90-state21-original-centre-acceptance.json"
CENTRE_PRODUCER_INTAKE = "serotine90-state21-original-centre-intake.json"
CENTRE_PRODUCER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-original-centre"
CENTRE_PRODUCER_PROJECT = "Actual196ZeroGapMarkerState21OriginalCentre"
CENTRE_PRODUCER_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceExitLift"
    ]
}
CENTRE_PRODUCER_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre.physical_state21_original_centre_profile",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre.physical_four_marker_original_source_centre_exit"
    ]
}
EVEN_PRODUCER_COMMIT = "c5dd5973f9a6965898692a215ae364bd8146ad36"
EVEN_PRODUCER_BASE = "15b6fff313427a4341008edfe5c130108895da47"
EVEN_PRODUCER_RUN_ID = 51701368527
EVEN_PRODUCER_RUN_ATTEMPT = 1
EVEN_PRODUCER_ARTIFACT_ID = 17815106613
EVEN_PRODUCER_ARTIFACT_NAME = "serotine90-state21-even-centre-evidence-51701368527-1"
EVEN_PRODUCER_ZIP_BYTES = 196912467
EVEN_PRODUCER_ZIP_SHA256 = "fd90b9f18805a314b7a7766cf140a8d8ec82932595843665805fe250f783a307"
EVEN_PRODUCER_BINDING_COUNT = 2912
EVEN_PRODUCER_BINDING_PIN = (730152, "76fdf9c4c8341f06a2699da2fa9d223c2bf57c50ae75a7d1a879639cb52d96b8")
EVEN_PRODUCER_REPORT_PIN = (808870, "a19ed72af8c286e4f0546da21bd10c023ba0fe46f7ca617e4057368cdcca5dd4")
EVEN_PRODUCER_ACCEPTANCE_PIN = (23822, "f767d1ef420f10dafaa09f40cb3e5d2ee3226e764e680a93177e6c8a5d59e236")
EVEN_PRODUCER_LEDGER_PIN = (3702, "456a4979df7f6dc8f8e542404ad38bcd8a7f94402365f905bbc38acff723a8df")
EVEN_PRODUCER_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre",
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl"
]
EVEN_PRODUCER_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": "75306eeac42b7d9a5d56099e008722fa9884cabf",
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": "580266315617fa67a0153ca01d7f2026b12fb07d"
}
EVEN_PRODUCER_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": "fda8391c2e95eb334b9efe775d18bc5f387d962a0636cb99c7fd7fb5573e604f",
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": "13aa972b884fb16716ec25b5731bf59f704b1b9bdc059e9530f1bd9fb05d6db7"
}
EVEN_PRODUCER_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre.physical_state21_even_centre_pair_is_seventeen",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre.physical_four_marker_source_strict_centre_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl.original_source_centre_control"
]
EVEN_PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre/candidate-inputs.json": "b30eaf52b956abe6c9bba8c90da465d5e6e9125c",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre/check_result.py": "deace11612e30f854e2551a10b4091abc72c4ebf",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre/collect_evidence.py": "810a357ca34c30a3f23bab57b7a6eb506bce2cfe",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre/preflight.py": "2784cff2dea928ba90c85eefcd1bf23a4e16bfbe",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre/restore_inputs.py": "03773c5fdd936886387fe107e8e1c6acdc2746e5",
    ".github/workflows/research-serotine90-state21-even-centre.yml": "663892542b9a4dc5a0c67d8c0d6c23ad58825207",
    "lean/registry.d/Actual196ZeroGapMarkerState21EvenCentre.json": "b3b64936b746af3ed329d04f0001d1119054239a"
}
EVEN_PRODUCER_REPORT = "serotine90-state21-even-centre-verification.json"
EVEN_PRODUCER_ACCEPTANCE = "serotine90-state21-even-centre-acceptance.json"
EVEN_PRODUCER_INTAKE = "serotine90-state21-even-centre-intake.json"
EVEN_PRODUCER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre"
EVEN_PRODUCER_PROJECT = "Actual196ZeroGapMarkerState21EvenCentre"
EVEN_PRODUCER_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}
EVEN_PRODUCER_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre.physical_state21_even_centre_pair_is_seventeen",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre.physical_four_marker_source_strict_centre_exit"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl.original_source_centre_control"
    ]
}
LIFT_PREFIX = "original/source_exit/"
CENTRE_PRODUCER_ALL_MODULES = CENTRE_ACCEPTED_MODULES + CENTRE_MODULES
CENTRE_PRODUCER_ALL_KEYS = {**CENTRE_ACCEPTED_KEYS, **CENTRE_PRODUCER_KEYS}
CENTRE_PRODUCER_ALL_SOURCE_BLOBS = {**CENTRE_ACCEPTED_SOURCE_BLOBS, **CENTRE_PRODUCER_SOURCE_BLOBS}
EVEN_CONTROL = "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl"
SHORT_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre"
]
SHORT_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre": "d670cc7a6a23cf18a10d4615cdd4865de3f54069"
}
SHORT_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre",
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre"
    ]
}
SHORT_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.short_four_four_centre_residue",
        "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.physical_four_four_centre_bound_mod_eleven"
    ]
}
SHORT_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.short_four_four_centre_residue",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourFourShortCentre.physical_four_four_centre_bound_mod_eleven"
]
SHORT_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/four-four-short-centre"
SHORT_PROJECT = "Actual196ZeroGapFourFourShortCentre"
SHORT_SUCCESS = "EXACT_ACCEPTED_FOUR_FOUR_SHORT_CENTRE_IMPORTS_READY"
SHORT_ACCEPTED_MODULES = CENTRE_PRODUCER_ALL_MODULES + [EVEN_CENTRE]
SHORT_ACCEPTED_KEYS = {**CENTRE_PRODUCER_ALL_KEYS, EVEN_CENTRE: EVEN_PRODUCER_KEYS[EVEN_CENTRE]}
SHORT_ACCEPTED_SOURCE_BLOBS = {**CENTRE_PRODUCER_ALL_SOURCE_BLOBS, EVEN_CENTRE: EVEN_PRODUCER_SOURCE_BLOBS[EVEN_CENTRE]}
SHORT_DEPENDENCY_DONORS = {module: ("even_centre" if module == EVEN_CENTRE else "original_centre") for module in SHORT_ACCEPTED_MODULES}
SHORT_RUNTIME_DONORS = {
    "original_centre": "serotine90-four-four-short-centre-original-centre-donor",
    "even_centre": "serotine90-four-four-short-centre-even-centre-donor"
}
SHORT_DONOR_ROWS = [
    {
        "tag": "original_centre",
        "id": 17816023528,
        "run_id": 51705591954,
        "run_attempt": 1,
        "name": "serotine90-state21-original-centre-evidence-51705591954-1",
        "source_commit": "c8d94ef4e4a9ccdc7a19b4e911f7cd067512c7f9",
        "base_commit": "29e580d4c12ccde97e2768b2987b37b7199e23f7",
        "zip_bytes": 112976218,
        "sha256": "8963d825d7841884783dbd6dba784e97d046a304fbbe51b06ee6ee17d2a39604",
        "binding_count": 1761,
        "binding_pin": {
            "bytes": 433894,
            "sha256": "f140848c5fd7f13ff575715699cfe1d00b322bb401d042eb61fcc901bb8522fe"
        },
        "report_pin": {
            "bytes": 808758,
            "sha256": "01c5103c101d74cdf7623b02f4b8bf12ecdc9b1a3f59117d0e24f1448cdffe55"
        },
        "acceptance_pin": {
            "bytes": 22616,
            "sha256": "7aebdf1e92786a685ce061cb61a4401791bc276df699bc941c94cf57bbfab7c5"
        },
        "ledger_pin": {
            "bytes": 3712,
            "sha256": "eb16e96a0c7a384473639c9887232f1e65a2d1325054fb510a2de34913bf1409"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": "afaecfac56e382a67d100466fd340d880ab021dd"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21OriginalCentre": "47a5db003d4870661c2cd7796a77ec44b7e3cc3eff05d08b11dee54c7f401f9a"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2
    },
    {
        "tag": "even_centre",
        "id": 17815106613,
        "run_id": 51701368527,
        "run_attempt": 1,
        "name": "serotine90-state21-even-centre-evidence-51701368527-1",
        "source_commit": "c5dd5973f9a6965898692a215ae364bd8146ad36",
        "base_commit": "15b6fff313427a4341008edfe5c130108895da47",
        "zip_bytes": 196912467,
        "sha256": "fd90b9f18805a314b7a7766cf140a8d8ec82932595843665805fe250f783a307",
        "binding_count": 2912,
        "binding_pin": {
            "bytes": 730152,
            "sha256": "76fdf9c4c8341f06a2699da2fa9d223c2bf57c50ae75a7d1a879639cb52d96b8"
        },
        "report_pin": {
            "bytes": 808870,
            "sha256": "a19ed72af8c286e4f0546da21bd10c023ba0fe46f7ca617e4057368cdcca5dd4"
        },
        "acceptance_pin": {
            "bytes": 23822,
            "sha256": "f767d1ef420f10dafaa09f40cb3e5d2ee3226e764e680a93177e6c8a5d59e236"
        },
        "ledger_pin": {
            "bytes": 3702,
            "sha256": "456a4979df7f6dc8f8e542404ad38bcd8a7f94402365f905bbc38acff723a8df"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": "75306eeac42b7d9a5d56099e008722fa9884cabf",
            "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": "580266315617fa67a0153ca01d7f2026b12fb07d"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre": "fda8391c2e95eb334b9efe775d18bc5f387d962a0636cb99c7fd7fb5573e604f",
            "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl": "13aa972b884fb16716ec25b5731bf59f704b1b9bdc059e9530f1bd9fb05d6db7"
        },
        "expected_fresh_modules": 2,
        "expected_fresh_replays": 2,
        "expected_audited_endpoints": 3
    }
]

EVEN_PRODUCER_INTAKE_SUCCESS = "EXACT_ACCEPTED_STATE21_EVEN_CENTRE_IMPORTS_READY"
EVEN_HISTORICAL_CACHE_METADATA = {
    "artifact_id": 17814920377,
    "artifact_name": "serotine90-state21-even-centre-evidence-51699665230-1",
    "artifact_zip_bytes": 98336804,
    "artifact_zip_sha256": "0e9adc97ce541197c57d99921e4223e3e812e57745b47fc0463e9de1ed666b34",
    "bindings": {
    "bytes": 343840,
    "sha256": "1edd8b3b256c56759be67286cb481ea51ff64e48476c98d00da647b0591202d0"
},
    "expected_first_replay_key": "fda8391c2e95eb334b9efe775d18bc5f387d962a0636cb99c7fd7fb5573e604f",
    "failed_control_partial_files": {
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapOriginalCentreControl.ilean": {
    "bytes": 14192,
    "sha256": "2373408202f2ad343a7b5273875aeca08d6167014de43d3344527309e8d47f45"
}
},
    "failed_control_products_installed": 0,
    "imported_endpoint_audit_pending": True,
    "kernel_replay_pending": True,
    "ledger_installed_from_failed_packet": False,
    "module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre",
    "official_acceptance": False,
    "original_report_status": "failed",
    "run_attempt": 1,
    "run_id": 51699665230,
    "source_commit": "5ad1f4bd4819136611e454c236e393ab7786c24b",
    "source_git_blob": "75306eeac42b7d9a5d56099e008722fa9884cabf",
    "verified_accepted_input_file_count": 232
}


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


PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column/restore_inputs.py": "647c223dcac4f222a6683413869385ec9a5ff7a8",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column/preflight.py": "c11a1a3207ee763879a2a3150649530d987fb04a",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column/check_result.py": "086bb8e5e60b60b970587a0dd3bf4ae7f3be62f3",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column/collect_evidence.py": "a5022e6befa564f4ce7411d42d9a7158babe8da5",
    "research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column/candidate-inputs.json": "659034a90ef1aef8ffc46426d338d08167b8001a",
    ".github/workflows/research-serotine90-state21-next-column.yml": "a7ced4f13bc993cc6f967bc73724c8275a81daed",
    "lean/registry.d/Actual196ZeroGapMarkerState21.json": "950443daef1a1e664dbd2f339633930226a310e6"
}

def require_producer_acceptance_pins():
    for name, value in (
            ("PRODUCER_COMMIT", PRODUCER_COMMIT),
            ("PRODUCER_BASE", PRODUCER_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("PRODUCER_RUN_ID", PRODUCER_RUN_ID),
            ("PRODUCER_RUN_ATTEMPT", PRODUCER_RUN_ATTEMPT),
            ("PRODUCER_ARTIFACT_ID", PRODUCER_ARTIFACT_ID),
            ("PRODUCER_ZIP_BYTES", PRODUCER_ZIP_BYTES),
            ("PRODUCER_BINDING_COUNT", PRODUCER_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(PRODUCER_ARTIFACT_NAME ==
            f"serotine90-state21-next-column-evidence-{PRODUCER_RUN_ID}-{PRODUCER_RUN_ATTEMPT}",
            "Unresolved or inconsistent original producer artifact name")
    require(isinstance(PRODUCER_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", PRODUCER_ZIP_SHA256),
            "Unresolved original producer ZIP digest")
    for name, pin in (
            ("PRODUCER_BINDING_PIN", PRODUCER_BINDING_PIN),
            ("PRODUCER_REPORT_PIN", PRODUCER_REPORT_PIN),
            ("PRODUCER_ACCEPTANCE_PIN", PRODUCER_ACCEPTANCE_PIN),
            ("PRODUCER_LEDGER_PIN", PRODUCER_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original accepted producer pin: " + name)
    require(set(PRODUCER_ACCEPTED_KEYS) == set(PRODUCER_MODULES),
            "Producer accepted-key coverage mismatch")
    for module, key in PRODUCER_ACCEPTED_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original accepted producer key: " + module)
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original producer control identity: " + name)


def read_original_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, PRODUCER_BINDING_PIN, "Original accepted State21 bindings")
    binding = parse_json(raw, "Original accepted State21 bindings")
    require(binding["source_commit"] == PRODUCER_COMMIT
            and str(binding["run_id"]) == str(PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == str(PRODUCER_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == PRODUCER_BINDING_COUNT,
            "Original State21 artifact provenance or completeness mismatch")
    names = CONTROLS + [
        LEDGER, PRODUCER_REPORT, PRODUCER_ACCEPTANCE, PRODUCER_INTAKE,
        INHERITED_LEDGER,
    ]
    names += list(PRODUCER_FIXED_FILES)
    names += [row["path"] for row in AUTHORITY_ROWS]
    names += ["original/" + row["tag"] + "/artifact-bindings.json"
              for row in TRANSPORT_ROWS]
    for module in [*PRIOR_MODULES, *PRODUCER_MODULES]:
        names += [source_path(module)] + build_paths(module)
    payload = {"artifact-bindings.json": raw}
    for name in sorted(set(names)):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original State21: " + name)
        payload[name] = data
    for name, pin in (
            (PRODUCER_REPORT, PRODUCER_REPORT_PIN),
            (PRODUCER_ACCEPTANCE, PRODUCER_ACCEPTANCE_PIN),
            (LEDGER, PRODUCER_LEDGER_PIN),
            (INHERITED_LEDGER, INHERITED_LEDGER_PIN)):
        check_pin(payload[name], pin, name)
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original State21 producer control changed: " + name)
    return payload, binding


def validate_producer(payload, parser):
    report = parse_json(payload[PRODUCER_REPORT], "Original State21 report")
    validate_report(report, PRODUCER_COMMIT)
    require(report["mode"] == "changed" and report["base"] == PRODUCER_BASE,
            "Original State21 selection base mismatch")
    require(report["requested_build_modules"] == sorted(PRODUCER_MODULES)
            and report["requested_audit_projects"] == [PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 4,
            "Original State21 must contain exactly two modules and four audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 2
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 2
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == PRODUCER_ACCEPTED_KEYS,
            "Original State21 did not establish two fresh SAME-object replays")
    audit = report["endpoint_audits"][PRODUCER_PROJECT]
    require(audit["requested"] == PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(PRODUCER_ENDPOINTS),
            "Original State21 four-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original State21 endpoint axiom")

    ledger = parse_json(payload[LEDGER], "Original accepted State21 ledger")
    inherited = parse_json(payload[INHERITED_LEDGER], "Inherited Neighbour ledger")
    require(all(module not in inherited for module in PRODUCER_MODULES),
            "An allegedly fresh State21 module was already accepted")
    expected_ledger = dict(inherited)
    expected_ledger.update(PRODUCER_ACCEPTED_KEYS)
    require(ledger == expected_ledger,
            "State21 changed inherited ledger entries or added other modules")
    require(all(module not in ledger for module in TARGET_MODULES),
            "A fresh structural target is already in the original ledger")
    for module in PRODUCER_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == PRODUCER_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == PRODUCER_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Accepted State21 source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == PRODUCER_ACCEPTED_KEYS[module] and ledger.get(module) == key,
                "Accepted State21 source/object/trace key mismatch: " + module)

    acceptance = parse_json(payload[PRODUCER_ACCEPTANCE], "Original State21 acceptance")
    require(acceptance["source_commit"] == PRODUCER_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == PRODUCER_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original complete State21 2/4 acceptance mismatch")
    intake = parse_json(payload[PRODUCER_INTAKE], "Original State21 intake")
    require(intake["status"] == "EXACT_ACCEPTED_STATE21_IMPORTS_READY"
            and intake["target_modules"] == PRODUCER_MODULES
            and intake["requested_new_audits"] == PRODUCER_ENDPOINTS
            and intake["target_ledger_entry_absent"] is True
            and intake["accepted_module_keys"] == PRIOR_KEYS
            and intake["dependency_donors"] == PRIOR_DONORS
            and intake["source_overwrites"] == 0
            and intake["ledger_entries_synthesized"] == 0
            and intake["compiler_invocations"] == 0
            and intake["lake_build_invocations"] == 0
            and intake["kernel_replay_invocations"] == 0,
            "Original State21 accepted-import intake scope mismatch")
    prior_products = {name for module in PRIOR_MODULES for name in build_paths(module)}
    require(len(prior_products) == 196
            and set(intake["installed_original_files"]) == prior_products | {LEDGER}
            and intake["validated_install_plan"] == intake["installed_original_files"],
            "Original State21 installed-file coverage mismatch")
    for name in prior_products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original unchanged input: " + name)
    # The intake precedes State21 replay. Its ledger is the retained Neighbour
    # ledger, not the later successful live State21 ledger.
    check_record(payload[INHERITED_LEDGER], intake["installed_original_files"][LEDGER],
                 "Original inherited ledger")
    check_record(payload[INHERITED_LEDGER], intake["live_ledger"],
                 "Original intake live ledger")
    require(intake["live_ledger"]["donor"] == "neighbour"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original State21 ledger authority mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(PRIOR_MODULES),
            "Original State21 dependency identity coverage mismatch")
    for module in PRIOR_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == PRIOR_SOURCE_BLOBS[module]
                and key == PRIOR_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source),
                    "accepted_key": key,
                    "unchanged_file_count": 8,
                }, "Original State21 changed accepted dependency: " + module)
        require(module not in ledger or ledger[module] == key,
                "Original live ledger conflicts with inherited authority: " + module)
    return report, acceptance, ledger


def validate_prior_authorities(payload):
    transports = {}
    for row in TRANSPORT_ROWS:
        tag = row["tag"]
        name = "original/" + tag + "/artifact-bindings.json"
        raw = payload[name]
        if "pin" in row:
            check_pin(raw, row["pin"], "Original " + tag + " binding")
        binding = parse_json(raw, "Original " + tag + " binding")
        require(binding["source_commit"] == row["commit"]
                and str(binding["run_id"]) == str(row["run_id"])
                and str(binding["run_attempt"]) == str(row["run_attempt"])
                and binding["missing"] == row["missing"]
                and len(binding["files"]) == row["count"],
                "Wrong original transport provenance: " + tag)
        transports[tag] = binding
    for module in PRIOR_MODULES:
        binding = transports[PRIOR_DONORS[module]]
        for name in [source_path(module), *build_paths(module)]:
            check_record(payload[name], binding["files"][name],
                         "Original transport " + module + ": " + name)
    seen = set()
    authority_map = {}
    for row in AUTHORITY_ROWS:
        name = row["path"]
        raw = payload[name]
        if "pin" in row:
            check_pin(raw, row["pin"], "Original accepted report " + name)
        check_record(raw, transports[row["tag"]]["files"][row["binding_path"]],
                     "Original authority transport: " + name)
        report = parse_json(raw, "Original accepted authority " + name)
        validate_report(report, row["commit"])
        for module in row["modules"]:
            require(module not in seen and module in PRIOR_KEYS,
                    "Duplicate or extra original authority: " + module)
            seen.add(module)
            require(report["source_modules_sha256"][module]
                    == sha(payload[source_path(module)])
                    and report["phases"]["kernel_replay"]["accepted_module_keys"].get(module)
                    == PRIOR_KEYS[module],
                    "Original authority does not accept the actual pair: " + module)
            authority_map[module] = name
    require(seen == set(PRIOR_MODULES) and len(seen) == 28,
            "Incomplete original acceptance authority coverage")
    authority_map[NEXT_COLUMN] = PRODUCER_REPORT
    return authority_map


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


def require_structure_acceptance_pins():
    for name, value in (
            ("STRUCTURE_COMMIT", STRUCTURE_COMMIT),
            ("STRUCTURE_BASE", STRUCTURE_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("STRUCTURE_RUN_ID", STRUCTURE_RUN_ID),
            ("STRUCTURE_RUN_ATTEMPT", STRUCTURE_RUN_ATTEMPT),
            ("STRUCTURE_ARTIFACT_ID", STRUCTURE_ARTIFACT_ID),
            ("STRUCTURE_ZIP_BYTES", STRUCTURE_ZIP_BYTES),
            ("STRUCTURE_BINDING_COUNT", STRUCTURE_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(STRUCTURE_ARTIFACT_NAME ==
            f"serotine90-state21-structure-evidence-{STRUCTURE_RUN_ID}-{STRUCTURE_RUN_ATTEMPT}",
            "Unresolved or inconsistent original producer artifact name")
    require(isinstance(STRUCTURE_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", STRUCTURE_ZIP_SHA256),
            "Unresolved original producer ZIP digest")
    for name, pin in (
            ("STRUCTURE_BINDING_PIN", STRUCTURE_BINDING_PIN),
            ("STRUCTURE_REPORT_PIN", STRUCTURE_REPORT_PIN),
            ("STRUCTURE_ACCEPTANCE_PIN", STRUCTURE_ACCEPTANCE_PIN),
            ("STRUCTURE_LEDGER_PIN", STRUCTURE_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original accepted producer pin: " + name)
    require(set(STRUCTURE_ACCEPTED_KEYS) == set(STRUCTURE_MODULES),
            "Producer accepted-key coverage mismatch")
    for module, key in STRUCTURE_ACCEPTED_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original accepted producer key: " + module)
    for name, blob in STRUCTURE_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original producer control identity: " + name)



def require_target_source_pin():
    require(len(TARGET_MODULES) == 1 and len(ENDPOINTS) == 2,
            "SourceAlternation must remain exactly one module and two audits")
    for module in TARGET_MODULES:
        blob = TARGET_BLOBS[module]
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed SourceAlternation source remains pending")


def module_input_path(module, relative):
    require(module in MODULES, "Unknown accepted import module")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected accepted module file path")
    return STATE21_PREFIX + relative if module == SOURCE_NEIGHBOURS else relative


def read_structure_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, STRUCTURE_BINDING_PIN, "Original accepted structural bindings")
    binding = parse_json(raw, "Original accepted structural bindings")
    require(binding["source_commit"] == STRUCTURE_COMMIT
            and str(binding["run_id"]) == str(STRUCTURE_RUN_ID)
            and str(binding["run_attempt"]) == str(STRUCTURE_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == STRUCTURE_BINDING_COUNT,
            "Original structural artifact provenance or completeness mismatch")
    prior_module_names = {
        name for module in PRIOR_MODULES for name in [source_path(module), *build_paths(module)]
    }
    state21_names = set(CONTROLS + [
        LEDGER, PRODUCER_REPORT, PRODUCER_ACCEPTANCE, PRODUCER_INTAKE, INHERITED_LEDGER,
    ])
    state21_names.update(PRODUCER_FIXED_FILES)
    state21_names.update(row["path"] for row in AUTHORITY_ROWS)
    state21_names.update("original/" + row["tag"] + "/artifact-bindings.json"
                         for row in TRANSPORT_ROWS)
    state21_names.update(prior_module_names)
    for module in PRODUCER_MODULES:
        state21_names.update([source_path(module), *build_paths(module)])
    state21_locations = {
        name: name if name in prior_module_names else STATE21_PREFIX + name
        for name in state21_names
    }
    names = set(CONTROLS + [
        LEDGER, STRUCTURE_REPORT, STRUCTURE_ACCEPTANCE, STRUCTURE_INTAKE,
        STATE21_PREFIX + "artifact-bindings.json",
    ])
    names.update(STRUCTURE_FIXED_FILES)
    names.update(state21_locations.values())
    for module in MODULES:
        names.update(module_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original structural packet: " + name)
        raw_payload[name] = data
    for name, pin in (
            (STRUCTURE_REPORT, STRUCTURE_REPORT_PIN),
            (STRUCTURE_ACCEPTANCE, STRUCTURE_ACCEPTANCE_PIN),
            (LEDGER, STRUCTURE_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "Original structural receipt " + name)
    for name, blob in STRUCTURE_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original structural producer control changed: " + name)

    state21_raw = raw_payload[STATE21_PREFIX + "artifact-bindings.json"]
    check_pin(state21_raw, PRODUCER_BINDING_PIN, "Retained original State21 bindings")
    state21_binding = parse_json(state21_raw, "Retained original State21 bindings")
    require(state21_binding["source_commit"] == PRODUCER_COMMIT
            and str(state21_binding["run_id"]) == str(PRODUCER_RUN_ID)
            and str(state21_binding["run_attempt"]) == str(PRODUCER_RUN_ATTEMPT)
            and state21_binding["missing"] == []
            and len(state21_binding["files"]) == PRODUCER_BINDING_COUNT,
            "Retained State21 transport provenance mismatch")
    state21_payload = {"artifact-bindings.json": state21_raw}
    for name, physical_name in state21_locations.items():
        data = raw_payload[physical_name]
        check_record(data, state21_binding["files"][name],
                     "Retained original State21 input: " + name)
        state21_payload[name] = data
    for name, pin in (
            (PRODUCER_REPORT, PRODUCER_REPORT_PIN),
            (PRODUCER_ACCEPTANCE, PRODUCER_ACCEPTANCE_PIN),
            (LEDGER, PRODUCER_LEDGER_PIN),
            (INHERITED_LEDGER, INHERITED_LEDGER_PIN)):
        check_pin(state21_payload[name], pin, "Retained original receipt " + name)
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(git_blob(state21_payload[name]) == blob,
                "Retained original State21 control changed: " + name)

    payload = {name: raw_payload[name] for name in CONTROLS + [
        LEDGER, STRUCTURE_REPORT, STRUCTURE_ACCEPTANCE, STRUCTURE_INTAKE,
    ]}
    payload["artifact-bindings.json"] = raw
    for module in MODULES:
        for name in [source_path(module), *build_paths(module)]:
            payload[name] = raw_payload[module_input_path(module, name)]
    for name in CONTROLS:
        require(payload[name] == state21_payload[name],
                "Structural producer changed an inherited control: " + name)
    for module in PRIOR_MODULES + [NEXT_COLUMN, SOURCE_NEIGHBOURS]:
        for name in [source_path(module), *build_paths(module)]:
            require(payload[name] == state21_payload[name],
                    "Structural transport changed an accepted input: " + name)
    return payload, state21_payload, binding, raw_payload


def structure_donor_metadata():
    return {
        "tag": "structure", "id": STRUCTURE_ARTIFACT_ID,
        "run_id": STRUCTURE_RUN_ID, "run_attempt": STRUCTURE_RUN_ATTEMPT,
        "name": STRUCTURE_ARTIFACT_NAME, "source_commit": STRUCTURE_COMMIT,
        "base_commit": STRUCTURE_BASE, "zip_bytes": STRUCTURE_ZIP_BYTES,
        "sha256": STRUCTURE_ZIP_SHA256, "binding_count": STRUCTURE_BINDING_COUNT,
        "binding_pin": {"bytes": STRUCTURE_BINDING_PIN[0], "sha256": STRUCTURE_BINDING_PIN[1]},
        "report_pin": {"bytes": STRUCTURE_REPORT_PIN[0], "sha256": STRUCTURE_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": STRUCTURE_ACCEPTANCE_PIN[0], "sha256": STRUCTURE_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": STRUCTURE_LEDGER_PIN[0], "sha256": STRUCTURE_LEDGER_PIN[1]},
        "source_git_blobs": STRUCTURE_SOURCE_BLOBS,
        "accepted_replay_keys": STRUCTURE_ACCEPTED_KEYS,
        "expected_fresh_modules": 2, "expected_fresh_replays": 2,
        "expected_audited_endpoints": 6,
    }


def state21_producer_metadata():
    return {
        "tag": "state21", "id": PRODUCER_ARTIFACT_ID,
        "run_id": PRODUCER_RUN_ID, "run_attempt": PRODUCER_RUN_ATTEMPT,
        "name": PRODUCER_ARTIFACT_NAME, "source_commit": PRODUCER_COMMIT,
        "base_commit": PRODUCER_BASE, "zip_bytes": PRODUCER_ZIP_BYTES,
        "sha256": PRODUCER_ZIP_SHA256, "binding_count": PRODUCER_BINDING_COUNT,
        "binding_pin": {"bytes": PRODUCER_BINDING_PIN[0], "sha256": PRODUCER_BINDING_PIN[1]},
        "report_pin": {"bytes": PRODUCER_REPORT_PIN[0], "sha256": PRODUCER_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": PRODUCER_ACCEPTANCE_PIN[0], "sha256": PRODUCER_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": PRODUCER_LEDGER_PIN[0], "sha256": PRODUCER_LEDGER_PIN[1]},
        "source_git_blobs": PRODUCER_SOURCE_BLOBS,
        "accepted_replay_keys": PRODUCER_ACCEPTED_KEYS,
        "expected_fresh_modules": 2, "expected_fresh_replays": 2,
        "expected_audited_endpoints": 4,
        "validated_fresh_modules": list(PRODUCER_MODULES),
        "validated_fresh_keys": dict(PRODUCER_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }


def validate_structure_producer(payload, state21_payload, parser):
    report = parse_json(payload[STRUCTURE_REPORT], "Original structural report")
    validate_report(report, STRUCTURE_COMMIT)
    require(report["mode"] == "changed" and report["base"] == STRUCTURE_BASE,
            "Original structural selection base mismatch")
    require(report["requested_build_modules"] == sorted(STRUCTURE_MODULES)
            and report["requested_audit_projects"] == [STRUCTURE_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 6,
            "Original structural producer must be exactly two modules and six audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 2
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 2
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == STRUCTURE_ACCEPTED_KEYS,
            "Original structural producer lacks two first SAME-object replays")
    audit = report["endpoint_audits"][STRUCTURE_PROJECT]
    require(audit["requested"] == STRUCTURE_ENDPOINTS
            and set(audit["observed_axioms"]) == set(STRUCTURE_ENDPOINTS),
            "Original structural six-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original structural endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original structural live ledger")
    state21_ledger = parse_json(state21_payload[LEDGER], "Original State21 predecessor ledger")
    require(all(module not in state21_ledger for module in STRUCTURE_MODULES)
            and ledger == {**state21_ledger, **STRUCTURE_ACCEPTED_KEYS},
            "Original structural ledger changed inherited keys or added extra modules")
    require(all(module not in ledger for module in TARGET_MODULES),
            "The new SourceAlternation target is already accepted")
    for module in STRUCTURE_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == STRUCTURE_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == STRUCTURE_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original structural source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == STRUCTURE_ACCEPTED_KEYS[module] and ledger.get(module) == key,
                "Original structural source/object/trace pair mismatch: " + module)
    acceptance = parse_json(payload[STRUCTURE_ACCEPTANCE], "Original structural acceptance")
    require(acceptance["source_commit"] == STRUCTURE_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == STRUCTURE_MODULES
            and acceptance["fresh_replay_keys"] == STRUCTURE_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == STRUCTURE_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 203,
            "Original complete structural 2/6 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in STRUCTURE_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 14 and acceptance["fresh_build_products"] == fresh_products,
            "Original accepted structural product bindings mismatch")
    intake = parse_json(payload[STRUCTURE_INTAKE], "Original structural intake")
    original_keys = {**PRIOR_KEYS, NEXT_COLUMN: PRODUCER_ACCEPTED_KEYS[NEXT_COLUMN]}
    original_modules = PRIOR_MODULES + [NEXT_COLUMN]
    require(intake["status"] == "EXACT_ACCEPTED_STATE21_STRUCTURE_IMPORTS_READY"
            and intake["carrier_commit"] == STRUCTURE_COMMIT
            and intake["target_modules"] == STRUCTURE_MODULES
            and intake["requested_new_audits"] == STRUCTURE_ENDPOINTS
            and intake["accepted_module_keys"] == original_keys
            and intake["dependency_donors"] == {module: "state21" for module in original_modules}
            and intake["provenance_only_modules"] == [SOURCE_NEIGHBOURS]
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original structural accepted-import intake scope mismatch")
    product_names = {name for module in original_modules for name in build_paths(module)}
    require(len(product_names) == 203
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original structural input product coverage mismatch")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original structural accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original structural preserved input fingerprint: " + name)
    check_record(state21_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original structural intake predecessor ledger")
    check_record(state21_payload[LEDGER], intake["live_ledger"],
                 "Original structural live intake ledger")
    require(intake["live_ledger"]["donor"] == "state21"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original structural live-ledger authority mismatch")
    require(intake["producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["producer"],
            "Original structural intake did not retain the full State21 2/4 authority")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(original_modules),
            "Original structural dependency identity coverage mismatch")
    for module in original_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == SOURCE_BLOBS[module]
                and key == original_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original structural producer changed an accepted input: " + module)
    for module, key in KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original structural ledger conflicts with accepted authority: " + module)
    return report, acceptance, ledger


def require_alternation_acceptance_pins():
    for name, value in (
            ("ALTERNATION_COMMIT", ALTERNATION_COMMIT),
            ("ALTERNATION_BASE", ALTERNATION_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("ALTERNATION_RUN_ID", ALTERNATION_RUN_ID),
            ("ALTERNATION_RUN_ATTEMPT", ALTERNATION_RUN_ATTEMPT),
            ("ALTERNATION_ARTIFACT_ID", ALTERNATION_ARTIFACT_ID),
            ("ALTERNATION_ZIP_BYTES", ALTERNATION_ZIP_BYTES),
            ("ALTERNATION_BINDING_COUNT", ALTERNATION_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(ALTERNATION_ARTIFACT_NAME ==
            f"serotine90-state21-source-alternation-evidence-{ALTERNATION_RUN_ID}-{ALTERNATION_RUN_ATTEMPT}",
            "Unresolved or inconsistent original producer artifact name")
    require(isinstance(ALTERNATION_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", ALTERNATION_ZIP_SHA256),
            "Unresolved original producer ZIP digest")
    for name, pin in (
            ("ALTERNATION_BINDING_PIN", ALTERNATION_BINDING_PIN),
            ("ALTERNATION_REPORT_PIN", ALTERNATION_REPORT_PIN),
            ("ALTERNATION_ACCEPTANCE_PIN", ALTERNATION_ACCEPTANCE_PIN),
            ("ALTERNATION_LEDGER_PIN", ALTERNATION_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original accepted producer pin: " + name)
    require(set(ALTERNATION_ACCEPTED_KEYS) == set(ALTERNATION_MODULES),
            "Producer accepted-key coverage mismatch")
    for module, key in ALTERNATION_ACCEPTED_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original accepted producer key: " + module)
    for name, blob in ALTERNATION_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original producer control identity: " + name)



def require_fresh_target_pins():
    require(len(FRESH_MODULES) == 2 and len(FRESH_AUDITS) == 3,
            "EvenCentre gate must contain exactly two modules and three audits")
    require(set(FRESH_BLOBS) == set(FRESH_IMPORTS) == set(FRESH_ENDPOINTS)
            == set(FRESH_MODULES), "Incomplete reviewed target metadata")
    for module, blob in FRESH_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed target source remains pending: " + module)


def fresh_input_path(module, relative):
    require(module in ACCEPTED_MODULES, "Unknown current accepted import module")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected current accepted module file path")
    return relative


def read_alternation_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, ALTERNATION_BINDING_PIN, "Original accepted SourceAlternation bindings")
    binding = parse_json(raw, "Original accepted SourceAlternation bindings")
    require(binding["source_commit"] == ALTERNATION_COMMIT
            and str(binding["run_id"]) == str(ALTERNATION_RUN_ID)
            and str(binding["run_attempt"]) == str(ALTERNATION_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == ALTERNATION_BINDING_COUNT,
            "Original SourceAlternation artifact provenance or completeness mismatch")
    names = set(CONTROLS + [
        LEDGER, ALTERNATION_REPORT, ALTERNATION_ACCEPTANCE, ALTERNATION_INTAKE,
    ])
    names.update(ALTERNATION_FIXED_FILES)
    for module in ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name],
                     "Original SourceAlternation packet: " + name)
        raw_payload[name] = data
    for name, pin in (
            (ALTERNATION_REPORT, ALTERNATION_REPORT_PIN),
            (ALTERNATION_ACCEPTANCE, ALTERNATION_ACCEPTANCE_PIN),
            (LEDGER, ALTERNATION_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "Original SourceAlternation receipt " + name)
    for name, blob in ALTERNATION_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original SourceAlternation producer control changed: " + name)

    structure_directory = safe_path(directory, STRUCTURE_PREFIX)
    structure_payload, state21_payload, structure_binding, structure_raw = (
        read_structure_packet(structure_directory))
    for name, data in structure_raw.items():
        physical_name = STRUCTURE_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "Retained original structural packet: " + physical_name)
        require(physical_name not in raw_payload,
                "Duplicate physical archive input: " + physical_name)
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == structure_payload[name],
                "SourceAlternation changed an inherited canonical control: " + name)
    for module in MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == structure_payload[name],
                    "SourceAlternation transport changed an accepted input: " + name)
    payload = {name: raw_payload[name] for name in names}
    payload["artifact-bindings.json"] = raw
    return payload, structure_payload, state21_payload, binding, raw_payload


def alternation_donor_metadata():
    return {
        "tag": "alternation", "id": ALTERNATION_ARTIFACT_ID,
        "run_id": ALTERNATION_RUN_ID, "run_attempt": ALTERNATION_RUN_ATTEMPT,
        "name": ALTERNATION_ARTIFACT_NAME, "source_commit": ALTERNATION_COMMIT,
        "base_commit": ALTERNATION_BASE, "zip_bytes": ALTERNATION_ZIP_BYTES,
        "sha256": ALTERNATION_ZIP_SHA256, "binding_count": ALTERNATION_BINDING_COUNT,
        "binding_pin": {"bytes": ALTERNATION_BINDING_PIN[0], "sha256": ALTERNATION_BINDING_PIN[1]},
        "report_pin": {"bytes": ALTERNATION_REPORT_PIN[0], "sha256": ALTERNATION_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": ALTERNATION_ACCEPTANCE_PIN[0], "sha256": ALTERNATION_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": ALTERNATION_LEDGER_PIN[0], "sha256": ALTERNATION_LEDGER_PIN[1]},
        "source_git_blobs": ALTERNATION_SOURCE_BLOBS,
        "accepted_replay_keys": ALTERNATION_ACCEPTED_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2,
    }


def structure_producer_metadata():
    return {
        **structure_donor_metadata(),
        "validated_fresh_modules": list(STRUCTURE_MODULES),
        "validated_fresh_keys": dict(STRUCTURE_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(STRUCTURE_ENDPOINTS),
        "official_acceptance": True,
    }


def validate_alternation_producer(payload, structure_payload, state21_payload, raw_payload, parser):
    report = parse_json(payload[ALTERNATION_REPORT], "Original SourceAlternation report")
    validate_report(report, ALTERNATION_COMMIT)
    require(report["mode"] == "changed" and report["base"] == ALTERNATION_BASE,
            "Original SourceAlternation selection base mismatch")
    require(report["requested_build_modules"] == sorted(ALTERNATION_MODULES)
            and report["requested_audit_projects"] == [ALTERNATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original SourceAlternation producer must contain one module and two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 1
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == ALTERNATION_ACCEPTED_KEYS,
            "Original SourceAlternation lacks its first SAME-object replay")
    audit = report["endpoint_audits"][ALTERNATION_PROJECT]
    require(audit["requested"] == ALTERNATION_ENDPOINTS
            and set(audit["observed_axioms"]) == set(ALTERNATION_ENDPOINTS),
            "Original SourceAlternation two-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original SourceAlternation endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original SourceAlternation live ledger")
    structure_ledger = parse_json(structure_payload[LEDGER], "Original structural predecessor ledger")
    require(all(module not in structure_ledger for module in ALTERNATION_MODULES)
            and ledger == {**structure_ledger, **ALTERNATION_ACCEPTED_KEYS},
            "Original SourceAlternation ledger changed inherited keys or added extra modules")
    require(all(module not in ledger for module in FRESH_MODULES),
            "A new EvenCentre target is already accepted")
    for module in ALTERNATION_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == ALTERNATION_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == ALTERNATION_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original SourceAlternation source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == ALTERNATION_ACCEPTED_KEYS[module] and ledger.get(module) == key,
                "Original SourceAlternation source/object/trace pair mismatch: " + module)

    acceptance = parse_json(payload[ALTERNATION_ACCEPTANCE], "Original SourceAlternation acceptance")
    require(acceptance["source_commit"] == ALTERNATION_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == ALTERNATION_MODULES
            and acceptance["fresh_replay_keys"] == ALTERNATION_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == ALTERNATION_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 224,
            "Original complete SourceAlternation 1/2 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in ALTERNATION_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original SourceAlternation product bindings mismatch")
    intake = parse_json(payload[ALTERNATION_INTAKE], "Original SourceAlternation intake")
    require(intake["status"] == SUCCESS
            and intake["carrier_commit"] == ALTERNATION_COMMIT
            and intake["target_modules"] == ALTERNATION_MODULES
            and intake["requested_new_audits"] == ALTERNATION_ENDPOINTS
            and intake["accepted_module_keys"] == KEYS
            and intake["dependency_donors"] == {module: "structure" for module in MODULES}
            and intake["provenance_only_modules"] == []
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original SourceAlternation accepted-import intake scope mismatch")
    product_names = {name for module in MODULES for name in build_paths(module)}
    require(len(product_names) == 224
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original SourceAlternation input product coverage mismatch")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original SourceAlternation accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original SourceAlternation preserved input fingerprint: " + name)
    check_record(structure_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original SourceAlternation intake predecessor ledger")
    check_record(structure_payload[LEDGER], intake["live_ledger"],
                 "Original SourceAlternation live intake ledger")
    require(intake["live_ledger"]["donor"] == "structure"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original SourceAlternation live-ledger authority mismatch")
    require(intake["producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original SourceAlternation did not retain structural 2/6 and State21 2/4 authorities")
    used_original_files = {
        name[len(STRUCTURE_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(STRUCTURE_PREFIX)
    }
    require(intake["used_original_files"] == used_original_files,
            "Original SourceAlternation consumed-file coverage mismatch")
    expected_paths = {
        module: {name: module_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original SourceAlternation nested input mapping mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(MODULES),
            "Original SourceAlternation dependency identity coverage mismatch")
    for module in MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == SOURCE_BLOBS[module]
                and key == KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original SourceAlternation changed an accepted input: " + module)
    for module, key in ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original SourceAlternation ledger conflicts with accepted authority: " + module)
    return report, acceptance, ledger


def require_exit_target_pins():
    require(len(EXIT_MODULES) == 1 and len(EXIT_AUDITS) == 2,
            "SourceExitLift must contain exactly one module and two audits")
    require(set(EXIT_BLOBS) == set(EXIT_IMPORTS) == set(EXIT_ENDPOINTS)
            == set(EXIT_MODULES), "Incomplete reviewed SourceExitLift metadata")
    for module, blob in EXIT_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed SourceExitLift source remains pending: " + module)


def require_lift_acceptance_pins():
    for name, value in (
            ("LIFT_COMMIT", LIFT_COMMIT),
            ("LIFT_BASE", LIFT_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("LIFT_RUN_ID", LIFT_RUN_ID),
            ("LIFT_RUN_ATTEMPT", LIFT_RUN_ATTEMPT),
            ("LIFT_ARTIFACT_ID", LIFT_ARTIFACT_ID),
            ("LIFT_ZIP_BYTES", LIFT_ZIP_BYTES),
            ("LIFT_BINDING_COUNT", LIFT_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(LIFT_ARTIFACT_NAME ==
            f"serotine90-state21-source-exit-lift-evidence-{LIFT_RUN_ID}-{LIFT_RUN_ATTEMPT}",
            "Unresolved or inconsistent original producer artifact name")
    require(isinstance(LIFT_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", LIFT_ZIP_SHA256),
            "Unresolved original producer ZIP digest")
    for name, pin in (
            ("LIFT_BINDING_PIN", LIFT_BINDING_PIN),
            ("LIFT_REPORT_PIN", LIFT_REPORT_PIN),
            ("LIFT_ACCEPTANCE_PIN", LIFT_ACCEPTANCE_PIN),
            ("LIFT_LEDGER_PIN", LIFT_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original accepted producer pin: " + name)
    require(set(LIFT_ACCEPTED_KEYS) == set(LIFT_MODULES),
            "Producer accepted-key coverage mismatch")
    for module, key in LIFT_ACCEPTED_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original accepted producer key: " + module)
    for name, blob in LIFT_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original producer control identity: " + name)
    require(set(LIFT_SOURCE_BLOBS) == set(LIFT_MODULES),
            "Actual SourceExitLift source coverage remains unresolved")
    for module, blob in LIFT_SOURCE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Actual accepted SourceExitLift source remains pending: " + module)


def require_centre_target_pins():
    require(len(CENTRE_MODULES) == 1 and len(CENTRE_AUDITS) == 2,
            "OriginalCentre must contain exactly one module and two audits")
    require(set(CENTRE_BLOBS) == set(CENTRE_IMPORTS) == set(CENTRE_ENDPOINTS)
            == set(CENTRE_MODULES), "Incomplete reviewed OriginalCentre metadata")
    for module, blob in CENTRE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed OriginalCentre source remains pending: " + module)


def centre_input_path(module, relative):
    require(module in CENTRE_ACCEPTED_MODULES, "Unknown OriginalCentre accepted import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected accepted module input path")
    return relative


def lift_donor_metadata():
    return {
        "tag": "source_exit", "id": LIFT_ARTIFACT_ID,
        "run_id": LIFT_RUN_ID, "run_attempt": LIFT_RUN_ATTEMPT,
        "name": LIFT_ARTIFACT_NAME, "source_commit": LIFT_COMMIT,
        "base_commit": LIFT_BASE, "zip_bytes": LIFT_ZIP_BYTES,
        "sha256": LIFT_ZIP_SHA256, "binding_count": LIFT_BINDING_COUNT,
        "binding_pin": {"bytes": LIFT_BINDING_PIN[0], "sha256": LIFT_BINDING_PIN[1]},
        "report_pin": {"bytes": LIFT_REPORT_PIN[0], "sha256": LIFT_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": LIFT_ACCEPTANCE_PIN[0], "sha256": LIFT_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": LIFT_LEDGER_PIN[0], "sha256": LIFT_LEDGER_PIN[1]},
        "source_git_blobs": LIFT_SOURCE_BLOBS,
        "accepted_replay_keys": LIFT_ACCEPTED_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2,
    }


def alternation_producer_metadata():
    return {
        **alternation_donor_metadata(),
        "validated_fresh_modules": list(ALTERNATION_MODULES),
        "validated_fresh_keys": dict(ALTERNATION_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(ALTERNATION_ENDPOINTS),
        "official_acceptance": True,
    }


def read_lift_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, LIFT_BINDING_PIN, "Original accepted SourceExitLift bindings")
    binding = parse_json(raw, "Original accepted SourceExitLift bindings")
    require(binding["source_commit"] == LIFT_COMMIT
            and str(binding["run_id"]) == str(LIFT_RUN_ID)
            and str(binding["run_attempt"]) == str(LIFT_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == LIFT_BINDING_COUNT,
            "Original SourceExitLift artifact provenance or completeness mismatch")
    names = set(CONTROLS + [
        LEDGER, LIFT_REPORT, LIFT_ACCEPTANCE, LIFT_INTAKE,
    ])
    names.update(LIFT_FIXED_FILES)
    for module in CENTRE_ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name],
                     "Original SourceExitLift packet: " + name)
        raw_payload[name] = data
    for name, pin in (
            (LIFT_REPORT, LIFT_REPORT_PIN),
            (LIFT_ACCEPTANCE, LIFT_ACCEPTANCE_PIN),
            (LEDGER, LIFT_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "Original SourceExitLift receipt " + name)
    for name, blob in LIFT_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original SourceExitLift producer control changed: " + name)

    alternation_directory = safe_path(directory, ALTERNATION_PREFIX)
    alternation_payload, structure_payload, state21_payload, alternation_binding, alternation_raw = (
        read_alternation_packet(alternation_directory))
    for name, data in alternation_raw.items():
        physical_name = ALTERNATION_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "Retained original SourceAlternation packet: " + physical_name)
        require(physical_name not in raw_payload,
                "Duplicate physical archive input: " + physical_name)
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == alternation_payload[name],
                "SourceExitLift changed an inherited canonical control: " + name)
    for module in ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == alternation_payload[name],
                    "SourceExitLift transport changed an accepted input: " + name)
    payload = {name: raw_payload[name] for name in names}
    payload["artifact-bindings.json"] = raw
    return payload, alternation_payload, structure_payload, state21_payload, binding, raw_payload


def validate_lift_producer(payload, alternation_payload, raw_payload, parser):
    report = parse_json(payload[LIFT_REPORT], "Original SourceExitLift report")
    validate_report(report, LIFT_COMMIT)
    require(report["mode"] == "changed" and report["base"] == LIFT_BASE,
            "Original SourceExitLift selection base mismatch")
    require(report["requested_build_modules"] == sorted(LIFT_MODULES)
            and report["requested_audit_projects"] == [LIFT_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original SourceExitLift producer must contain one module and two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 1
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == LIFT_ACCEPTED_KEYS,
            "Original SourceExitLift lacks its first SAME-object replay")
    audit = report["endpoint_audits"][LIFT_PROJECT]
    require(audit["requested"] == LIFT_ENDPOINTS
            and set(audit["observed_axioms"]) == set(LIFT_ENDPOINTS),
            "Original SourceExitLift two-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original SourceExitLift endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original SourceExitLift live ledger")
    alternation_ledger = parse_json(alternation_payload[LEDGER], "Original SourceAlternation predecessor ledger")
    require(all(module not in alternation_ledger for module in LIFT_MODULES)
            and ledger == {**alternation_ledger, **LIFT_ACCEPTED_KEYS},
            "Original SourceExitLift ledger changed inherited keys or added extra modules")
    require(all(module not in ledger for module in CENTRE_MODULES),
            "A new OriginalCentre target is already accepted")
    for module in LIFT_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == LIFT_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == LIFT_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original SourceExitLift source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == LIFT_ACCEPTED_KEYS[module] and ledger.get(module) == key,
                "Original SourceExitLift source/object/trace pair mismatch: " + module)

    acceptance = parse_json(payload[LIFT_ACCEPTANCE], "Original SourceExitLift acceptance")
    require(acceptance["source_commit"] == LIFT_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == LIFT_MODULES
            and acceptance["fresh_replay_keys"] == LIFT_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == LIFT_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 231,
            "Original complete SourceExitLift 1/2 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in LIFT_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original SourceExitLift product bindings mismatch")
    intake = parse_json(payload[LIFT_INTAKE], "Original SourceExitLift intake")
    require(intake["status"] == EXIT_SUCCESS
            and intake["carrier_commit"] == LIFT_COMMIT
            and intake["target_modules"] == LIFT_MODULES
            and intake["requested_new_audits"] == LIFT_ENDPOINTS
            and intake["accepted_module_keys"] == ACCEPTED_KEYS
            and intake["dependency_donors"] == {module: "alternation" for module in ACCEPTED_MODULES}
            and intake["provenance_only_modules"] == []
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original SourceExitLift accepted-import intake scope mismatch")
    product_names = {name for module in ACCEPTED_MODULES for name in build_paths(module)}
    require(len(product_names) == 231
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original SourceExitLift input product coverage mismatch")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original SourceExitLift accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original SourceExitLift preserved input fingerprint: " + name)
    check_record(alternation_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original SourceExitLift intake predecessor ledger")
    check_record(alternation_payload[LEDGER], intake["live_ledger"],
                 "Original SourceExitLift live intake ledger")
    require(intake["live_ledger"]["donor"] == "alternation"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original SourceExitLift live-ledger authority mismatch")
    require(intake["producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original SourceExitLift did not retain SourceAlternation 1/2, structural 2/6 and State21 2/4 authorities")
    used_original_files = {
        name[len(ALTERNATION_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(ALTERNATION_PREFIX)
    }
    require(intake["used_original_files"] == used_original_files,
            "Original SourceExitLift consumed-file coverage mismatch")
    expected_paths = {
        module: {name: fresh_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in ACCEPTED_MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original SourceExitLift nested input mapping mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(ACCEPTED_MODULES),
            "Original SourceExitLift dependency identity coverage mismatch")
    for module in ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == ACCEPTED_SOURCE_BLOBS[module]
                and key == ACCEPTED_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original SourceExitLift changed an accepted input: " + module)
    for module, key in CENTRE_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original SourceExitLift ledger conflicts with accepted authority: " + module)
    return report, acceptance, ledger


def centre_donor_metadata():
    return {
        "tag": "original_centre", "id": CENTRE_PRODUCER_ARTIFACT_ID,
        "run_id": CENTRE_PRODUCER_RUN_ID, "run_attempt": CENTRE_PRODUCER_RUN_ATTEMPT,
        "name": CENTRE_PRODUCER_ARTIFACT_NAME, "source_commit": CENTRE_PRODUCER_COMMIT,
        "base_commit": CENTRE_PRODUCER_BASE, "zip_bytes": CENTRE_PRODUCER_ZIP_BYTES,
        "sha256": CENTRE_PRODUCER_ZIP_SHA256, "binding_count": CENTRE_PRODUCER_BINDING_COUNT,
        "binding_pin": {"bytes": CENTRE_PRODUCER_BINDING_PIN[0], "sha256": CENTRE_PRODUCER_BINDING_PIN[1]},
        "report_pin": {"bytes": CENTRE_PRODUCER_REPORT_PIN[0], "sha256": CENTRE_PRODUCER_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": CENTRE_PRODUCER_ACCEPTANCE_PIN[0], "sha256": CENTRE_PRODUCER_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": CENTRE_PRODUCER_LEDGER_PIN[0], "sha256": CENTRE_PRODUCER_LEDGER_PIN[1]},
        "source_git_blobs": CENTRE_PRODUCER_SOURCE_BLOBS,
        "accepted_replay_keys": CENTRE_PRODUCER_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2,
    }


def even_donor_metadata():
    return {
        "tag": "even_centre", "id": EVEN_PRODUCER_ARTIFACT_ID,
        "run_id": EVEN_PRODUCER_RUN_ID, "run_attempt": EVEN_PRODUCER_RUN_ATTEMPT,
        "name": EVEN_PRODUCER_ARTIFACT_NAME, "source_commit": EVEN_PRODUCER_COMMIT,
        "base_commit": EVEN_PRODUCER_BASE, "zip_bytes": EVEN_PRODUCER_ZIP_BYTES,
        "sha256": EVEN_PRODUCER_ZIP_SHA256, "binding_count": EVEN_PRODUCER_BINDING_COUNT,
        "binding_pin": {"bytes": EVEN_PRODUCER_BINDING_PIN[0], "sha256": EVEN_PRODUCER_BINDING_PIN[1]},
        "report_pin": {"bytes": EVEN_PRODUCER_REPORT_PIN[0], "sha256": EVEN_PRODUCER_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": EVEN_PRODUCER_ACCEPTANCE_PIN[0], "sha256": EVEN_PRODUCER_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": EVEN_PRODUCER_LEDGER_PIN[0], "sha256": EVEN_PRODUCER_LEDGER_PIN[1]},
        "source_git_blobs": EVEN_PRODUCER_SOURCE_BLOBS,
        "accepted_replay_keys": EVEN_PRODUCER_KEYS,
        "expected_fresh_modules": 2, "expected_fresh_replays": 2,
        "expected_audited_endpoints": 3,
    }


def short_donor_metadata():
    return [centre_donor_metadata(), even_donor_metadata()]


def source_exit_producer_metadata():
    return {
        **lift_donor_metadata(), "official_acceptance": True,
        "validated_fresh_modules": list(LIFT_MODULES),
        "validated_fresh_keys": dict(LIFT_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(LIFT_ENDPOINTS),
    }


def centre_producer_metadata():
    return {
        **centre_donor_metadata(), "official_acceptance": True,
        "validated_fresh_modules": list(CENTRE_PRODUCER_MODULES),
        "validated_fresh_keys": dict(CENTRE_PRODUCER_KEYS),
        "validated_audited_endpoints": list(CENTRE_PRODUCER_AUDITS),
    }


def even_producer_metadata():
    return {
        **even_donor_metadata(), "official_acceptance": True,
        "validated_fresh_modules": list(EVEN_PRODUCER_MODULES),
        "validated_fresh_keys": dict(EVEN_PRODUCER_KEYS),
        "validated_audited_endpoints": list(EVEN_PRODUCER_AUDITS),
    }


def require_short_producer_pins():
    require_producer_acceptance_pins()
    require_structure_acceptance_pins()
    require_target_source_pin()
    require_alternation_acceptance_pins()
    require_exit_target_pins()
    require_lift_acceptance_pins()
    require_centre_target_pins()
    require(short_donor_metadata() == SHORT_DONOR_ROWS,
            "Original producer metadata differs from the pinned rows")
    for donor, modules, audits, fixed_files in (
            (centre_donor_metadata(), CENTRE_PRODUCER_MODULES,
             CENTRE_PRODUCER_AUDITS, CENTRE_PRODUCER_FIXED_FILES),
            (even_donor_metadata(), EVEN_PRODUCER_MODULES,
             EVEN_PRODUCER_AUDITS, EVEN_PRODUCER_FIXED_FILES)):
        for field in ("source_commit", "base_commit"):
            require(isinstance(donor[field], str)
                    and re.fullmatch(r"[0-9a-f]{40}", donor[field]) is not None,
                    "Unresolved original producer " + field)
        for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
            require(isinstance(donor[field], int) and donor[field] > 0,
                    "Unresolved original producer " + field)
        require(re.fullmatch(r"[0-9a-f]{64}", donor["sha256"]) is not None,
                "Unresolved original producer ZIP identity")
        for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
            pin = donor[field]
            require(isinstance(pin["bytes"], int) and pin["bytes"] > 0
                    and isinstance(pin["sha256"], str)
                    and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                    "Unresolved original producer receipt " + field)
        require(set(donor["source_git_blobs"]) == set(donor["accepted_replay_keys"]) == set(modules),
                "Original producer source/key coverage differs")
        require(all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{40}", v) is not None
                    for v in donor["source_git_blobs"].values())
                and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v) is not None
                        for v in donor["accepted_replay_keys"].values()),
                "Unresolved original source or accepted replay key")
        require(donor["expected_fresh_modules"] == donor["expected_fresh_replays"] == len(modules)
                and donor["expected_audited_endpoints"] == len(audits)
                and len(fixed_files) == 7
                and all(re.fullmatch(r"[0-9a-f]{40}", blob) is not None
                        for blob in fixed_files.values()),
                "Original producer scope or wrapper pins differ")
    require(len(CENTRE_PRODUCER_MODULES) == 1 and len(CENTRE_PRODUCER_AUDITS) == 2
            and len(EVEN_PRODUCER_MODULES) == 2 and len(EVEN_PRODUCER_AUDITS) == 3,
            "Only the successful OriginalCentre1/2 and EvenCentre2/3 producers are allowed")


def require_short_target_pins():
    require(len(SHORT_MODULES) == 1 and len(SHORT_AUDITS) == 2
            and set(SHORT_MODULES) == set(SHORT_BLOBS) == set(SHORT_IMPORTS) == set(SHORT_ENDPOINTS),
            "Wrong ShortCentre target scope")
    module = SHORT_MODULES[0]
    require(SHORT_IMPORTS[module] == [ORIGINAL_CENTRE, EVEN_CENTRE]
            and SHORT_ENDPOINTS[module] == SHORT_AUDITS
            and re.fullmatch(r"[0-9a-f]{40}", SHORT_BLOBS[module]) is not None,
            "ShortCentre source, imports or audits are unresolved")
    require(len(SHORT_ACCEPTED_MODULES) == len(set(SHORT_ACCEPTED_MODULES)) == 36
            and set(SHORT_ACCEPTED_MODULES) == set(SHORT_ACCEPTED_KEYS)
            == set(SHORT_ACCEPTED_SOURCE_BLOBS) == set(SHORT_DEPENDENCY_DONORS)
            and len(CENTRE_PRODUCER_ALL_MODULES) == 35
            and EVEN_CONTROL not in SHORT_ACCEPTED_MODULES
            and SHORT_DEPENDENCY_DONORS == {
                module: ("even_centre" if module == EVEN_CENTRE else "original_centre")
                for module in SHORT_ACCEPTED_MODULES},
            "Wrong exact 36-module accepted import closure")
    require(all(re.fullmatch(r"[0-9a-f]{64}", key) is not None
                for key in SHORT_ACCEPTED_KEYS.values())
            and all(re.fullmatch(r"[0-9a-f]{40}", blob) is not None
                    for blob in SHORT_ACCEPTED_SOURCE_BLOBS.values()),
            "Unresolved accepted input identity")


def short_input_path(module, relative):
    require(module in SHORT_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected ShortCentre original input path")
    return relative


def read_centre_producer_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, CENTRE_PRODUCER_BINDING_PIN, "Original accepted OriginalCentre bindings")
    binding = parse_json(raw, "Original accepted OriginalCentre bindings")
    require(binding["source_commit"] == CENTRE_PRODUCER_COMMIT
            and str(binding["run_id"]) == str(CENTRE_PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == str(CENTRE_PRODUCER_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == CENTRE_PRODUCER_BINDING_COUNT,
            "OriginalCentre success artifact provenance or completeness mismatch")
    names = set(CONTROLS + [LEDGER, CENTRE_PRODUCER_REPORT,
                           CENTRE_PRODUCER_ACCEPTANCE, CENTRE_PRODUCER_INTAKE])
    names.update(CENTRE_PRODUCER_FIXED_FILES)
    for module in CENTRE_PRODUCER_ALL_MODULES:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "OriginalCentre ROOT input " + name)
        raw_payload[name] = data
    for name, pin in ((CENTRE_PRODUCER_REPORT, CENTRE_PRODUCER_REPORT_PIN),
                      (CENTRE_PRODUCER_ACCEPTANCE, CENTRE_PRODUCER_ACCEPTANCE_PIN),
                      (LEDGER, CENTRE_PRODUCER_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "OriginalCentre success receipt " + name)
    for name, blob in CENTRE_PRODUCER_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "OriginalCentre successful wrapper differs: " + name)
    lift_payload, alternation_payload, structure_payload, state21_payload, lift_binding, lift_raw = (
        read_lift_packet(safe_path(directory, LIFT_PREFIX)))
    for name, data in lift_raw.items():
        physical_name = LIFT_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "OriginalCentre retained SourceExit authority " + physical_name)
        require(physical_name not in raw_payload, "Duplicate original physical member")
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == lift_payload[name],
                "OriginalCentre changed an inherited control: " + name)
    for module in CENTRE_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == lift_payload[name],
                    "OriginalCentre changed an accepted source/product: " + name)
    payload = {name: raw_payload[name] for name in names}
    payload["artifact-bindings.json"] = raw
    return (payload, lift_payload, alternation_payload, structure_payload,
            state21_payload, binding, raw_payload)


def read_even_producer_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, EVEN_PRODUCER_BINDING_PIN, "Original successful EvenCentre bindings")
    binding = parse_json(raw, "Original successful EvenCentre bindings")
    require(binding["source_commit"] == EVEN_PRODUCER_COMMIT
            and str(binding["run_id"]) == str(EVEN_PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == str(EVEN_PRODUCER_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == EVEN_PRODUCER_BINDING_COUNT,
            "EvenCentre success artifact provenance or completeness mismatch")
    names = set(CONTROLS + [LEDGER, EVEN_PRODUCER_REPORT,
                           EVEN_PRODUCER_ACCEPTANCE, EVEN_PRODUCER_INTAKE])
    names.update(EVEN_PRODUCER_FIXED_FILES)
    for module in [*ACCEPTED_MODULES, *EVEN_PRODUCER_MODULES]:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "EvenCentre successful ROOT input " + name)
        raw_payload[name] = data
    for name, pin in ((EVEN_PRODUCER_REPORT, EVEN_PRODUCER_REPORT_PIN),
                      (EVEN_PRODUCER_ACCEPTANCE, EVEN_PRODUCER_ACCEPTANCE_PIN),
                      (LEDGER, EVEN_PRODUCER_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "EvenCentre success receipt " + name)
    for name, blob in EVEN_PRODUCER_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "EvenCentre successful wrapper differs: " + name)
    alternation_payload, structure_payload, state21_payload, alternation_binding, alternation_raw = (
        read_alternation_packet(safe_path(directory, ALTERNATION_PREFIX)))
    for name, data in alternation_raw.items():
        physical_name = ALTERNATION_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "EvenCentre retained accepted authority " + physical_name)
        require(physical_name not in raw_payload, "Duplicate original physical member")
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == alternation_payload[name],
                "EvenCentre changed an inherited control: " + name)
    for module in ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == alternation_payload[name],
                    "EvenCentre changed an accepted source/product: " + name)
    payload = {name: raw_payload[name] for name in names}
    payload["artifact-bindings.json"] = raw
    return payload, alternation_payload, alternation_raw, binding, raw_payload


def validate_centre_producer(payload, lift_payload, raw_payload, parser):
    report = parse_json(payload[CENTRE_PRODUCER_REPORT], "OriginalCentre report")
    validate_report(report, CENTRE_PRODUCER_COMMIT)
    require(report["mode"] == "changed" and report["base"] == CENTRE_PRODUCER_BASE,
            "OriginalCentre selection base mismatch")
    require(report["requested_build_modules"] == sorted(CENTRE_PRODUCER_MODULES)
            and report["requested_audit_projects"] == [CENTRE_PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "OriginalCentre producer must contain one module and two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 1
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == CENTRE_PRODUCER_KEYS,
            "OriginalCentre lacks its first SAME-object replay")
    audit = report["endpoint_audits"][CENTRE_PRODUCER_PROJECT]
    require(audit["requested"] == CENTRE_PRODUCER_AUDITS
            and set(audit["observed_axioms"]) == set(CENTRE_PRODUCER_AUDITS),
            "OriginalCentre two-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected OriginalCentre endpoint axiom")
    ledger = parse_json(payload[LEDGER], "OriginalCentre live ledger")
    lift_ledger = parse_json(lift_payload[LEDGER], "Original SourceExitLift predecessor ledger")
    require(all(module not in lift_ledger for module in CENTRE_PRODUCER_MODULES)
            and ledger == {**lift_ledger, **CENTRE_PRODUCER_KEYS},
            "OriginalCentre ledger changed inherited keys or added extra modules")
    require(all(module not in ledger for module in SHORT_MODULES),
            "A new ShortCentre target is already accepted")
    for module in CENTRE_PRODUCER_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == CENTRE_PRODUCER_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == CENTRE_PRODUCER_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "OriginalCentre source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == CENTRE_PRODUCER_KEYS[module] and ledger.get(module) == key,
                "OriginalCentre source/object/trace pair mismatch: " + module)

    acceptance = parse_json(payload[CENTRE_PRODUCER_ACCEPTANCE], "OriginalCentre acceptance")
    require(acceptance["source_commit"] == CENTRE_PRODUCER_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == CENTRE_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == CENTRE_PRODUCER_KEYS
            and acceptance["audited_endpoints"] == CENTRE_PRODUCER_AUDITS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 238,
            "Original complete OriginalCentre 1/2 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in CENTRE_PRODUCER_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "OriginalCentre product bindings mismatch")
    intake = parse_json(payload[CENTRE_PRODUCER_INTAKE], "OriginalCentre intake")
    require(intake["status"] == CENTRE_SUCCESS
            and intake["carrier_commit"] == CENTRE_PRODUCER_COMMIT
            and intake["target_modules"] == CENTRE_PRODUCER_MODULES
            and intake["requested_new_audits"] == CENTRE_PRODUCER_AUDITS
            and intake["accepted_module_keys"] == CENTRE_ACCEPTED_KEYS
            and intake["dependency_donors"] == {module: "source_exit" for module in CENTRE_ACCEPTED_MODULES}
            and intake["provenance_only_modules"] == []
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "OriginalCentre accepted-import intake scope mismatch")
    product_names = {name for module in CENTRE_ACCEPTED_MODULES for name in build_paths(module)}
    require(len(product_names) == 238
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "OriginalCentre input product coverage mismatch")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "OriginalCentre accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "OriginalCentre preserved input fingerprint: " + name)
    check_record(lift_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "OriginalCentre intake predecessor ledger")
    check_record(lift_payload[LEDGER], intake["live_ledger"],
                 "OriginalCentre live intake ledger")
    require(intake["live_ledger"]["donor"] == "source_exit"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "OriginalCentre live-ledger authority mismatch")
    require(intake["producer"] == source_exit_producer_metadata()
            and acceptance["original_source_exit_producer"] == intake["producer"]
            and intake["alternation_producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["alternation_producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "OriginalCentre did not retain SourceExitLift 1/2, structural 2/6 and State21 2/4 authorities")
    used_original_files = {
        name[len(LIFT_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(LIFT_PREFIX)
    }
    require(intake["used_original_files"] == used_original_files,
            "OriginalCentre consumed-file coverage mismatch")
    expected_paths = {
        module: {name: centre_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in CENTRE_ACCEPTED_MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "OriginalCentre nested input mapping mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(CENTRE_ACCEPTED_MODULES),
            "OriginalCentre dependency identity coverage mismatch")
    for module in CENTRE_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == CENTRE_ACCEPTED_SOURCE_BLOBS[module]
                and key == CENTRE_ACCEPTED_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "OriginalCentre changed an accepted input: " + module)
    for module, key in SHORT_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "OriginalCentre ledger conflicts with accepted authority: " + module)
    return report, acceptance, ledger


def validate_even_producer(payload, alternation_payload, raw_payload, parser):
    report = parse_json(payload[EVEN_PRODUCER_REPORT], "Original EvenCentre report")
    validate_report(report, EVEN_PRODUCER_COMMIT)
    require(report["mode"] == "changed" and report["base"] == EVEN_PRODUCER_BASE,
            "Original EvenCentre selection base mismatch")
    require(report["requested_build_modules"] == sorted(EVEN_PRODUCER_MODULES)
            and report["requested_audit_projects"] == [EVEN_PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 3,
            "Original EvenCentre producer must contain two modules and three audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 2
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 2
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == EVEN_PRODUCER_KEYS,
            "Original EvenCentre lacks its first SAME-object replay")
    audit = report["endpoint_audits"][EVEN_PRODUCER_PROJECT]
    require(audit["requested"] == EVEN_PRODUCER_AUDITS
            and set(audit["observed_axioms"]) == set(EVEN_PRODUCER_AUDITS),
            "Original EvenCentre three-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original EvenCentre endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original EvenCentre live ledger")
    alternation_ledger = parse_json(alternation_payload[LEDGER], "Original SourceAlternation predecessor ledger")
    require(all(module not in alternation_ledger for module in EVEN_PRODUCER_MODULES)
            and ledger == {**alternation_ledger, **EVEN_PRODUCER_KEYS},
            "Original EvenCentre ledger changed inherited keys or added extra modules")
    require(all(module not in ledger for module in SHORT_MODULES),
            "A new ShortCentre target is already accepted")
    for module in EVEN_PRODUCER_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == EVEN_PRODUCER_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == EVEN_PRODUCER_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original EvenCentre source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == EVEN_PRODUCER_KEYS[module] and ledger.get(module) == key,
                "Original EvenCentre source/object/trace pair mismatch: " + module)

    acceptance = parse_json(payload[EVEN_PRODUCER_ACCEPTANCE], "Original EvenCentre acceptance")
    require(acceptance["source_commit"] == EVEN_PRODUCER_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == EVEN_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == EVEN_PRODUCER_KEYS
            and acceptance["audited_endpoints"] == EVEN_PRODUCER_AUDITS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 231,
            "Original complete EvenCentre 2/3 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in EVEN_PRODUCER_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 14 and acceptance["fresh_build_products"] == fresh_products,
            "Original EvenCentre product bindings mismatch")
    intake = parse_json(payload[EVEN_PRODUCER_INTAKE], "Original EvenCentre intake")
    require(intake["status"] == EVEN_PRODUCER_INTAKE_SUCCESS
            and intake["carrier_commit"] == EVEN_PRODUCER_COMMIT
            and intake["target_modules"] == EVEN_PRODUCER_MODULES
            and intake["requested_new_audits"] == EVEN_PRODUCER_AUDITS
            and intake["accepted_module_keys"] == ACCEPTED_KEYS
            and intake["dependency_donors"] == {module: "alternation" for module in ACCEPTED_MODULES}
            and intake["provenance_only_modules"] == []
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original EvenCentre accepted-import intake scope mismatch")
    product_names = {name for module in ACCEPTED_MODULES for name in build_paths(module)}
    require(len(product_names) == 231
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original EvenCentre input product coverage mismatch")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original EvenCentre accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original EvenCentre preserved input fingerprint: " + name)
    check_record(alternation_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original EvenCentre intake predecessor ledger")
    check_record(alternation_payload[LEDGER], intake["live_ledger"],
                 "Original EvenCentre live intake ledger")
    require(intake["live_ledger"]["donor"] == "alternation"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original EvenCentre live-ledger authority mismatch")
    require(intake["producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original EvenCentre did not retain SourceAlternation 1/2, structural 2/6 and State21 2/4 authorities")
    used_original_files = {
        name[len(ALTERNATION_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(ALTERNATION_PREFIX)
    }
    require(intake["used_original_files"] == used_original_files,
            "Original EvenCentre consumed-file coverage mismatch")
    expected_paths = {
        module: {name: fresh_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in ACCEPTED_MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original EvenCentre nested input mapping mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(ACCEPTED_MODULES),
            "Original EvenCentre dependency identity coverage mismatch")
    for module in ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == ACCEPTED_SOURCE_BLOBS[module]
                and key == ACCEPTED_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original EvenCentre changed an accepted input: " + module)
    require(acceptance["original_pending_even_centre_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["reused_previously_unaccepted_even_centre_product_count"] == 7
            and acceptance["even_centre_first_official_replay_key"] == EVEN_PRODUCER_KEYS[EVEN_CENTRE]
            and acceptance["original_compiled_even_centre"] == EVEN_HISTORICAL_CACHE_METADATA,
            "Successful EvenCentre acceptance lost the original compiled-cache identity")
    pending = intake["pending_even_centre"]
    require({name: value for name, value in pending.items() if name != "used_files"}
            == EVEN_HISTORICAL_CACHE_METADATA
            and pending["official_acceptance"] is False
            and pending["original_report_status"] != "passed"
            and pending["ledger_installed_from_failed_packet"] is False
            and pending["failed_control_products_installed"] == 0
            and pending["verified_accepted_input_file_count"] == 232,
            "Historical failed cache must remain distinct from successful acceptance")
    pending_names = set(build_paths(EVEN_CENTRE))
    require(set(intake["pending_even_centre_files"]) == pending_names
            == set(intake["pending_even_centre_fingerprints"])
            and len(pending_names) == 7
            and pending_names.isdisjoint(intake["installed_original_files"])
            and set(intake["target_products_absent"]) == set(build_paths(EVEN_CONTROL)),
            "Original EvenCentre pending-cache or fresh-Control scope mismatch")
    for name in pending_names:
        check_record(payload[name], intake["pending_even_centre_files"][name],
                     "Successful original EvenCentre cached product " + name)
        check_record(payload[name], intake["pending_even_centre_fingerprints"][name],
                     "Successful original EvenCentre cache fingerprint " + name)
        require(intake["pending_even_centre_files"][name] == pending["used_files"][name],
                "Historical cached EvenCentre bytes differ from success: " + name)
    check_record(payload[source_path(EVEN_CENTRE)], pending["used_files"][source_path(EVEN_CENTRE)],
                 "Original cached EvenCentre source")
    require(pending["expected_first_replay_key"] == EVEN_PRODUCER_KEYS[EVEN_CENTRE]
            and EVEN_CENTRE not in alternation_ledger,
            "Original EvenCentre first successful replay identity mismatch")
    for module, key in SHORT_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original EvenCentre ledger conflicts with accepted authority: " + module)
    return report, acceptance, ledger


def main():
    require(len(sys.argv) == 4,
            "Usage: restore_inputs.py ORIGINAL_CENTRE_DONOR EVEN_CENTRE_DONOR RECEIPT")
    centre_arg, even_arg, receipt = map(Path, sys.argv[1:])
    directories = {}
    for tag, argument in (("original_centre", centre_arg), ("even_centre", even_arg)):
        require(not argument.is_symlink(), "Donor directory is a symlink: " + tag)
        directory = argument.resolve(strict=True)
        require(directory.is_dir(), "Extracted original artifact directory required: " + tag)
        directories[tag] = directory
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == SHORT_PACKET,
            "Wrong ShortCentre checkpoint packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-four-four-short-centre-input-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0,
        "ledger_entries_synthesized": 0,
        "compiler_invocations": 0,
        "lake_build_invocations": 0,
        "kernel_replay_invocations": 0,
        "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_short_producer_pins()
        require_short_target_pins()
        keys = dict(SHORT_ACCEPTED_KEYS)
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["registry_key"] == SHORT_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + SHORT_PROJECT + ".json"
                and manifest["workflow_path"] == ".github/workflows/research-serotine90-four-four-short-centre.yml"
                and manifest["accepted_dependencies"] == keys
                and manifest["dependency_donors"] == SHORT_DEPENDENCY_DONORS,
                "Candidate must bind exactly the 36 accepted imports")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        require(manifest["donors"] == short_donor_metadata(),
                "Candidate differs from the two successful original producers")
        targets = manifest["targets"]
        require(isinstance(targets, list)
                and [target["module"] for target in targets] == SHORT_MODULES,
                "Exactly the one reviewed ShortCentre module is required")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == SHORT_BLOBS[module]
                    and target["imports"] == SHORT_IMPORTS[module]
                    and target["endpoints"] == SHORT_ENDPOINTS[module],
                    "Target metadata differs from reviewed source: " + module)
        require(manifest["endpoints"] == SHORT_AUDITS, "Ordered two-endpoint list mismatch")
        for name, expected in (
                ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
                ("expected_audited_endpoints", 2),
                ("expected_imported_project_modules", 36)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        state["target_modules"] = list(SHORT_MODULES)
        state["requested_new_audits"] = list(SHORT_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)

        (centre_payload, lift_payload, alternation_payload, structure_payload,
         state21_payload, centre_binding, centre_raw) = (
            read_centre_producer_packet(directories["original_centre"]))
        even_payload, even_alternation_payload, even_alternation_raw, even_binding, even_raw = (
            read_even_producer_packet(directories["even_centre"]))
        for name in CONTROLS:
            require(regular_bytes(root, name) == centre_payload[name] == even_payload[name],
                    "Checkout or original producer changed a canonical control: " + name)
            if name in CONTROL_PINS:
                require(sha(centre_payload[name]) == CONTROL_PINS[name],
                        "Protected canonical control hash mismatch: " + name)
        require(centre_payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Original toolchain mismatch")
        for module in ACCEPTED_MODULES:
            for name in [source_path(module), *build_paths(module)]:
                require(centre_payload[name] == even_payload[name],
                        "The two successful producers disagree on a shared accepted input: " + name)
        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None,
                "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        state21_report, state21_acceptance, state21_ledger = validate_producer(state21_payload, parser)
        prior_authorities = validate_prior_authorities(state21_payload)
        structure_report, structure_acceptance, structure_ledger = validate_structure_producer(
            structure_payload, state21_payload, parser)
        lift_raw = {
            name[len(LIFT_PREFIX):]: data
            for name, data in centre_raw.items() if name.startswith(LIFT_PREFIX)
        }
        alternation_raw = {
            name[len(ALTERNATION_PREFIX):]: data
            for name, data in lift_raw.items() if name.startswith(ALTERNATION_PREFIX)
        }
        require(even_alternation_raw == alternation_raw
                and even_alternation_payload == alternation_payload,
                "The successful producer copies disagree on the complete original SourceAlternation authority")
        alternation_report, alternation_acceptance, alternation_ledger = validate_alternation_producer(
            alternation_payload, structure_payload, state21_payload, alternation_raw, parser)
        lift_report, lift_acceptance, lift_ledger = validate_lift_producer(
            lift_payload, alternation_payload, lift_raw, parser)
        centre_report, centre_acceptance, original_ledger = validate_centre_producer(
            centre_payload, lift_payload, centre_raw, parser)
        even_report, even_acceptance, provenance_even_ledger = validate_even_producer(
            even_payload, even_alternation_payload, even_raw, parser)
        require(EVEN_CENTRE not in original_ledger
                and EVEN_CENTRE in provenance_even_ledger
                and provenance_even_ledger[EVEN_CENTRE] == SHORT_ACCEPTED_KEYS[EVEN_CENTRE]
                and all(module not in original_ledger for module in SHORT_MODULES)
                and all(module not in provenance_even_ledger for module in SHORT_MODULES),
                "Live-ledger freshness or independent accepted EvenCentre authority mismatch")

        authority_paths = {
            module: LIFT_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STATE21_PREFIX + name
            for module, name in prior_authorities.items()
        }
        authority_paths[SOURCE_NEIGHBOURS] = (
            LIFT_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STATE21_PREFIX + PRODUCER_REPORT)
        authority_paths.update({
            module: LIFT_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STRUCTURE_REPORT
            for module in STRUCTURE_MODULES
        })
        authority_paths.update({
            module: LIFT_PREFIX + ALTERNATION_PREFIX + ALTERNATION_REPORT
            for module in ALTERNATION_MODULES
        })
        authority_paths.update({module: LIFT_PREFIX + LIFT_REPORT for module in LIFT_MODULES})
        authority_paths.update({module: CENTRE_PRODUCER_REPORT for module in CENTRE_PRODUCER_MODULES})
        require(set(authority_paths) == set(CENTRE_PRODUCER_ALL_MODULES)
                and all(name in centre_raw for name in authority_paths.values()),
                "Incomplete OriginalCentre35 physical accepted-authority coverage")
        authorities = {
            module: {"donor": "original_centre", "path": name}
            for module, name in authority_paths.items()
        }
        authorities[EVEN_CENTRE] = {"donor": "even_centre", "path": EVEN_PRODUCER_REPORT}
        require(set(authorities) == set(SHORT_ACCEPTED_MODULES),
                "Incomplete exact36 accepted-authority coverage")
        payload = dict(centre_payload)
        for name in [source_path(EVEN_CENTRE), *build_paths(EVEN_CENTRE)]:
            require(name not in payload, "Unexpected overlapping extra EvenCentre input")
            payload[name] = even_payload[name]
        require(payload[LEDGER] == centre_payload[LEDGER],
                "The original live ledger must never be merged or replaced")

        protected = {name: payload[name] for name in CONTROLS}
        protected[SHORT_PACKET + "/candidate-inputs.json"] = manifest_raw
        protected[SHORT_PACKET + "/" + Path(__file__).name] = Path(__file__).read_bytes()
        source_imports = {}
        for module in SHORT_ACCEPTED_MODULES:
            name = source_path(module)
            require(regular_bytes(root, name) == payload[name]
                    and git_blob(payload[name]) == SHORT_ACCEPTED_SOURCE_BLOBS[module],
                    "Checkout differs from an original accepted source: " + module)
            protected[name] = payload[name]
            source_imports[module] = parser.imports(payload[name].decode())
        for target in targets:
            module = target["module"]
            name = source_path(module)
            data = regular_bytes(root, name)
            require(git_blob(data) == SHORT_BLOBS[module]
                    and parser.imports(data.decode()) == SHORT_IMPORTS[module],
                    "Reviewed target source or import mismatch: " + module)
            audit_names = re.findall(
                r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                data.decode(), re.MULTILINE)
            qualified = [name if name.startswith(module + ".") else module + "." + name
                         for name in audit_names]
            require(qualified == SHORT_ENDPOINTS[module],
                    "Reviewed target audit declarations mismatch: " + module)
            protected[name] = data
            source_imports[module] = SHORT_IMPORTS[module]
            checkpoint_name = target["source_checkpoint_path"]
            require(regular_bytes(root, checkpoint_name) == data,
                    "Target source checkpoint differs: " + module)
            protected[checkpoint_name] = data
        closure, pending = set(), list(SHORT_MODULES)
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            require(module in source_imports, "Missing accepted import: " + module)
            closure.add(module)
            pending += [m for m in source_imports[module] if m.startswith("P196.")]
        require(closure == set(SHORT_ACCEPTED_MODULES) | set(SHORT_MODULES),
                "ShortCentre imports differ from the minimal 36-module closure")

        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "ShortCentre registry")
        require(list(registry) == [SHORT_PROJECT], "Wrong fresh registry owner")
        entry = registry[SHORT_PROJECT]
        require(entry["roots"] == SHORT_MODULES and entry["modules"] == SHORT_MODULES
                and entry["endpoints"] == SHORT_AUDITS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in SHORT_MODULES
                    for endpoint in SHORT_ENDPOINTS[module]},
                "Fresh registry must contain exactly one root and two audits")
        protected[registry_name] = registry_raw
        protected[manifest["workflow_path"]] = regular_bytes(root, manifest["workflow_path"])
        require(set(manifest["ownership_files"]) == set(manifest["ownership_file_blobs"])
                and len(manifest["ownership_file_blobs"]) == 30,
                "Original ownership coverage mismatch")
        for name, blob in manifest["ownership_file_blobs"].items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original ownership file changed: " + name)
            protected[name] = data
        instruction_names = {"AGENTS.md"}
        for name in protected:
            parent = Path(name).parent
            for ancestor in (parent, *parent.parents):
                instruction_names.add((ancestor / "AGENTS.md").as_posix())
        for name in sorted(instruction_names):
            if safe_path(root, name).exists():
                protected[name] = regular_bytes(root, name)

        target_outputs = [name for module in SHORT_MODULES for name in build_paths(module)]
        require(len(target_outputs) == 7 and len(set(target_outputs)) == 7,
                "Wrong fresh target product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(),
                    "Fresh target product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            before_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in before_ledger for module in SHORT_MODULES),
                    "A fresh target already has a live ledger entry")
        install = {name: payload[name] for module in SHORT_ACCEPTED_MODULES for name in build_paths(module)}
        require(len(install) == 252,
                "Exactly the 36 accepted dependency product sets must be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 253, "Unexpected accepted installation scope")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)

        state["accepted_module_keys"] = keys
        state["dependency_donors"] = dict(SHORT_DEPENDENCY_DONORS)
        state["acceptance_authorities"] = authorities
        state["provenance_only_acceptance_authorities"] = {
            EVEN_CONTROL: {"donor": "even_centre", "path": EVEN_PRODUCER_REPORT},
        }
        state["producer"] = centre_producer_metadata()
        state["even_producer"] = even_producer_metadata()
        state["source_exit_producer"] = source_exit_producer_metadata()
        state["alternation_producer"] = alternation_producer_metadata()
        state["structure_producer"] = structure_producer_metadata()
        state["state21_producer"] = state21_producer_metadata()
        state["download_integrity_scope"] = (
            "ZIP expectations are provenance; this script verifies original extracted bytes. "
            "The workflow downloads the two specified immutable successful artifacts.")
        state["used_original_files"] = {
            "original_centre": {name: record(data) for name, data in centre_raw.items()},
            "even_centre": {name: record(data) for name, data in even_raw.items()},
        }
        state["dependency_original_files"] = {
            module: {
                "donor": SHORT_DEPENDENCY_DONORS[module],
                "files": {
                    name: short_input_path(module, name)
                    for name in [source_path(module), *build_paths(module)]
                },
            }
            for module in SHORT_ACCEPTED_MODULES
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "original_centre", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["provenance_even_ledger"] = {
            "donor": "even_centre", "path": LEDGER,
            **record(even_payload[LEDGER]), "installed": False,
        }
        state["independently_accepted_even_absent_from_live_ledger"] = True
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = [EVEN_CONTROL]
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Restored original live ledger")
        require(after_ledger == original_ledger
                and EVEN_CENTRE not in after_ledger
                and all(module not in after_ledger for module in SHORT_MODULES),
                "Original ledger changed, merged or includes a fresh target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in SHORT_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 252,
                "Wrong original-product fingerprint coverage")
        state["status"] = SHORT_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": SHORT_SUCCESS, "receipt": str(receipt),
            "target_modules": SHORT_MODULES,
            "accepted_dependency_modules": len(SHORT_ACCEPTED_MODULES),
            "installed_build_products": 252,
            "installed_original_files": len(install),
            "live_ledger_donor": "original_centre",
            "even_success_ledger_installed": False,
            "validated_producer_modules": {"original_centre": 1, "even_centre": 2},
            "validated_producer_audits": {"original_centre": 2, "even_centre": 3},
            "provenance_only_modules": [EVEN_CONTROL],
            "compiler_invocations": 0,
            "lake_build_invocations": 0,
            "kernel_replay_invocations": 0,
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
