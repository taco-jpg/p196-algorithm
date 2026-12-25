#!/usr/bin/env python3
"""Restore41 accepted imports for one guarded SourceCentre module and three audits.

Usage: restore_inputs.py CENTRE_EXIT_DONOR ENTRANCE_DONOR GROWTH_DONOR RECEIPT

Validate the complete original CentreExit1/3, Entrance1/2 and Growth2/3 producers.
Future acceptance identities remain explicitly pending. Preserve the genuine
CentreExit ledger; never union independent branch ledgers or synthesize keys.
Install only287 original products plus that ledger, with no old native work.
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





SEVEN_EIGHT = "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight"
SEVEN_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight"
SEVEN_PROJECT = "Actual196ZeroGapFourMarkerNextSevenEight"
SEVEN_SUCCESS = "EXACT_ACCEPTED_FOUR_MARKER_NEXT_SEVEN_EIGHT_IMPORTS_READY"
SEVEN_MODULES = [SEVEN_EIGHT]
SEVEN_BLOBS = {SEVEN_EIGHT: "e7a7648e07e6e864ac50ecd7aa5174eb8fd8cb1d"}
SEVEN_IMPORTS = {
    SEVEN_EIGHT: ["P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"],
}
SEVEN_ENDPOINTS = {SEVEN_EIGHT: [
    SEVEN_EIGHT + ".four_marker_next_seven_eight_support",
    SEVEN_EIGHT + ".physical_four_marker_next_seven_eight",
]}
SEVEN_AUDITS = [endpoint for module in SEVEN_MODULES for endpoint in SEVEN_ENDPOINTS[module]]
SEVEN_ACCEPTED_MODULES = list(PRIOR_MODULES)
SEVEN_ACCEPTED_KEYS = dict(PRIOR_KEYS)
SEVEN_ACCEPTED_SOURCE_BLOBS = dict(PRIOR_SOURCE_BLOBS)
SEVEN_PROVENANCE_ONLY_MODULES = [
    module for module in ACCEPTED_MODULES if module not in SEVEN_ACCEPTED_MODULES
]



# Accepted SevenEight producer. Earlier target-scope globals stay unchanged.
SEVEN_REPORT = "serotine90-four-marker-next-seven-eight-verification.json"
SEVEN_ACCEPTANCE = "serotine90-four-marker-next-seven-eight-acceptance.json"
SEVEN_INTAKE = "serotine90-four-marker-next-seven-eight-intake.json"
SEVEN_COMMIT = "5b5021902d0d66f16cc10e1fcdb9a464b611c805"
SEVEN_BASE = "853acc10950299500bd816b118e132b8f4a9f2b5"
SEVEN_RUN_ID = 51706234408
SEVEN_RUN_ATTEMPT = 1
SEVEN_ARTIFACT_ID = 17816764950
SEVEN_ARTIFACT_NAME = "serotine90-four-marker-next-seven-eight-evidence-51706234408-1"
SEVEN_ZIP_BYTES = 96848200
SEVEN_ZIP_SHA256 = "9776fff2a6a7ae88fc7d40a67291cde9d3a1c8d2bd3f475d4e3ec6a2278b902d"
SEVEN_BINDING_COUNT = 1402
SEVEN_BINDING_PIN = (331875, "d03803b2f17918452ccc65546e73690a3f35ddd388edc30eae32c9479d36fc7d")
SEVEN_REPORT_PIN = (808844, "40af98d2614afe7275c759d7526181711cc3c7e06470498e15aeef156330b0b5")
SEVEN_ACCEPTANCE_PIN = (19221, "c291b65ccad4fa30142da8dad5798b62fa170b7c708f50ff9d6771adc69ea923")
SEVEN_LEDGER_PIN = (3570, "1cd6e6b2f9f5e4eb8a7640dde1c52421276b183a48beec2606bc122c31b92ba3")
SEVEN_REPLAY_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "785e7a56cea62acf9dd34e86d920b3ca234a6765b75126ee2e1a7d9c043c7d3f"
}
SEVEN_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/restore_inputs.py": "051ea1f856ed5b1cc4b20347b4e82e65c78f0fed",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/preflight.py": "134490c11b5d35f81d9787020e0a8f33ab05328c",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/check_result.py": "67eb928bb6cf526759b9bf379b90b5781ef5aee0",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/collect_evidence.py": "7ef76597bb7b50c47ccd039b53f2d4b7e64b14a6",
    ".github/workflows/research-serotine90-four-marker-next-seven-eight.yml": "1eeb213c3aa5903604f9b67db2ec97b3f2a29d8b",
    "lean/registry.d/Actual196ZeroGapFourMarkerNextSevenEight.json": "4547fa251325fee254893909a521935726cf09b3",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-next-seven-eight/candidate-inputs.json": "52694393cfcd53446ae9701ffd9104c5c3cb6c2f"
}
ALTERNATION_PREFIX = "original/alternation/"

NEAREST_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre"
NEAREST_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre"
NEAREST_PROJECT = "Actual196ZeroGapFourMarkerNearestCentre"
NEAREST_SUCCESS = "EXACT_ACCEPTED_FOUR_MARKER_NEAREST_CENTRE_IMPORTS_READY"
NEAREST_MODULES = [NEAREST_CENTRE]
NEAREST_BLOBS = {NEAREST_CENTRE: "f11afef218eccdb0213dacfede7bc9963398e47e"}
NEAREST_IMPORTS = {NEAREST_CENTRE: [SEVEN_EIGHT, SOURCE_ALTERNATION]}
NEAREST_ENDPOINTS = {NEAREST_CENTRE: [NEAREST_CENTRE + ".physical_four_marker_centre_bound"]}
NEAREST_AUDITS = [endpoint for module in NEAREST_MODULES for endpoint in NEAREST_ENDPOINTS[module]]
NEAREST_ACCEPTED_MODULES = ACCEPTED_MODULES + SEVEN_MODULES
NEAREST_ACCEPTED_KEYS = {**ACCEPTED_KEYS, **SEVEN_REPLAY_KEYS}
NEAREST_ACCEPTED_SOURCE_BLOBS = {**ACCEPTED_SOURCE_BLOBS, **SEVEN_BLOBS}


# New selected scope. All predecessor target globals remain unchanged.
NEXT_NINE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine"
NEXT_NINE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine"
NEXT_NINE_PROJECT = "Actual196ZeroGapSevenEightNextNine"
NEXT_NINE_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_NEXT_NINE_IMPORTS_READY"
NEXT_NINE_MODULES = [NEXT_NINE]
NEXT_NINE_BLOBS = {NEXT_NINE: "8597daf757136e093cf55c521ca057d76989a5db"}
NEXT_NINE_IMPORTS = {NEXT_NINE: [SEVEN_EIGHT]}
NEXT_NINE_ENDPOINTS = {NEXT_NINE: [
    NEXT_NINE + ".physical_seven_eight_next_nine_transfer",
    NEXT_NINE + ".physical_four_marker_seven_eight_next_nine",
]}
NEXT_NINE_AUDITS = [
    endpoint for module in NEXT_NINE_MODULES for endpoint in NEXT_NINE_ENDPOINTS[module]
]
NEXT_NINE_ACCEPTED_MODULES = SEVEN_ACCEPTED_MODULES + SEVEN_MODULES
NEXT_NINE_ACCEPTED_KEYS = {**SEVEN_ACCEPTED_KEYS, **SEVEN_REPLAY_KEYS}
NEXT_NINE_ACCEPTED_SOURCE_BLOBS = {**SEVEN_ACCEPTED_SOURCE_BLOBS, **SEVEN_BLOBS}
NEXT_NINE_PROVENANCE_ONLY_MODULES = list(SEVEN_PROVENANCE_ONLY_MODULES)


# The original accepted NextNine producer stays separate from the fresh strip.
NEXT_NINE_REPORT = "serotine90-seven-eight-next-nine-verification.json"
NEXT_NINE_ACCEPTANCE = "serotine90-seven-eight-next-nine-acceptance.json"
NEXT_NINE_INTAKE = "serotine90-seven-eight-next-nine-intake.json"
NEXT_NINE_COMMIT = "0d3bcd0ba926ac224ed2d887d60f3df343695b31"
NEXT_NINE_BASE = "7504cef634ee4cd5afb9e8821d9bfba93622df85"
NEXT_NINE_RUN_ID = 51720836753
NEXT_NINE_RUN_ATTEMPT = 1
NEXT_NINE_ARTIFACT_ID = 17823511126
NEXT_NINE_ARTIFACT_NAME = "serotine90-seven-eight-next-nine-evidence-51720836753-1"
NEXT_NINE_ZIP_BYTES = 109425513
NEXT_NINE_ZIP_SHA256 = "155020424d493cfc842a6829f6ba1843df843071fcabc5e7d7a72d47095059da"
NEXT_NINE_BINDING_COUNT = 1673
NEXT_NINE_BINDING_PIN = [405487,"9786b81a9b2bb198dd701c6909a6d3eac10ab5cd4ffd24a5f1292f38d63237dc"]
NEXT_NINE_REPORT_PIN = [809885,"c63bc8b0eb41c86da27cbeaf1b0b64083e21671ef206b9ced17d9de12251be86"]
NEXT_NINE_ACCEPTANCE_PIN = [21430,"7a926db88fa50b25f83613f8f911ae90a694f6f1314bb2db1147a20942d699b6"]
NEXT_NINE_LEDGER_PIN = [3700,"10a3e13b02107a166959128fd8bf4bc309a88d2a6fb5b7e0f3a1f3a671a30109"]
NEXT_NINE_REPLAY_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "2407ee30d84bfd0fe5e417a83d216b27b21d9556cfaabae741d01d278389b303"
}
NEXT_NINE_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine/restore_inputs.py": "9432ed95b100aa6fe397a3dd419f19fc8a7c0060",
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine/preflight.py": "48e55e91f4470b45c469ef1651e83ed8ab782b3f",
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine/check_result.py": "6552af49ba41a6a13f1dc12b0b84aec4a20163a4",
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine/collect_evidence.py": "3c421354f6dfe82a1defa1eddd704a2e871d1d57",
    "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-next-nine/candidate-inputs.json": "ede37ce8db41d0c3232c7315c2565935a99c767c",
    ".github/workflows/research-serotine90-seven-eight-next-nine.yml": "81976191d92999d4e1a57cab2291fa4618ab51bf",
    "lean/registry.d/Actual196ZeroGapSevenEightNextNine.json": "fdb839a06bf1bc1e15e407de2fe900442f3e84b0"
}
SEVEN_PREFIX = "original/seven/"

SEVEN_EIGHT_NINE_STRIP = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip"
STRIP_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-strip"
STRIP_PROJECT = "Actual196ZeroGapSevenEightNineStrip"
STRIP_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_NINE_STRIP_IMPORTS_READY"
STRIP_MODULES = [SEVEN_EIGHT_NINE_STRIP]
STRIP_BLOBS = {SEVEN_EIGHT_NINE_STRIP: None}
STRIP_IMPORTS = {SEVEN_EIGHT_NINE_STRIP: [NEXT_NINE]}
STRIP_ENDPOINTS = {SEVEN_EIGHT_NINE_STRIP: [
    SEVEN_EIGHT_NINE_STRIP + ".physical_seven_eight_nine_strip",
    SEVEN_EIGHT_NINE_STRIP + ".physical_four_marker_seven_eight_nine_strip",
]}
STRIP_AUDITS = [endpoint for module in STRIP_MODULES for endpoint in STRIP_ENDPOINTS[module]]
STRIP_ACCEPTED_MODULES = NEXT_NINE_ACCEPTED_MODULES + NEXT_NINE_MODULES
STRIP_ACCEPTED_KEYS = {**NEXT_NINE_ACCEPTED_KEYS, **NEXT_NINE_REPLAY_KEYS}
STRIP_ACCEPTED_SOURCE_BLOBS = {**NEXT_NINE_ACCEPTED_SOURCE_BLOBS, **NEXT_NINE_BLOBS}
STRIP_PROVENANCE_ONLY_MODULES = list(NEXT_NINE_PROVENANCE_ONLY_MODULES)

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


def require_seven_target_pins():
    require(len(SEVEN_MODULES) == 1 and len(SEVEN_AUDITS) == 2,
            "SevenEight must contain exactly one module and two audits")
    require(set(SEVEN_BLOBS) == set(SEVEN_IMPORTS) == set(SEVEN_ENDPOINTS)
            == set(SEVEN_MODULES), "Incomplete reviewed SevenEight metadata")
    require(len(SEVEN_ACCEPTED_MODULES) == 28
            and set(SEVEN_ACCEPTED_KEYS) == set(SEVEN_ACCEPTED_SOURCE_BLOBS)
            == set(SEVEN_ACCEPTED_MODULES)
            and len(SEVEN_PROVENANCE_ONLY_MODULES) == 5
            and set(SEVEN_ACCEPTED_MODULES).isdisjoint(SEVEN_PROVENANCE_ONLY_MODULES)
            and set(SEVEN_ACCEPTED_MODULES) | set(SEVEN_PROVENANCE_ONLY_MODULES)
            == set(ACCEPTED_MODULES), "Wrong selected versus provenance-only module scope")
    for module, blob in SEVEN_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed SevenEight source remains pending: " + module)


def seven_input_path(module, relative):
    require(module in SEVEN_ACCEPTED_MODULES, "Unknown SevenEight accepted import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected accepted module input path")
    return relative


def require_seven_acceptance_pins():
    for name, value in (
            ("SEVEN_COMMIT", SEVEN_COMMIT),
            ("SEVEN_BASE", SEVEN_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("SEVEN_RUN_ID", SEVEN_RUN_ID),
            ("SEVEN_RUN_ATTEMPT", SEVEN_RUN_ATTEMPT),
            ("SEVEN_ARTIFACT_ID", SEVEN_ARTIFACT_ID),
            ("SEVEN_ZIP_BYTES", SEVEN_ZIP_BYTES),
            ("SEVEN_BINDING_COUNT", SEVEN_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(SEVEN_ARTIFACT_NAME ==
            f"serotine90-four-marker-next-seven-eight-evidence-{SEVEN_RUN_ID}-{SEVEN_RUN_ATTEMPT}",
            "Unresolved or inconsistent original producer artifact name")
    require(isinstance(SEVEN_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", SEVEN_ZIP_SHA256),
            "Unresolved original producer ZIP digest")
    for name, pin in (
            ("SEVEN_BINDING_PIN", SEVEN_BINDING_PIN),
            ("SEVEN_REPORT_PIN", SEVEN_REPORT_PIN),
            ("SEVEN_ACCEPTANCE_PIN", SEVEN_ACCEPTANCE_PIN),
            ("SEVEN_LEDGER_PIN", SEVEN_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original accepted producer pin: " + name)
    require(set(SEVEN_REPLAY_KEYS) == set(SEVEN_MODULES),
            "Producer accepted-key coverage mismatch")
    for module, key in SEVEN_REPLAY_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original accepted producer key: " + module)
    for name, blob in SEVEN_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original producer control identity: " + name)



def seven_donor_metadata():
    return {
        "tag": "seven", "id": SEVEN_ARTIFACT_ID,
        "run_id": SEVEN_RUN_ID, "run_attempt": SEVEN_RUN_ATTEMPT,
        "name": SEVEN_ARTIFACT_NAME, "source_commit": SEVEN_COMMIT,
        "base_commit": SEVEN_BASE, "zip_bytes": SEVEN_ZIP_BYTES,
        "sha256": SEVEN_ZIP_SHA256, "binding_count": SEVEN_BINDING_COUNT,
        "binding_pin": {"bytes": SEVEN_BINDING_PIN[0], "sha256": SEVEN_BINDING_PIN[1]},
        "report_pin": {"bytes": SEVEN_REPORT_PIN[0], "sha256": SEVEN_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": SEVEN_ACCEPTANCE_PIN[0], "sha256": SEVEN_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": SEVEN_LEDGER_PIN[0], "sha256": SEVEN_LEDGER_PIN[1]},
        "source_git_blobs": SEVEN_BLOBS,
        "accepted_replay_keys": SEVEN_REPLAY_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2,
    }



def require_nearest_target_pins():
    require(len(NEAREST_MODULES) == 1 and len(NEAREST_AUDITS) == 1,
            "NearestCentre requires one module and one endpoint")
    require(set(NEAREST_BLOBS) == set(NEAREST_IMPORTS) == set(NEAREST_ENDPOINTS)
            == set(NEAREST_MODULES), "Incomplete reviewed NearestCentre metadata")
    require(len(NEAREST_ACCEPTED_MODULES) == 34
            and len(set(NEAREST_ACCEPTED_MODULES)) == 34
            and set(NEAREST_ACCEPTED_KEYS) == set(NEAREST_ACCEPTED_SOURCE_BLOBS)
            == set(NEAREST_ACCEPTED_MODULES),
            "NearestCentre must restore exactly 34 accepted imports")
    require(NEAREST_IMPORTS[NEAREST_CENTRE] == [SEVEN_EIGHT, SOURCE_ALTERNATION],
            "NearestCentre import order changed")
    for module, blob in NEAREST_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed NearestCentre source remains pending: " + module)


def nearest_input_path(module, relative):
    require(module in NEAREST_ACCEPTED_MODULES, "Unknown NearestCentre accepted import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected NearestCentre original input path")
    return relative if module in SEVEN_MODULES else ALTERNATION_PREFIX + relative


def alternation_producer_metadata():
    return {
        **alternation_donor_metadata(),
        "validated_fresh_modules": list(ALTERNATION_MODULES),
        "validated_fresh_keys": dict(ALTERNATION_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(ALTERNATION_ENDPOINTS),
        "official_acceptance": True,
    }


def read_seven_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, SEVEN_BINDING_PIN, "Original accepted SevenEight bindings")
    binding = parse_json(raw, "Original accepted SevenEight bindings")
    require(binding["source_commit"] == SEVEN_COMMIT
            and str(binding["run_id"]) == str(SEVEN_RUN_ID)
            and str(binding["run_attempt"]) == str(SEVEN_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == SEVEN_BINDING_COUNT,
            "Original SevenEight artifact provenance or completeness mismatch")
    names = set(CONTROLS + [LEDGER, SEVEN_REPORT, SEVEN_ACCEPTANCE, SEVEN_INTAKE])
    names.update(SEVEN_FIXED_FILES)
    # Only these 29 modules have products at the SevenEight artifact root.
    # The other five SourceAlternation modules are retained nested inputs.
    for module in SEVEN_ACCEPTED_MODULES + SEVEN_MODULES:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original SevenEight packet: " + name)
        raw_payload[name] = data
    for name, pin in (
            (SEVEN_REPORT, SEVEN_REPORT_PIN),
            (SEVEN_ACCEPTANCE, SEVEN_ACCEPTANCE_PIN),
            (LEDGER, SEVEN_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "Original SevenEight receipt " + name)
    for name, blob in SEVEN_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original SevenEight producer control changed: " + name)
    alternation_payload, structure_payload, state21_payload, _, alternation_raw = (
        read_alternation_packet(safe_path(directory, ALTERNATION_PREFIX)))
    for name, data in alternation_raw.items():
        physical_name = ALTERNATION_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "Retained original SourceAlternation packet: " + physical_name)
        require(physical_name not in raw_payload,
                "Duplicate physical original archive input: " + physical_name)
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == alternation_payload[name],
                "SevenEight changed an inherited canonical control: " + name)
    for module in SEVEN_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == alternation_payload[name],
                    "SevenEight changed an accepted original input: " + name)
    payload = {name: raw_payload[name] for name in names}
    payload["artifact-bindings.json"] = raw
    for module in ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            payload[name] = alternation_payload[name]
    require(all(name in raw_payload for module in NEAREST_ACCEPTED_MODULES
                for name in [nearest_input_path(module, relative)
                             for relative in [source_path(module), *build_paths(module)]]),
            "Incomplete physical NearestCentre input mapping")
    return payload, alternation_payload, structure_payload, state21_payload, binding, raw_payload


def validate_seven_producer(payload, alternation_payload, raw_payload, parser):
    report = parse_json(payload[SEVEN_REPORT], "Original SevenEight report")
    validate_report(report, SEVEN_COMMIT)
    require(report["mode"] == "changed" and report["base"] == SEVEN_BASE,
            "Original SevenEight selection base mismatch")
    require(report["requested_build_modules"] == sorted(SEVEN_MODULES)
            and report["requested_audit_projects"] == [SEVEN_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original SevenEight must contain one module and two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == 0
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == SEVEN_REPLAY_KEYS,
            "Original SevenEight lacks its first SAME-object replay")
    audit = report["endpoint_audits"][SEVEN_PROJECT]
    require(audit["requested"] == SEVEN_AUDITS
            and set(audit["observed_axioms"]) == set(SEVEN_AUDITS),
            "Original SevenEight two-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original SevenEight endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original SevenEight live ledger")
    predecessor_ledger = parse_json(alternation_payload[LEDGER], "Original SourceAlternation ledger")
    require(all(module not in predecessor_ledger for module in SEVEN_MODULES)
            and ledger == {**predecessor_ledger, **SEVEN_REPLAY_KEYS},
            "Original SevenEight ledger changed inherited entries or added other modules")
    require(all(module not in ledger for module in NEAREST_MODULES),
            "A NearestCentre target is already accepted")
    for module in SEVEN_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == SEVEN_BLOBS[module]
                and parser.imports(source.decode()) == SEVEN_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original SevenEight source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == SEVEN_REPLAY_KEYS[module] and ledger.get(module) == key,
                "Original SevenEight source/object/trace mismatch: " + module)
    acceptance = parse_json(payload[SEVEN_ACCEPTANCE], "Original SevenEight acceptance")
    require(acceptance["source_commit"] == SEVEN_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == SEVEN_MODULES
            and acceptance["fresh_replay_keys"] == SEVEN_REPLAY_KEYS
            and acceptance["audited_endpoints"] == SEVEN_AUDITS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 196
            and acceptance["provenance_only_modules"] == SEVEN_PROVENANCE_ONLY_MODULES,
            "Original complete SevenEight 1/2 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in SEVEN_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original SevenEight product bindings mismatch")
    intake = parse_json(payload[SEVEN_INTAKE], "Original SevenEight intake")
    require(intake["status"] == SEVEN_SUCCESS
            and intake["carrier_commit"] == SEVEN_COMMIT
            and intake["target_modules"] == SEVEN_MODULES
            and intake["requested_new_audits"] == SEVEN_AUDITS
            and intake["accepted_module_keys"] == SEVEN_ACCEPTED_KEYS
            and intake["dependency_donors"] == {m: "alternation" for m in SEVEN_ACCEPTED_MODULES}
            and intake["provenance_only_modules"] == SEVEN_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original SevenEight accepted-input intake scope mismatch")
    products = {name for module in SEVEN_ACCEPTED_MODULES for name in build_paths(module)}
    require(len(products) == 196
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original SevenEight accepted input coverage mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original SevenEight accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original SevenEight preserved input fingerprint: " + name)
    check_record(alternation_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original SevenEight intake predecessor ledger")
    check_record(alternation_payload[LEDGER], intake["live_ledger"],
                 "Original SevenEight live intake ledger")
    require(intake["live_ledger"]["donor"] == "alternation"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original SevenEight live-ledger authority mismatch")
    require(intake["producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original SevenEight did not retain the complete predecessor authority chain")
    originals = {
        name[len(ALTERNATION_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(ALTERNATION_PREFIX)
    }
    require(intake["used_original_files"] == originals,
            "Original SevenEight consumed-file coverage mismatch")
    expected_paths = {
        module: {name: seven_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in SEVEN_ACCEPTED_MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original SevenEight dependency location mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(SEVEN_ACCEPTED_MODULES),
            "Original SevenEight preserved dependency coverage mismatch")
    for module in SEVEN_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == SEVEN_ACCEPTED_SOURCE_BLOBS[module]
                and key == SEVEN_ACCEPTED_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original SevenEight changed an accepted input: " + module)
    for module, key in NEAREST_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Current producer ledger conflicts with original acceptance: " + module)
    return report, acceptance, ledger


def require_next_nine_target_pins():
    require(len(NEXT_NINE_MODULES) == 1 and len(NEXT_NINE_AUDITS) == 2,
            "SevenEightNextNine requires one module and two endpoints")
    require(set(NEXT_NINE_BLOBS) == set(NEXT_NINE_IMPORTS) == set(NEXT_NINE_ENDPOINTS)
            == set(NEXT_NINE_MODULES), "Incomplete reviewed SevenEightNextNine metadata")
    require(len(NEXT_NINE_ACCEPTED_MODULES) == 29
            and len(set(NEXT_NINE_ACCEPTED_MODULES)) == 29
            and set(NEXT_NINE_ACCEPTED_KEYS) == set(NEXT_NINE_ACCEPTED_SOURCE_BLOBS)
            == set(NEXT_NINE_ACCEPTED_MODULES),
            "SevenEightNextNine must restore exactly 29 accepted imports")
    require(len(NEXT_NINE_PROVENANCE_ONLY_MODULES) == 5
            and set(NEXT_NINE_ACCEPTED_MODULES).isdisjoint(NEXT_NINE_PROVENANCE_ONLY_MODULES)
            and set(NEXT_NINE_ACCEPTED_MODULES) | set(NEXT_NINE_PROVENANCE_ONLY_MODULES)
            == set(NEAREST_ACCEPTED_MODULES),
            "Wrong selected versus provenance-only accepted scope")
    require(NEXT_NINE_IMPORTS[NEXT_NINE] == [SEVEN_EIGHT],
            "SevenEightNextNine sole import changed")
    for module, blob in NEXT_NINE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed SevenEightNextNine source remains pending: " + module)


def next_nine_input_path(module, relative):
    require(module in NEXT_NINE_ACCEPTED_MODULES, "Unknown SevenEightNextNine accepted import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected SevenEightNextNine original input path")
    return relative


def require_next_nine_acceptance_pins():
    for name, value in (
            ("NEXT_NINE_COMMIT", NEXT_NINE_COMMIT),
            ("NEXT_NINE_BASE", NEXT_NINE_BASE)):
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
                "Unresolved original accepted producer pin: " + name)
    for name, value in (
            ("NEXT_NINE_RUN_ID", NEXT_NINE_RUN_ID),
            ("NEXT_NINE_RUN_ATTEMPT", NEXT_NINE_RUN_ATTEMPT),
            ("NEXT_NINE_ARTIFACT_ID", NEXT_NINE_ARTIFACT_ID),
            ("NEXT_NINE_ZIP_BYTES", NEXT_NINE_ZIP_BYTES),
            ("NEXT_NINE_BINDING_COUNT", NEXT_NINE_BINDING_COUNT)):
        require(type(value) is int and value > 0,
                "Unresolved original accepted producer pin: " + name)
    require(NEXT_NINE_ARTIFACT_NAME ==
            f"serotine90-seven-eight-next-nine-evidence-{NEXT_NINE_RUN_ID}-{NEXT_NINE_RUN_ATTEMPT}",
            "Unresolved or inconsistent original NextNine artifact name")
    require(isinstance(NEXT_NINE_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", NEXT_NINE_ZIP_SHA256),
            "Unresolved original NextNine ZIP digest")
    for name, pin in (
            ("NEXT_NINE_BINDING_PIN", NEXT_NINE_BINDING_PIN),
            ("NEXT_NINE_REPORT_PIN", NEXT_NINE_REPORT_PIN),
            ("NEXT_NINE_ACCEPTANCE_PIN", NEXT_NINE_ACCEPTANCE_PIN),
            ("NEXT_NINE_LEDGER_PIN", NEXT_NINE_LEDGER_PIN)):
        require(isinstance(pin, (tuple, list)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1]),
                "Unresolved original NextNine receipt pin: " + name)
    require(set(NEXT_NINE_REPLAY_KEYS) == set(NEXT_NINE_MODULES),
            "Original NextNine accepted-key coverage mismatch")
    for module, key in NEXT_NINE_REPLAY_KEYS.items():
        require(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key),
                "Unresolved original NextNine accepted key: " + module)
    require(len(NEXT_NINE_FIXED_FILES) == 7, "Incomplete original NextNine controls")
    for name, blob in NEXT_NINE_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Unresolved original NextNine control identity: " + name)


def next_nine_donor_metadata():
    return {
        "tag": "next_nine", "id": NEXT_NINE_ARTIFACT_ID,
        "run_id": NEXT_NINE_RUN_ID, "run_attempt": NEXT_NINE_RUN_ATTEMPT,
        "name": NEXT_NINE_ARTIFACT_NAME, "source_commit": NEXT_NINE_COMMIT,
        "base_commit": NEXT_NINE_BASE, "zip_bytes": NEXT_NINE_ZIP_BYTES,
        "sha256": NEXT_NINE_ZIP_SHA256, "binding_count": NEXT_NINE_BINDING_COUNT,
        "binding_pin": {"bytes": NEXT_NINE_BINDING_PIN[0], "sha256": NEXT_NINE_BINDING_PIN[1]},
        "report_pin": {"bytes": NEXT_NINE_REPORT_PIN[0], "sha256": NEXT_NINE_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": NEXT_NINE_ACCEPTANCE_PIN[0], "sha256": NEXT_NINE_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": NEXT_NINE_LEDGER_PIN[0], "sha256": NEXT_NINE_LEDGER_PIN[1]},
        "source_git_blobs": NEXT_NINE_BLOBS,
        "accepted_replay_keys": NEXT_NINE_REPLAY_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2,
    }


def seven_producer_metadata():
    return {
        **seven_donor_metadata(),
        "validated_fresh_modules": list(SEVEN_MODULES),
        "validated_fresh_keys": dict(SEVEN_REPLAY_KEYS),
        "validated_audited_endpoints": list(SEVEN_AUDITS),
        "official_acceptance": True,
    }


def require_strip_target_pins():
    require(len(STRIP_MODULES) == 1 and len(STRIP_AUDITS) == 2,
            "SevenEightNineStrip requires one module and two endpoints")
    require(set(STRIP_BLOBS) == set(STRIP_IMPORTS) == set(STRIP_ENDPOINTS)
            == set(STRIP_MODULES), "Incomplete reviewed strip target metadata")
    require(len(STRIP_ACCEPTED_MODULES) == 30
            and len(set(STRIP_ACCEPTED_MODULES)) == 30
            and set(STRIP_ACCEPTED_KEYS) == set(STRIP_ACCEPTED_SOURCE_BLOBS)
            == set(STRIP_ACCEPTED_MODULES),
            "SevenEightNineStrip must restore exactly 30 accepted imports")
    require(len(STRIP_PROVENANCE_ONLY_MODULES) == 5
            and set(STRIP_ACCEPTED_MODULES).isdisjoint(STRIP_PROVENANCE_ONLY_MODULES)
            and set(STRIP_ACCEPTED_MODULES) | set(STRIP_PROVENANCE_ONLY_MODULES)
            == set(NEAREST_ACCEPTED_MODULES) | set(NEXT_NINE_MODULES),
            "Wrong strip selected versus provenance-only accepted scope")
    require(STRIP_IMPORTS[SEVEN_EIGHT_NINE_STRIP] == [NEXT_NINE],
            "SevenEightNineStrip sole import changed")
    for module, blob in STRIP_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed SevenEightNineStrip source remains pending: " + module)


def strip_input_path(module, relative):
    require(module in STRIP_ACCEPTED_MODULES, "Unknown strip accepted import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected strip original input path")
    return relative


def read_next_nine_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, NEXT_NINE_BINDING_PIN, "Original accepted NextNine bindings")
    binding = parse_json(raw, "Original accepted NextNine bindings")
    require(binding["source_commit"] == NEXT_NINE_COMMIT
            and str(binding["run_id"]) == str(NEXT_NINE_RUN_ID)
            and str(binding["run_attempt"]) == str(NEXT_NINE_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == NEXT_NINE_BINDING_COUNT,
            "Original NextNine artifact provenance or completeness mismatch")
    names = set(CONTROLS + [
        LEDGER, NEXT_NINE_REPORT, NEXT_NINE_ACCEPTANCE, NEXT_NINE_INTAKE,
    ])
    names.update(NEXT_NINE_FIXED_FILES)
    for module in STRIP_ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original NextNine packet: " + name)
        raw_payload[name] = data
    for name, pin in (
            (NEXT_NINE_REPORT, NEXT_NINE_REPORT_PIN),
            (NEXT_NINE_ACCEPTANCE, NEXT_NINE_ACCEPTANCE_PIN),
            (LEDGER, NEXT_NINE_LEDGER_PIN)):
        check_pin(raw_payload[name], pin, "Original NextNine receipt " + name)
    for name, blob in NEXT_NINE_FIXED_FILES.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original NextNine producer control changed: " + name)
    seven_payload, alternation_payload, structure_payload, state21_payload, _, seven_raw = (
        read_seven_packet(safe_path(directory, SEVEN_PREFIX)))
    for name, data in seven_raw.items():
        physical_name = SEVEN_PREFIX + name
        check_record(data, binding["files"][physical_name],
                     "Retained original SevenEight packet: " + physical_name)
        require(physical_name not in raw_payload,
                "Duplicate physical original archive input: " + physical_name)
        raw_payload[physical_name] = data
    for name in CONTROLS:
        require(raw_payload[name] == seven_payload[name],
                "NextNine changed an inherited canonical control: " + name)
    for module in NEXT_NINE_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payload[name] == seven_payload[name],
                    "NextNine changed an accepted original input: " + name)
    # Preserve the full predecessor authority view; installation selects 30 only.
    payload = dict(seven_payload)
    payload.update({name: raw_payload[name] for name in names})
    payload["artifact-bindings.json"] = raw
    require(all(name in raw_payload for module in STRIP_ACCEPTED_MODULES
                for name in [source_path(module), *build_paths(module)]),
            "Incomplete physical root strip input mapping")
    return (payload, seven_payload, alternation_payload, structure_payload,
            state21_payload, binding, raw_payload)


def validate_next_nine_producer(payload, seven_payload, raw_payload, parser):
    report = parse_json(payload[NEXT_NINE_REPORT], "Original NextNine report")
    validate_report(report, NEXT_NINE_COMMIT)
    require(report["mode"] == "changed" and report["base"] == NEXT_NINE_BASE,
            "Original NextNine selection base mismatch")
    require(report["requested_build_modules"] == sorted(NEXT_NINE_MODULES)
            and report["requested_audit_projects"] == [NEXT_NINE_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original NextNine must contain one module and two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == 0
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == NEXT_NINE_REPLAY_KEYS,
            "Original NextNine lacks its first SAME-object replay")
    audit = report["endpoint_audits"][NEXT_NINE_PROJECT]
    require(audit["requested"] == NEXT_NINE_AUDITS
            and set(audit["observed_axioms"]) == set(NEXT_NINE_AUDITS),
            "Original NextNine two-endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original NextNine endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original NextNine live ledger")
    predecessor_ledger = parse_json(seven_payload[LEDGER], "Original SevenEight ledger")
    require(all(module not in predecessor_ledger for module in NEXT_NINE_MODULES)
            and ledger == {**predecessor_ledger, **NEXT_NINE_REPLAY_KEYS},
            "Original NextNine ledger changed inherited entries or added other modules")
    require(all(module not in ledger for module in STRIP_MODULES),
            "A SevenEightNineStrip target is already accepted")
    for module in NEXT_NINE_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == NEXT_NINE_BLOBS[module]
                and parser.imports(source.decode()) == NEXT_NINE_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original NextNine source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == NEXT_NINE_REPLAY_KEYS[module] and ledger.get(module) == key,
                "Original NextNine source/object/trace mismatch: " + module)
    acceptance = parse_json(payload[NEXT_NINE_ACCEPTANCE], "Original NextNine acceptance")
    require(acceptance["source_commit"] == NEXT_NINE_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == NEXT_NINE_MODULES
            and acceptance["fresh_replay_keys"] == NEXT_NINE_REPLAY_KEYS
            and acceptance["audited_endpoints"] == NEXT_NINE_AUDITS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 203
            and acceptance["provenance_only_modules"] == NEXT_NINE_PROVENANCE_ONLY_MODULES,
            "Original complete NextNine 1/2 acceptance mismatch")
    fresh_products = {
        name: record(payload[name]) for module in NEXT_NINE_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original NextNine product bindings mismatch")
    intake = parse_json(payload[NEXT_NINE_INTAKE], "Original NextNine intake")
    require(intake["status"] == NEXT_NINE_SUCCESS
            and intake["carrier_commit"] == NEXT_NINE_COMMIT
            and intake["target_modules"] == NEXT_NINE_MODULES
            and intake["requested_new_audits"] == NEXT_NINE_AUDITS
            and intake["accepted_module_keys"] == NEXT_NINE_ACCEPTED_KEYS
            and intake["dependency_donors"] == {m: "seven" for m in NEXT_NINE_ACCEPTED_MODULES}
            and intake["provenance_only_modules"] == NEXT_NINE_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original NextNine accepted-input intake scope mismatch")
    require(intake["target_products_absent"] ==
            [name for module in NEXT_NINE_MODULES for name in build_paths(module)]
            and set(intake["acceptance_authorities"]) == set(NEXT_NINE_ACCEPTED_MODULES)
            and set(intake["provenance_only_acceptance_authorities"])
            == set(NEXT_NINE_PROVENANCE_ONLY_MODULES),
            "Original NextNine fresh absence or authority partition mismatch")
    products = {name for module in NEXT_NINE_ACCEPTED_MODULES for name in build_paths(module)}
    require(len(products) == 203
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original NextNine accepted input coverage mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original NextNine accepted input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original NextNine preserved input fingerprint: " + name)
    check_record(seven_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original NextNine intake predecessor ledger")
    check_record(seven_payload[LEDGER], intake["live_ledger"],
                 "Original NextNine live intake ledger")
    require(intake["live_ledger"]["donor"] == "seven"
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original NextNine live-ledger authority mismatch")
    require(intake["producer"] == seven_producer_metadata()
            and acceptance["original_seven_eight_producer"] == intake["producer"]
            and intake["alternation_producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["alternation_producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original NextNine did not retain the complete predecessor authority chain")
    originals = {
        name[len(SEVEN_PREFIX):]: record(data)
        for name, data in raw_payload.items() if name.startswith(SEVEN_PREFIX)
    }
    require(intake["used_original_files"] == originals,
            "Original NextNine consumed-file coverage mismatch")
    expected_paths = {
        module: {name: next_nine_input_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in NEXT_NINE_ACCEPTED_MODULES
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original NextNine dependency location mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(NEXT_NINE_ACCEPTED_MODULES),
            "Original NextNine preserved dependency coverage mismatch")
    for module in NEXT_NINE_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == NEXT_NINE_ACCEPTED_SOURCE_BLOBS[module]
                and key == NEXT_NINE_ACCEPTED_KEYS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original NextNine changed an accepted input: " + module)
    for module, key in {**NEAREST_ACCEPTED_KEYS, **NEXT_NINE_REPLAY_KEYS}.items():
        require(module not in ledger or ledger[module] == key,
                "Current producer ledger conflicts with original acceptance: " + module)
    return report, acceptance, ledger




# Independent accepted Nearest authority and pending original Strip authority.
NINE_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit"
NINE_CENTRE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit"
NINE_CENTRE_PROJECT = "Actual196ZeroGapSevenEightNineCentreExit"
NINE_CENTRE_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_NINE_CENTRE_EXIT_IMPORTS_READY"
NINE_CENTRE_MODULES = [NINE_CENTRE]
NINE_CENTRE_BLOBS = {NINE_CENTRE: "82ae7db6e63b459c137e38347717dd87a1437665"}
NINE_CENTRE_IMPORTS = {NINE_CENTRE: [SEVEN_EIGHT_NINE_STRIP, NEAREST_CENTRE]}
NINE_CENTRE_ENDPOINTS = {NINE_CENTRE: [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_seven_eight_nine_centre_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_four_marker_seven_eight_nine_centre_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_seven_eight_nine_odd_centre_exit_cases"
]}
NINE_CENTRE_AUDITS = [endpoint for module in NINE_CENTRE_MODULES for endpoint in NINE_CENTRE_ENDPOINTS[module]]
NINE_CENTRE_KEYS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f"
}
NINE_CENTRE_SOURCE_BLOBS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5"
}
NINE_CENTRE_MODULE_DONORS = {
    "P196.Drafts.Agent3TwoHistory.InverseFibers": "nearest",
    "P196.Drafts.Agent3PrefixContraction.PathCounts": "nearest",
    "P196.Drafts.Agent3TwoHistory.WordBridge": "nearest",
    "P196.Actual196NongrowthAdjacency.Basic": "nearest",
    "P196.Direct196Nongrowth.Scalar": "nearest",
    "P196.Direct196Nongrowth.Triple": "nearest",
    "P196.Direct196Nongrowth.TripleProduct": "nearest",
    "P196.Foundations.LychrelDigitSums": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit": "nearest",
    "P196.Actual196NongrowthAdjacency.Profiles": "nearest",
    "P196.Direct196Nongrowth.Profiles": "nearest",
    "P196.Direct196Nongrowth.Double": "nearest",
    "P196.Direct196Nongrowth.DoubleProfiles": "nearest",
    "P196.Direct196Nongrowth.Actual": "nearest",
    "P196.Direct196Nongrowth.TripleProfiles": "nearest",
    "P196.Direct196Nongrowth.ActualFour": "nearest",
    "P196.Direct196Nongrowth.TripleProductConstraints": "nearest",
    "P196.Direct196Nongrowth.TripleProductProfiles": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "nearest",
    "P196.Foundations.IncomingCarry": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNextSevenEight": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "nearest",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine": "strip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "strip"
}
NINE_CENTRE_ACCEPTED_MODULES = list(NINE_CENTRE_KEYS)
NINE_CENTRE_OWNER_PINS = {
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
    "lean/registry.d/Direct196Nongrowth.json": "e5b1cd8eea033c61fff6a33fcddc212a2f0045e8"
}
NEAREST_PRODUCER_REPORT = "serotine90-four-marker-nearest-centre-verification.json"
NEAREST_PRODUCER_ACCEPTANCE = "serotine90-four-marker-nearest-centre-acceptance.json"
NEAREST_PRODUCER_INTAKE = "serotine90-four-marker-nearest-centre-intake.json"
NEAREST_PRODUCER_MODULES = [NEAREST_CENTRE]
NEAREST_PRODUCER_BLOBS = {NEAREST_CENTRE: "648d1fe6fe8b7b8195d8be2c6c636880fc031bb3"}
NEAREST_PRODUCER_KEYS = {NEAREST_CENTRE: "6f677007b69cd80ed277d649a5fedf719d0ebe3e28e51b71f7a7940570dba574"}
NEAREST_PRODUCER_AUDITS = [NEAREST_CENTRE + ".physical_four_marker_centre_bound"]
NEAREST_PRODUCER_METADATA = {
    "tag": "nearest",
    "id": 17818392578,
    "run_id": 51710071263,
    "run_attempt": 1,
    "name": "serotine90-four-marker-nearest-centre-evidence-51710071263-1",
    "source_commit": "337075d1b13aaa1c2c51d107bbb6b1e74fd18256",
    "base_commit": "15c440c226f20c66b94a07e6ad4a5f17e7c38f0b",
    "zip_bytes": 111100800,
    "sha256": "a1bf641c26cc62813267d3419241bbd3f2ee372b12278363d23ca3f10c4eac04",
    "binding_count": 1724,
    "binding_pin": {
        "bytes": 416812,
        "sha256": "5fa788a36ec7f49b0ad68f51ceebc497cf0348b969c87f54af324e1025e3a8fa"
    },
    "report_pin": {
        "bytes": 808790,
        "sha256": "aa7d430072073ef15df16ae583b991d9d584dd49c29e537e7ccd41b250a331bf"
    },
    "acceptance_pin": {
        "bytes": 22277,
        "sha256": "78a0b92a526871b197e99279321709a7b28f7fb472e65877039a9f65c7683a80"
    },
    "ledger_pin": {
        "bytes": 3705,
        "sha256": "1c4e02113f0eed010d9639140d22bf0de676bd4d96a040d5fbe5a101398545e4"
    },
    "source_git_blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "648d1fe6fe8b7b8195d8be2c6c636880fc031bb3"
    },
    "accepted_replay_keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre": "6f677007b69cd80ed277d649a5fedf719d0ebe3e28e51b71f7a7940570dba574"
    },
    "expected_fresh_modules": 1,
    "expected_fresh_replays": 1,
    "expected_audited_endpoints": 1
}
NEAREST_PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/restore_inputs.py": "9e4087f76ae929984f7365fa297029f936ea51c4",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/preflight.py": "b0b94609565c78979adfbd7581eb51b2a0b4e1f2",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/check_result.py": "9d8cc1093f40679771eb83cf9c99f9d02937fd0f",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/collect_evidence.py": "61e2b219eb756bc99525b591e5ea3843877be169",
    "research/checkpoints/serotine90-zero-gap-predecessor/four-marker-nearest-centre/candidate-inputs.json": "e5b3d5f1bae2d5434cd5a0dd67ee0464e7e3d132",
    ".github/workflows/research-serotine90-four-marker-nearest-centre.yml": "2943ab925ffbb7004a9f0bd1ef6802eb21499b9a",
    "lean/registry.d/Actual196ZeroGapFourMarkerNearestCentre.json": "77bb51b57461ee23ca5207f3d7955657583b95f7"
}
NEAREST_COMPLETE_MODULES = NEAREST_ACCEPTED_MODULES + NEAREST_PRODUCER_MODULES
STRIP_PRODUCER_REPORT = "serotine90-seven-eight-nine-strip-verification.json"
STRIP_PRODUCER_ACCEPTANCE = "serotine90-seven-eight-nine-strip-acceptance.json"
STRIP_PRODUCER_INTAKE = "serotine90-seven-eight-nine-strip-intake.json"
STRIP_PRODUCER_MODULES = list(STRIP_MODULES)
STRIP_PRODUCER_BLOBS = {SEVEN_EIGHT_NINE_STRIP: "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5"}
STRIP_PRODUCER_KEYS = {SEVEN_EIGHT_NINE_STRIP: "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f"}
STRIP_PRODUCER_METADATA = {
    "tag": "strip",
    "id": 17824416901,
    "run_id": 51724347850,
    "run_attempt": 1,
    "name": "serotine90-seven-eight-nine-strip-evidence-51724347850-1",
    "source_commit": "3528f481b244dbf903d61c2bca39644c3f75249e",
    "base_commit": "4755cf3d2ebe8c7c941fb0ae8cffe0b828f0c873",
    "zip_bytes": 122234677,
    "sha256": "beb6db83665fd3f979605cfc0b6dfa37a0fbfe28e7e05f6484adc059e3793685",
    "binding_count": 1951,
    "binding_pin": {
        "bytes": 491251,
        "sha256": "7d863e35a87317f8f19c20dce3ed6c09ffaf9f2095db0aeb7ada560788b3c446"
    },
    "report_pin": {
        "bytes": 810156,
        "sha256": "98c718ce8c1cbb27b46174b1b3fd97182e8300755037fbe2f245aa473c51008b"
    },
    "acceptance_pin": {
        "bytes": 23730,
        "sha256": "f12f379b7e80ac9e1d135f3c1f42b08f95ac858d30f52ccbdb6c6ba18d9a4d4a"
    },
    "ledger_pin": {
        "bytes": 3831,
        "sha256": "e1b6419afe425f9047945f74e18da094a5fa2f79b0e309a8be9fad47528799bd"
    },
    "source_git_blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "ccc7fd7fea7ef97863b395037405b06bd1c5a2d5"
    },
    "accepted_replay_keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip": "b0b61d0ff1450cddc8b204cd0e237a818e5fa48ebd1dc06659197c9128b05f6f"
    },
    "expected_fresh_modules": 1,
    "expected_fresh_replays": 1,
    "expected_audited_endpoints": 2
}
STRIP_PRODUCER_FIXED_FILES = {
    STRIP_PACKET + "/restore_inputs.py": "bfba15f34f20fdbf3c39f1fe5fa911093ab46ff2",
    STRIP_PACKET + "/preflight.py": "8a15d49fc868dd64ad9e1414757f64a111f7a9ca",
    STRIP_PACKET + "/check_result.py": "0c5d6183b5be962148a8d736141950941e470e52",
    STRIP_PACKET + "/collect_evidence.py": "ef44857600ece70577fb8122dad852368bec302d",
    STRIP_PACKET + "/candidate-inputs.json": "510522b7613df0f293c9222d758d3a853965f65e",
    ".github/workflows/research-serotine90-seven-eight-nine-strip.yml": "6c75643a60c7694724640e0e51ff8a467d5fca69",
    "lean/registry.d/Actual196ZeroGapSevenEightNineStrip.json": "3fd3669b4e7ccc73b5300321e548cdb18cc87202",
}
STRIP_COMPLETE_MODULES = STRIP_ACCEPTED_MODULES + STRIP_PRODUCER_MODULES
NEXT_NINE_PREFIX = "original/next_nine/"


def require_centre_producer_pins():
    for label, metadata, modules, blobs, keys, controls in (
            ("nearest", NEAREST_PRODUCER_METADATA, NEAREST_PRODUCER_MODULES,
             NEAREST_PRODUCER_BLOBS, NEAREST_PRODUCER_KEYS, NEAREST_PRODUCER_FIXED_FILES),
            ("strip", STRIP_PRODUCER_METADATA, STRIP_PRODUCER_MODULES,
             STRIP_PRODUCER_BLOBS, STRIP_PRODUCER_KEYS, STRIP_PRODUCER_FIXED_FILES)):
        require(metadata["tag"] == label, "Wrong original producer tag")
        for name in ("source_commit", "base_commit"):
            require(isinstance(metadata[name], str)
                    and re.fullmatch(r"[0-9a-f]{40}", metadata[name]),
                    "Pending original producer identity: " + label + "/" + name)
        for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
            require(type(metadata[name]) is int and metadata[name] > 0,
                    "Pending original producer identity: " + label + "/" + name)
        expected_prefix = ("serotine90-four-marker-nearest-centre-evidence-" if label == "nearest"
                           else "serotine90-seven-eight-nine-strip-evidence-")
        require(metadata["name"] == expected_prefix + str(metadata["run_id"]) + "-"
                + str(metadata["run_attempt"]), "Original producer artifact name mismatch")
        require(isinstance(metadata["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
                "Pending original producer ZIP identity")
        for name in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
            pin = metadata[name]
            require(type(pin["bytes"]) is int and pin["bytes"] > 0
                    and isinstance(pin["sha256"], str)
                    and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                    "Pending original producer receipt identity: " + label + "/" + name)
        require(metadata["source_git_blobs"] == blobs
                and metadata["accepted_replay_keys"] == keys
                and set(blobs) == set(keys) == set(modules),
                "Original producer source/key map mismatch")
        for module in modules:
            require(isinstance(blobs[module], str)
                    and re.fullmatch(r"[0-9a-f]{40}", blobs[module])
                    and isinstance(keys[module], str)
                    and re.fullmatch(r"[0-9a-f]{64}", keys[module]),
                    "Pending original producer source/key: " + module)
        require(len(controls) == 7, "Incomplete original producer wrapper identities")
        for name, blob in controls.items():
            require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                    "Pending original producer wrapper identity: " + label + "/" + name)
        expected_audits = 1 if label == "nearest" else 2
        require(metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
                and metadata["expected_audited_endpoints"] == expected_audits,
                "Original producer acceptance scope changed")
    require(NINE_CENTRE_KEYS[SEVEN_EIGHT_NINE_STRIP] == STRIP_PRODUCER_KEYS[SEVEN_EIGHT_NINE_STRIP]
            and NINE_CENTRE_SOURCE_BLOBS[SEVEN_EIGHT_NINE_STRIP]
            == STRIP_PRODUCER_BLOBS[SEVEN_EIGHT_NINE_STRIP],
            "Selected Strip source/key differs from its original acceptance")


def require_nine_centre_target_pins():
    require(len(NINE_CENTRE_MODULES) == 1 and len(NINE_CENTRE_AUDITS) == 3
            and set(NINE_CENTRE_BLOBS) == set(NINE_CENTRE_IMPORTS)
            == set(NINE_CENTRE_ENDPOINTS) == set(NINE_CENTRE_MODULES),
            "Fresh CentreExit requires exactly one module and three audits")
    require(len(NINE_CENTRE_ACCEPTED_MODULES) == 37
            and len(set(NINE_CENTRE_ACCEPTED_MODULES)) == 37
            and set(NINE_CENTRE_KEYS) == set(NINE_CENTRE_SOURCE_BLOBS)
            == set(NINE_CENTRE_MODULE_DONORS) == set(NINE_CENTRE_ACCEPTED_MODULES),
            "Wrong exact37-module selected closure")
    require(set(NINE_CENTRE_ACCEPTED_MODULES) ==
            set(NEAREST_COMPLETE_MODULES) | set(STRIP_COMPLETE_MODULES)
            and len(set(NEAREST_COMPLETE_MODULES) & set(STRIP_COMPLETE_MODULES)) == 29,
            "Nearest35 and Strip31 do not form the reviewed37-module union")
    require(NINE_CENTRE_IMPORTS[NINE_CENTRE] == [SEVEN_EIGHT_NINE_STRIP, NEAREST_CENTRE],
            "Reviewed CentreExit direct import order changed")
    require({m for m, d in NINE_CENTRE_MODULE_DONORS.items() if d == "nearest"}
            == set(NEAREST_COMPLETE_MODULES)
            and {m for m, d in NINE_CENTRE_MODULE_DONORS.items() if d == "strip"}
            == {NEXT_NINE, SEVEN_EIGHT_NINE_STRIP},
            "Wrong selected physical donor map")
    for module, blob in NINE_CENTRE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed CentreExit source remains pending: " + module)


def centre_input_path(module, relative):
    require(module in NINE_CENTRE_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected CentreExit selected original path")
    return relative


def centre_producer_metadata(tag):
    if tag == "nearest":
        return dict(NEAREST_PRODUCER_METADATA)
    require(tag == "strip", "Unknown CentreExit original producer")
    return dict(STRIP_PRODUCER_METADATA)


def read_centre_outer_packet(directory, tag):
    require(tag in ("nearest", "strip"), "Unknown original outer packet")
    metadata = centre_producer_metadata(tag)
    modules = NEAREST_COMPLETE_MODULES if tag == "nearest" else STRIP_COMPLETE_MODULES
    controls = NEAREST_PRODUCER_FIXED_FILES if tag == "nearest" else STRIP_PRODUCER_FIXED_FILES
    reports = ([NEAREST_PRODUCER_REPORT, NEAREST_PRODUCER_ACCEPTANCE, NEAREST_PRODUCER_INTAKE]
               if tag == "nearest" else
               [STRIP_PRODUCER_REPORT, STRIP_PRODUCER_ACCEPTANCE, STRIP_PRODUCER_INTAKE])
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original " + tag + " binding")
    binding = parse_json(raw, "Original " + tag + " binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original " + tag + " archive identity or completeness mismatch")
    names = set(CONTROLS + [LEDGER, *reports])
    names.update(controls)
    for module in modules:
        names.update([source_path(module), *build_paths(module)])
    raw_payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original " + tag + " member: " + name)
        raw_payload[name] = data
    for name, field in ((reports[0], "report_pin"), (reports[1], "acceptance_pin"),
                        (LEDGER, "ledger_pin")):
        check_record(raw_payload[name], metadata[field], "Original " + tag + " receipt: " + name)
    for name, blob in controls.items():
        require(git_blob(raw_payload[name]) == blob,
                "Original " + tag + " producer wrapper changed: " + name)
    return raw_payload, binding


def bind_centre_predecessor(raw_payload, binding, prefix, predecessor_raw):
    for name, data in predecessor_raw.items():
        physical = prefix + name
        require(physical not in raw_payload, "Duplicate physical predecessor member")
        check_record(data, binding["files"][physical],
                     "Retained exact predecessor member: " + physical)
        raw_payload[physical] = data


def validate_centre_original_producer(tag, payload, predecessor_payload,
                                     predecessor_raw, parser):
    require(tag in ("nearest", "strip"), "Unknown CentreExit producer")
    nearest = tag == "nearest"
    metadata = centre_producer_metadata(tag)
    modules = NEAREST_PRODUCER_MODULES if nearest else STRIP_PRODUCER_MODULES
    blobs = NEAREST_PRODUCER_BLOBS if nearest else STRIP_PRODUCER_BLOBS
    accepted_keys = NEAREST_PRODUCER_KEYS if nearest else STRIP_PRODUCER_KEYS
    audits = NEAREST_PRODUCER_AUDITS if nearest else STRIP_AUDITS
    imports = {NEAREST_CENTRE: [SEVEN_EIGHT, SOURCE_ALTERNATION]} if nearest else STRIP_IMPORTS
    project = NEAREST_PROJECT if nearest else STRIP_PROJECT
    report_name = NEAREST_PRODUCER_REPORT if nearest else STRIP_PRODUCER_REPORT
    acceptance_name = NEAREST_PRODUCER_ACCEPTANCE if nearest else STRIP_PRODUCER_ACCEPTANCE
    intake_name = NEAREST_PRODUCER_INTAKE if nearest else STRIP_PRODUCER_INTAKE
    old_modules = NEAREST_ACCEPTED_MODULES if nearest else STRIP_ACCEPTED_MODULES
    old_keys = NEAREST_ACCEPTED_KEYS if nearest else STRIP_ACCEPTED_KEYS
    old_blobs = NEAREST_ACCEPTED_SOURCE_BLOBS if nearest else STRIP_ACCEPTED_SOURCE_BLOBS
    old_path = nearest_input_path if nearest else strip_input_path
    old_donor = "seven" if nearest else "next_nine"
    old_success = NEAREST_SUCCESS if nearest else STRIP_SUCCESS
    provenance_only = [] if nearest else STRIP_PROVENANCE_ONLY_MODULES
    audit_count = 1 if nearest else 2
    product_count = 238 if nearest else 210
    report = parse_json(payload[report_name], "Original " + tag + " report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [project]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original " + tag + " selected scope mismatch")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == accepted_keys,
            "Original " + tag + " lacks its first official SAME-object replay")
    audit = report["endpoint_audits"][project]
    require(audit["requested"] == audits and set(audit["observed_axioms"]) == set(audits),
            "Original " + tag + " ordered endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original producer endpoint axiom")
    ledger = parse_json(payload[LEDGER], "Original " + tag + " accepted ledger")
    predecessor = parse_json(predecessor_payload[LEDGER], "Original " + tag + " predecessor ledger")
    require(all(module not in predecessor for module in modules)
            and ledger == {**predecessor, **accepted_keys},
            "Original producer ledger is not the genuine predecessor plus its accepted key")
    require(all(module not in ledger for module in NINE_CENTRE_MODULES),
            "Fresh CentreExit already occurs in an original accepted ledger")
    if nearest:
        require(NEXT_NINE not in ledger and SEVEN_EIGHT_NINE_STRIP not in ledger,
                "Original Nearest ledger unexpectedly contains later Strip branch keys")
    else:
        require(NEAREST_CENTRE not in ledger,
                "Original Strip ledger unexpectedly contains the independent Nearest key")
    for module in modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == blobs[module]
                and parser.imports(source.decode()) == imports[module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == accepted_keys[module] == ledger[module],
                "Original producer source/object/trace identity mismatch")
    acceptance = parse_json(payload[acceptance_name], "Original " + tag + " acceptance")
    require(acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == accepted_keys
            and acceptance["audited_endpoints"] == audits
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == product_count
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == provenance_only,
            "Original complete producer success receipt mismatch")
    fresh_products = {
        name: record(payload[name]) for module in modules for name in build_paths(module)
    }
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original producer seven-product binding mismatch")
    intake = parse_json(payload[intake_name], "Original " + tag + " intake")
    require(intake["status"] == old_success
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == audits
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == {m: old_donor for m in old_modules}
            and intake["provenance_only_modules"] == provenance_only
            and intake["target_ledger_entry_absent"] is True
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original producer input scope mismatch")
    require(intake["target_products_absent"] ==
            [name for module in modules for name in build_paths(module)]
            and set(intake["acceptance_authorities"]) == set(old_modules)
            and set(intake["provenance_only_acceptance_authorities"]) == set(provenance_only),
            "Original producer authority partition or first-build absence mismatch")
    products = {name for module in old_modules for name in build_paths(module)}
    require(len(products) == product_count
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original producer exact accepted-input inventory mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original producer accepted input " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original producer accepted input fingerprint " + name)
    check_record(predecessor_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer installed predecessor ledger")
    check_record(predecessor_payload[LEDGER], intake["live_ledger"],
                 "Original producer live predecessor ledger")
    require(intake["live_ledger"]["donor"] == old_donor
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original producer live-ledger source mismatch")
    if nearest:
        expected_producer = seven_producer_metadata()
        require(acceptance["original_seven_eight_producer"] == expected_producer,
                "Nearest lost its original SevenEight success authority")
    else:
        expected_producer = {
            **next_nine_donor_metadata(),
            "validated_fresh_modules": list(NEXT_NINE_MODULES),
            "validated_fresh_keys": dict(NEXT_NINE_REPLAY_KEYS),
            "validated_audited_endpoints": list(NEXT_NINE_AUDITS),
            "official_acceptance": True,
        }
        require(acceptance["original_next_nine_producer"] == expected_producer
                and intake["seven_eight_producer"] == seven_producer_metadata()
                and acceptance["original_seven_eight_producer"] == intake["seven_eight_producer"],
                "Strip lost its original NextNine or SevenEight success authority")
    require(intake["producer"] == expected_producer
            and intake["alternation_producer"] == alternation_producer_metadata()
            and acceptance["original_alternation_producer"] == intake["alternation_producer"]
            and intake["structure_producer"] == structure_producer_metadata()
            and acceptance["original_structural_producer"] == intake["structure_producer"]
            and intake["state21_producer"] == state21_producer_metadata()
            and acceptance["original_state21_producer"] == intake["state21_producer"],
            "Original producer lost part of the historical acceptance authority")
    require(intake["used_original_files"] ==
            {name: record(data) for name, data in predecessor_raw.items()},
            "Original producer consumed-member coverage mismatch")
    expected_paths = {
        module: {name: old_path(module, name)
                 for name in [source_path(module), *build_paths(module)]}
        for module in old_modules
    }
    require(intake["dependency_original_files"] == expected_paths,
            "Original producer normalized dependency location mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(old_modules),
            "Original producer preserved dependency identity coverage mismatch")
    for module in old_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == old_blobs[module] and key == old_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original producer changed an accepted dependency " + module)
    for module, key in NINE_CENTRE_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original producer partial ledger conflicts with independently accepted input")
    return report, acceptance, ledger



# SourceCentre joins genuine accepted producer packets; future receipts stay guarded.
SOURCE_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
SOURCE_CENTRE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre"
SOURCE_CENTRE_PROJECT = "Actual196ZeroGapSevenEightSourceCentre"
SOURCE_CENTRE_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_SOURCE_CENTRE_IMPORTS_READY"
SOURCE_CENTRE_MODULES = [SOURCE_CENTRE]
SOURCE_CENTRE_BLOBS = {SOURCE_CENTRE: "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"}
SOURCE_CENTRE_IMPORTS = {SOURCE_CENTRE: [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
]}
SOURCE_CENTRE_ENDPOINTS = {SOURCE_CENTRE: [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_seven_eight_source_odd_centre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_four_marker_seven_eight_source_centre",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_four_marker_seven_eight_source_centre_bound"
]}
SOURCE_CENTRE_AUDITS = list(SOURCE_CENTRE_ENDPOINTS[SOURCE_CENTRE])
SOURCE_PRODUCERS = {
    "centre_exit": {
        "metadata": {
            "tag": "centre_exit",
            "id": 17825163283,
            "run_id": 51726280245,
            "run_attempt": 1,
            "name": "serotine90-seven-eight-nine-centre-exit-evidence-51726280245-1",
            "source_commit": "594d5650cd99f53504c027cc705fc8f3163b677b",
            "base_commit": "f2a99f9a5fbcca4e402bfa154f1e2c15633e633d",
            "zip_bytes": 248677257,
            "sha256": "1c895c7142c507a568d0829ccc1c0d281cb484a3a14237eb1037d2d32b81a160",
            "binding_count": 3998,
            "binding_pin": {
                "bytes": 1030165,
                "sha256": "d48ec3c577dc13a58032939ee9ee59ef82b39786502fb57e66b6b8124b9561f7"
            },
            "report_pin": {
                "bytes": 810695,
                "sha256": "be09b34fdebf0be240743d0bb49eb3aa329dcea3ae914f1232d460d9ab9f29c2"
            },
            "acceptance_pin": {
                "bytes": 32741,
                "sha256": "036aae1900f4301f05010188b7f41e483e5c9da59b77d754eddf4235d86dcb32"
            },
            "ledger_pin": {
                "bytes": 3841,
                "sha256": "5fd343c39551167a05ea9e35e3451202f7ea9526a0795f584571d655ff76bea6"
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 3
        },
        "artifact_prefix": "serotine90-seven-eight-nine-centre-exit-evidence-",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit"
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "82ae7db6e63b459c137e38347717dd87a1437665"
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": "0f4c0ecd2e8d054d17928f5c1ce024a75f81b8a09b2f1bdd92e344743e8bde0e"
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
                "P196.Actual196NongrowthAdjacency.ZeroGapFourMarkerNearestCentre"
            ]
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_seven_eight_nine_centre_exit",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_four_marker_seven_eight_nine_centre_exit",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit.physical_seven_eight_nine_odd_centre_exit_cases"
        ],
        "project": "Actual196ZeroGapSevenEightNineCentreExit",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit",
        "report": "serotine90-seven-eight-nine-centre-exit-verification.json",
        "acceptance": "serotine90-seven-eight-nine-centre-exit-acceptance.json",
        "intake": "serotine90-seven-eight-nine-centre-exit-intake.json",
        "log": "serotine90-seven-eight-nine-centre-exit-verification.log",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit/restore_inputs.py": "49e92047e46de674cf51b3bce6e70ed0c27fa44f",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit/preflight.py": "351d9a14bc5c63ed11a387a62e18e713a7d65b3e",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit/check_result.py": "e0f1b81691414ab3d5ee3301a0ba88eb0261ac6c",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit/collect_evidence.py": "0c7b4cfd227116d3bfd81fd7660534d5e94d2ad1",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit/candidate-inputs.json": "2416f1ebd27f934ddf4c00a1b3898598270eaa36",
            ".github/workflows/research-serotine90-seven-eight-nine-centre-exit.yml": "c8536bc53f2c88ad8cb0a8a80c658ae1285c5b38",
            "lean/registry.d/Actual196ZeroGapSevenEightNineCentreExit.json": "06638a0a342996beff6e067a2416cf3b32b698f7"
        },
        "old_success": "EXACT_ACCEPTED_SEVEN_EIGHT_NINE_CENTRE_EXIT_IMPORTS_READY",
        "provenance_only_modules": []
    },
    "entrance": {
        "metadata": {
            "tag": "entrance",
            "id": 17826996640,
            "run_id": 51729784594,
            "run_attempt": 1,
            "name": "serotine90-seven-eight-source-entrance-lift-evidence-51729784594-1",
            "source_commit": "ae9b6cc3ce7bceb558d1997ce018bf00b59d0f7b",
            "base_commit": "f94936216345d553cc96d1e1f5ad4304a4c9a288",
            "zip_bytes": 122822165,
            "sha256": "523fc35f926e5f68639a5a90a6dbb252db60b3195dc2a5381cf483b03e1ed492",
            "binding_count": 1965,
            "binding_pin": {
                "bytes": 494982,
                "sha256": "fda30eb3b55cd9b1a75f2ce218629db4ed62f24fad028229b1eff7630762886e"
            },
            "report_pin": {
                "bytes": 810560,
                "sha256": "e04194ed7c65e47db02a6e1ab994d3061238448301eba97eaba25d96f7f32fa4"
            },
            "acceptance_pin": {
                "bytes": 23910,
                "sha256": "b32909edfc89e1c48b09130665a859a8fac609ffa25bbf52a243f783e8c5bbd0"
            },
            "ledger_pin": {
                "bytes": 3840,
                "sha256": "52e8a867f47b1fb0e6e314a537a9db31c616489171f96fd940fa6ebe66aae043"
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 2
        },
        "artifact_prefix": "serotine90-seven-eight-source-entrance-lift-evidence-",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift"
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "5e275844ffce91c2c351afef626d49c78da8f501"
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": "a9a3e26b9a07937bb63ffbb2f441352c4f3f71d3c98808b5f3cf98c6d2172747"
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine"
            ]
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift.seven_eight_source_entrance_support",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift.physical_four_marker_seven_eight_source_entrance"
        ],
        "project": "Actual196ZeroGapSevenEightSourceEntranceLift",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift",
        "report": "serotine90-seven-eight-source-entrance-lift-verification.json",
        "acceptance": "serotine90-seven-eight-source-entrance-lift-acceptance.json",
        "intake": "serotine90-seven-eight-source-entrance-lift-intake.json",
        "log": "serotine90-seven-eight-source-entrance-lift-verification.log",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift/restore_inputs.py": "7e4b7f673240285c674b2b11c5c5078f4c199d28",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift/preflight.py": "a8a5cd66e197b8fce154038725c9d94942879b2f",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift/check_result.py": "522c6b0cdfb7302ee302388f125f99582e7375f5",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift/collect_evidence.py": "9ab30ada7dd0873be57ea1b70a73aef0f074070a",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-entrance-lift/candidate-inputs.json": "b8ba39ccd89e8ff3d690b229ed65fb5697225cad",
            ".github/workflows/research-serotine90-seven-eight-source-entrance-lift.yml": "fc71d4f440528b0de8570c0c33c93f25e2a3ec23",
            "lean/registry.d/Actual196ZeroGapSevenEightSourceEntranceLift.json": "79f331525c1c1eb01fb3a572960c94b7ca32330a"
        },
        "old_success": "EXACT_ACCEPTED_SEVEN_EIGHT_SOURCE_ENTRANCE_LIFT_IMPORTS_READY",
        "provenance_only_modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21CentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceAlternation"
        ]
    },
    "growth": {
        "metadata": {
            "tag": "growth",
            "id": 17827590232,
            "run_id": 51730920159,
            "run_attempt": 1,
            "name": "serotine90-seven-eight-growth-nine-strip-evidence-51730920159-1",
            "source_commit": "370deeac633f0bf88b18acb7d4ca673135554e57",
            "base_commit": "38b927c6a13f0637256983c3f3c6329d3d88d83b",
            "zip_bytes": 51713357,
            "sha256": "b15143b3ad4fad2851d3757f8936e66dffb9963500d38fa1f5dacb8635eff1a3",
            "binding_count": 530,
            "binding_pin": {
                "bytes": 116873,
                "sha256": "75b4f6fd7a705d9dd9945aeda464b7d1cd1e3353369a3172d32e2876a21c0c3a"
            },
            "report_pin": {
                "bytes": 811333,
                "sha256": "226d05a737e0b3ec482313d50903850f605f41011f2fd04db2284df9d8c5b110"
            },
            "acceptance_pin": {
                "bytes": 11474,
                "sha256": "3b5f1efda16d7e8870e26f88c67e1576aa60e0cac3632cb829b9be8b8ba7e5a7"
            },
            "ledger_pin": {
                "bytes": 3025,
                "sha256": "9f66363dd1de9ee438b88fe126047d494bef5e3950a61de5d4b76bc5e3af4f39"
            },
            "expected_fresh_modules": 2,
            "expected_fresh_replays": 2,
            "expected_audited_endpoints": 3
        },
        "artifact_prefix": "serotine90-seven-eight-growth-nine-strip-evidence-",
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "5ab04561709f040773e628adc1b136dac55ef259",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "ff8dfdfd7ac4e8658e77909b295de40429252b0e"
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855"
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": [
                "P196.Foundations.IncomingCarry"
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": [
                "P196.Foundations.LychrelDigitSums"
            ]
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip.physical_seven_eight_growth_nine_strip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip.physical_seven_eight_growth_nine_even_centre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine.growth_three_six_profile_mod_nine"
        ],
        "project": "Actual196ZeroGapSevenEightGrowthNineStrip",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip",
        "report": "serotine90-seven-eight-growth-nine-strip-verification.json",
        "acceptance": "serotine90-seven-eight-growth-nine-strip-acceptance.json",
        "intake": "serotine90-seven-eight-growth-nine-strip-intake.json",
        "log": "serotine90-seven-eight-growth-nine-strip-verification.log",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/restore_inputs.py": "bed93da82e58e43c6208898cf28814489dc92173",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/preflight.py": "c8722d279c307b611cbc0dd0b142e02afc39eac3",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/check_result.py": "262a333a5085393d25fa5491eafed434a907144a",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/collect_evidence.py": "f3d756830b061e9372800989425fd44aeb3e312a",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/candidate-inputs.json": "1d96a1d98f32f4971fbceea52ca6f1f105e2eeb1",
            ".github/workflows/research-serotine90-seven-eight-growth-nine-strip.yml": "9450e82d9c1d414d0faba4b5a2b2b6f6518a2c12",
            "lean/registry.d/Actual196ZeroGapSevenEightGrowthNineStrip.json": "ac77e84adca46af05e4c75d14df381f7244ca05f"
        },
        "old_success": "EXACT_ACCEPTED_SEVEN_EIGHT_GROWTH_NINE_IMPORTS_READY",
        "provenance_only_modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
            "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic",
            "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions",
            "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse"
        ]
    }
}
SOURCE_CENTRE_TAGS = ["centre_exit", "entrance", "growth"]
SOURCE_PRODUCERS["centre_exit"].update({
    "old_modules": list(NINE_CENTRE_ACCEPTED_MODULES),
    "old_keys": dict(NINE_CENTRE_KEYS),
    "old_blobs": dict(NINE_CENTRE_SOURCE_BLOBS),
    "old_donors": dict(NINE_CENTRE_MODULE_DONORS),
    "owner_pins": dict(NINE_CENTRE_OWNER_PINS),
})
SOURCE_PRODUCERS["entrance"].update({
    "old_modules": list(STRIP_ACCEPTED_MODULES),
    "old_keys": dict(STRIP_ACCEPTED_KEYS),
    "old_blobs": dict(STRIP_ACCEPTED_SOURCE_BLOBS),
    "old_donors": {m: "next_nine" for m in STRIP_ACCEPTED_MODULES},
    "owner_pins": dict(NINE_CENTRE_OWNER_PINS),
})
SOURCE_PRODUCERS["growth"].update({
    "old_modules": ["P196.Foundations.LychrelDigitSums", "P196.Foundations.IncomingCarry"],
    "old_keys": {m: NINE_CENTRE_KEYS[m] for m in
                 ("P196.Foundations.LychrelDigitSums", "P196.Foundations.IncomingCarry")},
    "old_blobs": {m: NINE_CENTRE_SOURCE_BLOBS[m] for m in
                  ("P196.Foundations.LychrelDigitSums", "P196.Foundations.IncomingCarry")},
    "old_donors": {m: "neighbour" for m in
                   ("P196.Foundations.LychrelDigitSums", "P196.Foundations.IncomingCarry")},
    "owner_pins": {
        "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json":
            "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
    },
})
SOURCE_CENTRE_ACCEPTED_MODULES = list(NINE_CENTRE_ACCEPTED_MODULES)
SOURCE_CENTRE_KEYS = dict(NINE_CENTRE_KEYS)
SOURCE_CENTRE_SOURCE_BLOBS = dict(NINE_CENTRE_SOURCE_BLOBS)
SOURCE_CENTRE_MODULE_DONORS = {m: "centre_exit" for m in NINE_CENTRE_ACCEPTED_MODULES}
SOURCE_CENTRE_OWNER_PINS = dict(NINE_CENTRE_OWNER_PINS)
for _source_tag in SOURCE_CENTRE_TAGS:
    _source_spec = SOURCE_PRODUCERS[_source_tag]
    _source_spec["metadata"]["source_git_blobs"] = dict(_source_spec["blobs"])
    _source_spec["metadata"]["accepted_replay_keys"] = dict(_source_spec["keys"])
    SOURCE_CENTRE_ACCEPTED_MODULES.extend(_source_spec["modules"])
    SOURCE_CENTRE_KEYS.update(_source_spec["keys"])
    SOURCE_CENTRE_SOURCE_BLOBS.update(_source_spec["blobs"])
    SOURCE_CENTRE_MODULE_DONORS.update({m: _source_tag for m in _source_spec["modules"]})
    SOURCE_CENTRE_OWNER_PINS.update(_source_spec["owner_pins"])
del _source_tag, _source_spec
SOURCE_CENTRE_SUPPORT_FILES = {
    SOURCE_CENTRE_PACKET + "/growth_authority.py": "63cec09d605563336b9dd36e6d72322af23cd076",
}
SOURCE_CENTRE_ABSENT_IMPORTS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
]


def require_source_centre_producer_pins():
    require(SOURCE_CENTRE_TAGS == ["centre_exit", "entrance", "growth"],
            "Wrong original SourceCentre donor order")
    for tag in SOURCE_CENTRE_TAGS:
        spec = SOURCE_PRODUCERS[tag]
        metadata = spec["metadata"]
        require(metadata["tag"] == tag, "Original producer tag mismatch")
        for name in ("source_commit", "base_commit"):
            require(isinstance(metadata[name], str)
                    and re.fullmatch(r"[0-9a-f]{40}", metadata[name]),
                    "Pending original producer identity: " + tag + "/" + name)
        for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
            require(type(metadata[name]) is int and metadata[name] > 0,
                    "Pending original producer identity: " + tag + "/" + name)
        require(metadata["name"] == spec["artifact_prefix"] + str(metadata["run_id"])
                + "-" + str(metadata["run_attempt"]),
                "Original producer artifact name mismatch")
        require(isinstance(metadata["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
                "Pending original producer ZIP identity")
        for name in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
            pin = metadata[name]
            require(type(pin["bytes"]) is int and pin["bytes"] > 0
                    and isinstance(pin["sha256"], str)
                    and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                    "Pending original producer receipt: " + tag + "/" + name)
        require(set(spec["blobs"]) == set(spec["keys"]) == set(spec["imports"])
                == set(spec["modules"])
                and metadata["source_git_blobs"] == spec["blobs"]
                and metadata["accepted_replay_keys"] == spec["keys"],
                "Original producer source/key/import coverage mismatch")
        for module in spec["modules"]:
            require(isinstance(spec["blobs"][module], str)
                    and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module])
                    and isinstance(spec["keys"][module], str)
                    and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]),
                    "Pending original producer accepted source/key: " + module)
        require(len(spec["fixed_files"]) == 7,
                "Exactly seven original producer wrappers required")
        for name, blob in spec["fixed_files"].items():
            require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                    "Pending original producer wrapper: " + tag + "/" + name)
        expected = {"centre_exit": (1, 3), "entrance": (1, 2), "growth": (2, 3)}[tag]
        require(metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"]
                == len(spec["modules"]) == expected[0]
                and metadata["expected_audited_endpoints"] == len(spec["audits"]) == expected[1],
                "Original producer complete acceptance scope changed")


def require_source_centre_target_pins():
    require(len(SOURCE_CENTRE_MODULES) == 1 and len(SOURCE_CENTRE_AUDITS) == 3
            and set(SOURCE_CENTRE_BLOBS) == set(SOURCE_CENTRE_IMPORTS)
            == set(SOURCE_CENTRE_ENDPOINTS) == set(SOURCE_CENTRE_MODULES),
            "SourceCentre requires one module and three audits")
    require(len(SOURCE_CENTRE_ACCEPTED_MODULES) == 41
            and len(set(SOURCE_CENTRE_ACCEPTED_MODULES)) == 41
            and set(SOURCE_CENTRE_KEYS) == set(SOURCE_CENTRE_SOURCE_BLOBS)
            == set(SOURCE_CENTRE_MODULE_DONORS) == set(SOURCE_CENTRE_ACCEPTED_MODULES),
            "Exact41-input SourceCentre closure required")
    require(SOURCE_CENTRE_IMPORTS[SOURCE_CENTRE] == [
        SOURCE_PRODUCERS["entrance"]["modules"][0],
        SOURCE_PRODUCERS["growth"]["modules"][0],
        NINE_CENTRE,
        SOURCE_PRODUCERS["growth"]["modules"][1],
    ], "Reviewed four-import order changed")
    require([sum(d == tag for d in SOURCE_CENTRE_MODULE_DONORS.values())
             for tag in SOURCE_CENTRE_TAGS] == [38, 1, 2],
            "Wrong original38/1/2 source-product selection")
    require(len(SOURCE_CENTRE_OWNER_PINS) == 31
            and set(SOURCE_CENTRE_SUPPORT_FILES)
            == {SOURCE_CENTRE_PACKET + "/growth_authority.py"}
            and SOURCE_CENTRE_SUPPORT_FILES[SOURCE_CENTRE_PACKET + "/growth_authority.py"]
            == "63cec09d605563336b9dd36e6d72322af23cd076",
            "Original ownership or local authority helper changed")
    for module, blob in SOURCE_CENTRE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Fresh SourceCentre source remains pending: " + module)
    for module in SOURCE_CENTRE_ACCEPTED_MODULES:
        require(isinstance(SOURCE_CENTRE_SOURCE_BLOBS[module], str)
                and re.fullmatch(r"[0-9a-f]{40}", SOURCE_CENTRE_SOURCE_BLOBS[module])
                and isinstance(SOURCE_CENTRE_KEYS[module], str)
                and re.fullmatch(r"[0-9a-f]{64}", SOURCE_CENTRE_KEYS[module]),
                "Pending original accepted input identity: " + module)


def source_producer_metadata(tag):
    require(tag in SOURCE_CENTRE_TAGS, "Unknown original SourceCentre producer")
    return json.loads(json.dumps(SOURCE_PRODUCERS[tag]["metadata"]))


def source_producer_receipt(tag):
    spec = SOURCE_PRODUCERS[tag]
    return {
        **source_producer_metadata(tag),
        "validated_fresh_modules": list(spec["modules"]),
        "validated_fresh_keys": dict(spec["keys"]),
        "validated_audited_endpoints": list(spec["audits"]),
        "official_acceptance": True,
    }


def source_centre_input_path(module, relative):
    require(module in SOURCE_CENTRE_ACCEPTED_MODULES,
            "Unknown selected SourceCentre input")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected original SourceCentre input member")
    return relative


def read_source_centre_outer_packet(directory, tag):
    spec = SOURCE_PRODUCERS[tag]
    metadata = source_producer_metadata(tag)
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original " + tag + " binding")
    binding = parse_json(raw, "Original " + tag + " binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original producer archive identity or completeness mismatch")
    names = set(CONTROLS + [LEDGER, spec["report"], spec["acceptance"], spec["intake"]])
    names.update(spec["fixed_files"])
    for module in [*spec["old_modules"], *spec["modules"]]:
        names.update([source_path(module), *build_paths(module)])
    payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original " + tag + " member " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original " + tag + " receipt " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original producer wrapper changed: " + name)
    return payload, binding


def load_growth_original_authority(root):
    name = SOURCE_CENTRE_PACKET + "/growth_authority.py"
    data = regular_bytes(root, name)
    require(git_blob(data) == SOURCE_CENTRE_SUPPORT_FILES[name],
            "Pinned original Growth authority helper changed")
    spec = importlib.util.spec_from_file_location(
        "serotine90_original_growth_authority", safe_path(root, name))
    require(spec is not None and spec.loader is not None, "Original Growth authority unavailable")
    authority = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(authority)
    authority.require_producer_acceptance_pins()
    return authority


def read_source_growth_history(directory, root, outer_payload, binding, parser):
    authority = load_growth_original_authority(root)
    payload, original_binding = authority.read_empty_seven_packet(
        safe_path(directory, "original/neighbour"))
    for name in CONTROLS:
        require(payload[name] == outer_payload[name] == regular_bytes(root, name),
                "Original Growth canonical control differs: " + name)
    report, acceptance, ledger = authority.validate_producer(payload, parser)
    authority.validate_foundation(payload, report, acceptance, parser)
    authorities = authority.validate_early_inputs(payload, report, acceptance, ledger, parser)
    authorities.update({m: authority.PRODUCER_REPORT for m in authority.PRODUCER_MODULES})
    preservation = authority.validate_neighbour_transport(payload, acceptance, ledger)
    bind_centre_predecessor(outer_payload, binding, "original/neighbour/", payload)
    for module in SOURCE_PRODUCERS["growth"]["old_modules"]:
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == payload[name],
                    "Growth producer changed an original accepted input: " + name)
    return {
        "authority": authority, "payload": payload, "binding": original_binding,
        "report": report, "acceptance": acceptance, "ledger": ledger,
        "authorities": authorities, "preservation": preservation,
    }



def read_source_centre_history(directory, root, outer_payload, binding):
    directories = {
        "nearest": safe_path(directory, "original/nearest"),
        "strip": safe_path(directory, "original/strip"),
    }
    raw_payloads, bindings = {}, {}
    for tag in ("nearest", "strip"):
        raw_payloads[tag], bindings[tag] = read_centre_outer_packet(directories[tag], tag)
    (nearest_seven, nearest_alternation, nearest_structure, nearest_state21,
     _, nearest_seven_raw) = read_seven_packet(safe_path(directories["nearest"], SEVEN_PREFIX))
    (next_payload, next_seven, next_alternation, next_structure,
     next_state21, _, next_raw) = read_next_nine_packet(
        safe_path(directories["strip"], NEXT_NINE_PREFIX))
    bind_centre_predecessor(raw_payloads["nearest"], bindings["nearest"],
                           SEVEN_PREFIX, nearest_seven_raw)
    bind_centre_predecessor(raw_payloads["strip"], bindings["strip"],
                           NEXT_NINE_PREFIX, next_raw)
    next_seven_raw = {
        name[len(SEVEN_PREFIX):]: data for name, data in next_raw.items()
        if name.startswith(SEVEN_PREFIX)
    }
    require(set(nearest_seven_raw) == set(next_seven_raw)
            and all(data == next_seven_raw[name] for name, data in nearest_seven_raw.items()),
            "The two original producers do not retain identical shared SevenEight authorities")
    require(set(nearest_seven) == set(next_seven)
            and all(data == next_seven[name] for name, data in nearest_seven.items()),
            "Shared predecessor normalized source/object authority changed")
    for module in NEAREST_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payloads["nearest"][name] == nearest_seven[name],
                    "Nearest producer changed original dependency " + name)
    for module in STRIP_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payloads["strip"][name] == next_payload[name],
                    "Strip producer changed original dependency " + name)
    for name in CONTROLS:
        data = regular_bytes(root, name)
        require(data == raw_payloads["nearest"][name] == raw_payloads["strip"][name]
                == nearest_seven[name] == next_payload[name],
                "Canonical control differs across checkout or original producers: " + name)
        if name in CONTROL_PINS:
            require(sha(data) == CONTROL_PINS[name], "Canonical control hash mismatch")
    require(regular_bytes(root, "lean/lean-toolchain").decode().strip() == TOOLCHAIN,
            "Pinned toolchain mismatch")
    spec = importlib.util.spec_from_file_location(
        "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
    require(spec is not None and spec.loader is not None, "Pinned source parser unavailable")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    validate_producer(nearest_state21, parser)
    prior_authorities = validate_prior_authorities(nearest_state21)
    validate_structure_producer(nearest_structure, nearest_state21, parser)
    alternation_raw = {
        name[len(ALTERNATION_PREFIX):]: data
        for name, data in nearest_seven_raw.items() if name.startswith(ALTERNATION_PREFIX)
    }
    validate_alternation_producer(
        nearest_alternation, nearest_structure, nearest_state21, alternation_raw, parser)
    validate_seven_producer(
        nearest_seven, nearest_alternation, nearest_seven_raw, parser)
    validate_next_nine_producer(next_payload, next_seven, next_raw, parser)
    nearest_report, nearest_acceptance, nearest_ledger = validate_centre_original_producer(
        "nearest", raw_payloads["nearest"], nearest_seven, nearest_seven_raw, parser)
    strip_report, strip_acceptance, strip_ledger = validate_centre_original_producer(
        "strip", raw_payloads["strip"], next_payload, next_raw, parser)
    shared_modules = set(NEAREST_COMPLETE_MODULES) & set(STRIP_COMPLETE_MODULES)
    require(len(shared_modules) == 29, "Wrong common accepted source closure")
    for module in shared_modules:
        for name in [source_path(module), *build_paths(module)]:
            require(raw_payloads["nearest"][name] == raw_payloads["strip"][name],
                    "The two original producers disagree on a shared accepted input " + name)
    authority_paths = {
        module: SEVEN_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STATE21_PREFIX + name
        for module, name in prior_authorities.items()
    }
    authority_paths[SOURCE_NEIGHBOURS] = (
        SEVEN_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STATE21_PREFIX + PRODUCER_REPORT)
    authority_paths.update({
        module: SEVEN_PREFIX + ALTERNATION_PREFIX + STRUCTURE_PREFIX + STRUCTURE_REPORT
        for module in STRUCTURE_MODULES
    })
    authority_paths.update({
        module: SEVEN_PREFIX + ALTERNATION_PREFIX + ALTERNATION_REPORT
        for module in ALTERNATION_MODULES
    })
    authority_paths.update({module: SEVEN_PREFIX + SEVEN_REPORT for module in SEVEN_MODULES})
    authority_paths[NEAREST_CENTRE] = NEAREST_PRODUCER_REPORT
    require(set(authority_paths) == set(NEAREST_COMPLETE_MODULES),
            "Incomplete Nearest35 original authority map")
    authorities = {
        module: {"donor": "nearest", "path": path}
        for module, path in authority_paths.items()
    }
    authorities[NEXT_NINE] = {"donor": "strip", "path": NEXT_NINE_PREFIX + NEXT_NINE_REPORT}
    authorities[SEVEN_EIGHT_NINE_STRIP] = {"donor": "strip", "path": STRIP_PRODUCER_REPORT}
    require(set(authorities) == set(NINE_CENTRE_ACCEPTED_MODULES)
            and all(row["path"] in raw_payloads[row["donor"]] for row in authorities.values()),
            "Incomplete physical37-module acceptance authority")

    for tag in ("nearest", "strip"):
        bind_centre_predecessor(outer_payload, binding, "original/" + tag + "/", raw_payloads[tag])
    for module in NINE_CENTRE_ACCEPTED_MODULES:
        old_payload = raw_payloads[NINE_CENTRE_MODULE_DONORS[module]]
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == old_payload[name],
                    "CentreExit producer changed an accepted input: " + name)
    return {
        "raw_payloads": raw_payloads, "bindings": bindings, "authorities": authorities,
        "parser": parser, "nearest_ledger": nearest_ledger, "strip_ledger": strip_ledger,
        "next_payload": next_payload, "next_raw": next_raw,
        "nearest_seven": nearest_seven, "nearest_seven_raw": nearest_seven_raw,
    }


def read_source_entrance_history(directory, outer_payload, binding, history):
    (next_payload, next_seven, next_alternation, next_structure,
     next_state21, _, next_raw) = read_next_nine_packet(
        safe_path(directory, NEXT_NINE_PREFIX))
    require(set(next_raw) == set(history["next_raw"])
            and all(data == history["next_raw"][name] for name, data in next_raw.items()),
            "Entrance and CentreExit retain different original NextNine authority")
    require(set(next_payload) == set(history["next_payload"])
            and all(data == history["next_payload"][name]
                    for name, data in next_payload.items()),
            "Entrance original normalized accepted source/object history differs")
    bind_centre_predecessor(outer_payload, binding, NEXT_NINE_PREFIX, next_raw)
    for module in SOURCE_PRODUCERS["entrance"]["old_modules"]:
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == next_payload[name],
                    "Entrance producer changed an original accepted input: " + name)
    return {"payload": next_payload, "raw": next_raw}



def validate_source_centre_producer(tag, payload, predecessor_payload, parser):
    spec = SOURCE_PRODUCERS[tag]
    metadata = source_producer_metadata(tag)
    modules, keys, audits = spec["modules"], spec["keys"], spec["audits"]
    count, audit_count = len(modules), len(audits)
    old_modules, old_keys = spec["old_modules"], spec["old_keys"]
    product_count = 7 * len(old_modules)
    report = parse_json(payload[spec["report"]], "Original " + tag + " report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == count
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original complete producer selected scope mismatch: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == count
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == keys,
            "Original producer lacks its complete first SAME-object replays: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == audits and set(audit["observed_axioms"]) == set(audits),
            "Original ordered producer endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original producer axiom")
    ledger = parse_json(payload[LEDGER], "Original " + tag + " accepted ledger")
    predecessor = parse_json(predecessor_payload[LEDGER], "Original predecessor ledger")
    require(all(module not in predecessor for module in modules)
            and ledger == {**predecessor, **keys},
            "Original ledger differs from genuine predecessor plus fresh keys")
    require(all(module not in ledger for module in SOURCE_CENTRE_MODULES),
            "Fresh SourceCentre already occurs in an original ledger")
    for module in modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == keys[module] == ledger[module],
                "Original source/object/trace identity mismatch: " + module)
    acceptance = parse_json(payload[spec["acceptance"]], "Original producer acceptance")
    require(acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == keys
            and acceptance["audited_endpoints"] == audits
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == product_count
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == spec["provenance_only_modules"],
            "Original whole producer success receipt mismatch: " + tag)
    products = {name for module in old_modules for name in build_paths(module)}
    fresh_products = {name: record(payload[name])
                      for module in modules for name in build_paths(module)}
    require(len(fresh_products) == 7 * count
            and acceptance["fresh_build_products"] == fresh_products,
            "Original producer fresh product identities differ")
    intake = parse_json(payload[spec["intake"]], "Original producer intake")
    manifest_name = spec["packet"] + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original producer manifest")
    require(intake["status"] == spec["old_success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == audits
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == spec["old_donors"]
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["provenance_only_modules"] == spec["provenance_only_modules"]
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"] ==
                [name for module in modules for name in build_paths(module)]
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original input scope or first-build absence mismatch")
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["accepted_dependencies"] == old_keys
            and manifest["dependency_donors"] == spec["old_donors"]
            and manifest["ownership_file_blobs"] == spec["owner_pins"]
            and manifest["endpoints"] == audits
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == count
            and manifest["expected_audited_endpoints"] == audit_count
            and manifest["expected_imported_project_modules"] == len(old_modules)
            and [row["module"] for row in manifest["targets"]] == modules,
            "Original pinned manifest scope mismatch")
    for row in manifest["targets"]:
        module = row["module"]
        require(row["source_git_blob"] == spec["blobs"][module]
                and row["source_path"] == source_path(module)
                and row["imports"] == spec["imports"][module]
                and row["endpoints"] == [n for n in audits if n.startswith(module + ".")],
                "Original manifest target identity mismatch")
    require(set(intake["acceptance_authorities"]) == set(old_modules)
            and set(intake["provenance_only_acceptance_authorities"])
            == set(spec["provenance_only_modules"])
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and len(products) == product_count
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original accepted-product or authority inventory mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original unchanged dependency " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original unchanged dependency fingerprint " + name)
    check_record(predecessor_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original installed genuine ledger")
    check_record(predecessor_payload[LEDGER], intake["live_ledger"],
                 "Original declared genuine ledger")
    donor = {"centre_exit": "nearest", "entrance": "next_nine", "growth": "neighbour"}[tag]
    require(intake["live_ledger"]["donor"] == donor
            and intake["live_ledger"]["entries_synthesized"] == 0,
            "Original live-ledger origin mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(old_modules), "Original dependency identity coverage differs")
    for module in old_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == spec["old_blobs"][module] and key == old_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
                }, "Original producer changed an accepted input: " + module)
    for module, key in SOURCE_CENTRE_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original partial ledger conflicts with an accepted source/object")
    for name, original in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], original, "Original protected producer file " + name)
    return report, acceptance, intake, ledger



def validate_source_centre_receipt_history(tag, payload, acceptance, intake, history,
                                         entrance_history, growth_history):
    spec = SOURCE_PRODUCERS[tag]
    if tag == "centre_exit":
        original = history["raw_payloads"]
        require(intake["used_original_files"] == {
                    old_tag: {name: record(data) for name, data in values.items()}
                    for old_tag, values in original.items()},
                "CentreExit original consumed-member inventory changed")
        expected_paths = {
            module: {name: centre_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in NINE_CENTRE_ACCEPTED_MODULES
        }
        require(intake["dependency_original_files"] == expected_paths
                and intake["acceptance_authorities"] == history["authorities"]
                and intake["shared_original_source_product_sets"] ==
                    sorted(set(NEAREST_COMPLETE_MODULES) & set(STRIP_COMPLETE_MODULES)),
                "CentreExit predecessor authority or shared-set mapping changed")
        expected_receipts = {
            "producer": {
                **centre_producer_metadata("strip"),
                "validated_fresh_modules": list(STRIP_PRODUCER_MODULES),
                "validated_fresh_keys": dict(STRIP_PRODUCER_KEYS),
                "validated_audited_endpoints": list(STRIP_AUDITS), "official_acceptance": True,
            },
            "nearest_producer": {
                **centre_producer_metadata("nearest"),
                "validated_fresh_modules": list(NEAREST_PRODUCER_MODULES),
                "validated_fresh_keys": dict(NEAREST_PRODUCER_KEYS),
                "validated_audited_endpoints": list(NEAREST_PRODUCER_AUDITS), "official_acceptance": True,
            },
        }
        for field, receipt in expected_receipts.items():
            require(intake[field] == receipt, "CentreExit original producer receipt changed")
        require(acceptance["original_strip_producer"] == expected_receipts["producer"]
                and acceptance["original_nearest_producer"] == expected_receipts["nearest_producer"],
                "CentreExit success lost original producer authorities")
        separate = {m: NINE_CENTRE_KEYS[m] for m in (NEXT_NINE, SEVEN_EIGHT_NINE_STRIP)}
        require(intake["separately_accepted_keys_absent_from_live_ledger"] == separate
                and acceptance["separately_accepted_keys_absent_from_live_ledger"] == separate
                and acceptance["original_live_ledger_donor"] == "nearest"
                and acceptance["original_live_ledger_bytes"] == len(original["nearest"][LEDGER])
                and acceptance["original_live_ledger_sha256"] == sha(original["nearest"][LEDGER])
                and acceptance["ledger_entries_synthesized"] == 0,
                "CentreExit genuine partial-ledger receipt changed")
        for old_tag, raw in original.items():
            require(intake["original_bindings"][old_tag] == record(raw["artifact-bindings.json"])
                    and intake["preserved_original_ledgers"][old_tag] == {
                        "donor": old_tag, "path": LEDGER, **record(raw[LEDGER]),
                        "installed_as_live_ledger": old_tag == "nearest",
                    }, "CentreExit retained predecessor ledger or binding changed")
    elif tag == "entrance":
        require(intake["used_original_files"] ==
                {name: record(data) for name, data in entrance_history["raw"].items()},
                "Entrance original consumed-member inventory changed")
        require(intake["dependency_original_files"] == {
            module: {name: strip_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in STRIP_ACCEPTED_MODULES
        }, "Entrance original dependency location changed")
    else:
        require(tag == "growth", "Unknown producer receipt history")
        authority = growth_history["authority"]
        require(intake["used_original_files"] ==
                {name: record(data) for name, data in growth_history["payload"].items()},
                "Growth original consumed-member inventory changed")
        require(intake["dependency_original_files"] == {
            module: {name: authority.growth_nine_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in spec["old_modules"]
        }, "Growth original dependency locations changed")
        expected = {
            **authority.neighbour_donor_metadata(),
            "validated_fresh_modules": list(authority.PRODUCER_MODULES),
            "validated_fresh_keys": dict(authority.PRODUCER_ACCEPTED_KEYS),
            "validated_audited_endpoints": list(authority.PRODUCER_ENDPOINTS),
            "official_acceptance": True,
        }
        early = {
            row["path"]: {"source_commit": row["commit"], "modules": row["modules"]}
            for row in authority.EARLY_AUTHORITY_ROWS
        }
        require(intake["producer"] == expected
                and acceptance["original_neighbour_producer"] == expected
                and intake["producer_preservation"] == growth_history["preservation"]
                and acceptance["original_producer_preservation"] == growth_history["preservation"]
                and intake["early_authority_sources"] == early
                and acceptance["original_early_acceptance_authorities"] == early
                and intake["acceptance_authorities"] ==
                    {m: growth_history["authorities"][m] for m in spec["old_modules"]}
                and intake["provenance_only_acceptance_authorities"] ==
                    {m: growth_history["authorities"][m] for m in spec["provenance_only_modules"]},
                "Growth success lost its complete original Neighbour and early authority")
        return
    next_receipt = {
        **next_nine_donor_metadata(),
        "validated_fresh_modules": list(NEXT_NINE_MODULES),
        "validated_fresh_keys": dict(NEXT_NINE_REPLAY_KEYS),
        "validated_audited_endpoints": list(NEXT_NINE_AUDITS), "official_acceptance": True,
    }
    next_field = "next_nine_producer" if tag == "centre_exit" else "producer"
    require(intake[next_field] == next_receipt
            and acceptance["original_next_nine_producer"] == next_receipt
            and intake["seven_eight_producer"] == seven_producer_metadata()
            and acceptance["original_seven_eight_producer"] == seven_producer_metadata(),
            "Original success lost its NextNine or SevenEight authority")
    for intake_field, acceptance_field, expected in (
            ("alternation_producer", "original_alternation_producer", alternation_producer_metadata()),
            ("structure_producer", "original_structural_producer", structure_producer_metadata()),
            ("state21_producer", "original_state21_producer", state21_producer_metadata())):
        require(intake[intake_field] == expected and acceptance[acceptance_field] == expected,
                "Original success lost a predecessor authority: " + intake_field)



# Guarded6701 packet. SourceCentre acceptance is a future original authority.
EVEN_SOURCE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre"
EVEN_SOURCE_RUNTIME = "serotine90-seven-eight-even-source-centre"
EVEN_SOURCE_PROJECT = "Actual196ZeroGapSevenEightEvenSourceCentre"
EVEN_SOURCE_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_EVEN_SOURCE_CENTRE_IMPORTS_READY"
EVEN_SOURCE_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre"
]
EVEN_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "cf7e5d6fb63debf293990858f2b09e9c0ead4e2b",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "899f58382edb0ae269da4889b971b6b6f1043d90",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "077037f4d6d6c2dfbbaa93c46765652aa8ac1423"
}
EVEN_SOURCE_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass"
    ]
}
EVEN_SOURCE_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles.physical_seven_eight_even_centre_profiles"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass.growth_complementary_odd_profile_mod_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_seven_eight_even_source_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_four_marker_seven_eight_even_source_centre"
    ]
}
EVEN_SOURCE_AUDITS = [endpoint for module in EVEN_SOURCE_MODULES for endpoint in EVEN_SOURCE_ENDPOINTS[module]]
SOURCE_CENTRE_PRODUCER = {
    "metadata": {
        "tag": "source_centre",
        "id": 17828091123,
        "run_id": 51732168456,
        "run_attempt": 1,
        "name": "serotine90-seven-eight-source-centre-evidence-51732168456-1",
        "source_commit": "5084c6f907c30b0d79ef2c6bea00fac6945d25be",
        "base_commit": "eeb5a5687be4c4918eafb7875b7ea2d7ca703ec0",
        "zip_bytes": 440508285,
        "sha256": "7aee08015d525cd22166de7c1eabfadf856f08cf2515774ba4642f7c61339ec7",
        "binding_count": 6860,
        "binding_pin": {
            "bytes": 1842156,
            "sha256": "0d00e6b32f19f2c0675ddf83b4cf822e135cad996247555495e844893a9b1b5d"
        },
        "report_pin": {
            "bytes": 811279,
            "sha256": "38affc941a6aa5d4472c3dbe93e016dc8b33050c840c89ab629a2f537e29965d"
        },
        "acceptance_pin": {
            "bytes": 47452,
            "sha256": "499d1f8dc35924bb521fdfce99ceee774f8288dc0424bec0fb92eee7adcf654f"
        },
        "ledger_pin": {
            "bytes": 3975,
            "sha256": "d331f6220e5f2ce052f8fec89d18f378e5b8e751cb327fff2e4def5eb5835918"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 3
    },
    "artifact_prefix": "serotine90-seven-eight-source-centre-evidence-",
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "2f7c8c3c6a5d8f9faaf0ae592087d4100cad7898"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": "331fa222ab3f513c38d37a877b03ed87a093fda855fe64cc37296f93b8e8cd5e"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_seven_eight_source_odd_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_four_marker_seven_eight_source_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre.physical_four_marker_seven_eight_source_centre_bound"
    ],
    "project": "Actual196ZeroGapSevenEightSourceCentre",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre",
    "report": "serotine90-seven-eight-source-centre-verification.json",
    "acceptance": "serotine90-seven-eight-source-centre-acceptance.json",
    "intake": "serotine90-seven-eight-source-centre-intake.json",
    "log": "serotine90-seven-eight-source-centre-verification.log",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/restore_inputs.py": "5f08ab61a37cb9a5de2e2b334edbc1022b80ceb7",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/preflight.py": "0724453f032a49841c764eea6a57b8e06b5aaaef",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/check_result.py": "266f84efd925c8e11c859ceeab65f3f1860b8ac7",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/collect_evidence.py": "09f5ebe2d49027a1e627f7c648ba76eb7f7606a6",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/candidate-inputs.json": "079bc3ee7b86fc92bfc29a10245a16f031fb443f",
        ".github/workflows/research-serotine90-seven-eight-source-centre.yml": "8df67c06d6dc5a0e41b145b8c3919033cb2d310c",
        "lean/registry.d/Actual196ZeroGapSevenEightSourceCentre.json": "518a14ad83c02fd5e272e054489fa72465af8a70"
    },
    "source_checkpoint": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre/ZeroGapSevenEightSourceCentre.lean.txt"
}
EVEN_SOURCE_ACCEPTED_MODULES = [*SOURCE_CENTRE_ACCEPTED_MODULES, *SOURCE_CENTRE_MODULES]
EVEN_SOURCE_ACCEPTED_KEYS = {**SOURCE_CENTRE_KEYS, **SOURCE_CENTRE_PRODUCER["keys"]}
EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS = {**SOURCE_CENTRE_SOURCE_BLOBS, **SOURCE_CENTRE_PRODUCER["blobs"]}
EVEN_SOURCE_MODULE_DONORS = {m: "source_centre" for m in EVEN_SOURCE_ACCEPTED_MODULES}
EVEN_SOURCE_OWNER_PINS = dict(SOURCE_CENTRE_OWNER_PINS)
EVEN_SOURCE_SUPPORT_FILES = dict(SOURCE_CENTRE_SUPPORT_FILES)
EVEN_SOURCE_ABSENT_IMPORTS = list(SOURCE_CENTRE_ABSENT_IMPORTS)


def require_completed_source_centre_pins():
    require_producer_acceptance_pins()
    require_structure_acceptance_pins()
    require_target_source_pin()
    require_alternation_acceptance_pins()
    require_seven_target_pins()
    require_seven_acceptance_pins()
    require_next_nine_target_pins()
    require_next_nine_acceptance_pins()
    require_centre_producer_pins()
    require_source_centre_producer_pins()
    require_source_centre_target_pins()
    spec = SOURCE_CENTRE_PRODUCER
    metadata = spec["metadata"]
    require(metadata["tag"] == "source_centre", "Wrong completed SourceCentre producer tag")
    for name in ("source_commit", "base_commit"):
        require(isinstance(metadata[name], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[name]),
                "SourceCentre acceptance remains pending: " + name)
    for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[name]) is int and metadata[name] > 0,
                "SourceCentre acceptance remains pending: " + name)
    require(metadata["name"] == spec["artifact_prefix"] + str(metadata["run_id"])
            + "-" + str(metadata["run_attempt"]), "Original SourceCentre artifact mismatch")
    require(isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
            "SourceCentre original ZIP identity remains pending")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "SourceCentre original receipt remains pending: " + field)
    require(spec["modules"] == SOURCE_CENTRE_MODULES
            and spec["blobs"] == SOURCE_CENTRE_BLOBS
            and spec["imports"] == SOURCE_CENTRE_IMPORTS
            and spec["audits"] == SOURCE_CENTRE_AUDITS
            and set(spec["keys"]) == set(spec["modules"])
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"],
            "Original SourceCentre source/interface identity mismatch")
    for module in spec["modules"]:
        require(isinstance(spec["blobs"][module], str)
                and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module])
                and isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]),
                "SourceCentre accepted source/key remains pending")
    require(len(spec["fixed_files"]) == 7, "Seven original SourceCentre wrappers required")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "SourceCentre original wrapper remains pending: " + name)
    require(metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 3,
            "Complete original SourceCentre1/3 acceptance required")


def require_even_source_target_pins():
    require(len(EVEN_SOURCE_MODULES) == len(set(EVEN_SOURCE_MODULES)) == 3
            and len(EVEN_SOURCE_AUDITS) == 4
            and set(EVEN_SOURCE_BLOBS) == set(EVEN_SOURCE_IMPORTS)
            == set(EVEN_SOURCE_ENDPOINTS) == set(EVEN_SOURCE_MODULES),
            "The6701 packet requires exactly three targets and four audits")
    require(len(EVEN_SOURCE_ACCEPTED_MODULES) == len(set(EVEN_SOURCE_ACCEPTED_MODULES)) == 42
            and set(EVEN_SOURCE_ACCEPTED_KEYS) == set(EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS)
            == set(EVEN_SOURCE_MODULE_DONORS) == set(EVEN_SOURCE_ACCEPTED_MODULES)
            and set(EVEN_SOURCE_MODULE_DONORS.values()) == {"source_centre"},
            "Exactly42 original SourceCentre inputs required")
    require(set(EVEN_SOURCE_MODULES).isdisjoint(EVEN_SOURCE_ACCEPTED_MODULES),
            "Fresh6701 target overlaps an original input")
    require(len(EVEN_SOURCE_OWNER_PINS) == 31
            and EVEN_SOURCE_SUPPORT_FILES == SOURCE_CENTRE_SUPPORT_FILES
            and EVEN_SOURCE_SUPPORT_FILES[SOURCE_CENTRE_PACKET + "/growth_authority.py"]
            == "63cec09d605563336b9dd36e6d72322af23cd076"
            and EVEN_SOURCE_ABSENT_IMPORTS == SOURCE_CENTRE_ABSENT_IMPORTS
            and len(EVEN_SOURCE_ABSENT_IMPORTS) == 5,
            "Original authority-helper path, ownership or partial-ledger contract changed")
    for module, blob in EVEN_SOURCE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Fresh reviewed source remains pending: " + module)
    for module in EVEN_SOURCE_ACCEPTED_MODULES:
        require(isinstance(EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS[module], str)
                and re.fullmatch(r"[0-9a-f]{40}", EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS[module])
                and isinstance(EVEN_SOURCE_ACCEPTED_KEYS[module], str)
                and re.fullmatch(r"[0-9a-f]{64}", EVEN_SOURCE_ACCEPTED_KEYS[module]),
                "Original accepted input remains pending: " + module)


def even_source_donor_metadata():
    return json.loads(json.dumps(SOURCE_CENTRE_PRODUCER["metadata"]))


def even_source_producer_receipt():
    return {
        **even_source_donor_metadata(),
        "validated_fresh_modules": list(SOURCE_CENTRE_MODULES),
        "validated_fresh_keys": dict(SOURCE_CENTRE_PRODUCER["keys"]),
        "validated_audited_endpoints": list(SOURCE_CENTRE_AUDITS),
        "official_acceptance": True,
    }


def even_source_input_path(module, relative):
    require(module in EVEN_SOURCE_ACCEPTED_MODULES, "Unknown original6701 input")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected original6701 source/product member")
    return relative


def read_even_source_original_packet(directory):
    spec = SOURCE_CENTRE_PRODUCER
    metadata = even_source_donor_metadata()
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original SourceCentre binding")
    binding = parse_json(raw, "Original SourceCentre binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original SourceCentre archive identity or completeness mismatch")
    names = set(CONTROLS + [LEDGER, spec["report"], spec["acceptance"],
                            spec["intake"], spec["log"], spec["source_checkpoint"]])
    names.update(spec["fixed_files"])
    names.update(name for name in binding["files"] if name.startswith(spec["packet"] + "/"))
    names.update(SOURCE_CENTRE_OWNER_PINS)
    names.update(SOURCE_CENTRE_SUPPORT_FILES)
    for module in EVEN_SOURCE_ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original SourceCentre member " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original SourceCentre receipt " + name)
    for name, blob in {**spec["fixed_files"], **SOURCE_CENTRE_SUPPORT_FILES,
                       **SOURCE_CENTRE_OWNER_PINS}.items():
        require(git_blob(payload[name]) == blob, "Original SourceCentre protected file changed: " + name)
    return payload, binding


def read_even_source_predecessor_history(directory, root, outer_payload, binding):
    directories = {tag: safe_path(directory, "original/" + tag) for tag in SOURCE_CENTRE_TAGS}
    raw_payloads, bindings = {}, {}
    for tag in SOURCE_CENTRE_TAGS:
        raw_payloads[tag], bindings[tag] = read_source_centre_outer_packet(directories[tag], tag)
    history = read_source_centre_history(
        directories["centre_exit"], root, raw_payloads["centre_exit"], bindings["centre_exit"])
    parser = history["parser"]
    entrance_history = read_source_entrance_history(
        directories["entrance"], raw_payloads["entrance"], bindings["entrance"], history)
    growth_history = read_source_growth_history(
        directories["growth"], root, raw_payloads["growth"], bindings["growth"], parser)
    predecessor_payloads = {
        "centre_exit": history["raw_payloads"]["nearest"],
        "entrance": entrance_history["payload"],
        "growth": growth_history["payload"],
    }
    producer_results, original_ledgers = {}, {}
    for tag in SOURCE_CENTRE_TAGS:
        report, acceptance, original_intake, ledger = validate_source_centre_producer(
            tag, raw_payloads[tag], predecessor_payloads[tag], parser)
        validate_source_centre_receipt_history(
            tag, raw_payloads[tag], acceptance, original_intake,
            history, entrance_history, growth_history)
        producer_results[tag] = (report, acceptance, original_intake)
        original_ledgers[tag] = ledger
    live_ledger = original_ledgers["centre_exit"]
    shared_modules = {}
    expected_shared_counts = {
        ("centre_exit", "entrance"): 30,
        ("centre_exit", "growth"): 2,
        ("entrance", "growth"): 2,
    }
    for (left, right), expected_count in expected_shared_counts.items():
        left_spec, right_spec = SOURCE_PRODUCERS[left], SOURCE_PRODUCERS[right]
        common = set(left_spec["old_modules"] + left_spec["modules"]) & set(
            right_spec["old_modules"] + right_spec["modules"])
        require(len(common) == expected_count, "Wrong original shared module count")
        for module in common:
            for name in [source_path(module), *build_paths(module)]:
                require(raw_payloads[left][name] == raw_payloads[right][name],
                        "Original producers disagree on a shared source/product: " + name)
        shared_modules[left + "/" + right] = sorted(common)
    for name in CONTROLS:
        require(all(regular_bytes(root, name) == values[name]
                    for values in raw_payloads.values()),
                "Original producers disagree with checkout canonical control: " + name)
    authorities = {
        module: {
            "donor": "centre_exit",
            "path": "original/" + row["donor"] + "/" + row["path"],
        }
        for module, row in history["authorities"].items()
    }
    for tag in SOURCE_CENTRE_TAGS:
        spec = SOURCE_PRODUCERS[tag]
        authorities.update({m: {"donor": tag, "path": spec["report"]} for m in spec["modules"]})
    require(set(authorities) == set(SOURCE_CENTRE_ACCEPTED_MODULES)
            and all(row["path"] in raw_payloads[row["donor"]] for row in authorities.values()),
            "Incomplete physical41-input original acceptance authority")

    for tag in SOURCE_CENTRE_TAGS:
        bind_centre_predecessor(outer_payload, binding, "original/" + tag + "/", raw_payloads[tag])
    for module in SOURCE_CENTRE_ACCEPTED_MODULES:
        selected = raw_payloads[SOURCE_CENTRE_MODULE_DONORS[module]]
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == selected[name],
                    "SourceCentre changed an original accepted source/product: " + name)
    return {"raw_payloads": raw_payloads, "bindings": bindings, "history": history,
            "entrance_history": entrance_history, "growth_history": growth_history,
            "producer_results": producer_results, "original_ledgers": original_ledgers,
            "authorities": authorities, "shared_modules": shared_modules, "parser": parser}


def validate_even_source_original_producer(payload, predecessor_history):
    spec = SOURCE_CENTRE_PRODUCER
    metadata = even_source_donor_metadata()
    modules, keys, audits = spec["modules"], spec["keys"], spec["audits"]
    parser = predecessor_history["parser"]
    old_modules, old_keys = SOURCE_CENTRE_ACCEPTED_MODULES, SOURCE_CENTRE_KEYS
    predecessor_payload = predecessor_history["raw_payloads"]["centre_exit"]
    report = parse_json(payload[spec["report"]], "Original completed SourceCentre report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [SOURCE_CENTRE_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 3,
            "Original SourceCentre selected scope differs from1/3")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == keys,
            "Original SourceCentre lacks its first SAME-object replay")
    audit = report["endpoint_audits"][SOURCE_CENTRE_PROJECT]
    require(audit["requested"] == audits and set(audit["observed_axioms"]) == set(audits),
            "Original SourceCentre three ordered endpoint audits differ")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original SourceCentre axiom")
    ledger = parse_json(payload[LEDGER], "Original completed SourceCentre ledger")
    predecessor = parse_json(predecessor_payload[LEDGER], "Original SourceCentre predecessor ledger")
    require(all(module not in predecessor for module in modules)
            and ledger == {**predecessor, **keys}
            and all(module not in ledger for module in EVEN_SOURCE_ABSENT_IMPORTS)
            and all(module not in ledger for module in EVEN_SOURCE_MODULES),
            "SourceCentre ledger is not genuine predecessor plus its one fresh key")
    for module in modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == keys[module] == ledger[module]
                and source == payload[spec["source_checkpoint"]],
                "Original SourceCentre source/object/trace/checkpoint mismatch")
        printed = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
        qualified = [n if n.startswith(module + ".") else module + "." + n for n in printed]
        require(qualified == audits, "Original SourceCentre explicit audit declarations differ")
    acceptance = parse_json(payload[spec["acceptance"]], "Original SourceCentre acceptance")
    require(acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == keys
            and acceptance["audited_endpoints"] == audits
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 287
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == [],
            "Original complete SourceCentre acceptance mismatch")
    fresh_products = {name: record(payload[name]) for module in modules for name in build_paths(module)}
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original SourceCentre seven fresh products differ")
    intake = parse_json(payload[spec["intake"]], "Original SourceCentre intake")
    manifest_name = SOURCE_CENTRE_PACKET + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original SourceCentre manifest")
    require(intake["status"] == SOURCE_CENTRE_SUCCESS
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == audits
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == SOURCE_CENTRE_MODULE_DONORS
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["provenance_only_modules"] == []
            and intake["provenance_only_acceptance_authorities"] == {}
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"] == [name for module in modules for name in build_paths(module)]
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original SourceCentre input scope or first-build absence mismatch")
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["accepted_dependencies"] == old_keys
            and manifest["dependency_donors"] == SOURCE_CENTRE_MODULE_DONORS
            and manifest["ownership_file_blobs"] == SOURCE_CENTRE_OWNER_PINS
            and set(manifest["ownership_files"]) == set(SOURCE_CENTRE_OWNER_PINS)
            and manifest["support_file_blobs"] == SOURCE_CENTRE_SUPPORT_FILES
            and manifest["live_ledger_donor"] == "centre_exit"
            and manifest["donors"] == [source_producer_metadata(tag) for tag in SOURCE_CENTRE_TAGS]
            and manifest["endpoints"] == audits
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
            and manifest["expected_audited_endpoints"] == 3
            and manifest["expected_imported_project_modules"] == 41
            and [row["module"] for row in manifest["targets"]] == modules
            and manifest["registry_key"] == SOURCE_CENTRE_PROJECT
            and manifest["registry_path"] == "lean/registry.d/" + SOURCE_CENTRE_PROJECT + ".json"
            and manifest["workflow_path"] == ".github/workflows/research-serotine90-seven-eight-source-centre.yml"
            and manifest["restorer_source_git_blob"] == spec["fixed_files"][SOURCE_CENTRE_PACKET + "/restore_inputs.py"],
            "Original SourceCentre manifest or accepted wrapper identity mismatch")
    for row in manifest["targets"]:
        module = row["module"]
        require(row["source_git_blob"] == spec["blobs"][module]
                and row["source_path"] == source_path(module)
                and row["source_checkpoint_path"] == spec["source_checkpoint"]
                and row["imports"] == spec["imports"][module]
                and row["endpoints"] == audits,
                "Original SourceCentre target metadata mismatch")
    registry = parse_json(payload[manifest["registry_path"]], "Original SourceCentre registry")
    require(list(registry) == [SOURCE_CENTRE_PROJECT], "Original SourceCentre registry owner mismatch")
    entry = registry[SOURCE_CENTRE_PROJECT]
    require(entry["roots"] == entry["modules"] == modules
            and entry["endpoints"] == audits
            and entry["endpoint_modules"] == {endpoint: SOURCE_CENTRE for endpoint in audits},
            "Original SourceCentre registry scope mismatch")
    products = {name for module in old_modules for name in build_paths(module)}
    require(len(products) == 287
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and len(intake["installed_original_files"]) == 288
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original SourceCentre287-product/288-file intake inventory mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original unchanged SourceCentre input " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original SourceCentre input fingerprint " + name)
    check_record(predecessor_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original installed SourceCentre predecessor ledger")
    require(intake["live_ledger"] == {
        "donor": "centre_exit", "path": LEDGER, **record(predecessor_payload[LEDGER]),
        "entries_synthesized": 0,
    }, "Original SourceCentre genuine live ledger changed")
    raw = predecessor_history["raw_payloads"]
    require(intake["used_original_files"] == {
                tag: {name: record(data) for name, data in values.items()}
                for tag, values in raw.items()}
            and intake["original_bindings"] == {
                tag: record(values["artifact-bindings.json"]) for tag, values in raw.items()}
            and intake["dependency_original_files"] == {
                module: {name: source_centre_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in old_modules}
            and intake["acceptance_authorities"] == predecessor_history["authorities"]
            and intake["shared_original_source_product_sets"] == predecessor_history["shared_modules"],
            "Original SourceCentre physical authority mapping changed")
    expected_ledgers = {
        tag: {"donor": tag, "path": LEDGER, **record(values[LEDGER]),
              "installed_as_live_ledger": tag == "centre_exit"}
        for tag, values in raw.items()
    }
    separate = {m: SOURCE_CENTRE_KEYS[m] for m in SOURCE_CENTRE_ABSENT_IMPORTS}
    require(intake["preserved_original_ledgers"] == expected_ledgers
            and intake["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["preserved_original_ledgers"] == expected_ledgers
            and acceptance["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["live_ledger_donor"] == "centre_exit"
            and acceptance["original_shared_source_product_sets"] == predecessor_history["shared_modules"],
            "Original SourceCentre separate ledger or shared-object history changed")
    expected_producers = {tag: source_producer_receipt(tag) for tag in SOURCE_CENTRE_TAGS}
    require(intake["producers"] == expected_producers and acceptance["original_producers"] == expected_producers,
            "Original SourceCentre lost a complete producer acceptance")
    original_intakes = {tag: result[2] for tag, result in predecessor_history["producer_results"].items()}
    receipts = {
        "nearest_producer": original_intakes["centre_exit"]["nearest_producer"],
        "strip_producer": original_intakes["centre_exit"]["producer"],
        "next_nine_producer": original_intakes["centre_exit"]["next_nine_producer"],
        "seven_eight_producer": seven_producer_metadata(),
        "alternation_producer": alternation_producer_metadata(),
        "structure_producer": structure_producer_metadata(),
        "state21_producer": state21_producer_metadata(),
        "neighbour_producer": original_intakes["growth"]["producer"],
        "growth_early_authority_sources": original_intakes["growth"]["early_authority_sources"],
    }
    for field, expected in receipts.items():
        require(intake[field] == expected and acceptance["original_" + field] == expected,
                "Original SourceCentre predecessor receipt changed: " + field)
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(old_modules), "Original SourceCentre identity coverage differs")
    for module in old_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
        require(git_blob(source) == SOURCE_CENTRE_SOURCE_BLOBS[module]
                and key == old_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key,
                    "donor": SOURCE_CENTRE_MODULE_DONORS[module], "unchanged_file_count": 8,
                }, "SourceCentre changed an originally accepted input: " + module)
    for module, key in EVEN_SOURCE_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original SourceCentre partial ledger conflicts with an accepted key")
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected SourceCentre file " + name)
    authorities = {
        module: {"donor": "source_centre", "path": "original/" + row["donor"] + "/" + row["path"]}
        for module, row in predecessor_history["authorities"].items()
    }
    authorities.update({module: {"donor": "source_centre", "path": spec["report"]} for module in modules})
    require(set(authorities) == set(EVEN_SOURCE_ACCEPTED_MODULES)
            and all(row["path"] in payload for row in authorities.values()),
            "Incomplete42-input original report authority")
    return report, acceptance, intake, ledger, authorities



# Guarded Pullback packet. Full original6701 acceptance remains pending.
PULLBACK_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback"
PULLBACK_RUNTIME = "serotine90-seven-eight-even-source-pullback"
PULLBACK_PROJECT = "Actual196ZeroGapSevenEightEvenSourcePullback"
PULLBACK_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_EVEN_SOURCE_PULLBACK_IMPORTS_READY"
PULLBACK_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback"
]
PULLBACK_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "a09bc28361e546b631dd8fd51a59c1c588920f37"
}
PULLBACK_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre"
    ]
}
PULLBACK_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_even_source_centre_pair",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_four_marker_seven_eight_original_source_centre"
    ]
}
PULLBACK_AUDITS = [endpoint for module in PULLBACK_MODULES for endpoint in PULLBACK_ENDPOINTS[module]]
PULLBACK_PRODUCER = {
    "metadata": {
        "tag": "even_source_centre",
        "id": 17832050611,
        "run_id": 51741921780,
        "run_attempt": 1,
        "name": "serotine90-seven-eight-even-source-centre-evidence-51741921780-1",
        "source_commit": "8f9fab4d4a441b8f2678f26d999e857dc98657d8",
        "base_commit": "60b670c17cfe528c4acfcd6cef2c7580a0fd55f0",
        "zip_bytes": 459272384,
        "sha256": "b97c7f3d9fd6f999553904863ee9b9ad147c92a100ef2cf4be406584bde3e15e",
        "binding_count": 7321,
        "binding_pin": {
            "bytes": 2094365,
            "sha256": "442ea46e72b1c8f0e12f7edd38b6470ea7607afb4943c83c249ddf26ef71d9e7"
        },
        "report_pin": {
            "bytes": 812612,
            "sha256": "3a1511acfd06493267a22115e40e0acb702db1309e84d74f60a9fb3e675f2e1a"
        },
        "acceptance_pin": {
            "bytes": 54195,
            "sha256": "40016e39859730b09e0761d84b3ec0a4668043889ad5819536c396ea99810776"
        },
        "ledger_pin": {
            "bytes": 4388,
            "sha256": "f6c740cd32cd4b88e147f6ded601c8db5f0cb5690adf480eb151b0693519b55b"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "cf7e5d6fb63debf293990858f2b09e9c0ead4e2b",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "899f58382edb0ae269da4889b971b6b6f1043d90",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "077037f4d6d6c2dfbbaa93c46765652aa8ac1423"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "1b78dac6135cc5874f156b1d0e60963c211ac5e1922ad2ce090a3cb98894eb51",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "bc12ccd935aabbdcc745630b9bfd13c093abeeb26c73b63778c226e126d4c6e2",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "fed10ffa3aebfc6c9e13489de048003e4711ce5c032f2680640ae983955bad4d"
        },
        "expected_fresh_modules": 3,
        "expected_fresh_replays": 3,
        "expected_audited_endpoints": 4
    },
    "artifact_prefix": "serotine90-seven-eight-even-source-centre-evidence-",
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "cf7e5d6fb63debf293990858f2b09e9c0ead4e2b",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "899f58382edb0ae269da4889b971b6b6f1043d90",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "077037f4d6d6c2dfbbaa93c46765652aa8ac1423"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "1b78dac6135cc5874f156b1d0e60963c211ac5e1922ad2ce090a3cb98894eb51",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "bc12ccd935aabbdcc745630b9bfd13c093abeeb26c73b63778c226e126d4c6e2",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "fed10ffa3aebfc6c9e13489de048003e4711ce5c032f2680640ae983955bad4d"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles.physical_seven_eight_even_centre_profiles"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass.growth_complementary_odd_profile_mod_nine"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_seven_eight_even_source_centre",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_four_marker_seven_eight_even_source_centre"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles.physical_seven_eight_even_centre_profiles",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass.growth_complementary_odd_profile_mod_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_seven_eight_even_source_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.physical_four_marker_seven_eight_even_source_centre"
    ],
    "project": "Actual196ZeroGapSevenEightEvenSourceCentre",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre",
    "report": "serotine90-seven-eight-even-source-centre-verification.json",
    "acceptance": "serotine90-seven-eight-even-source-centre-acceptance.json",
    "intake": "serotine90-seven-eight-even-source-centre-intake.json",
    "log": "serotine90-seven-eight-even-source-centre-verification.log",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/restore_inputs.py": "fd40db95cc6233e266525eb2b2c4893cd05a39b3",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/preflight.py": "0b90b4a3ae72f95849da638e18147967d58d4bd8",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/check_result.py": "71bc2440ba04d4eb967a0f5018922e3ff843c287",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/collect_evidence.py": "87af1684b629e2b3c474e1508267ec8b3c3f4638",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/candidate-inputs.json": "e864667da78262cd9be959227d8aa09a6d0fc8a0",
        ".github/workflows/research-serotine90-seven-eight-even-source-centre.yml": "da577ab6b0153b2d0bcfe56e84789d2b80bab867",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenSourceCentre.json": "b65bbe00e6a0c5a29d85cc52617a92a7bb789031"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenCentreProfiles": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/ZeroGapSevenEightEvenCentreProfiles.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightOddGrowthMass": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/ZeroGapSevenEightOddGrowthMass.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-centre/ZeroGapSevenEightEvenSourceCentre.lean.txt"
    }
}
PULLBACK_ACCEPTED_MODULES = [*EVEN_SOURCE_ACCEPTED_MODULES, *EVEN_SOURCE_MODULES]
PULLBACK_ACCEPTED_KEYS = {**EVEN_SOURCE_ACCEPTED_KEYS, **PULLBACK_PRODUCER["keys"]}
PULLBACK_ACCEPTED_SOURCE_BLOBS = {**EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS, **PULLBACK_PRODUCER["blobs"]}
PULLBACK_MODULE_DONORS = {m: "even_source_centre" for m in PULLBACK_ACCEPTED_MODULES}
PULLBACK_OWNER_PINS = dict(EVEN_SOURCE_OWNER_PINS)
PULLBACK_SUPPORT_FILES = dict(EVEN_SOURCE_SUPPORT_FILES)
PULLBACK_ABSENT_IMPORTS = list(EVEN_SOURCE_ABSENT_IMPORTS)


def require_completed_even_source_pins():
    require_completed_source_centre_pins()
    require_even_source_target_pins()
    spec = PULLBACK_PRODUCER
    metadata = spec["metadata"]
    require(metadata["tag"] == "even_source_centre", "Wrong completed6701 producer tag")
    for name in ("source_commit", "base_commit"):
        require(isinstance(metadata[name], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[name]),
                "Original6701 acceptance remains pending: " + name)
    for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[name]) is int and metadata[name] > 0,
                "Original6701 acceptance remains pending: " + name)
    require(metadata["name"] == spec["artifact_prefix"] + str(metadata["run_id"])
            + "-" + str(metadata["run_attempt"]), "Original6701 artifact mismatch")
    require(isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
            "Original6701 ZIP identity remains pending")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "Original6701 receipt remains pending: " + field)
    require(spec["modules"] == EVEN_SOURCE_MODULES
            and spec["blobs"] == EVEN_SOURCE_BLOBS
            and spec["imports"] == EVEN_SOURCE_IMPORTS
            and spec["endpoints"] == EVEN_SOURCE_ENDPOINTS
            and spec["audits"] == EVEN_SOURCE_AUDITS
            and set(spec["keys"]) == set(spec["source_checkpoints"]) == set(spec["modules"])
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"],
            "Original6701 source/interface identity mismatch")
    for module in spec["modules"]:
        require(isinstance(spec["blobs"][module], str)
                and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module])
                and isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]),
                "Original6701 accepted source/key remains pending")
        require(spec["source_checkpoints"][module] ==
                EVEN_SOURCE_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original6701 checkpoint path mismatch")
    require(len(spec["fixed_files"]) == 7, "Seven original6701 wrappers required")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Original6701 wrapper remains pending: " + name)
    require(metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 3
            and metadata["expected_audited_endpoints"] == 4,
            "Complete original6701 three-module/four-audit acceptance required")

def require_pullback_target_pins():
    require(len(PULLBACK_MODULES) == len(set(PULLBACK_MODULES)) == 1
            and len(PULLBACK_AUDITS) == 2
            and set(PULLBACK_BLOBS) == set(PULLBACK_IMPORTS)
            == set(PULLBACK_ENDPOINTS) == set(PULLBACK_MODULES),
            "Pullback requires exactly one target and two audits")
    require(len(PULLBACK_ACCEPTED_MODULES) == len(set(PULLBACK_ACCEPTED_MODULES)) == 45
            and set(PULLBACK_ACCEPTED_KEYS) == set(PULLBACK_ACCEPTED_SOURCE_BLOBS)
            == set(PULLBACK_MODULE_DONORS) == set(PULLBACK_ACCEPTED_MODULES)
            and set(PULLBACK_MODULE_DONORS.values()) == {"even_source_centre"},
            "Exactly45 original6701 inputs required")
    require(set(PULLBACK_MODULES).isdisjoint(PULLBACK_ACCEPTED_MODULES),
            "Fresh Pullback overlaps an original input")
    require(len(PULLBACK_OWNER_PINS) == 31
            and PULLBACK_SUPPORT_FILES == EVEN_SOURCE_SUPPORT_FILES
            and PULLBACK_SUPPORT_FILES[SOURCE_CENTRE_PACKET + "/growth_authority.py"]
            == "63cec09d605563336b9dd36e6d72322af23cd076"
            and PULLBACK_ABSENT_IMPORTS == EVEN_SOURCE_ABSENT_IMPORTS
            and len(PULLBACK_ABSENT_IMPORTS) == 5,
            "Original helper path, ownership or partial-ledger contract changed")
    for module, blob in PULLBACK_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Fresh reviewed Pullback source remains pending: " + module)
    for module in PULLBACK_ACCEPTED_MODULES:
        require(isinstance(PULLBACK_ACCEPTED_SOURCE_BLOBS[module], str)
                and re.fullmatch(r"[0-9a-f]{40}", PULLBACK_ACCEPTED_SOURCE_BLOBS[module])
                and isinstance(PULLBACK_ACCEPTED_KEYS[module], str)
                and re.fullmatch(r"[0-9a-f]{64}", PULLBACK_ACCEPTED_KEYS[module]),
                "Original accepted input remains pending: " + module)

def pullback_donor_metadata():
    return json.loads(json.dumps(PULLBACK_PRODUCER["metadata"]))

def pullback_producer_receipt():
    return {
        **pullback_donor_metadata(),
        "validated_fresh_modules": list(EVEN_SOURCE_MODULES),
        "validated_fresh_keys": dict(PULLBACK_PRODUCER["keys"]),
        "validated_audited_endpoints": list(EVEN_SOURCE_AUDITS),
        "official_acceptance": True,
    }

def pullback_input_path(module, relative):
    require(module in PULLBACK_ACCEPTED_MODULES, "Unknown original Pullback input")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected original Pullback source/product member")
    return relative

def read_pullback_original_packet(directory):
    spec = PULLBACK_PRODUCER
    metadata = pullback_donor_metadata()
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original6701 binding")
    binding = parse_json(raw, "Original6701 binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original6701 archive identity or completeness mismatch")
    names = set(CONTROLS + [LEDGER, spec["report"], spec["acceptance"], spec["intake"], spec["log"]])
    names.update(spec["source_checkpoints"].values())
    names.update(spec["fixed_files"])
    names.update(name for name in binding["files"] if name.startswith(spec["packet"] + "/"))
    names.update(PULLBACK_OWNER_PINS)
    names.update(PULLBACK_SUPPORT_FILES)
    for module in PULLBACK_ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original6701 member " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original6701 receipt " + name)
    for name, blob in {**spec["fixed_files"], **PULLBACK_SUPPORT_FILES,
                       **PULLBACK_OWNER_PINS}.items():
        require(git_blob(payload[name]) == blob, "Original6701 protected file changed: " + name)
    return payload, binding

def read_pullback_predecessor_history(directory, root, outer_payload, binding):
    predecessor_directory = safe_path(directory, "original/source_centre")
    payload, original_binding = read_even_source_original_packet(predecessor_directory)
    history = read_even_source_predecessor_history(
        predecessor_directory, root, payload, original_binding)
    result = validate_even_source_original_producer(payload, history)
    bind_centre_predecessor(outer_payload, binding, "original/source_centre/", payload)
    for module in EVEN_SOURCE_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == payload[name],
                    "Original6701 changed an accepted SourceCentre input: " + name)
    for name in CONTROLS:
        require(regular_bytes(root, name) == outer_payload[name] == payload[name],
                "Original6701 canonical control changed: " + name)
    return {"payload": payload, "binding": original_binding, "history": history,
            "producer_result": result, "authorities": result[4], "parser": history["parser"]}


def validate_pullback_original_producer(payload, predecessor_history):
    spec = PULLBACK_PRODUCER
    metadata = pullback_donor_metadata()
    modules, keys, audits = spec["modules"], spec["keys"], spec["audits"]
    parser = predecessor_history["parser"]
    old_modules, old_keys = EVEN_SOURCE_ACCEPTED_MODULES, EVEN_SOURCE_ACCEPTED_KEYS
    predecessor_payload = predecessor_history["payload"]
    report = parse_json(payload[spec["report"]], "Original completed6701 report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [EVEN_SOURCE_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 3
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 4,
            "Original6701 selected scope differs from three modules/four audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 3
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == keys,
            "Original6701 lacks its three first SAME-object replays")
    audit = report["endpoint_audits"][EVEN_SOURCE_PROJECT]
    require(audit["requested"] == audits and set(audit["observed_axioms"]) == set(audits),
            "Original6701 four ordered audits differ")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original6701 axiom")
    ledger = parse_json(payload[LEDGER], "Original completed6701 ledger")
    predecessor = parse_json(predecessor_payload[LEDGER], "Original6701 predecessor ledger")
    require(all(module not in predecessor for module in modules)
            and ledger == {**predecessor, **keys}
            and all(module not in ledger for module in PULLBACK_ABSENT_IMPORTS)
            and all(module not in ledger for module in PULLBACK_MODULES),
            "Original6701 ledger is not genuine predecessor plus three fresh keys")
    for module in modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == keys[module] == ledger[module]
                and source == payload[spec["source_checkpoints"][module]],
                "Original6701 source/object/trace/checkpoint mismatch")
        printed = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
        qualified = [n if n.startswith(module + ".") else module + "." + n for n in printed]
        require(qualified == spec["endpoints"][module],
                "Original6701 module audit declarations differ")
    acceptance = parse_json(payload[spec["acceptance"]], "Original6701 acceptance")
    require(acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == keys
            and acceptance["audited_endpoints"] == audits
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 294
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == [],
            "Original complete6701 acceptance mismatch")
    fresh_products = {name: record(payload[name]) for module in modules for name in build_paths(module)}
    require(len(fresh_products) == 21 and acceptance["fresh_build_products"] == fresh_products,
            "Original6701 twenty-one fresh products differ")
    intake = parse_json(payload[spec["intake"]], "Original6701 intake")
    manifest_name = EVEN_SOURCE_PACKET + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original6701 manifest")
    require(intake["status"] == EVEN_SOURCE_SUCCESS
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == audits
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == EVEN_SOURCE_MODULE_DONORS
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["provenance_only_modules"] == []
            and intake["provenance_only_acceptance_authorities"] == {}
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"] == [name for module in modules for name in build_paths(module)]
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original6701 input scope or first-build absence mismatch")
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["accepted_dependencies"] == old_keys
            and manifest["dependency_donors"] == EVEN_SOURCE_MODULE_DONORS
            and manifest["ownership_file_blobs"] == EVEN_SOURCE_OWNER_PINS
            and set(manifest["ownership_files"]) == set(EVEN_SOURCE_OWNER_PINS)
            and manifest["support_file_blobs"] == EVEN_SOURCE_SUPPORT_FILES
            and manifest["live_ledger_donor"] == "source_centre"
            and manifest["donors"] == [even_source_donor_metadata()]
            and manifest["endpoints"] == audits
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 3
            and manifest["expected_audited_endpoints"] == 4
            and manifest["expected_imported_project_modules"] == 42
            and [row["module"] for row in manifest["targets"]] == modules
            and manifest["registry_key"] == EVEN_SOURCE_PROJECT
            and manifest["registry_path"] == "lean/registry.d/" + EVEN_SOURCE_PROJECT + ".json"
            and manifest["workflow_path"] ==
                ".github/workflows/research-serotine90-seven-eight-even-source-centre.yml"
            and manifest["restorer_source_git_blob"] == spec["fixed_files"][EVEN_SOURCE_PACKET + "/restore_inputs.py"],
            "Original6701 manifest or accepted wrapper identity mismatch")
    for row in manifest["targets"]:
        module = row["module"]
        require(row["source_git_blob"] == spec["blobs"][module]
                and row["source_path"] == source_path(module)
                and row["source_checkpoint_path"] == spec["source_checkpoints"][module]
                and row["imports"] == spec["imports"][module]
                and row["endpoints"] == spec["endpoints"][module],
                "Original6701 target metadata mismatch")
    registry = parse_json(payload[manifest["registry_path"]], "Original6701 registry")
    require(list(registry) == [EVEN_SOURCE_PROJECT], "Original6701 registry owner mismatch")
    entry = registry[EVEN_SOURCE_PROJECT]
    require(entry["roots"] == entry["modules"] == modules
            and entry["endpoints"] == audits
            and entry["endpoint_modules"] == {
                endpoint: module for module in modules for endpoint in spec["endpoints"][module]},
            "Original6701 registry scope mismatch")
    products = {name for module in old_modules for name in build_paths(module)}
    require(len(products) == 294
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and len(intake["installed_original_files"]) == 295
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original6701294-product/295-file intake inventory mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original unchanged6701 input " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original6701 input fingerprint " + name)
    check_record(predecessor_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original installed6701 predecessor ledger")
    require(intake["live_ledger"] == {
        "donor": "source_centre", "path": LEDGER, **record(predecessor_payload[LEDGER]),
        "entries_synthesized": 0,
    }, "Original6701 genuine live ledger changed")
    require(intake["used_original_files"] == {
                name: record(data) for name, data in predecessor_payload.items()}
            and intake["original_binding"] == record(predecessor_payload["artifact-bindings.json"])
            and intake["dependency_original_files"] == {
                module: {name: even_source_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in old_modules}
            and intake["acceptance_authorities"] == predecessor_history["authorities"],
            "Original6701 physical authority mapping changed")
    previous_intake = predecessor_history["producer_result"][2]
    require(intake["producer"] == even_source_producer_receipt()
            and acceptance["original_source_centre_producer"] == even_source_producer_receipt(),
            "Original6701 lost complete SourceCentre1/3 acceptance")
    historical_rows = {
        "source_centre_producers": ("producers", "original_source_centre_producers"),
        "source_centre_original_bindings": ("original_bindings", "original_source_centre_bindings"),
        "source_centre_preserved_original_ledgers":
            ("preserved_original_ledgers", "original_source_centre_preserved_ledgers"),
        "source_centre_shared_original_source_product_sets":
            ("shared_original_source_product_sets", "original_source_centre_shared_source_product_sets"),
    }
    for field, (old_field, acceptance_field) in historical_rows.items():
        require(intake[field] == previous_intake[old_field]
                and acceptance[acceptance_field] == previous_intake[old_field],
                "Original6701 SourceCentre receipt history changed: " + field)
    for field in ("nearest_producer", "strip_producer", "next_nine_producer",
                  "seven_eight_producer", "alternation_producer", "structure_producer",
                  "state21_producer", "neighbour_producer", "growth_early_authority_sources"):
        require(intake[field] == previous_intake[field]
                and acceptance["original_" + field] == previous_intake[field],
                "Original6701 earlier authority changed: " + field)
    separate = {m: EVEN_SOURCE_ACCEPTED_KEYS[m] for m in EVEN_SOURCE_ABSENT_IMPORTS}
    require(intake["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["live_ledger_donor"] == "source_centre",
            "Original6701 partial-ledger semantics changed")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(old_modules), "Original6701 identity coverage differs")
    for module in old_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
        require(git_blob(source) == EVEN_SOURCE_ACCEPTED_SOURCE_BLOBS[module]
                and key == old_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key,
                    "donor": "source_centre", "unchanged_file_count": 8,
                }, "Original6701 changed an accepted input: " + module)
    for module, key in PULLBACK_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original6701 partial ledger conflicts with an accepted key")
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected6701 file " + name)
    authorities = {
        module: {"donor": "even_source_centre", "path": "original/source_centre/" + row["path"]}
        for module, row in predecessor_history["authorities"].items()
    }
    authorities.update({
        module: {"donor": "even_source_centre", "path": spec["report"]} for module in modules})
    require(set(authorities) == set(PULLBACK_ACCEPTED_MODULES)
            and all(row["path"] in payload for row in authorities.values()),
            "Incomplete45-input original report authority")
    return report, acceptance, intake, ledger, authorities


# Future original Pullback acceptance is deliberately unbound. No failed run is authority.
SUFFIX_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix"
SUFFIX_PROJECT = "Actual196ZeroGapSevenEightSeventhBoundarySuffix"
SUFFIX_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_SEVENTH_BOUNDARY_SUFFIX_IMPORTS_READY"
SUFFIX_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix"
]
SUFFIX_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": "67079aa508f704ddc540269ace965429949d290b"
}
SUFFIX_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback"
    ]
}
SUFFIX_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_f8_seventh_boundary_suffix",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSeventhBoundarySuffix.physical_four_marker_f8_seventh_boundary_suffix"
    ]
}
SUFFIX_AUDITS = [endpoint for module in SUFFIX_MODULES for endpoint in SUFFIX_ENDPOINTS[module]]
SUFFIX_PRODUCER = {
    "metadata": {
        "tag": "pullback",
        "id": 17832854003,
        "run_id": 51747376223,
        "run_attempt": 1,
        "name": "serotine90-seven-eight-even-source-pullback-evidence-51747376223-1",
        "source_commit": "99cdafacee4e0fc37f3539ad0d98f084244aa200",
        "base_commit": "04e7c2ff3e03e38a14a06123fd10dcfbb2afb95a",
        "zip_bytes": 478572590,
        "sha256": "30c2e765c73c9a33bfe08151ad409dabcae946847246e0bbbea0bc10cc9e865d",
        "binding_count": 7759,
        "binding_pin": {
            "bytes": 2388035,
            "sha256": "759edf4317ed61af841b594cb03b3e15cf4a137d068bf277384ae099329b6074"
        },
        "report_pin": {
            "bytes": 812010,
            "sha256": "cec95ec7e39a1d256503c7565d3359143774b24f41c3f7d00c97fd7b085f8751"
        },
        "acceptance_pin": {
            "bytes": 55089,
            "sha256": "5be7477524149347529cb8731cd28bb3ca3317795e3eadbf315ca3713d6a36d3"
        },
        "ledger_pin": {
            "bytes": 4528,
            "sha256": "495ee399fb4d9a9d1a32f79e1ccd0a2ef79e361c7b6dad837bd837ee4b3759db"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "a09bc28361e546b631dd8fd51a59c1c588920f37"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "21cb5e97a9740b613a3f9db0516bd3e559e68adc888d060f6ba8123857d4e38f"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2
    },
    "artifact_prefix": "serotine90-seven-eight-even-source-pullback-evidence-",
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "a09bc28361e546b631dd8fd51a59c1c588920f37"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "21cb5e97a9740b613a3f9db0516bd3e559e68adc888d060f6ba8123857d4e38f"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_even_source_centre_pair",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_four_marker_seven_eight_original_source_centre"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_even_source_centre_pair",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.physical_four_marker_seven_eight_original_source_centre"
    ],
    "project": "Actual196ZeroGapSevenEightEvenSourcePullback",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback",
    "report": "serotine90-seven-eight-even-source-pullback-verification.json",
    "acceptance": "serotine90-seven-eight-even-source-pullback-acceptance.json",
    "intake": "serotine90-seven-eight-even-source-pullback-intake.json",
    "log": "serotine90-seven-eight-even-source-pullback-verification.log",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/restore_inputs.py": "27a2536df9700b6ae5b4733657589f4db1bc1946",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/preflight.py": "2ea63af4487af6425c7e78c424b48573db64bc4e",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/check_result.py": "47e21a2eb93e13378db6b02c92a3a83f38dea1f6",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/collect_evidence.py": "fb5768b7d6d73e0d134559a4306f3ee3ffc48589",
        "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/candidate-inputs.json": "a6014dd060bbcdb1afa2e377f31e397ccd576da1",
        ".github/workflows/research-serotine90-seven-eight-even-source-pullback.yml": "8aea2ecaf8bb1e4490d074e47dde512fd9faf52f",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenSourcePullback.json": "85c8a0c53e0b457773eabbedb2a2a0e67028cb9c"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-source-pullback/ZeroGapSevenEightEvenSourcePullback.lean.txt"
    }
}
SUFFIX_ACCEPTED_MODULES = [*PULLBACK_ACCEPTED_MODULES, *PULLBACK_MODULES]
SUFFIX_ACCEPTED_KEYS = {**PULLBACK_ACCEPTED_KEYS, **SUFFIX_PRODUCER["keys"]}
SUFFIX_ACCEPTED_SOURCE_BLOBS = {**PULLBACK_ACCEPTED_SOURCE_BLOBS, **SUFFIX_PRODUCER["blobs"]}
SUFFIX_MODULE_DONORS = {m: "pullback" for m in SUFFIX_ACCEPTED_MODULES}
SUFFIX_OWNER_PINS = dict(PULLBACK_OWNER_PINS)
SUFFIX_SUPPORT_FILES = dict(PULLBACK_SUPPORT_FILES)
SUFFIX_ABSENT_IMPORTS = list(PULLBACK_ABSENT_IMPORTS)

def require_completed_pullback_pins():
    require_completed_even_source_pins()
    require_pullback_target_pins()
    spec = SUFFIX_PRODUCER
    metadata = spec["metadata"]
    require(metadata["tag"] == "pullback", "Wrong completed Pullback producer tag")
    for name in ("source_commit", "base_commit"):
        require(isinstance(metadata[name], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[name]),
                "Original Pullback acceptance remains pending: " + name)
    for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[name]) is int and metadata[name] > 0,
                "Original Pullback acceptance remains pending: " + name)
    require(metadata["name"] == spec["artifact_prefix"] + str(metadata["run_id"])
            + "-" + str(metadata["run_attempt"]), "Original Pullback artifact mismatch")
    require(isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]),
            "Original Pullback ZIP identity remains pending")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "Original Pullback receipt remains pending: " + field)
    require(spec["modules"] == PULLBACK_MODULES
            and spec["blobs"] == PULLBACK_BLOBS
            and spec["imports"] == PULLBACK_IMPORTS
            and spec["endpoints"] == PULLBACK_ENDPOINTS
            and spec["audits"] == PULLBACK_AUDITS
            and set(spec["keys"]) == set(spec["source_checkpoints"]) == set(spec["modules"])
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"],
            "Original Pullback source/interface identity mismatch")
    for module in spec["modules"]:
        require(isinstance(spec["blobs"][module], str)
                and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module])
                and isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]),
                "Original Pullback accepted source/key remains pending")
        require(spec["source_checkpoints"][module] ==
                PULLBACK_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original Pullback checkpoint path mismatch")
    require(len(spec["fixed_files"]) == 7, "Seven original Pullback wrappers required")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Original Pullback wrapper remains pending: " + name)
    require(metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 2,
            "Complete original Pullback one-module/two-audit acceptance required")


def require_suffix_target_pins():
    require(len(SUFFIX_MODULES) == len(set(SUFFIX_MODULES)) == 1
            and len(SUFFIX_AUDITS) == 2
            and set(SUFFIX_BLOBS) == set(SUFFIX_IMPORTS)
            == set(SUFFIX_ENDPOINTS) == set(SUFFIX_MODULES),
            "Suffix requires exactly one target and two audits")
    require(len(SUFFIX_ACCEPTED_MODULES) == len(set(SUFFIX_ACCEPTED_MODULES)) == 46
            and set(SUFFIX_ACCEPTED_KEYS) == set(SUFFIX_ACCEPTED_SOURCE_BLOBS)
            == set(SUFFIX_MODULE_DONORS) == set(SUFFIX_ACCEPTED_MODULES)
            and set(SUFFIX_MODULE_DONORS.values()) == {"pullback"},
            "Exactly 46 original Pullback inputs required")
    require(set(SUFFIX_MODULES).isdisjoint(SUFFIX_ACCEPTED_MODULES),
            "Fresh Suffix overlaps an original input")
    require(len(SUFFIX_OWNER_PINS) == 31
            and SUFFIX_SUPPORT_FILES == PULLBACK_SUPPORT_FILES
            and SUFFIX_SUPPORT_FILES[SOURCE_CENTRE_PACKET + "/growth_authority.py"]
            == "63cec09d605563336b9dd36e6d72322af23cd076"
            and SUFFIX_ABSENT_IMPORTS == PULLBACK_ABSENT_IMPORTS
            and len(SUFFIX_ABSENT_IMPORTS) == 5,
            "Original helper path, ownership or partial-ledger contract changed")
    for module, blob in SUFFIX_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Fresh reviewed Suffix source remains pending: " + module)
    for module in SUFFIX_ACCEPTED_MODULES:
        require(isinstance(SUFFIX_ACCEPTED_SOURCE_BLOBS[module], str)
                and re.fullmatch(r"[0-9a-f]{40}", SUFFIX_ACCEPTED_SOURCE_BLOBS[module])
                and isinstance(SUFFIX_ACCEPTED_KEYS[module], str)
                and re.fullmatch(r"[0-9a-f]{64}", SUFFIX_ACCEPTED_KEYS[module]),
                "Original accepted input remains pending: " + module)


def suffix_donor_metadata():
    return json.loads(json.dumps(SUFFIX_PRODUCER["metadata"]))


def suffix_producer_receipt():
    return {
        **suffix_donor_metadata(),
        "validated_fresh_modules": list(PULLBACK_MODULES),
        "validated_fresh_keys": dict(SUFFIX_PRODUCER["keys"]),
        "validated_audited_endpoints": list(PULLBACK_AUDITS),
        "official_acceptance": True,
    }


def suffix_input_path(module, relative):
    require(module in SUFFIX_ACCEPTED_MODULES, "Unknown original Suffix input")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected original Suffix source/product member")
    return relative


def read_suffix_original_packet(directory):
    spec = SUFFIX_PRODUCER
    metadata = suffix_donor_metadata()
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original Pullback binding")
    binding = parse_json(raw, "Original Pullback binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original Pullback archive identity or completeness mismatch")
    names = set(CONTROLS + [LEDGER, spec["report"], spec["acceptance"], spec["intake"], spec["log"]])
    names.update(spec["source_checkpoints"].values())
    names.update(spec["fixed_files"])
    names.update(name for name in binding["files"] if name.startswith(spec["packet"] + "/"))
    names.update(SUFFIX_OWNER_PINS)
    names.update(SUFFIX_SUPPORT_FILES)
    for module in SUFFIX_ACCEPTED_MODULES:
        names.update([source_path(module), *build_paths(module)])
    payload = {"artifact-bindings.json": raw}
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original Pullback member " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original Pullback receipt " + name)
    for name, blob in {**spec["fixed_files"], **SUFFIX_SUPPORT_FILES,
                       **SUFFIX_OWNER_PINS}.items():
        require(git_blob(payload[name]) == blob, "Original Pullback protected file changed: " + name)
    return payload, binding


def read_suffix_predecessor_history(directory, root, outer_payload, binding):
    predecessor_directory = safe_path(directory, "original/even_source_centre")
    payload, original_binding = read_pullback_original_packet(predecessor_directory)
    history = read_pullback_predecessor_history(
        predecessor_directory, root, payload, original_binding)
    result = validate_pullback_original_producer(payload, history)
    bind_centre_predecessor(outer_payload, binding, "original/even_source_centre/", payload)
    for module in PULLBACK_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(outer_payload[name] == payload[name],
                    "Original Pullback changed an accepted EvenSource input: " + name)
    for name in CONTROLS:
        require(regular_bytes(root, name) == outer_payload[name] == payload[name],
                "Original Pullback canonical control changed: " + name)
    return {"payload": payload, "binding": original_binding, "history": history,
            "producer_result": result, "authorities": result[4], "parser": history["parser"]}




def validate_suffix_original_producer(payload, predecessor_history):
    spec = SUFFIX_PRODUCER
    metadata = suffix_donor_metadata()
    modules, keys, audits = spec["modules"], spec["keys"], spec["audits"]
    parser = predecessor_history["parser"]
    old_modules, old_keys = PULLBACK_ACCEPTED_MODULES, PULLBACK_ACCEPTED_KEYS
    predecessor_payload = predecessor_history["payload"]
    report = parse_json(payload[spec["report"]], "Original completed Pullback report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [PULLBACK_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original Pullback selected scope differs from one module/two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == keys,
            "Original Pullback lacks its one first SAME-object replays")
    audit = report["endpoint_audits"][PULLBACK_PROJECT]
    require(audit["requested"] == audits and set(audit["observed_axioms"]) == set(audits),
            "Original Pullback two ordered audits differ")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original Pullback axiom")
    ledger = parse_json(payload[LEDGER], "Original completed Pullback ledger")
    predecessor = parse_json(predecessor_payload[LEDGER], "Original Pullback predecessor ledger")
    require(all(module not in predecessor for module in modules)
            and ledger == {**predecessor, **keys}
            and all(module not in ledger for module in SUFFIX_ABSENT_IMPORTS)
            and all(module not in ledger for module in SUFFIX_MODULES),
            "Original Pullback ledger is not genuine predecessor plus one fresh key")
    for module in modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == keys[module] == ledger[module]
                and source == payload[spec["source_checkpoints"][module]],
                "Original Pullback source/object/trace/checkpoint mismatch")
        printed = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                             source.decode(), re.MULTILINE)
        qualified = [n if n.startswith(module + ".") else module + "." + n for n in printed]
        require(qualified == spec["endpoints"][module],
                "Original Pullback module audit declarations differ")
    acceptance = parse_json(payload[spec["acceptance"]], "Original Pullback acceptance")
    require(acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == keys
            and acceptance["audited_endpoints"] == audits
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 315
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == [],
            "Original complete Pullback acceptance mismatch")
    fresh_products = {name: record(payload[name]) for module in modules for name in build_paths(module)}
    require(len(fresh_products) == 7 and acceptance["fresh_build_products"] == fresh_products,
            "Original Pullback seven fresh products differ")
    intake = parse_json(payload[spec["intake"]], "Original Pullback intake")
    manifest_name = PULLBACK_PACKET + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original Pullback manifest")
    require(intake["status"] == PULLBACK_SUCCESS
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["target_modules"] == modules
            and intake["requested_new_audits"] == audits
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == PULLBACK_MODULE_DONORS
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["provenance_only_modules"] == []
            and intake["provenance_only_acceptance_authorities"] == {}
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"] == [name for module in modules for name in build_paths(module)]
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original Pullback input scope or first-build absence mismatch")
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["accepted_dependencies"] == old_keys
            and manifest["dependency_donors"] == PULLBACK_MODULE_DONORS
            and manifest["ownership_file_blobs"] == PULLBACK_OWNER_PINS
            and set(manifest["ownership_files"]) == set(PULLBACK_OWNER_PINS)
            and manifest["support_file_blobs"] == PULLBACK_SUPPORT_FILES
            and manifest["live_ledger_donor"] == "even_source_centre"
            and manifest["donors"] == [pullback_donor_metadata()]
            and manifest["endpoints"] == audits
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
            and manifest["expected_audited_endpoints"] == 2
            and manifest["expected_imported_project_modules"] == 45
            and [row["module"] for row in manifest["targets"]] == modules
            and manifest["registry_key"] == PULLBACK_PROJECT
            and manifest["registry_path"] == "lean/registry.d/" + PULLBACK_PROJECT + ".json"
            and manifest["workflow_path"] ==
                ".github/workflows/research-serotine90-seven-eight-even-source-pullback.yml"
            and manifest["restorer_source_git_blob"] == spec["fixed_files"][PULLBACK_PACKET + "/restore_inputs.py"],
            "Original Pullback manifest or accepted wrapper identity mismatch")
    for row in manifest["targets"]:
        module = row["module"]
        require(row["source_git_blob"] == spec["blobs"][module]
                and row["source_path"] == source_path(module)
                and row["source_checkpoint_path"] == spec["source_checkpoints"][module]
                and row["imports"] == spec["imports"][module]
                and row["endpoints"] == spec["endpoints"][module],
                "Original Pullback target metadata mismatch")
    registry = parse_json(payload[manifest["registry_path"]], "Original Pullback registry")
    require(list(registry) == [PULLBACK_PROJECT], "Original Pullback registry owner mismatch")
    entry = registry[PULLBACK_PROJECT]
    require(entry["roots"] == entry["modules"] == modules
            and entry["endpoints"] == audits
            and entry["endpoint_modules"] == {
                endpoint: module for module in modules for endpoint in spec["endpoints"][module]},
            "Original Pullback registry scope mismatch")
    products = {name for module in old_modules for name in build_paths(module)}
    require(len(products) == 315
            and set(intake["installed_original_files"]) == products | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and len(intake["installed_original_files"]) == 316
            and set(intake["installed_dependency_fingerprints"]) == products,
            "Original Pullback315-product/316-file intake inventory mismatch")
    for name in products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original unchanged Pullback input " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Pullback input fingerprint " + name)
    check_record(predecessor_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original installed Pullback predecessor ledger")
    require(intake["live_ledger"] == {
        "donor": "even_source_centre", "path": LEDGER, **record(predecessor_payload[LEDGER]),
        "entries_synthesized": 0,
    }, "Original Pullback genuine live ledger changed")
    require(intake["used_original_files"] == {
                name: record(data) for name, data in predecessor_payload.items()}
            and intake["original_binding"] == record(predecessor_payload["artifact-bindings.json"])
            and intake["dependency_original_files"] == {
                module: {name: pullback_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in old_modules}
            and intake["acceptance_authorities"] == predecessor_history["authorities"],
            "Original Pullback physical authority mapping changed")
    previous_intake = predecessor_history["producer_result"][2]
    require(intake["producer"] == pullback_producer_receipt()
            and acceptance["original_even_source_producer"] == pullback_producer_receipt(),
            "Original Pullback lost complete EvenSource3/4 acceptance")
    require(intake["source_centre_producer"] == previous_intake["producer"]
            and acceptance["original_source_centre_producer"] == previous_intake["producer"]
            and intake["even_source_original_binding"] == previous_intake["original_binding"]
            and acceptance["original_even_source_original_binding"] == previous_intake["original_binding"]
            and intake["even_source_preserved_live_ledger"] == previous_intake["live_ledger"]
            and acceptance["original_even_source_preserved_live_ledger"] == previous_intake["live_ledger"],
            "Original Pullback lost the exact EvenSource intake history")
    historical_rows = {
        "source_centre_producers": "original_source_centre_producers",
        "source_centre_original_bindings": "original_source_centre_bindings",
        "source_centre_preserved_original_ledgers": "original_source_centre_preserved_ledgers",
        "source_centre_shared_original_source_product_sets":
            "original_source_centre_shared_source_product_sets",
    }
    for field, acceptance_field in historical_rows.items():
        require(intake[field] == previous_intake[field]
                and acceptance[acceptance_field] == previous_intake[field],
                "Original Pullback SourceCentre receipt history changed: " + field)
    for field in ("nearest_producer", "strip_producer", "next_nine_producer",
                  "seven_eight_producer", "alternation_producer", "structure_producer",
                  "state21_producer", "neighbour_producer", "growth_early_authority_sources"):
        require(intake[field] == previous_intake[field]
                and acceptance["original_" + field] == previous_intake[field],
                "Original Pullback earlier authority changed: " + field)
    separate = {m: PULLBACK_ACCEPTED_KEYS[m] for m in PULLBACK_ABSENT_IMPORTS}
    require(intake["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["separately_accepted_keys_absent_from_live_ledger"] == separate
            and acceptance["live_ledger_donor"] == "even_source_centre",
            "Original Pullback partial-ledger semantics changed")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(old_modules), "Original Pullback identity coverage differs")
    for module in old_modules:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
        require(git_blob(source) == PULLBACK_ACCEPTED_SOURCE_BLOBS[module]
                and key == old_keys[module]
                and report["source_modules_sha256"][module] == sha(source)
                and identities[module] == {
                    "source_sha256": sha(source), "accepted_key": key,
                    "donor": "even_source_centre", "unchanged_file_count": 8,
                }, "Original Pullback changed an accepted input: " + module)
    for module, key in SUFFIX_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original Pullback partial ledger conflicts with an accepted key")
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected Pullback file " + name)
    authorities = {
        module: {"donor": "pullback", "path": "original/even_source_centre/" + row["path"]}
        for module, row in predecessor_history["authorities"].items()
    }
    authorities.update({
        module: {"donor": "pullback", "path": spec["report"]} for module in modules})
    require(set(authorities) == set(SUFFIX_ACCEPTED_MODULES)
            and all(row["path"] in payload for row in authorities.values()),
            "Incomplete46-input original report authority")
    return report, acceptance, intake, ledger, authorities

def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py PULLBACK_DONOR RECEIPT")
    directory, receipt = map(Path, sys.argv[1:])
    require(not directory.is_symlink(), "Original Pullback donor directory is a symlink")
    directory = directory.resolve(strict=True)
    require(directory.is_dir(), "Extracted original Pullback directory required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == SUFFIX_PACKET, "Wrong Suffix checkpoint packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-seven-eight-seventh-boundary-suffix-input-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_completed_pullback_pins()
        require_suffix_target_pins()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "Suffix manifest")
        require(manifest["registry_key"] == SUFFIX_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + SUFFIX_PROJECT + ".json"
                and manifest["workflow_path"] ==
                    ".github/workflows/research-serotine90-seven-eight-seventh-boundary-suffix.yml"
                and manifest["accepted_dependencies"] == SUFFIX_ACCEPTED_KEYS
                and manifest["dependency_donors"] == SUFFIX_MODULE_DONORS
                and manifest["donors"] == [suffix_donor_metadata()]
                and manifest["live_ledger_donor"] == "pullback"
                and manifest["support_file_blobs"] == SUFFIX_SUPPORT_FILES
                and manifest["provenance_only_modules"] == [],
                "Candidate differs from exact46-input/one-target Suffix scope")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]),
                "Fresh Suffix candidate base remains pending")
        require(isinstance(manifest["restorer_source_git_blob"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["restorer_source_git_blob"])
                and git_blob(regular_bytes(packet, "restore_inputs.py"))
                    == manifest["restorer_source_git_blob"],
                "Exact Suffix restorer identity remains pending or differs")
        targets = manifest["targets"]
        require(isinstance(targets, list)
                and [row["module"] for row in targets] == SUFFIX_MODULES,
                "Exactly one reviewed Suffix target in dependency order required")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == SUFFIX_BLOBS[module]
                    and target["imports"] == SUFFIX_IMPORTS[module]
                    and target["endpoints"] == SUFFIX_ENDPOINTS[module],
                    "Reviewed fresh Suffix target metadata mismatch")
        require(manifest["endpoints"] == SUFFIX_AUDITS, "Two ordered Suffix audits required")
        for name, value in (("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
                            ("expected_audited_endpoints", 2), ("expected_imported_project_modules", 46)):
            require(manifest[name] == value, "Fresh Suffix scope mismatch: " + name)
        state["target_modules"] = list(SUFFIX_MODULES)
        state["requested_new_audits"] = list(SUFFIX_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        payload, binding = read_suffix_original_packet(directory)
        predecessor_history = read_suffix_predecessor_history(directory, root, payload, binding)
        report, acceptance, original_intake, ledger, authorities = \
            validate_suffix_original_producer(payload, predecessor_history)
        parser = predecessor_history["parser"]
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Original Pullback canonical control differs: " + name)
        protected = {name: payload[name] for name in CONTROLS}
        protected[SUFFIX_PACKET + "/candidate-inputs.json"] = manifest_raw
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        require(manifest["ownership_file_blobs"] == SUFFIX_OWNER_PINS
                and set(manifest["ownership_files"]) == set(SUFFIX_OWNER_PINS)
                and len(SUFFIX_OWNER_PINS) == 31,
                "Original 31 ownership identities changed")
        for name, blob in {**SUFFIX_OWNER_PINS, **SUFFIX_SUPPORT_FILES}.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob and data == payload[name],
                    "Original ownership or unchanged helper path differs: " + name)
            protected[name] = data
        source_imports = {}
        for module in SUFFIX_ACCEPTED_MODULES:
            name = source_path(module)
            source = regular_bytes(root, name)
            key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
            require(source == payload[name]
                    and git_blob(source) == SUFFIX_ACCEPTED_SOURCE_BLOBS[module]
                    and key == SUFFIX_ACCEPTED_KEYS[module],
                    "Original 46 source/object identity mismatch: " + module)
            protected[name] = source
            source_imports[module] = parser.imports(source.decode())
        for target in targets:
            module = target["module"]
            name = source_path(module)
            source = regular_bytes(root, name)
            require(git_blob(source) == SUFFIX_BLOBS[module]
                    and parser.imports(source.decode()) == SUFFIX_IMPORTS[module],
                    "Reviewed fresh Suffix source/import identity mismatch")
            audit_names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                                     source.decode(), re.MULTILINE)
            qualified = [n if n.startswith(module + ".") else module + "." + n for n in audit_names]
            require(qualified == SUFFIX_ENDPOINTS[module],
                    "Reviewed fresh Suffix audit declarations differ")
            checkpoint = target["source_checkpoint_path"]
            require(regular_bytes(root, checkpoint) == source, "Fresh Suffix source checkpoint differs")
            protected[name] = source
            protected[checkpoint] = source
            source_imports[module] = SUFFIX_IMPORTS[module]
        closure, pending = set(), list(SUFFIX_MODULES)
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            require(module in source_imports, "Missing exact accepted import " + module)
            closure.add(module)
            pending += [m for m in source_imports[module] if m.startswith("P196.")]
        require(closure == set(SUFFIX_ACCEPTED_MODULES) | set(SUFFIX_MODULES),
                "Actual import headers differ from exact46-old/one-fresh closure")
        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Suffix registry")
        require(list(registry) == [SUFFIX_PROJECT], "Wrong Suffix registry owner")
        entry = registry[SUFFIX_PROJECT]
        require(entry["roots"] == entry["modules"] == SUFFIX_MODULES
                and entry["endpoints"] == SUFFIX_AUDITS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in SUFFIX_MODULES
                    for endpoint in SUFFIX_ENDPOINTS[module]},
                "Suffix registry must contain exactly one root and two audits")
        protected[registry_name] = registry_raw
        protected[manifest["workflow_path"]] = regular_bytes(root, manifest["workflow_path"])
        instruction_names = {"AGENTS.md"}
        for name in protected:
            parent = Path(name).parent
            for ancestor in (parent, *parent.parents):
                instruction_names.add((ancestor / "AGENTS.md").as_posix())
        for name in sorted(instruction_names):
            if safe_path(root, name).exists():
                protected[name] = regular_bytes(root, name)
        target_outputs = [name for module in SUFFIX_MODULES for name in build_paths(module)]
        require(len(target_outputs) == len(set(target_outputs)) == 7, "Wrong 7 fresh-product inventory")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Fresh Suffix target product already exists: " + name)
        require(all(module not in ledger for module in SUFFIX_MODULES),
                "Fresh Suffix target has an original accepted key")
        if safe_path(root, LEDGER).exists():
            current = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in current for module in SUFFIX_MODULES),
                    "Fresh Suffix target already has a live ledger key")
        install = {name: payload[name] for module in SUFFIX_ACCEPTED_MODULES
                   for name in build_paths(module)}
        require(len(install) == 322, "Wrong original 322-product inventory")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 323, "Wrong original 323-file installation")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting original destination: " + name)
        require(all(module not in ledger for module in SUFFIX_ABSENT_IMPORTS),
                "Missing original accepted-import keys must not be synthesized")
        state["accepted_module_keys"] = dict(SUFFIX_ACCEPTED_KEYS)
        state["dependency_donors"] = dict(SUFFIX_MODULE_DONORS)
        state["acceptance_authorities"] = authorities
        state["provenance_only_acceptance_authorities"] = {}
        state["producer"] = suffix_producer_receipt()
        state["pullback_producer"] = original_intake["producer"]
        state["pullback_original_binding"] = original_intake["original_binding"]
        state["pullback_preserved_live_ledger"] = original_intake["live_ledger"]
        for field in ("source_centre_producer", "even_source_original_binding",
                      "even_source_preserved_live_ledger"):
            state[field] = original_intake[field]
        for field in ("source_centre_producers", "source_centre_original_bindings",
                      "source_centre_preserved_original_ledgers",
                      "source_centre_shared_original_source_product_sets"):
            state[field] = original_intake[field]
        for field in ("nearest_producer", "strip_producer", "next_nine_producer",
                      "seven_eight_producer", "alternation_producer", "structure_producer",
                      "state21_producer", "neighbour_producer", "growth_early_authority_sources"):
            state[field] = original_intake[field]
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["dependency_original_files"] = {
            module: {name: suffix_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in SUFFIX_ACCEPTED_MODULES}
        state["original_binding"] = record(payload["artifact-bindings.json"])
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "pullback", "path": LEDGER, **record(payload[LEDGER]), "entries_synthesized": 0}
        state["separately_accepted_keys_absent_from_live_ledger"] = {
            module: SUFFIX_ACCEPTED_KEYS[module] for module in SUFFIX_ABSENT_IMPORTS}
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = []
        state["download_integrity_scope"] = (
            "Original ZIP identity is retained as provenance metadata. The single complete original Pullback "
            "binding/report/acceptance/ledger and every consumed original member are authenticated; "
            "all nested predecessor authorities retain their own genuine raw receipt identities.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored original bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Restored genuine Pullback ledger")
        require(after_ledger == ledger
                and all(module not in after_ledger for module in SUFFIX_ABSENT_IMPORTS)
                and all(module not in after_ledger for module in SUFFIX_MODULES),
                "Genuine Pullback partial ledger changed or was supplemented")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a fresh product " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in SUFFIX_ACCEPTED_MODULES for name in build_paths(module)}
        require(len(state["installed_dependency_fingerprints"]) == 322,
                "Wrong 322-product byte/stat preservation scope")
        state["status"] = SUFFIX_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": SUFFIX_SUCCESS, "receipt": str(receipt),
            "target_modules": SUFFIX_MODULES, "accepted_dependency_modules": 46,
            "installed_build_products": 322, "installed_original_files": 323,
            "validated_original_pullback_modules": 1,
            "validated_original_pullback_first_replays": 1,
            "validated_original_pullback_audits": 2,
            "fresh_modules_pending": 1, "fresh_first_replays_pending": 1, "fresh_audits_pending": 2,
            "live_ledger_donor": "pullback",
            "separately_accepted_import_keys_not_inserted": list(SUFFIX_ABSENT_IMPORTS),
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
