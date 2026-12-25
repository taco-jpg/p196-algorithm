#!/usr/bin/env python3
"""Restore 28 accepted imports and one original unaccepted State21 target cache.

Usage from repository root:
  python3 -B restore_inputs.py PRODUCT_DONOR OWN_DONOR COLLAR_DONOR CLASSIFICATION_DONOR NONEMPTY_DONOR NEIGHBOUR_DONOR STATE21_COMPILED_DONOR RECEIPT

196 original accepted Lake products and the unchanged accepted Neighbour ledger
remain a separate 197-file accepted map. Seven original NextColumn products are
restored as unaccepted material awaiting first official replay and imported audits.
Only SourceNeighbours has absent products; its failed partial outputs are not copied.
The other five original accepted ledgers are preserved as provenance.
The full three-module/five-audit Neighbour producer receipt is validated; its
OneInverse module is provenance only and is never installed as an import.
The earlier Nonempty Controls provenance and all original acceptance checks remain.
No compiler, Lake command, checker, or ledger-key synthesis runs.
Unresolved acceptance identities remain None and reject before installation.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

INVERSE = "P196.Drafts.Agent3TwoHistory.InverseFibers"
PATHCOUNTS = "P196.Drafts.Agent3PrefixContraction.PathCounts"
WORD = "P196.Drafts.Agent3TwoHistory.WordBridge"
BASIC = "P196.Actual196NongrowthAdjacency.Basic"
ADJ_PROFILES = "P196.Actual196NongrowthAdjacency.Profiles"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
INCOMING = "P196.Foundations.IncomingCarry"
FORWARD = "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
MARKER = "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
STRIP = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
SECOND = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth"
LOWEXIT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
COLLAR = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar"
BOUNDARY = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary"
CLASSIFICATION = "P196.Actual196NongrowthAdjacency.ZeroGapEmptyCollarClassification"
CLASSIFICATION_SOURCE_BLOB = "c15529094cf30ac8e84143c1d015814a6262989e"
# Pending: fill only from the successful original classification gate.
CLASSIFICATION_ACCEPTED_KEY = "1130fda0dce7af0289f7d29afaa8411718e271b66b70652a5841d8d5a5668222"
FOURSEVEN = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven"
CONTROL_TARGET = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyCollarControls"
FOURSEVEN_SOURCE_BLOB = "108bac9e49fa6aa22a7d59642bb020e2c28b2934"
CONTROL_SOURCE_BLOB = "0a7f3781fce0f0c0c12c2c2706ff04bf2acaad71"
# Pending: fill only from the successful original Nonempty producer gate.
NONEMPTY_FOURSEVEN_ACCEPTED_KEY = "39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84"
NONEMPTY_CONTROLS_ACCEPTED_KEY = "355e107f37aa4ec93db7d82107c55d68e2420ce865a2d6821dffd2e62d8a2b01"
ARITHMETIC = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic"
PHYSICAL = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
ONE_INVERSE = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse"
# Pending actual accepted producer source identities; failed candidate sources
# are not treated as acceptance evidence.
ARITHMETIC_SOURCE_BLOB = "689bfeda04b761e5f755aa13f869c80d7e8db888"
PHYSICAL_SOURCE_BLOB = "18df72bbc008004b433b6c36250a613d4e5b7021"
ONE_INVERSE_SOURCE_BLOB = "e5e0b5e6feeaf444e3a1381efe4fa5b43afe89f0"
NEIGHBOUR_ARITHMETIC_ACCEPTED_KEY = "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f"
NEIGHBOUR_PHYSICAL_ACCEPTED_KEY = "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41"
NEIGHBOUR_ONE_INVERSE_ACCEPTED_KEY = "3c23d6846126ac5ffb73cc5e892de54abd632603afc295e13eedc4a949774f88"
NEXT_COLUMN = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn"
SOURCE_NEIGHBOURS = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours"
SOURCE_NEIGHBOURS_SOURCE_BLOB = "1a697e7d6fec2473d9a9340e5da396d29e63c88d"
SOURCE_NEIGHBOURS_IMPORTS = [NEXT_COLUMN]
SOURCE_NEIGHBOURS_ENDPOINTS = [
    SOURCE_NEIGHBOURS + ".source_two_neighbour_restriction",
    SOURCE_NEIGHBOURS + ".physical_four_marker_source_two_neighbours",
]
TARGET_MODULES = [NEXT_COLUMN, SOURCE_NEIGHBOURS]
TARGET_BLOBS = {
    NEXT_COLUMN: "461de314dce4a4146e6821100432f2be61725c3f",
    SOURCE_NEIGHBOURS: SOURCE_NEIGHBOURS_SOURCE_BLOB,
}
TARGET_IMPORTS = {
    NEXT_COLUMN: [PHYSICAL],
    SOURCE_NEIGHBOURS: SOURCE_NEIGHBOURS_IMPORTS,
}
TARGET_ENDPOINTS = {
    NEXT_COLUMN: [NEXT_COLUMN + ".state21_label_restriction",
                  NEXT_COLUMN + ".physical_four_marker_next_four_next_label"],
    SOURCE_NEIGHBOURS: SOURCE_NEIGHBOURS_ENDPOINTS,
}
ENDPOINTS = [endpoint for module in TARGET_MODULES for endpoint in TARGET_ENDPOINTS[module]]
TARGET_PROJECT = "Actual196ZeroGapMarkerState21"

KEYS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66"
}
KEYS[CLASSIFICATION] = CLASSIFICATION_ACCEPTED_KEY
KEYS[FOURSEVEN] = NONEMPTY_FOURSEVEN_ACCEPTED_KEY
KEYS[ARITHMETIC] = NEIGHBOUR_ARITHMETIC_ACCEPTED_KEY
KEYS[PHYSICAL] = NEIGHBOUR_PHYSICAL_ACCEPTED_KEY
SOURCE_BLOBS = {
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
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "7acd5fac2591327dd94f93697860347c145e62c0"
}
SOURCE_BLOBS[CLASSIFICATION] = CLASSIFICATION_SOURCE_BLOB
SOURCE_BLOBS[FOURSEVEN] = FOURSEVEN_SOURCE_BLOB
SOURCE_BLOBS[ARITHMETIC] = ARITHMETIC_SOURCE_BLOB
SOURCE_BLOBS[PHYSICAL] = PHYSICAL_SOURCE_BLOB
PRODUCT_MODULES = [
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Actual196NongrowthAdjacency.Profiles",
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
    "P196.Drafts.Agent3TwoHistory.WordBridge"
]
OWN_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
    "P196.Foundations.IncomingCarry",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
]
COLLAR_MODULES = [COLLAR]
PREVIOUS_MODULES = PRODUCT_MODULES + OWN_MODULES + COLLAR_MODULES
CLASSIFICATION_MODULES = [CLASSIFICATION]
PRE_NONEMPTY_MODULES = PREVIOUS_MODULES + CLASSIFICATION_MODULES
NONEMPTY_MODULES = [FOURSEVEN]
NONEMPTY_PRODUCER_MODULES = [FOURSEVEN, CONTROL_TARGET]
PRE_NEIGHBOUR_MODULES = PRE_NONEMPTY_MODULES + NONEMPTY_MODULES
NEIGHBOUR_MODULES = [ARITHMETIC, PHYSICAL]
NEIGHBOUR_PRODUCER_MODULES = [ARITHMETIC, PHYSICAL, ONE_INVERSE]
MODULES = PRE_NEIGHBOUR_MODULES + NEIGHBOUR_MODULES
DIRECT_MODULES = [m for m in PRODUCT_MODULES if m.startswith("P196.Direct196Nongrowth.")]
DEPENDENCY_DONORS = {m: "product" for m in PRODUCT_MODULES}
DEPENDENCY_DONORS.update({m: "own" for m in OWN_MODULES})
DEPENDENCY_DONORS[COLLAR] = "collar"
DEPENDENCY_DONORS[CLASSIFICATION] = "classification"
DEPENDENCY_DONORS[FOURSEVEN] = "nonempty"
DEPENDENCY_DONORS[ARITHMETIC] = "neighbour"
DEPENDENCY_DONORS[PHYSICAL] = "neighbour"
PREVIOUS_PRODUCT_MODULES = [
    "P196.Drafts.Agent3TwoHistory.InverseFibers",
    "P196.Drafts.Agent3PrefixContraction.PathCounts",
    "P196.Drafts.Agent3TwoHistory.WordBridge",
    "P196.Actual196NongrowthAdjacency.Basic",
    "P196.Direct196Nongrowth.Scalar",
    "P196.Direct196Nongrowth.Triple",
    "P196.Direct196Nongrowth.TripleProduct",
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit"
]

TOOLCHAIN = "leanprover/lean4:v4.19.0"
PRODUCT_COMMIT = "7b04f146c9a34d9a8ff13712e7c47e351ca8f54d"
OWN_COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
COLLAR_COMMIT = "6b52da02f5a26d103f0ab94d2e08d0446b8c6c44"
CLASSIFICATION_COMMIT = "7f077306469e49a3ccb1157b5e81dcfdb1f955f5"
CLASSIFICATION_BASE = "2f12fd29a51256ac2cdd6349211df9b9751cdf92"
NONEMPTY_COMMIT = "c7ee5a75fd246f4dff421f56b6671b66ba5e1af7"
NONEMPTY_BASE = "5fea720a5310157b13e77a0791e272cf46c68b7f"
NEIGHBOUR_COMMIT = "a270318fb077290b1b1790bc223e51af0c8d1291"
NEIGHBOUR_BASE = "bf706d8bfe1ec9853db7ce75bd5c423edab9142d"
BASIC_COMMIT = "f5485ebfc6e8ecd7f4b130b59e216d1836fc45f3"
FULL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
FORWARD_COMMIT = "f46095e3aba623ec68298603cc6c6733c600a839"
MARKER_COMMIT = "98237c570a8453cef1f9d6ad6494d9a10a0cc157"
STRIP_COMMIT = "9d1b596ed53f8549e58026b1bf60f49b6aadd692"

CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
CONTROLS = ["lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
            "tools/verify.py", "tools/lean_source.py"]
LEDGER = "lean/.lake/kernel-replay-ok.json"
PRODUCT_REPORT = "r1-direct196-verification.json"
OWN_REPORT = "serotine90-second-growth-verification.json"
OWN_ACCEPTANCE = "serotine90-second-growth-acceptance.json"
COLLAR_REPORT = "serotine90-product-verification.json"
COLLAR_ACCEPTANCE = "serotine90-product-acceptance.json"
CLASSIFICATION_REPORT = "serotine90-empty-classification-verification.json"
CLASSIFICATION_ACCEPTANCE = "serotine90-empty-classification-acceptance.json"
CLASSIFICATION_INTAKE = "serotine90-empty-classification-intake.json"
NONEMPTY_REPORT = "serotine90-nonempty-marker-verification.json"
NONEMPTY_ACCEPTANCE = "serotine90-nonempty-marker-acceptance.json"
NONEMPTY_INTAKE = "serotine90-nonempty-marker-intake.json"
NEIGHBOUR_REPORT = "serotine90-marker-neighbours-verification.json"
NEIGHBOUR_ACCEPTANCE = "serotine90-marker-neighbours-acceptance.json"
NEIGHBOUR_INTAKE = "serotine90-marker-neighbours-intake.json"
BASIC_REPORT = "research/checkpoints/serotine90-zero-gap-predecessor/product/original-basic-report.json"
FULL_REPORT = "original/92af-active-verification.json"
FORWARD_REPORT = "original/forward-verification.json"
MARKER_REPORT = "original/marker-verification.json"
STRIP_REPORT = "original/strip-verification.json"
FORWARD_LEDGER = "original/forward-kernel-replay-ok.json"
MARKER_LEDGER = "original/marker-kernel-replay-ok.json"
STRIP_LEDGER = "original/strip-kernel-replay-ok.json"

PRODUCT_BINDING_PIN = (40478, "9e7b1a8ce1ceda51e6b867296f0c3c955a4960336f359d3ce5b4a507479cda76")
PRODUCT_REPORT_PIN = (819359, "ed64aeeb51b135a5f9151abb4d4907d450c6378882fca75a8a567a8191178840")
PRODUCT_LEDGER_PIN = (1665, "b336d606befad865250160e2cc2192fba1141ce6bf5be758e5193e1a4c33da2e")
BASIC_REPORT_PIN = (837510, "633b164deef5d5b8b6475832f3f56497da3dd2301dbeba83ae508977ce57aa8d")
FULL_REPORT_PIN = (4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d")
# Original artifact pins are populated from the retained run51671323850 bytes.
COLLAR_BINDING_PIN = (28329, "26b8ec1f0a1f40a991fd0344b8d098bcaea7a566c2611a08c108b8faf6a54cd1")
COLLAR_REPORT_PIN = (806922, "fa86246559074531113bd66b9e01b77b2c49fb1f3cd2f9dad390eccf2cd8d0f2")
COLLAR_LEDGER_PIN = (1927, "5bc1990d2e7adda6dbc8f1a35b0cb1f3126ebe90674fe662b6cbd09fbb45a725")

# Pending original accepted classification receipt identities.
CLASSIFICATION_BINDING_PIN = (54282, "e2f110b9e9f6a42bbe935a3d6efcc576c17edee592bb696303cff20c5e487c36")
CLASSIFICATION_REPORT_PIN = (806625, "5c09df0c68de98b9950f80d76aca55da30e9fd2ed12cb2b2cebfba2eef6efa1d")
CLASSIFICATION_LEDGER_PIN = (2064, "9dc904f4d88136e2fcb3eabb42e0bd63de0ca161464d627ea4a331d2b2a39f9b")
CLASSIFICATION_ACCEPTANCE_PIN = (8182, "904d3b6c66d0e40b0ab20bd13d3ef1bf5f037be1b64a97cbc07ade1aab7d9805")
CLASSIFICATION_ARTIFACT_ID = 17805852894
CLASSIFICATION_ARTIFACT_NAME = "serotine90-empty-classification-evidence-51680271334-1"
CLASSIFICATION_ZIP_SHA256 = "e0b1aa04e8b1cc5649e6e951673bce0e3483e7ed1e8c7c31979fa6ed625da79a"
CLASSIFICATION_BINDING_COUNT = 285
CLASSIFICATION_PROJECT = "Actual196ZeroGapEmptyCollarClassification"
CLASSIFICATION_ENDPOINTS = [
    CLASSIFICATION + ".coupled_neighbours",
    CLASSIFICATION + ".three_low_columns_exclude",
    CLASSIFICATION + ".physical_empty_collar_marker_restriction",
]
CLASSIFICATION_ACCEPTED = {CLASSIFICATION: CLASSIFICATION_ACCEPTED_KEY}

# Pending original Nonempty acceptance: no key, receipt pin, or artifact identity
# may be inferred from source-only review or a producer candidate.
NONEMPTY_BINDING_PIN = (64660, "0e7b4e68702741bf16793d104fb14624ce1fba5b160a68976faea96d521546a9")
NONEMPTY_REPORT_PIN = (807196, "6730ccbaa34cd7f251071d362814ced53318a698e570b85fed027a84901c0c5e")
NONEMPTY_LEDGER_PIN = (2333, "18b9dc1b1f8b5371c6d6710a2727d91f0199e91630066c2050eb5a6b100746e4")
NONEMPTY_ACCEPTANCE_PIN = (8789, "d8758fbb67b0c08af248001ad01c845faa55cae5f2195e62318755e0d19274b8")
NONEMPTY_ARTIFACT_ID = 17806966630
NONEMPTY_RUN_ID = 51680795419
NONEMPTY_ARTIFACT_NAME = "serotine90-nonempty-marker-evidence-51680795419-1"
NONEMPTY_ZIP_SHA256 = "eb07115e7ddc81c8836563b42e7c900633a177a1354849b97f9f9a37d08e3348"
NONEMPTY_BINDING_COUNT = 338
NONEMPTY_PROJECT = "Actual196ZeroGapNonemptyMarkerSharpness"
NONEMPTY_ENDPOINTS = [
    FOURSEVEN + ".physical_marker_ports",
    FOURSEVEN + ".physical_nonempty_marker_four_or_seven",
    CONTROL_TARGET + ".four_and_seven_have_nonempty_physical_controls",
]
NONEMPTY_ACCEPTED = {
    FOURSEVEN: NONEMPTY_FOURSEVEN_ACCEPTED_KEY,
    CONTROL_TARGET: NONEMPTY_CONTROLS_ACCEPTED_KEY,
}

# Pending original Neighbour acceptance: no proof key or receipt identity is
# inferred from a candidate, successful compilation, or source-only review.
NEIGHBOUR_BINDING_PIN = (127929, "c67289e9eea149c406afb0cabbe9371f9dd319d6ade74aac45677842de5c0c41")
NEIGHBOUR_REPORT_PIN = (808500, "c8ee44337fc0b9e18a1a36b7e728a5deda58c661207f6eb40ec87f82a62ffe83")
NEIGHBOUR_LEDGER_PIN = (2747, "9fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f")
NEIGHBOUR_ACCEPTANCE_PIN = (10762, "bd182b6f0173950461fd5bea035f693b3534bb14259cc65d4271ee0c69694611")
NEIGHBOUR_ARTIFACT_ID = 17811200485
NEIGHBOUR_RUN_ID = 51690396111
NEIGHBOUR_ARTIFACT_NAME = "serotine90-marker-neighbours-evidence-51690396111-1"
NEIGHBOUR_ZIP_SHA256 = "d58e5f94a1a9ebd1732ee460a622b74b233ac32cedc12b63d1182dff8e041211"
NEIGHBOUR_BINDING_COUNT = 640
NEIGHBOUR_PROJECT = "Actual196ZeroGapMarkerNeighbourRestrictions"
NEIGHBOUR_ENDPOINTS = [
    ARITHMETIC + ".marker_neighbour_restrictions",
    ARITHMETIC + ".four_marker_next_four",
    PHYSICAL + ".physical_nonempty_marker_neighbour_restrictions",
    PHYSICAL + ".physical_four_marker_next_four",
    ONE_INVERSE + ".fixed_controls_have_one_nongrowth_inverse",
]
NEIGHBOUR_ACCEPTED = {
    ARITHMETIC: NEIGHBOUR_ARITHMETIC_ACCEPTED_KEY,
    PHYSICAL: NEIGHBOUR_PHYSICAL_ACCEPTED_KEY,
    ONE_INVERSE: NEIGHBOUR_ONE_INVERSE_ACCEPTED_KEY,
}

OWN_PROJECT = "Actual196ZeroGapMarkerContinuation"
OWN_ENDPOINTS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth.high_marker_output_strip",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth.first_marker_two_step_output",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit.low_marker_exit_iff"
]
OWN_ACCEPTED = {SECOND: KEYS[SECOND], LOWEXIT: KEYS[LOWEXIT]}
COLLAR_PROJECT = "Actual196ZeroGapMarkerProduct"
COLLAR_ENDPOINTS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar.prefix_states",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar.low_edge_first_high_zero",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar.edge22_exact_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar.collar_low_marker_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary.empty_collar_exit_iff",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary.every_low_marker_has_empty_collar_path"
]
COLLAR_ACCEPTED = {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleBoundary": "cf64e40181295f1284a037f1d491c6d7c760b6949a5d4119c2fb038d720e2966",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerTripleCollar": "cf0a6ac30c59ace01662e581978d68f82906e847d0ffb6a5f7827060c53bdd66"
}
FORWARD_ENDPOINTS = [
    FORWARD + ".source_prefix_output",
    FORWARD + ".source_prefix_zero_gap_iff",
    FORWARD + ".source_prefix_fourth_of_inward_zero",
]
MARKER_ENDPOINTS = [
    MARKER + ".long_zero_gap_iff_marker",
    MARKER + ".zero_gap_iff_short_or_marker",
]
STRIP_ENDPOINTS = [
    STRIP + ".first_marker_output_strip",
    STRIP + ".long_zero_gap_has_first_high_output",
]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DONOR_METADATA = {
    "product": {
        "artifact_id": 17798126696, "run_id": 51659863047,
        "artifact_name": "r1-direct196-source-gate-51659863047-1",
        "source_commit": PRODUCT_COMMIT,
        "expected_zip_bytes": 8135897,
        "expected_zip_sha256": "ed34c85c41f5694bb46381ea09d441a93843432c595b6a030817abdfe826c851",
        "expected_bound_files": 211, "expected_missing": ["lean/lakefile.lean"],
    },
    "own": {
        "artifact_id": 17801338631, "run_id": 51667518395,
        "artifact_name": "serotine90-second-growth-evidence-51667518395-1",
        "source_commit": OWN_COMMIT,
        "expected_zip_sha256": "9fe23c146e0c799b8ab9fd3ed8f1a72ef87ca8e91bf5f7b2c764114a4cd70c5b",
        "expected_bound_files": 88, "expected_missing": [],
    },
    "collar": {
        "artifact_id": 17801434619, "run_id": 51671323850,
        "artifact_name": "serotine90-product-evidence-51671323850-1",
        "source_commit": COLLAR_COMMIT,
        "expected_zip_bytes": 8718170,
        "expected_zip_sha256": "9477fcb3739143a0d16e1cf1e3fd7dcda8c7aca58bbcafb9f8f7f23bdb5f85da",
        "expected_bound_files": 151, "expected_missing": [],
    },
}

DONOR_METADATA["classification"] = {
    "artifact_id": CLASSIFICATION_ARTIFACT_ID, "run_id": 51680271334,
    "artifact_name": CLASSIFICATION_ARTIFACT_NAME,
    "source_commit": CLASSIFICATION_COMMIT,
    "expected_zip_sha256": CLASSIFICATION_ZIP_SHA256,
    "expected_bound_files": CLASSIFICATION_BINDING_COUNT,
    "expected_missing": [],
}
DONOR_METADATA["nonempty"] = {
    "artifact_id": NONEMPTY_ARTIFACT_ID, "run_id": NONEMPTY_RUN_ID,
    "artifact_name": NONEMPTY_ARTIFACT_NAME,
    "source_commit": NONEMPTY_COMMIT,
    "expected_zip_sha256": NONEMPTY_ZIP_SHA256,
    "expected_bound_files": NONEMPTY_BINDING_COUNT,
    "expected_missing": [],
}


DONOR_METADATA["neighbour"] = {
    "artifact_id": NEIGHBOUR_ARTIFACT_ID, "run_id": NEIGHBOUR_RUN_ID,
    "artifact_name": NEIGHBOUR_ARTIFACT_NAME,
    "source_commit": NEIGHBOUR_COMMIT,
    "expected_zip_sha256": NEIGHBOUR_ZIP_SHA256,
    "expected_bound_files": NEIGHBOUR_BINDING_COUNT,
    "expected_missing": [],
}


NEXT_COLUMN_COMPILED_REPORT = "serotine90-state21-next-column-verification.json"
NEXT_COLUMN_COMPILED_INTAKE = "serotine90-state21-next-column-intake.json"
NEXT_COLUMN_COMPILED_COMMIT = "9771033e0caa78fd8c83c2bf20677f4b4bb3cafc"
NEXT_COLUMN_COMPILED_MANIFEST = (
    "research/checkpoints/serotine90-zero-gap-predecessor/"
    "state21-next-column/candidate-inputs.json"
)
NEXT_COLUMN_COMPILED_BINDING_PIN = (
    154920, "d69ba278f76e0cdc038e2fba0e7e9c7510ca087cf18b6a415f7c327d29a6c3ac",
)
NEXT_COLUMN_COMPILED_REPORT_PIN = (
    814694, "aece4dc472f315bcfee0f64d622ca83c8c480e215550261d438b27377b1de2f1",
)
NEXT_COLUMN_COMPILED_LEDGER_PIN = (
    2747, "9fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f",
)
NEXT_COLUMN_COMPILED_METADATA = {
    "artifact_id": 17810916914,
    "artifact_name": "serotine90-state21-next-column-evidence-51691528935-1",
    "run_id": 51691528935,
    "run_attempt": 1,
    "source_commit": NEXT_COLUMN_COMPILED_COMMIT,
    "source_git_blob": "461de314dce4a4146e6821100432f2be61725c3f",
    "expected_zip_bytes": 68997595,
    "expected_zip_sha256":
        "462fc2ca1b4ef328c3318c8c7c8cc30e91408c1db12e97eb03c0fbd6b914fd2e",
    "official_acceptance": False,
}
NEXT_COLUMN_COMPILED_MISSING = [
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.c",
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.c.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.ilean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.olean",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.olean.hash",
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerState21SourceNeighbours.trace",
    "serotine90-state21-next-column-acceptance.json",
]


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



def validate_counts(report, modules, unchanged, fresh, endpoints):
    replay = report["phases"]["kernel_replay"]
    require(report["phases"]["build"]["selected_module_count"] == modules,
            "Original selected-module count mismatch")
    require(replay["module_count"] == modules
            and replay["accepted_unchanged_count"] == unchanged
            and replay["requested_replay_count"] == fresh,
            "Original replay scope mismatch")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == endpoints,
            "Original endpoint count mismatch")


def validate_single_fresh(report, module, project, endpoints):
    require(report["mode"] == "changed", "Unexpected selected-gate mode")
    require(report["requested_build_modules"] == [module], "Selected module mismatch")
    require(report["requested_audit_projects"] == [project], "Audit project mismatch")
    require(report["phases"]["build"]["selected_module_count"] == 1,
            "Selected build count mismatch")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == 0,
            "Original selected gate was not one fresh same-object replay")
    require(replay["accepted_module_keys"] == {module: KEYS[module]},
            "Actual accepted module key mismatch")
    require(report["phases"]["axioms"]["endpoint_entries_checked"] == len(endpoints),
            "Endpoint count mismatch")
    audit = report["endpoint_audits"][project]
    require(audit["requested"] == endpoints, "Exact endpoint list mismatch")
    require(set(audit["observed_axioms"]) == set(endpoints), "Endpoint audit coverage mismatch")
    for endpoint in endpoints:
        require(set(audit["observed_axioms"][endpoint]) <= AXIOMS,
                "Unapproved endpoint axiom: " + endpoint)



def validate_changed_roots(report, commit, project, accepted, endpoints):
    validate_report(report, commit)
    validate_counts(report, len(accepted), 0, len(accepted), len(endpoints))
    require(report["mode"] == "changed", "Unexpected selected-gate mode")
    roots = report["requested_build_modules"]
    require(len(roots) == len(accepted) and set(roots) == set(accepted),
            "Original selected roots mismatch")
    require(report["requested_audit_projects"] == [project],
            "Original audit project mismatch")
    require(report["phases"]["kernel_replay"]["accepted_module_keys"] == accepted,
            "Original accepted keys mismatch")
    audit = report["endpoint_audits"][project]
    require(audit["requested"] == endpoints
            and set(audit["observed_axioms"]) == set(endpoints),
            "Original endpoint coverage mismatch")
    for endpoint in endpoints:
        require(set(audit["observed_axioms"][endpoint]) <= AXIOMS,
                "Original endpoint has an unapproved axiom")


def verify_authority(report, modules, payloads):
    for module in modules:
        payload = payloads[DEPENDENCY_DONORS[module]]
        require(report["source_modules_sha256"][module] == sha(payload[source_path(module)]),
                "Original authority binds a different source: " + module)
        require(report["phases"]["kernel_replay"]["accepted_module_keys"].get(module)
                == KEYS[module], "Original authority does not accept the actual pair: " + module)


def validate_acceptance(acceptance, commit, project, accepted, endpoints,
                        dependencies, report, payloads):
    require(acceptance["source_commit"] == commit
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED",
            "Acceptance receipt provenance mismatch")
    roots = acceptance["fresh_modules"]
    require(len(roots) == len(accepted) and set(roots) == set(accepted)
            and acceptance["fresh_replay_keys"] == accepted,
            "Acceptance receipt roots or keys mismatch")
    require(acceptance["audited_endpoints"] == endpoints
            and acceptance["observed_axioms"] == report["endpoint_audits"][project]["observed_axioms"],
            "Acceptance receipt audit mismatch")
    require(acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original acceptance reports dependency compilation")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(dependencies), "Acceptance dependency coverage mismatch")
    for module, row in identities.items():
        payload = payloads[DEPENDENCY_DONORS[module]]
        require(row["source_sha256"] == sha(payload[source_path(module)])
                and row["accepted_key"] == KEYS[module]
                and row["unchanged_file_count"] == 8,
                "Original acceptance dependency identity mismatch: " + module)


def require_classification_acceptance_pins():
    require(isinstance(CLASSIFICATION_ACCEPTED_KEY, str)
            and re.fullmatch(r"[0-9a-f]{64}", CLASSIFICATION_ACCEPTED_KEY) is not None,
            "Classification acceptance is pending: original accepted key is required")
    for label, pin in (
            ("bindings", CLASSIFICATION_BINDING_PIN),
            ("report", CLASSIFICATION_REPORT_PIN),
            ("ledger", CLASSIFICATION_LEDGER_PIN),
            ("acceptance", CLASSIFICATION_ACCEPTANCE_PIN)):
        require(isinstance(pin, tuple) and len(pin) == 2
                and isinstance(pin[0], int) and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]) is not None,
                "Classification acceptance is pending: original " + label + " pin is required")
    require(isinstance(CLASSIFICATION_ARTIFACT_ID, int) and CLASSIFICATION_ARTIFACT_ID > 0,
            "Classification acceptance is pending: actual artifact ID is required")
    require(isinstance(CLASSIFICATION_ARTIFACT_NAME, str) and bool(CLASSIFICATION_ARTIFACT_NAME),
            "Classification acceptance is pending: actual artifact name is required")
    require(isinstance(CLASSIFICATION_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", CLASSIFICATION_ZIP_SHA256) is not None,
            "Classification acceptance is pending: actual ZIP digest is required")
    require(isinstance(CLASSIFICATION_BINDING_COUNT, int) and CLASSIFICATION_BINDING_COUNT > 0,
            "Classification acceptance is pending: actual binding count is required")


def require_nonempty_acceptance_pins():
    for label, key in (("FourSeven", NONEMPTY_FOURSEVEN_ACCEPTED_KEY),
                       ("Controls", NONEMPTY_CONTROLS_ACCEPTED_KEY)):
        require(isinstance(key, str)
                and re.fullmatch(r"[0-9a-f]{64}", key) is not None,
                "Nonempty acceptance is pending: original " + label + " key is required")
    for label, commit in (("source", NONEMPTY_COMMIT), ("base", NONEMPTY_BASE)):
        require(isinstance(commit, str)
                and re.fullmatch(r"[0-9a-f]{40}", commit) is not None,
                "Nonempty acceptance is pending: actual " + label + " commit is required")
    for label, pin in (
            ("bindings", NONEMPTY_BINDING_PIN),
            ("report", NONEMPTY_REPORT_PIN),
            ("ledger", NONEMPTY_LEDGER_PIN),
            ("acceptance", NONEMPTY_ACCEPTANCE_PIN)):
        require(isinstance(pin, tuple) and len(pin) == 2
                and isinstance(pin[0], int) and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]) is not None,
                "Nonempty acceptance is pending: original " + label + " pin is required")
    for label, number in (("artifact ID", NONEMPTY_ARTIFACT_ID),
                          ("run ID", NONEMPTY_RUN_ID),
                          ("binding count", NONEMPTY_BINDING_COUNT)):
        require(isinstance(number, int) and number > 0,
                "Nonempty acceptance is pending: actual " + label + " is required")
    require(isinstance(NONEMPTY_ARTIFACT_NAME, str) and bool(NONEMPTY_ARTIFACT_NAME),
            "Nonempty acceptance is pending: actual artifact name is required")
    require(isinstance(NONEMPTY_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", NONEMPTY_ZIP_SHA256) is not None,
            "Nonempty acceptance is pending: actual ZIP digest is required")


def require_neighbour_acceptance_pins():
    for label, key in (("Arithmetic", NEIGHBOUR_ARITHMETIC_ACCEPTED_KEY),
                       ("Physical", NEIGHBOUR_PHYSICAL_ACCEPTED_KEY),
                       ("OneInverse", NEIGHBOUR_ONE_INVERSE_ACCEPTED_KEY)):
        require(isinstance(key, str)
                and re.fullmatch(r"[0-9a-f]{64}", key) is not None,
                "Neighbour acceptance is pending: original " + label + " key is required")
    for label, identity in (("source commit", NEIGHBOUR_COMMIT),
                            ("base commit", NEIGHBOUR_BASE),
                            ("Arithmetic source", ARITHMETIC_SOURCE_BLOB),
                            ("Physical source", PHYSICAL_SOURCE_BLOB),
                            ("OneInverse source", ONE_INVERSE_SOURCE_BLOB)):
        require(isinstance(identity, str)
                and re.fullmatch(r"[0-9a-f]{40}", identity) is not None,
                "Neighbour acceptance is pending: actual " + label + " is required")
    for label, pin in (
            ("bindings", NEIGHBOUR_BINDING_PIN),
            ("report", NEIGHBOUR_REPORT_PIN),
            ("ledger", NEIGHBOUR_LEDGER_PIN),
            ("acceptance", NEIGHBOUR_ACCEPTANCE_PIN)):
        require(isinstance(pin, tuple) and len(pin) == 2
                and isinstance(pin[0], int) and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]) is not None,
                "Neighbour acceptance is pending: original " + label + " pin is required")
    for label, number in (("artifact ID", NEIGHBOUR_ARTIFACT_ID),
                          ("run ID", NEIGHBOUR_RUN_ID),
                          ("binding count", NEIGHBOUR_BINDING_COUNT)):
        require(isinstance(number, int) and number > 0,
                "Neighbour acceptance is pending: actual " + label + " is required")
    require(isinstance(NEIGHBOUR_ARTIFACT_NAME, str) and bool(NEIGHBOUR_ARTIFACT_NAME),
            "Neighbour acceptance is pending: actual artifact name is required")
    require(isinstance(NEIGHBOUR_ZIP_SHA256, str)
            and re.fullmatch(r"[0-9a-f]{64}", NEIGHBOUR_ZIP_SHA256) is not None,
            "Neighbour acceptance is pending: actual ZIP digest is required")


def require_state21_target_metadata():
    require(len(TARGET_MODULES) == 2 and len(set(TARGET_MODULES)) == 2
            and all(isinstance(module, str)
                    and re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None
                    for module in TARGET_MODULES),
            "State21 target module identities are pending")
    require(len(ENDPOINTS) == 4 and all(isinstance(e, str) for e in ENDPOINTS)
            and len(set(ENDPOINTS)) == 4, "State21 exact four audit names are pending")
    for module in TARGET_MODULES:
        blob = TARGET_BLOBS[module]
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "State21 reviewed target source is pending: " + module)
        imports = TARGET_IMPORTS[module]
        require(isinstance(imports, list) and bool(imports)
                and all(isinstance(dependency, str) and dependency in MODULES + TARGET_MODULES
                        for dependency in imports),
                "State21 exact import closure is pending: " + module)
        endpoints = TARGET_ENDPOINTS[module]
        require(isinstance(endpoints, list) and len(endpoints) == 2
                and all(endpoint.startswith(module + ".") for endpoint in endpoints),
                "State21 exact endpoint ownership is pending: " + module)


def read_donor(directory, kind):
    raw = regular_bytes(directory, "artifact-bindings.json")
    if kind == "product":
        check_pin(raw, PRODUCT_BINDING_PIN, "Original root1 artifact bindings")
        names = CONTROLS + [LEDGER, PRODUCT_REPORT]
        modules = PRODUCT_MODULES
    elif kind == "own":
        names = CONTROLS + [
            LEDGER, OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json",
            FULL_REPORT, FORWARD_REPORT, MARKER_REPORT, STRIP_REPORT,
            FORWARD_LEDGER, MARKER_LEDGER, STRIP_LEDGER,
        ]
        modules = OWN_MODULES
    elif kind == "collar":
        check_pin(raw, COLLAR_BINDING_PIN, "Original accepted Collar artifact bindings")
        names = CONTROLS + [
            LEDGER, COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json",
            BASIC_REPORT, FULL_REPORT,
            "original/product-verification.json",
            "original/product-artifact-bindings.json",
            "original/product-kernel-replay-ok.json",
            "original/second-growth-verification.json",
            "original/second-growth-acceptance.json",
            "original/second-growth-intake.json",
            "original/second-growth-artifact-bindings.json",
            "original/second-growth-kernel-replay-ok.json",
        ]
        modules = COLLAR_MODULES
    elif kind == "classification":
        check_pin(raw, CLASSIFICATION_BINDING_PIN, "Original classification artifact bindings")
        names = CONTROLS + [
            LEDGER, CLASSIFICATION_REPORT, CLASSIFICATION_ACCEPTANCE, CLASSIFICATION_INTAKE,
            "original/original-basic-report.json",
            "original/own/" + FULL_REPORT,
        ]
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"])):
            names += ["original/" + tag + "/" + name
                      for name in ["artifact-bindings.json", LEDGER, *receipts]]
        modules = CLASSIFICATION_MODULES
    elif kind == "nonempty":
        check_pin(raw, NONEMPTY_BINDING_PIN, "Original nonempty artifact bindings")
        names = CONTROLS + [
            LEDGER, NONEMPTY_REPORT, NONEMPTY_ACCEPTANCE, NONEMPTY_INTAKE,
            "original/original-basic-report.json",
            "original/own/" + FULL_REPORT,
        ]
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"]),
                ("classification", [CLASSIFICATION_REPORT, CLASSIFICATION_ACCEPTANCE,
                                    CLASSIFICATION_INTAKE])):
            names += ["original/" + tag + "/" + name
                      for name in ["artifact-bindings.json", LEDGER, *receipts]]
        # Read both producer roots to validate the original 2-module/3-audit
        # acceptance. Only FourSeven belongs to MODULES and is installed.
        modules = NONEMPTY_PRODUCER_MODULES
    elif kind == "neighbour":
        check_pin(raw, NEIGHBOUR_BINDING_PIN, "Original neighbour artifact bindings")
        names = CONTROLS + [
            LEDGER, NEIGHBOUR_REPORT, NEIGHBOUR_ACCEPTANCE, NEIGHBOUR_INTAKE,
            "original/original-basic-report.json",
            "original/own/" + FULL_REPORT,
        ]
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"]),
                ("classification", [CLASSIFICATION_REPORT, CLASSIFICATION_ACCEPTANCE,
                                    CLASSIFICATION_INTAKE]),
                ("nonempty", [NONEMPTY_REPORT, NONEMPTY_ACCEPTANCE, NONEMPTY_INTAKE])):
            names += ["original/" + tag + "/" + name
                      for name in ["artifact-bindings.json", LEDGER, *receipts]]
        # Validate all three original roots, including OneInverse provenance.
        # Only Arithmetic and Physical belong to the restored import closure.
        modules = NEIGHBOUR_PRODUCER_MODULES
    else:
        raise RuntimeError("Unknown donor")
    wanted = DONOR_METADATA[kind]
    binding = parse_json(raw, kind + " artifact bindings")
    require(binding["source_commit"] == wanted["source_commit"]
            and str(binding["run_id"]) == str(wanted["run_id"])
            and str(binding["run_attempt"]) == "1", "Wrong artifact provenance: " + kind)
    require(binding["missing"] == wanted["expected_missing"],
            "Unexpected artifact missing files: " + kind)
    require(isinstance(binding["files"], dict)
            and len(binding["files"]) == wanted["expected_bound_files"],
            "Unexpected artifact binding count: " + kind)
    for module in modules:
        names += [source_path(module)] + build_paths(module)
    payload = {}
    for name in sorted(set(names)):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], kind + ": " + name)
        payload[name] = data
    payload["artifact-bindings.json"] = raw
    evidence = {"bindings": record(raw), "used_files": {
        name: record(data) for name, data in payload.items()}}
    return payload, binding, evidence



def installed_file_fingerprint(root, name):
    path = safe_path(root, name)
    require(path.is_file(), "Missing installed pending product: " + name)
    stat = path.stat()
    return {
        "inode": stat.st_ino,
        "mtime_ns": stat.st_mtime_ns,
        "ctime_ns": stat.st_ctime_ns,
    }


def read_unaccepted_next_column(directory, root, payloads, parser):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, NEXT_COLUMN_COMPILED_BINDING_PIN,
              "Original failed State21 packet bindings")
    binding = parse_json(raw, "Original failed State21 bindings")
    require(binding["source_commit"] == NEXT_COLUMN_COMPILED_COMMIT
            and str(binding["run_id"]) == "51691528935"
            and str(binding["run_attempt"]) == "1"
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == 754
            and binding["missing"] == NEXT_COLUMN_COMPILED_MISSING,
            "Wrong original failed State21 artifact")
    # The failed SourceNeighbours .ilean exists. It is neither consumed nor copied.
    names = CONTROLS + [
        LEDGER, NEXT_COLUMN_COMPILED_REPORT, NEXT_COLUMN_COMPILED_INTAKE,
        NEXT_COLUMN_COMPILED_MANIFEST, source_path(SOURCE_NEIGHBOURS),
    ]
    for module in [*MODULES, NEXT_COLUMN]:
        names += [source_path(module)] + build_paths(module)
    payload = {}
    for name in sorted(set(names)):
        require(name not in binding["missing"], "Missing original NextColumn input: " + name)
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], name)
        payload[name] = data
    check_pin(payload[NEXT_COLUMN_COMPILED_REPORT], NEXT_COLUMN_COMPILED_REPORT_PIN,
              "Original failed State21 canonical report")
    check_pin(payload[LEDGER], NEXT_COLUMN_COMPILED_LEDGER_PIN,
              "Original failed State21 unchanged ledger")
    report = parse_json(payload[NEXT_COLUMN_COMPILED_REPORT], "Original failed State21 report")
    require(report["schema"] == 1
            and report["source_commit"] == NEXT_COLUMN_COMPILED_COMMIT
            and report["toolchain"] == TOOLCHAIN
            and report["status"] != "passed"
            and not report.get("endpoint_audits"),
            "Failed State21 packet must not be treated as accepted")
    replayed = report.get("phases", {}).get("kernel_replay", {}).get("accepted_module_keys", {})
    require(all(module not in replayed for module in TARGET_MODULES),
            "Original failed State21 packet records a target acceptance")
    if "requested_build_modules" in report:
        require(report["requested_build_modules"] == sorted(TARGET_MODULES),
                "Failed State21 producer target scope mismatch")
    if "requested_audit_projects" in report:
        require(report["requested_audit_projects"] == [TARGET_PROJECT],
                "Failed State21 producer audit project mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"]
            and set(report["allowed_axioms"]) == AXIOMS,
            "Failed State21 producer canonical control mismatch")
    for name in CONTROLS:
        require(payload[name] == payloads["product"][name],
                "NextColumn compiled-target control mismatch: " + name)
    for module in MODULES:
        accepted = payloads[DEPENDENCY_DONORS[module]]
        for name in [source_path(module)] + build_paths(module):
            require(payload[name] == accepted[name],
                    "NextColumn original accepted import mismatch: " + name)
        require(report["source_modules_sha256"][module] == sha(accepted[source_path(module)]),
                "NextColumn producer accepted-source hash mismatch: " + module)
    source = payload[source_path(NEXT_COLUMN)]
    require(git_blob(source) == NEXT_COLUMN_COMPILED_METADATA["source_git_blob"]
            and TARGET_BLOBS[NEXT_COLUMN] == NEXT_COLUMN_COMPILED_METADATA["source_git_blob"]
            and regular_bytes(root, source_path(NEXT_COLUMN)) == source
            and parser.imports(source.decode()) == [PHYSICAL]
            and report["source_modules_sha256"][NEXT_COLUMN] == sha(source),
            "Original NextColumn source or import identity mismatch")
    failed_source = payload[source_path(SOURCE_NEIGHBOURS)]
    require(git_blob(failed_source) == "5808d6c9e8c64bf4f4c779aa2fe6633d45d5de96"
            and report["source_modules_sha256"][SOURCE_NEIGHBOURS] == sha(failed_source),
            "Original failed SourceNeighbours provenance mismatch")
    old_manifest_raw = payload[NEXT_COLUMN_COMPILED_MANIFEST]
    require(git_blob(old_manifest_raw) == "39a6ca7c3a0a270f79904ecfea874cef53c35407",
            "Original failed State21 manifest mismatch")
    old_manifest = parse_json(old_manifest_raw, "Original failed State21 manifest")
    require(old_manifest["base_commit"] == "432ab0f5e4ca5c929eedbcb3588f98d411f3b186"
            and old_manifest["accepted_dependencies"] == KEYS
            and old_manifest["dependency_donors"] == DEPENDENCY_DONORS
            and old_manifest["endpoints"] == ENDPOINTS
            and [row["module"] for row in old_manifest["targets"]] == TARGET_MODULES,
            "Original failed State21 selected scope mismatch")
    require(payload[LEDGER] == payloads["neighbour"][LEDGER],
            "Failed State21 packet changed the original accepted Neighbour ledger")
    ledger = parse_json(payload[LEDGER], "Original failed State21 ledger")
    require(all(module not in ledger for module in TARGET_MODULES),
            "A target already has an original failed State21 ledger entry")
    original_install = {}
    for module in MODULES:
        accepted = payloads[DEPENDENCY_DONORS[module]]
        for name in build_paths(module):
            original_install[name] = record(accepted[name])
    original_install[LEDGER] = record(payloads["neighbour"][LEDGER])
    require(len(original_install) == 197, "Wrong original State21 accepted import count")
    intake = parse_json(payload[NEXT_COLUMN_COMPILED_INTAKE], "Original failed State21 intake")
    require(intake["status"] == "EXACT_ACCEPTED_STATE21_IMPORTS_READY"
            and intake["carrier_commit"] == NEXT_COLUMN_COMPILED_COMMIT
            and intake["accepted_module_keys"] == KEYS
            and intake["dependency_donors"] == DEPENDENCY_DONORS
            and intake["target_modules"] == TARGET_MODULES
            and intake["requested_new_audits"] == ENDPOINTS
            and intake["installed_original_files"] == intake["validated_install_plan"]
            == original_install
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"]
            == [name for module in TARGET_MODULES for name in build_paths(module)]
            and all(intake[name] == 0 for name in (
                "compiler_invocations", "lake_build_invocations",
                "kernel_replay_invocations", "ledger_entries_synthesized")),
            "Original failed State21 accepted-import intake mismatch")
    products = {name: payload[name] for name in build_paths(NEXT_COLUMN)}
    require(len(products) == 7, "Wrong original NextColumn product count")
    evidence = {
        **NEXT_COLUMN_COMPILED_METADATA,
        "module": NEXT_COLUMN,
        "original_report_status": report["status"],
        "kernel_replay_pending": True,
        "imported_endpoint_audit_pending": True,
        "ledger_installed_from_failed_packet": False,
        "failed_source_neighbours_products_installed": 0,
        "original_accepted_import_file_count": len(original_install),
        "expected_first_replay_key": replay_key(
            products[object_stem(NEXT_COLUMN) + ".olean"],
            products[object_stem(NEXT_COLUMN) + ".trace"]),
        "bindings": record(raw),
        "used_files": {name: record(data) for name, data in payload.items()},
    }
    return products, evidence


def main():
    require(len(sys.argv) == 9,
            "Usage: restore_inputs.py PRODUCT_DONOR OWN_DONOR COLLAR_DONOR CLASSIFICATION_DONOR NONEMPTY_DONOR NEIGHBOUR_DONOR STATE21_COMPILED_DONOR RECEIPT")
    (product_arg, own_arg, collar_arg, classification_arg, nonempty_arg,
     neighbour_arg, compiled_arg, receipt) = map(Path, sys.argv[1:])
    donor_args = {"product": product_arg, "own": own_arg, "collar": collar_arg,
                  "classification": classification_arg, "nonempty": nonempty_arg,
                  "neighbour": neighbour_arg}
    require(all(not path.is_symlink() for path in donor_args.values()),
            "Donor directory is a symlink")
    directories = {kind: path.resolve(strict=True) for kind, path in donor_args.items()}
    require(all(path.is_dir() for path in directories.values())
            and len(set(directories.values())) == 6,
            "Six distinct extracted artifact directories required")
    require(not compiled_arg.is_symlink(), "Compiled NextColumn donor is a symlink")
    compiled_directory = compiled_arg.resolve(strict=True)
    require(compiled_directory.is_dir() and compiled_directory not in directories.values(),
            "Separate original compiled NextColumn donor directory required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    packet_relative = packet.relative_to(root).as_posix()
    require(not packet.is_symlink(), "Script packet is a symlink")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    provenance_names = {
        kind: receipt.stem + ".provenance/" + kind + "-kernel-replay-ok.json"
        for kind in ("product", "own", "collar", "classification", "nonempty")
    }
    state = {
        "schema": "serotine90-state21-accepted-input-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "donors": {kind: dict(value) for kind, value in DONOR_METADATA.items()},
        "compiled_next_column_donor": dict(NEXT_COLUMN_COMPILED_METADATA),
        "download_integrity_scope":
            "ZIP expectations are provenance; this script validates extracted bytes. "
            "The workflow must download the specified immutable artifacts.",
    }
    write_receipt(receipt, state)
    try:
        require_classification_acceptance_pins()
        require_nonempty_acceptance_pins()
        require_neighbour_acceptance_pins()
        require_state21_target_metadata()
        require(len(MODULES) == 28 and len(set(MODULES)) == 28
                and set(KEYS) == set(MODULES) == set(SOURCE_BLOBS)
                and set(DEPENDENCY_DONORS) == set(MODULES),
                "Pinned import closure is inconsistent")
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["accepted_dependencies"] == KEYS,
                "Candidate must bind exactly the 28 accepted dependency keys")
        require(manifest["dependency_donors"] == DEPENDENCY_DONORS,
                "Candidate dependency donor assignment mismatch")
        require(manifest["registry_key"] == TARGET_PROJECT,
                "New candidate registry key mismatch")
        require(re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Invalid candidate base commit")
        targets = manifest["targets"]
        require(isinstance(targets, list) and len(targets) == 2,
                "Exactly two new targets required")
        require([target["module"] for target in targets] == TARGET_MODULES,
                "New target module order or coverage mismatch")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == TARGET_BLOBS[module]
                    and target["imports"] == TARGET_IMPORTS[module]
                    and target["endpoints"] == TARGET_ENDPOINTS[module],
                    "New target declaration differs from the reviewed source: " + module)
        if "endpoints" in manifest:
            require(manifest["endpoints"] == ENDPOINTS, "New endpoint list mismatch")
        for name, wanted in (
                ("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                ("expected_audited_endpoints", 4), ("expected_imported_project_modules", 28)):
            if name in manifest:
                require(manifest[name] == wanted, "Candidate scope mismatch: " + name)
        expected_compiled_metadata = {
            **NEXT_COLUMN_COMPILED_METADATA,
            "module": NEXT_COLUMN,
            "binding_pin": dict(zip(("bytes", "sha256"), NEXT_COLUMN_COMPILED_BINDING_PIN)),
            "report_pin": dict(zip(("bytes", "sha256"), NEXT_COLUMN_COMPILED_REPORT_PIN)),
            "ledger_pin": dict(zip(("bytes", "sha256"), NEXT_COLUMN_COMPILED_LEDGER_PIN)),
            "binding_count": 754,
            "expected_missing": NEXT_COLUMN_COMPILED_MISSING,
        }
        require(manifest.get("compiled_unaccepted_next_column") == expected_compiled_metadata,
                "Candidate original unaccepted NextColumn provenance mismatch")
        state["target_modules"] = list(TARGET_MODULES)
        state["requested_new_audits"] = list(ENDPOINTS)
        state["candidate_manifest"] = record(manifest_raw)

        payloads, bindings = {}, {}
        for kind, directory in directories.items():
            payload, binding, evidence = read_donor(directory, kind)
            payloads[kind], bindings[kind] = payload, binding
            state["donors"][kind].update(evidence)
        product, own, collar = payloads["product"], payloads["own"], payloads["collar"]
        classification = payloads["classification"]
        nonempty = payloads["nonempty"]
        neighbour = payloads["neighbour"]
        check_pin(collar[COLLAR_REPORT], COLLAR_REPORT_PIN, "Original accepted Collar report")
        check_pin(collar[LEDGER], COLLAR_LEDGER_PIN, "Original accepted Collar ledger")
        cross_copies = [
            ("product", PRODUCT_REPORT, "original/product-verification.json"),
            ("product", "artifact-bindings.json", "original/product-artifact-bindings.json"),
            ("product", LEDGER, "original/product-kernel-replay-ok.json"),
            ("own", OWN_REPORT, "original/second-growth-verification.json"),
            ("own", OWN_ACCEPTANCE, "original/second-growth-acceptance.json"),
            ("own", "serotine90-second-growth-intake.json", "original/second-growth-intake.json"),
            ("own", "artifact-bindings.json", "original/second-growth-artifact-bindings.json"),
            ("own", LEDGER, "original/second-growth-kernel-replay-ok.json"),
            ("own", FULL_REPORT, FULL_REPORT),
        ]
        for kind, original_name, retained_name in cross_copies:
            require(payloads[kind][original_name] == collar[retained_name],
                    "Original receipt differs from its accepted Collar copy: " + retained_name)
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"])):
            for name in ["artifact-bindings.json", LEDGER, *receipts]:
                retained = "original/" + tag + "/" + name
                require(classification[retained] == payloads[tag][name],
                        "Classification donor changed an original receipt: " + retained)
        require(classification["original/original-basic-report.json"] == collar[BASIC_REPORT],
                "Classification donor changed the original adjacency report")
        require(classification["original/own/" + FULL_REPORT] == own[FULL_REPORT],
                "Classification donor changed the original 92af report")
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"]),
                ("classification", [CLASSIFICATION_REPORT, CLASSIFICATION_ACCEPTANCE,
                                    CLASSIFICATION_INTAKE])):
            for name in ["artifact-bindings.json", LEDGER, *receipts]:
                retained = "original/" + tag + "/" + name
                require(nonempty[retained] == payloads[tag][name],
                        "Nonempty donor changed an original receipt: " + retained)
        require(nonempty["original/original-basic-report.json"] == collar[BASIC_REPORT],
                "Nonempty donor changed the original adjacency report")
        require(nonempty["original/own/" + FULL_REPORT] == own[FULL_REPORT],
                "Nonempty donor changed the original 92af report")
        for tag, receipts in (
                ("product", [PRODUCT_REPORT]),
                ("own", [OWN_REPORT, OWN_ACCEPTANCE, "serotine90-second-growth-intake.json"]),
                ("collar", [COLLAR_REPORT, COLLAR_ACCEPTANCE, "serotine90-product-intake.json"]),
                ("classification", [CLASSIFICATION_REPORT, CLASSIFICATION_ACCEPTANCE,
                                    CLASSIFICATION_INTAKE]),
                ("nonempty", [NONEMPTY_REPORT, NONEMPTY_ACCEPTANCE, NONEMPTY_INTAKE])):
            for name in ["artifact-bindings.json", LEDGER, *receipts]:
                retained = "original/" + tag + "/" + name
                require(neighbour[retained] == payloads[tag][name],
                        "Neighbour donor changed an original receipt: " + retained)
        require(neighbour["original/original-basic-report.json"] == collar[BASIC_REPORT],
                "Neighbour donor changed the original adjacency report")
        require(neighbour["original/own/" + FULL_REPORT] == own[FULL_REPORT],
                "Neighbour donor changed the original 92af report")
        for name in CONTROLS:
            require(product[name] == own[name] == collar[name] == classification[name] == nonempty[name] == neighbour[name],
                    "Donors have different protected controls: " + name)
            require(regular_bytes(root, name) == product[name],
                    "Checkout protected control differs from donors: " + name)
        for name, wanted in CONTROL_PINS.items():
            require(sha(product[name]) == wanted, "Protected control pin mismatch: " + name)
        require(product["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain mismatch")

        for module in MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            require(git_blob(payload[source_path(module)]) == SOURCE_BLOBS[module],
                    "Accepted source Git blob mismatch: " + module)
            key = replay_key(payload[object_stem(module) + ".olean"],
                             payload[object_stem(module) + ".trace"])
            require(key == KEYS[module], "Actual accepted object/trace pair mismatch: " + module)
        for module in PREVIOUS_PRODUCT_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in [source_path(module)] + build_paths(module):
                check_record(payload[name], bindings["collar"]["files"][name],
                             "Accepted Collar preserves original dependency: " + name)

        for module in PREVIOUS_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in [source_path(module)] + build_paths(module):
                check_record(payload[name], bindings["classification"]["files"][name],
                             "Classification donor preserves original dependency: " + name)

        for module in PRE_NONEMPTY_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in [source_path(module)] + build_paths(module):
                check_record(payload[name], bindings["nonempty"]["files"][name],
                             "Nonempty donor preserves original dependency: " + name)

        for module in PRE_NEIGHBOUR_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in [source_path(module)] + build_paths(module):
                check_record(payload[name], bindings["neighbour"]["files"][name],
                             "Neighbour donor preserves original dependency: " + name)

        check_pin(product[PRODUCT_REPORT], PRODUCT_REPORT_PIN, "Original root1 report")
        product_report = parse_json(product[PRODUCT_REPORT], PRODUCT_REPORT)
        validate_report(product_report, PRODUCT_COMMIT)
        validate_counts(product_report, 15, 14, 1, 63)
        require(product_report["mode"] == "changed", "Original root1 report mode mismatch")
        for module in PRODUCT_MODULES:
            require(product_report["source_modules_sha256"][module]
                    == sha(product[source_path(module)]),
                    "Root1 report source mismatch: " + module)
        verify_authority(product_report, DIRECT_MODULES, payloads)

        basic_raw = collar[BASIC_REPORT]
        check_pin(basic_raw, BASIC_REPORT_PIN, "Original complete adjacency report")
        basic_report = parse_json(basic_raw, BASIC_REPORT)
        validate_report(basic_report, BASIC_COMMIT)
        validate_counts(basic_report, 21, 13, 8, 135)
        require(basic_report["mode"] == "changed"
                and basic_report["base"] == "c8cf42b01cf6f21ff19028106d30c2d104460b4f",
                "Original adjacency report provenance mismatch")
        verify_authority(basic_report, (BASIC, ADJ_PROFILES), payloads)
        state["original_adjacency_acceptance"] = {
            "artifact_id": 17798032810, "run_id": 51658889000,
            "source_commit": BASIC_COMMIT, "report": record(basic_raw),
            "source_git_blob": "d59497655e47dd1ea30d09a06545029440fa830c",
            "accepted_keys": {m: KEYS[m] for m in (BASIC, ADJ_PROFILES)},
        }

        own_report = parse_json(own[OWN_REPORT], OWN_REPORT)
        validate_changed_roots(own_report, OWN_COMMIT, OWN_PROJECT, OWN_ACCEPTED, OWN_ENDPOINTS)
        verify_authority(own_report, (SECOND, LOWEXIT), payloads)
        for module in OWN_MODULES:
            require(own_report["source_modules_sha256"][module] == sha(own[source_path(module)]),
                    "Original own report source mismatch: " + module)
        own_acceptance = parse_json(own[OWN_ACCEPTANCE], OWN_ACCEPTANCE)
        validate_acceptance(own_acceptance, OWN_COMMIT, OWN_PROJECT, OWN_ACCEPTED, OWN_ENDPOINTS,
                            (FOUNDATION, FORWARD, INCOMING, MARKER, STRIP), own_report, payloads)

        forward_report = parse_json(own[FORWARD_REPORT], FORWARD_REPORT)
        validate_report(forward_report, FORWARD_COMMIT)
        validate_single_fresh(forward_report, FORWARD,
                              "Actual196ZeroGapCarryCompletion", FORWARD_ENDPOINTS)
        require(forward_report["base"] == "84ba139d9a826cced3ce3b255a2abb0a1a701e70",
                "Original Forward base mismatch")
        verify_authority(forward_report, (FORWARD,), payloads)
        marker_report = parse_json(own[MARKER_REPORT], MARKER_REPORT)
        validate_report(marker_report, MARKER_COMMIT)
        validate_single_fresh(marker_report, MARKER,
                              "Actual196ZeroGapInteriorMarker", MARKER_ENDPOINTS)
        require(marker_report["base"] == "b6e05c169a2581d0278e2bf75fa337fab7d7d549",
                "Original Marker base mismatch")
        verify_authority(marker_report, (MARKER,), payloads)
        strip_report = parse_json(own[STRIP_REPORT], STRIP_REPORT)
        validate_report(strip_report, STRIP_COMMIT)
        validate_single_fresh(strip_report, STRIP,
                              "Actual196ZeroGapMarkerOutput", STRIP_ENDPOINTS)
        verify_authority(strip_report, (STRIP,), payloads)
        historical_ledgers = {}
        for name, module in ((FORWARD_LEDGER, FORWARD), (MARKER_LEDGER, MARKER),
                             (STRIP_LEDGER, STRIP)):
            historical = parse_json(own[name], name)
            require(historical.get(module) == KEYS[module],
                    "Original historical ledger does not retain its accepted pair: " + module)
            historical_ledgers[name] = historical

        check_pin(own[FULL_REPORT], FULL_REPORT_PIN, "Original complete 92af report")
        full = parse_json(own[FULL_REPORT], FULL_REPORT)
        validate_report(full, FULL_COMMIT)
        validate_counts(full, 6784, 6321, 463, 12031)
        require(full["mode"] == "full" and full["base"] is None,
                "Original 92af report scope mismatch")
        verify_authority(full, (INVERSE, PATHCOUNTS, WORD, FOUNDATION, INCOMING), payloads)

        collar_report = parse_json(collar[COLLAR_REPORT], COLLAR_REPORT)
        validate_changed_roots(collar_report, COLLAR_COMMIT, COLLAR_PROJECT,
                               COLLAR_ACCEPTED, COLLAR_ENDPOINTS)
        require(collar_report["base"] == "64a0edea5c1f4c1b45f2d995139ff9756bee4b55",
                "Original accepted Collar gate base mismatch")
        verify_authority(collar_report, (COLLAR,), payloads)
        for endpoint in COLLAR_ENDPOINTS:
            require(set(collar_report["endpoint_audits"][COLLAR_PROJECT]["observed_axioms"][endpoint])
                    == {"propext", "Quot.sound"}, "Original product endpoint axioms mismatch")
        collar_acceptance = parse_json(collar[COLLAR_ACCEPTANCE], COLLAR_ACCEPTANCE)
        validate_acceptance(collar_acceptance, COLLAR_COMMIT, COLLAR_PROJECT,
                            COLLAR_ACCEPTED, COLLAR_ENDPOINTS,
                            PREVIOUS_PRODUCT_MODULES, collar_report, payloads)
        collar_intake = parse_json(collar["serotine90-product-intake.json"],
                                  "serotine90-product-intake.json")
        require(collar_intake["status"] == "EXACT_ACCEPTED_PRODUCT_IMPORTS_READY"
                and collar_intake["accepted_module_keys"]
                == {m: KEYS[m] for m in PREVIOUS_PRODUCT_MODULES},
                "Original Collar intake does not retain the nine accepted dependencies")


        check_pin(classification[CLASSIFICATION_REPORT], CLASSIFICATION_REPORT_PIN,
                  "Original classification canonical report")
        check_pin(classification[CLASSIFICATION_ACCEPTANCE], CLASSIFICATION_ACCEPTANCE_PIN,
                  "Original classification acceptance receipt")
        check_pin(classification[LEDGER], CLASSIFICATION_LEDGER_PIN,
                  "Original classification ledger")
        classification_report = parse_json(classification[CLASSIFICATION_REPORT],
                                           CLASSIFICATION_REPORT)
        validate_changed_roots(classification_report, CLASSIFICATION_COMMIT,
                               CLASSIFICATION_PROJECT, CLASSIFICATION_ACCEPTED,
                               CLASSIFICATION_ENDPOINTS)
        require(classification_report["base"] == CLASSIFICATION_BASE,
                "Original classification base mismatch")
        verify_authority(classification_report, CLASSIFICATION_MODULES, payloads)
        classification_acceptance = parse_json(classification[CLASSIFICATION_ACCEPTANCE],
                                               CLASSIFICATION_ACCEPTANCE)
        validate_acceptance(classification_acceptance, CLASSIFICATION_COMMIT,
                            CLASSIFICATION_PROJECT, CLASSIFICATION_ACCEPTED,
                            CLASSIFICATION_ENDPOINTS, PREVIOUS_MODULES,
                            classification_report, payloads)
        classification_intake = parse_json(classification[CLASSIFICATION_INTAKE],
                                          CLASSIFICATION_INTAKE)
        require(classification_intake["status"] == "EXACT_ACCEPTED_EMPTY_CLASSIFICATION_IMPORTS_READY"
                and classification_intake["accepted_module_keys"]
                == {m: KEYS[m] for m in PREVIOUS_MODULES},
                "Original classification intake does not retain the 24 accepted dependencies")

        check_pin(nonempty[NONEMPTY_REPORT], NONEMPTY_REPORT_PIN,
                  "Original nonempty canonical report")
        check_pin(nonempty[NONEMPTY_ACCEPTANCE], NONEMPTY_ACCEPTANCE_PIN,
                  "Original nonempty acceptance receipt")
        check_pin(nonempty[LEDGER], NONEMPTY_LEDGER_PIN,
                  "Original nonempty ledger")
        nonempty_report = parse_json(nonempty[NONEMPTY_REPORT], NONEMPTY_REPORT)
        validate_changed_roots(nonempty_report, NONEMPTY_COMMIT, NONEMPTY_PROJECT,
                               NONEMPTY_ACCEPTED, NONEMPTY_ENDPOINTS)
        require(nonempty_report["base"] == NONEMPTY_BASE,
                "Original nonempty base mismatch")
        verify_authority(nonempty_report, NONEMPTY_MODULES, payloads)
        for module in PRE_NONEMPTY_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            require(nonempty_report["source_modules_sha256"][module]
                    == sha(payload[source_path(module)]),
                    "Original nonempty report changed an accepted dependency source: " + module)
        nonempty_acceptance = parse_json(nonempty[NONEMPTY_ACCEPTANCE], NONEMPTY_ACCEPTANCE)
        validate_acceptance(nonempty_acceptance, NONEMPTY_COMMIT, NONEMPTY_PROJECT,
                            NONEMPTY_ACCEPTED, NONEMPTY_ENDPOINTS, PRE_NONEMPTY_MODULES,
                            nonempty_report, payloads)
        # Validate the producer's second accepted root as provenance without
        # adding it to the import closure or installing any of its products.
        require(CONTROL_TARGET not in MODULES and CONTROL_TARGET not in TARGET_MODULES,
                "The producer Controls module must remain provenance only")
        control_source = nonempty[source_path(CONTROL_TARGET)]
        require(git_blob(control_source) == CONTROL_SOURCE_BLOB,
                "Original producer Controls source differs from its reviewed source")
        require(nonempty_report["source_modules_sha256"][CONTROL_TARGET]
                == sha(control_source),
                "Original report binds a different producer Controls source")
        require(replay_key(nonempty[object_stem(CONTROL_TARGET) + ".olean"],
                           nonempty[object_stem(CONTROL_TARGET) + ".trace"])
                == NONEMPTY_CONTROLS_ACCEPTED_KEY,
                "Original producer Controls object/trace pair mismatch")
        nonempty_intake = parse_json(nonempty[NONEMPTY_INTAKE], NONEMPTY_INTAKE)
        require(nonempty_intake["status"] == "EXACT_ACCEPTED_NONEMPTY47_IMPORTS_READY"
                and nonempty_intake["accepted_module_keys"]
                == {m: KEYS[m] for m in PRE_NONEMPTY_MODULES}
                and nonempty_intake["dependency_donors"]
                == {m: DEPENDENCY_DONORS[m] for m in PRE_NONEMPTY_MODULES}
                and nonempty_intake["target_modules"] == NONEMPTY_PRODUCER_MODULES
                and nonempty_intake["requested_new_audits"] == NONEMPTY_ENDPOINTS,
                "Original nonempty intake scope or accepted identities mismatch")
        for name in ("source_overwrites", "ledger_entries_synthesized",
                     "compiler_invocations", "lake_build_invocations",
                     "kernel_replay_invocations", "new_mathematical_results"):
            require(nonempty_intake[name] == 0,
                    "Original nonempty intake performed an unexpected operation: " + name)
        prior_live = nonempty_intake["live_ledger"]
        require(prior_live["donor"] == "classification" and prior_live["path"] == LEDGER
                and prior_live["entries_synthesized"] == 0
                and prior_live["bytes"] == len(classification[LEDGER])
                and prior_live["sha256"] == sha(classification[LEDGER]),
                "Original nonempty intake changed its live Classification ledger")
        state["nonempty_producer_acceptance"] = {
            "source_commit": NONEMPTY_COMMIT, "project": NONEMPTY_PROJECT,
            "fresh_modules": list(NONEMPTY_PRODUCER_MODULES),
            "fresh_replay_keys": dict(NONEMPTY_ACCEPTED),
            "audited_endpoints": list(NONEMPTY_ENDPOINTS),
            "report": record(nonempty[NONEMPTY_REPORT]),
            "acceptance": record(nonempty[NONEMPTY_ACCEPTANCE]),
            "imported_old_modules": list(NONEMPTY_MODULES),
            "provenance_only_modules": [CONTROL_TARGET],
            "provenance_only_files": {
                name: record(nonempty[name])
                for name in [source_path(CONTROL_TARGET)] + build_paths(CONTROL_TARGET)
            },
            "controls_products_installed": 0,
        }

        check_pin(neighbour[NEIGHBOUR_REPORT], NEIGHBOUR_REPORT_PIN,
                  "Original neighbour canonical report")
        check_pin(neighbour[NEIGHBOUR_ACCEPTANCE], NEIGHBOUR_ACCEPTANCE_PIN,
                  "Original neighbour acceptance receipt")
        check_pin(neighbour[LEDGER], NEIGHBOUR_LEDGER_PIN,
                  "Original neighbour ledger")
        neighbour_report = parse_json(neighbour[NEIGHBOUR_REPORT], NEIGHBOUR_REPORT)
        validate_changed_roots(neighbour_report, NEIGHBOUR_COMMIT, NEIGHBOUR_PROJECT,
                               NEIGHBOUR_ACCEPTED, NEIGHBOUR_ENDPOINTS)
        require(neighbour_report["base"] == NEIGHBOUR_BASE,
                "Original neighbour base mismatch")
        verify_authority(neighbour_report, NEIGHBOUR_MODULES, payloads)
        for module in PRE_NEIGHBOUR_MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            require(neighbour_report["source_modules_sha256"][module]
                    == sha(payload[source_path(module)]),
                    "Original neighbour report changed an accepted dependency source: " + module)
        neighbour_acceptance = parse_json(neighbour[NEIGHBOUR_ACCEPTANCE], NEIGHBOUR_ACCEPTANCE)
        validate_acceptance(neighbour_acceptance, NEIGHBOUR_COMMIT, NEIGHBOUR_PROJECT,
                            NEIGHBOUR_ACCEPTED, NEIGHBOUR_ENDPOINTS, PRE_NEIGHBOUR_MODULES,
                            neighbour_report, payloads)
        require(ONE_INVERSE not in MODULES and ONE_INVERSE not in TARGET_MODULES,
                "The producer OneInverse module must remain provenance only")
        one_inverse_source = neighbour[source_path(ONE_INVERSE)]
        require(git_blob(one_inverse_source) == ONE_INVERSE_SOURCE_BLOB,
                "Original producer OneInverse source identity mismatch")
        require(neighbour_report["source_modules_sha256"][ONE_INVERSE]
                == sha(one_inverse_source),
                "Original report binds a different producer OneInverse source")
        require(replay_key(neighbour[object_stem(ONE_INVERSE) + ".olean"],
                           neighbour[object_stem(ONE_INVERSE) + ".trace"])
                == NEIGHBOUR_ONE_INVERSE_ACCEPTED_KEY,
                "Original producer OneInverse object/trace pair mismatch")
        neighbour_intake = parse_json(neighbour[NEIGHBOUR_INTAKE], NEIGHBOUR_INTAKE)
        require(neighbour_intake["status"] == "EXACT_ACCEPTED_NEIGHBOUR_IMPORTS_READY"
                and neighbour_intake["accepted_module_keys"]
                == {m: KEYS[m] for m in PRE_NEIGHBOUR_MODULES}
                and neighbour_intake["dependency_donors"]
                == {m: DEPENDENCY_DONORS[m] for m in PRE_NEIGHBOUR_MODULES}
                and neighbour_intake["target_modules"] == NEIGHBOUR_PRODUCER_MODULES
                and neighbour_intake["requested_new_audits"] == NEIGHBOUR_ENDPOINTS,
                "Original neighbour intake scope or accepted identities mismatch")
        for name in ("source_overwrites", "ledger_entries_synthesized",
                     "compiler_invocations", "lake_build_invocations",
                     "kernel_replay_invocations", "new_mathematical_results"):
            require(neighbour_intake[name] == 0,
                    "Original neighbour intake performed an unexpected operation: " + name)
        neighbour_prior_live = neighbour_intake["live_ledger"]
        require(neighbour_prior_live["donor"] == "nonempty"
                and neighbour_prior_live["path"] == LEDGER
                and neighbour_prior_live["entries_synthesized"] == 0
                and neighbour_prior_live["bytes"] == len(nonempty[LEDGER])
                and neighbour_prior_live["sha256"] == sha(nonempty[LEDGER]),
                "Original neighbour intake changed its live Nonempty ledger")
        state["neighbour_producer_acceptance"] = {
            "source_commit": NEIGHBOUR_COMMIT, "project": NEIGHBOUR_PROJECT,
            "fresh_modules": list(NEIGHBOUR_PRODUCER_MODULES),
            "fresh_replay_keys": dict(NEIGHBOUR_ACCEPTED),
            "audited_endpoints": list(NEIGHBOUR_ENDPOINTS),
            "report": record(neighbour[NEIGHBOUR_REPORT]),
            "acceptance": record(neighbour[NEIGHBOUR_ACCEPTANCE]),
            "imported_old_modules": list(NEIGHBOUR_MODULES),
            "provenance_only_modules": [ONE_INVERSE],
            "provenance_only_files": {
                name: record(neighbour[name])
                for name in [source_path(ONE_INVERSE)] + build_paths(ONE_INVERSE)
            },
            "one_inverse_products_installed": 0,
        }

        check_pin(product[LEDGER], PRODUCT_LEDGER_PIN, "Original root1 ledger")
        original_ledgers = {
            kind: parse_json(payload[LEDGER], kind + " original ledger")
            for kind, payload in payloads.items()
        }
        product_keys = product_report["phases"]["kernel_replay"]["accepted_module_keys"]
        require(len(product_keys) == 15
                and all(original_ledgers["product"].get(module) == key
                        for module, key in product_keys.items()),
                "Original root1 ledger/report mismatch")
        require(all(original_ledgers["own"].get(module) == key
                    for module, key in OWN_ACCEPTED.items()),
                "Original own ledger/report mismatch")
        require(all(original_ledgers["own"].get(module) == KEYS[module]
                    for module in (FORWARD, MARKER, STRIP)),
                "Original own ledger lost accepted growth-chain entries")
        require(all(original_ledgers["collar"].get(module) == key
                    for module, key in COLLAR_ACCEPTED.items()),
                "Original Collar ledger/report mismatch")
        require(all(original_ledgers["collar"].get(module) == key
                    for module, key in original_ledgers["product"].items()),
                "Original Collar ledger changed an inherited root1 entry")
        require(original_ledgers["classification"].get(CLASSIFICATION) == KEYS[CLASSIFICATION],
                "Original classification ledger/report mismatch")
        require(all(original_ledgers["classification"].get(module) == key
                    for module, key in original_ledgers["collar"].items()),
                "Original classification ledger changed an inherited Collar entry")
        require(all(original_ledgers["nonempty"].get(module) == key
                    for module, key in NONEMPTY_ACCEPTED.items()),
                "Original nonempty ledger/report mismatch")
        require(all(original_ledgers["nonempty"].get(module) == key
                    for module, key in original_ledgers["classification"].items()),
                "Original nonempty ledger changed an inherited Classification entry")
        require(all(original_ledgers["neighbour"].get(module) == key
                    for module, key in NEIGHBOUR_ACCEPTED.items()),
                "Original neighbour ledger/report mismatch")
        require(all(original_ledgers["neighbour"].get(module) == key
                    for module, key in original_ledgers["nonempty"].items()),
                "Original neighbour ledger changed an inherited Nonempty entry")
        for original_ledger in [*original_ledgers.values(), *historical_ledgers.values()]:
            for module, key in KEYS.items():
                if module in original_ledger:
                    require(original_ledger[module] == key,
                            "Conflicting original ledger entry: " + module)
            require(all(module not in original_ledger for module in TARGET_MODULES),
                    "A new target already appears in an original donor ledger")

        protected = {name: product[name] for name in CONTROLS}
        protected[packet_relative + "/candidate-inputs.json"] = manifest_raw
        protected[packet_relative + "/" + Path(__file__).name] = Path(__file__).read_bytes()
        protected[BASIC_REPORT] = basic_raw
        for module in MODULES:
            protected[source_path(module)] = payloads[DEPENDENCY_DONORS[module]][source_path(module)]
        for name in (manifest["registry_path"], manifest["workflow_path"]):
            protected[name] = regular_bytes(root, name)
        for name in manifest.get("ownership_files", []):
            data = regular_bytes(root, name)
            if "ownership_file_blobs" in manifest:
                require(git_blob(data) == manifest["ownership_file_blobs"][name],
                        "Original ownership source or registry changed: " + name)
            protected[name] = data
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Checkout differs from accepted input: " + name)

        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        for module in MODULES:
            dependencies = parser.imports(protected[source_path(module)].decode())
            require(all(not dependency.startswith("P196.") or dependency in MODULES
                        for dependency in dependencies),
                    "Accepted source has an unbound project import: " + module)
        for target in targets:
            module = target["module"]
            target_data = regular_bytes(root, source_path(module))
            require(git_blob(target_data) == TARGET_BLOBS[module],
                    "New source Git blob mismatch: " + module)
            require(parser.imports(target_data.decode()) == TARGET_IMPORTS[module],
                    "New target imports differ from the reviewed source: " + module)
            protected[source_path(module)] = target_data
            if "source_checkpoint_path" in target:
                name = target["source_checkpoint_path"]
                require(regular_bytes(root, name) == target_data,
                        "New source checkpoint differs: " + module)
                protected[name] = target_data

        # Preserve applicable instruction files without creating or editing them.
        instruction_names = {"AGENTS.md"}
        for name in protected:
            relative_parent = Path(name).parent
            for ancestor in (relative_parent, *relative_parent.parents):
                instruction_names.add((ancestor / "AGENTS.md").as_posix())
        for name in sorted(instruction_names):
            path = safe_path(root, name)
            if path.exists():
                protected[name] = regular_bytes(root, name)

        compiled_products, compiled_evidence = read_unaccepted_next_column(
            compiled_directory, root, payloads, parser)
        target_outputs = build_paths(SOURCE_NEIGHBOURS)
        require(len(target_outputs) == 7 and len(set(target_outputs)) == 7,
                "Unexpected uncached SourceNeighbours product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "New target product already exists: " + name)
        install = {}
        for module in MODULES:
            payload = payloads[DEPENDENCY_DONORS[module]]
            for name in build_paths(module):
                install[name] = payload[name]
        require(len(install) == 196, "Unexpected accepted build-product count")
        require(all(name not in install for name in build_paths(CONTROL_TARGET)),
                "Producer Controls cache products must not be installed")
        require(all(name not in install for name in build_paths(ONE_INVERSE)),
                "Producer OneInverse cache products must not be installed")
        install[LEDGER] = neighbour[LEDGER]
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)
        for name, data in compiled_products.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting pending NextColumn product: " + name)
        provenance_paths = {}
        for kind, name in provenance_names.items():
            path = safe_path(receipt.parent, name)
            provenance_paths[kind] = path
            if path.exists():
                require(path.is_file() and path.read_bytes() == payloads[kind][LEDGER],
                        "Different preexisting provenance ledger: " + kind)

        authorities = {
            m: "product:" + PRODUCT_REPORT for m in DIRECT_MODULES
        }
        authorities.update({m: "own:" + FULL_REPORT
                            for m in (INVERSE, PATHCOUNTS, WORD, FOUNDATION, INCOMING)})
        authorities.update({m: "collar:" + BASIC_REPORT for m in (BASIC, ADJ_PROFILES)})
        authorities.update({
            FORWARD: "own:" + FORWARD_REPORT, MARKER: "own:" + MARKER_REPORT,
            STRIP: "own:" + STRIP_REPORT, SECOND: "own:" + OWN_REPORT,
            LOWEXIT: "own:" + OWN_REPORT, COLLAR: "collar:" + COLLAR_REPORT,
            CLASSIFICATION: "classification:" + CLASSIFICATION_REPORT,
            FOURSEVEN: "nonempty:" + NONEMPTY_REPORT,
            ARITHMETIC: "neighbour:" + NEIGHBOUR_REPORT,
            PHYSICAL: "neighbour:" + NEIGHBOUR_REPORT,
        })
        require(set(authorities) == set(MODULES), "Incomplete original acceptance authority coverage")
        state["accepted_module_keys"] = dict(KEYS)
        state["dependency_donors"] = dict(DEPENDENCY_DONORS)
        state["acceptance_authorities"] = authorities
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["unaccepted_next_column_target"] = compiled_evidence
        state["unaccepted_next_column_install_plan"] = {
            name: record(data) for name, data in compiled_products.items()
        }
        state["preserved_original_ledgers"] = {
            kind: {"path": str(provenance_paths[kind]), **record(payloads[kind][LEDGER]),
                   "installed_as_live_ledger": False}
            for kind in provenance_names
        }
        state["live_ledger"] = {
            "donor": "neighbour", "path": LEDGER, **record(neighbour[LEDGER]),
            "entries_synthesized": 0,
        }
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for kind, name in provenance_names.items():
            install_exact(receipt.parent, name, payloads[kind][LEDGER])
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in compiled_products.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for kind, name in provenance_names.items():
            require(regular_bytes(receipt.parent, name) == payloads[kind][LEDGER],
                    "Preserved original ledger changed: " + kind)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Restored live ledger")
        require(after_ledger == original_ledgers["neighbour"]
                and all(module not in after_ledger for module in TARGET_MODULES),
                "Live ledger changed or contains a new target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a new target product: " + name)
        for name, data in compiled_products.items():
            require(regular_bytes(root, name) == data,
                    "Restored pending NextColumn bytes changed: " + name)
        state["installed_unaccepted_next_column_files"] = dict(
            state["unaccepted_next_column_install_plan"])
        state["unaccepted_next_column_stat_fingerprints"] = {
            name: installed_file_fingerprint(root, name) for name in compiled_products
        }
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["original_input_file_count"] = len(install) + len(compiled_products)
        require(state["original_input_file_count"] == 204,
                "Wrong accepted plus pending original-input file count")
        state["status"] = "EXACT_ACCEPTED_STATE21_IMPORTS_READY"
        write_receipt(receipt, state)
        print(json.dumps({
            "status": state["status"], "receipt": str(receipt),
            "target_modules": TARGET_MODULES, "accepted_dependency_modules": 28,
            "installed_build_products": 196, "installed_original_files": len(install),
            "installed_unaccepted_next_column_products": len(compiled_products),
            "unaccepted_next_column_target": NEXT_COLUMN,
            "compiled_target_official_acceptance": False,
            "original_input_file_count": state["original_input_file_count"],
            "live_ledger_donor": "neighbour",
            "preserved_original_ledgers": {k: str(v) for k, v in provenance_paths.items()},
            "compiler_invocations": 0, "lake_build_invocations": 0,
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
