#!/usr/bin/env python3
"""Restore28 accepted SevenEven inputs without old proof execution.

Usage: python3 -B restore_inputs.py DONOR RECEIPT
The sole original accepted SevenCentre artifact supplies all28 original inputs.
Its genuine partial ledger remains unchanged. Complete Nonempty and Centre
acceptance chains are verified from original retained bytes. The historical
Centre ZIP-validation receipt is reused verbatim without reconstructing a ZIP.
Only196 original products plus the original SevenCentre ledger are installed.
Fresh source and activation base must both be bound before installation.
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
MARKER_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre"
SEVEN_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre"
TARGET_MODULES = [SEVEN_CENTRE]
TARGET_BLOBS = {SEVEN_CENTRE: "ef60336a7c15b9a0c76c79b4c9ce76f288d68aa7"}
TARGET_IMPORTS = {SEVEN_CENTRE: [MARKER_CENTRE, FOURSEVEN]}
TARGET_ENDPOINTS = {SEVEN_CENTRE: [
    SEVEN_CENTRE + ".seven_centre_middle_mod11",
    SEVEN_CENTRE + ".physical_seven_marker_centre_bound",
]}
ENDPOINTS = TARGET_ENDPOINTS[SEVEN_CENTRE]
TARGET_PROJECT = "Actual196ZeroGapSevenMarkerNearestCentre"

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
MODULES = PRE_NONEMPTY_MODULES + NONEMPTY_MODULES
DIRECT_MODULES = [m for m in PRODUCT_MODULES if m.startswith("P196.Direct196Nongrowth.")]
DEPENDENCY_DONORS = {m: "product" for m in PRODUCT_MODULES}
DEPENDENCY_DONORS.update({m: "own" for m in OWN_MODULES})
DEPENDENCY_DONORS[COLLAR] = "collar"
DEPENDENCY_DONORS[CLASSIFICATION] = "classification"
DEPENDENCY_DONORS[FOURSEVEN] = "nonempty"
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



# Fresh selection is separate from the inherited 26-input authority map.
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre"
RUNTIME = "serotine90-seven-marker-nearest-centre"
SUCCESS = "EXACT_ACCEPTED_SEVEN_MARKER_NEAREST_CENTRE_IMPORTS_READY"
CENTRE_AUTHORITY_BLOB = "06d936f09bed29fe1f9569a1cb4e778b908b2201"
CENTRE_ACCEPTED_KEY = "6c94422d0b4621a5e2f13e3e67d501d22498fc35f63ec8ac690c9b619f17fd71"
CENTRE_SOURCE_BLOB = "098c0489bfa9c7c5b1a9d36127313806b0f762fb"
SEVEN_KEYS = {**KEYS, MARKER_CENTRE: CENTRE_ACCEPTED_KEY}
SEVEN_SOURCE_BLOBS = {**SOURCE_BLOBS, MARKER_CENTRE: CENTRE_SOURCE_BLOB}
SEVEN_MODULES = list(SEVEN_KEYS)
SEVEN_DEPENDENCY_DONORS = {module: "nonempty" for module in MODULES}
SEVEN_DEPENDENCY_DONORS[MARKER_CENTRE] = "centre"
SEVEN_RUNTIME_DONORS = {
    "nonempty": RUNTIME + "-nonempty-donor",
    "centre": RUNTIME + "-centre-donor",
}
OWNER_FILES = json.loads(r'''{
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
  "lean/registry.d/Actual196ZeroGapMarkerCentre.json": "645fbae7e126c893eb415ae0d2df95e4606b3067"
}''')
SEVEN_DONORS = json.loads(r'''[
  {
    "tag": "nonempty",
    "id": 17806966630,
    "run_id": 51680795419,
    "run_attempt": 1,
    "name": "serotine90-nonempty-marker-evidence-51680795419-1",
    "source_commit": "c7ee5a75fd246f4dff421f56b6671b66ba5e1af7",
    "base_commit": "5fea720a5310157b13e77a0791e272cf46c68b7f",
    "zip_bytes": 20663512,
    "sha256": "eb07115e7ddc81c8836563b42e7c900633a177a1354849b97f9f9a37d08e3348",
    "binding_count": 338,
    "expected_missing": [],
    "source_git_blobs": {
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "108bac9e49fa6aa22a7d59642bb020e2c28b2934",
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyCollarControls": "0a7f3781fce0f0c0c12c2c2706ff04bf2acaad71"
    },
    "accepted_replay_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven": "39f03d95b0c2539212cf9ca154bfdc8c7582538a3882c7dffbff1bca652f4d84",
      "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyCollarControls": "355e107f37aa4ec93db7d82107c55d68e2420ce865a2d6821dffd2e62d8a2b01"
    },
    "expected_fresh_modules": 2,
    "expected_fresh_replays": 2,
    "expected_audited_endpoints": 3,
    "binding_pin": {
      "bytes": 64660,
      "sha256": "0e7b4e68702741bf16793d104fb14624ce1fba5b160a68976faea96d521546a9"
    },
    "report_pin": {
      "bytes": 807196,
      "sha256": "6730ccbaa34cd7f251071d362814ced53318a698e570b85fed027a84901c0c5e"
    },
    "acceptance_pin": {
      "bytes": 8789,
      "sha256": "d8758fbb67b0c08af248001ad01c845faa55cae5f2195e62318755e0d19274b8"
    },
    "ledger_pin": {
      "bytes": 2333,
      "sha256": "18b9dc1b1f8b5371c6d6710a2727d91f0199e91630066c2050eb5a6b100746e4"
    }
  },
  {
    "tag": "centre",
    "id": 17803291554,
    "run_id": 51672507087,
    "run_attempt": 1,
    "name": "serotine90-centre-evidence-51672507087-1",
    "source_commit": "9f44c3a5e2b587656f4a1b31dff9fb97575efda9",
    "base_commit": "71754e866f0fc519f12718306a91af5bf4e3ebf9",
    "zip_bytes": 6495931,
    "sha256": "0e6e9960842d32f93349ec297cd5036e3a9e91fcf8566bdb7f0218ea3afab249",
    "member_count": 47,
    "binding_count": 46,
    "source_git_blobs": {
      "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre": "098c0489bfa9c7c5b1a9d36127313806b0f762fb"
    },
    "accepted_replay_keys": {
      "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre": "6c94422d0b4621a5e2f13e3e67d501d22498fc35f63ec8ac690c9b619f17fd71"
    },
    "expected_fresh_modules": 1,
    "expected_fresh_replays": 1,
    "expected_audited_endpoints": 1,
    "raw_receipt_authority": "ENTIRE_ORIGINAL_ZIP_SIZE_AND_SHA256"
  }
]''')


NONEMPTY_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker"
NONEMPTY_FIXED_FILES = json.loads(r'''{
  "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker/restore_inputs.py": "a1983f83bcba9087699e38c6e9af9da54c089653",
  "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker/preflight.py": "f5d09f491e95a2c3fa2f3bead9f93e54a9bebd55",
  "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker/check_result.py": "11c168f63a1915774ae42a89d51525dda7f771ee",
  "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker/collect_evidence.py": "c77eace868db0c56887da81d92ccb18937716a66",
  "research/checkpoints/serotine90-zero-gap-predecessor/nonempty-marker/candidate-inputs.json": "cdb69b0d15bba428e2f77aa497106bb09ec4db3e",
  ".github/workflows/research-serotine90-nonempty-marker.yml": "290af745f8602f24bd91a5d920926f72922bdf7b",
  "lean/registry.d/Actual196ZeroGapNonemptyMarkerSharpness.json": "fe51ed9613933ea7f975a5ff7b15febf11b7eabf"
}''')

# Accepted SevenCentre transport is independent of the new guarded target.
SEVEN_PRODUCER_MODULES = list(TARGET_MODULES)
SEVEN_PRODUCER_SOURCE_BLOBS = dict(TARGET_BLOBS)
SEVEN_PRODUCER_IMPORTS = dict(TARGET_IMPORTS)
SEVEN_PRODUCER_ENDPOINTS = list(ENDPOINTS)
SEVEN_PRODUCER_PROJECT = TARGET_PROJECT
SEVEN_PRODUCER_PACKET = PACKET
SEVEN_PRODUCER_REPORT = RUNTIME + "-verification.json"
SEVEN_PRODUCER_ACCEPTANCE = RUNTIME + "-acceptance.json"
SEVEN_PRODUCER_INTAKE = RUNTIME + "-intake.json"
SEVEN_PRODUCER_COMMIT = "188cb26e44cebdc740b3bb71aabe6911da9d06ff"
SEVEN_PRODUCER_BASE = "e0f863c4acfcf4d877e2b192f7586d55b1d7f34d"
SEVEN_PRODUCER_RUN_ID = 51715837311
SEVEN_PRODUCER_ARTIFACT_ID = 17820594205
SEVEN_PRODUCER_ARTIFACT_NAME = "serotine90-seven-marker-nearest-centre-evidence-51715837311-1"
SEVEN_PRODUCER_ZIP_BYTES = 39538203
SEVEN_PRODUCER_ZIP_SHA256 = "5a2c475d8848103c84ec1ab988b13d5a2839afdda6e38cbfc56c758a4c8aa76d"
SEVEN_PRODUCER_BINDING_COUNT = 679
SEVEN_PRODUCER_BINDING_PIN = (137859, "aac4bb6572ed6adc3d60a9d2bc3e8f46de9e5df35cf3eeaa527976809a30037f")
SEVEN_PRODUCER_REPORT_PIN = (809509, "0892d2ef31096566aba59e1f3ae7042f5798dc256bb87223e48a0fed20e5a63c")
SEVEN_PRODUCER_ACCEPTANCE_PIN = (25248, "3508eec45af3056e8ce3cc4def3f539f962884349919ab62cc918d99abcc9329")
SEVEN_PRODUCER_LEDGER_PIN = (2469, "ff8c49e46439b15795604c7610eaa480e7058ef5f63e466f90552867185f777a")
SEVEN_PRODUCER_ACCEPTED_KEYS = {SEVEN_CENTRE: "dcce0b5ae06fcec6ebeb4cbfbf2154ea5d211e52a1a6bd1cf8ebec24e0c91561"}
SEVEN_PRODUCER_FIXED_FILES = json.loads(r'''{
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/restore_inputs.py": "f8f2965203b9fc0e39d6ce76fb64f17db27df987",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/preflight.py": "6fec5babf4b620f408cea4ec2b7548b3585b6e26",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/check_result.py": "dec22d1caf658240afeba3d45a9ae87ca9280fad",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/collect_evidence.py": "5c7094b6d2eab0284fc6844d5af1346cee3eace3",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/candidate-inputs.json": "eae4e050976990876d851a77650f0938328b94ea",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/centre_authority.py": "06d936f09bed29fe1f9569a1cb4e778b908b2201",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre/download_original.py": "91186ea1f49b96f1a5b3808c144b7990a72b0a01",
  ".github/workflows/research-serotine90-seven-marker-nearest-centre.yml": "ca6ea1142e918814c4f7269a174950847922ccfc",
  "lean/registry.d/Actual196ZeroGapSevenMarkerNearestCentre.json": "56f7bec9767733ec5cdba2100f57aedf6ed89654"
}''')
SEVEN_PRODUCER_METADATA = json.loads(r'''{
  "tag": "seven",
  "id": 17820594205,
  "run_id": 51715837311,
  "run_attempt": 1,
  "name": "serotine90-seven-marker-nearest-centre-evidence-51715837311-1",
  "source_commit": "188cb26e44cebdc740b3bb71aabe6911da9d06ff",
  "base_commit": "e0f863c4acfcf4d877e2b192f7586d55b1d7f34d",
  "zip_bytes": 39538203,
  "sha256": "5a2c475d8848103c84ec1ab988b13d5a2839afdda6e38cbfc56c758a4c8aa76d",
  "binding_count": 679,
  "expected_missing": [],
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre": "ef60336a7c15b9a0c76c79b4c9ce76f288d68aa7"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerNearestCentre": "dcce0b5ae06fcec6ebeb4cbfbf2154ea5d211e52a1a6bd1cf8ebec24e0c91561"
  },
  "expected_fresh_modules": 1,
  "expected_fresh_replays": 1,
  "expected_audited_endpoints": 2,
  "binding_pin": {
    "bytes": 137859,
    "sha256": "aac4bb6572ed6adc3d60a9d2bc3e8f46de9e5df35cf3eeaa527976809a30037f"
  },
  "report_pin": {
    "bytes": 809509,
    "sha256": "0892d2ef31096566aba59e1f3ae7042f5798dc256bb87223e48a0fed20e5a63c"
  },
  "acceptance_pin": {
    "bytes": 25248,
    "sha256": "3508eec45af3056e8ce3cc4def3f539f962884349919ab62cc918d99abcc9329"
  },
  "ledger_pin": {
    "bytes": 2469,
    "sha256": "ff8c49e46439b15795604c7610eaa480e7058ef5f63e466f90552867185f777a"
  }
}''')
SEVEN_NONEMPTY_PREFIX = "original/nonempty/"
SEVEN_CENTRE_PREFIX = "original/centre/"

SEVEN_EVEN = "P196.Actual196NongrowthAdjacency.ZeroGapSevenMarkerEvenCentre"
SEVEN_EVEN_MODULES = [SEVEN_EVEN]
SEVEN_EVEN_BLOBS = {SEVEN_EVEN: "4709d7148ca32c153d3c3b85285f0e57056e0fc4"}
SEVEN_EVEN_IMPORTS = {SEVEN_EVEN: [SEVEN_CENTRE]}
SEVEN_EVEN_ENDPOINTS = {SEVEN_EVEN: [
    SEVEN_EVEN + ".physical_seven_marker_even_centre_middle_cases",
    SEVEN_EVEN + ".seven_even_centre_sharp_control",
]}
SEVEN_EVEN_AUDITS = SEVEN_EVEN_ENDPOINTS[SEVEN_EVEN]
SEVEN_EVEN_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-even-centre"
SEVEN_EVEN_RUNTIME = "serotine90-seven-marker-even-centre"
SEVEN_EVEN_PROJECT = "Actual196ZeroGapSevenMarkerEvenCentre"
SEVEN_EVEN_SUCCESS = "EXACT_ACCEPTED_SEVEN_MARKER_EVEN_CENTRE_IMPORTS_READY"
SEVEN_EVEN_ACCEPTED_KEYS = {**SEVEN_KEYS, **SEVEN_PRODUCER_ACCEPTED_KEYS}
SEVEN_EVEN_ACCEPTED_SOURCE_BLOBS = {**SEVEN_SOURCE_BLOBS, **SEVEN_PRODUCER_SOURCE_BLOBS}
SEVEN_EVEN_ACCEPTED_MODULES = list(SEVEN_EVEN_ACCEPTED_KEYS)
SEVEN_EVEN_OWNER_FILES = dict(OWNER_FILES)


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



def load_centre_authority():
    packet = Path(__file__).resolve(strict=True).parent
    raw = regular_bytes(packet, "centre_authority.py")
    require(git_blob(raw) == CENTRE_AUTHORITY_BLOB,
            "Original Centre authority helper changed")
    spec = importlib.util.spec_from_file_location(
        "serotine90_original_centre_authority", packet / "centre_authority.py")
    require(spec is not None and spec.loader is not None,
            "Original Centre authority helper cannot be loaded")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def require_seven_target_pins():
    require(TARGET_MODULES == [SEVEN_CENTRE]
            and TARGET_BLOBS == {
                SEVEN_CENTRE: "ef60336a7c15b9a0c76c79b4c9ce76f288d68aa7"}
            and TARGET_IMPORTS == {SEVEN_CENTRE: [MARKER_CENTRE, FOURSEVEN]}
            and TARGET_ENDPOINTS == {SEVEN_CENTRE: [
                SEVEN_CENTRE + ".seven_centre_middle_mod11",
                SEVEN_CENTRE + ".physical_seven_marker_centre_bound",
            ]} and ENDPOINTS == TARGET_ENDPOINTS[SEVEN_CENTRE],
            "SevenCentre source or ordered public interface changed")


def require_seven_producer_pins():
    require_classification_acceptance_pins()
    require_nonempty_acceptance_pins()
    centre = load_centre_authority()
    centre.require_producer_acceptance_pins()
    require(len(MODULES) == 26 and set(MODULES) == set(KEYS) == set(SOURCE_BLOBS),
            "Original Nonempty accepted closure changed")
    require(len(SEVEN_MODULES) == 27
            and set(SEVEN_MODULES) == set(SEVEN_KEYS) == set(SEVEN_SOURCE_BLOBS)
            == set(SEVEN_DEPENDENCY_DONORS)
            and SEVEN_KEYS == {**KEYS, MARKER_CENTRE: CENTRE_ACCEPTED_KEY}
            and SEVEN_SOURCE_BLOBS == {**SOURCE_BLOBS, MARKER_CENTRE: CENTRE_SOURCE_BLOB},
            "SevenCentre accepted import closure changed")
    require(centre.PRODUCER_ACCEPTED_KEYS == {MARKER_CENTRE: CENTRE_ACCEPTED_KEY}
            and centre.PRODUCER_SOURCE_BLOBS == {MARKER_CENTRE: CENTRE_SOURCE_BLOB},
            "Original MarkerCentre authority differs")
    require(SEVEN_DEPENDENCY_DONORS
            == {**{module: "nonempty" for module in MODULES}, MARKER_CENTRE: "centre"},
            "SevenCentre original donor mapping changed")
    require(len(OWNER_FILES) == 31
            and OWNER_FILES["lean/registry.d/Actual196ZeroGapMarkerCentre.json"]
            == "645fbae7e126c893eb415ae0d2df95e4606b3067",
            "Original source ownership scope changed")
    require(SEVEN_DONORS[1] == centre.producer_metadata(),
            "Original Centre transport metadata changed")
    nonempty = SEVEN_DONORS[0]
    require(nonempty["tag"] == "nonempty"
            and nonempty["id"] == NONEMPTY_ARTIFACT_ID
            and nonempty["run_id"] == NONEMPTY_RUN_ID
            and nonempty["run_attempt"] == 1
            and nonempty["source_commit"] == NONEMPTY_COMMIT
            and nonempty["base_commit"] == NONEMPTY_BASE
            and nonempty["name"] == NONEMPTY_ARTIFACT_NAME
            and nonempty["zip_bytes"] == 20663512
            and nonempty["sha256"] == NONEMPTY_ZIP_SHA256
            and nonempty["binding_count"] == NONEMPTY_BINDING_COUNT
            and nonempty["expected_missing"] == []
            and nonempty["source_git_blobs"] == {
                FOURSEVEN: FOURSEVEN_SOURCE_BLOB, CONTROL_TARGET: CONTROL_SOURCE_BLOB}
            and nonempty["accepted_replay_keys"] == NONEMPTY_ACCEPTED
            and nonempty["expected_fresh_modules"] == 2
            and nonempty["expected_fresh_replays"] == 2
            and nonempty["expected_audited_endpoints"] == 3,
            "Original Nonempty transport or accepted scope changed")
    for field, pin in (
            ("binding_pin", NONEMPTY_BINDING_PIN), ("report_pin", NONEMPTY_REPORT_PIN),
            ("acceptance_pin", NONEMPTY_ACCEPTANCE_PIN), ("ledger_pin", NONEMPTY_LEDGER_PIN)):
        require(nonempty[field] == {"bytes": pin[0], "sha256": pin[1]},
                "Original Nonempty receipt pin changed: " + field)


def seven_donor_metadata():
    return json.loads(json.dumps(SEVEN_DONORS))


def read_nonempty_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, NONEMPTY_BINDING_PIN, "Original successful Nonempty bindings")
    binding = parse_json(raw, "Original successful Nonempty bindings")
    require(binding["source_commit"] == NONEMPTY_COMMIT
            and str(binding["run_id"]) == str(NONEMPTY_RUN_ID)
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == NONEMPTY_BINDING_COUNT,
            "Original Nonempty packet identity or coverage mismatch")
    payload = {"artifact-bindings.json": raw}
    for name, identity in sorted(binding["files"].items()):
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original Nonempty packet member: " + name)
        payload[name] = data
    check_pin(payload[NONEMPTY_REPORT], NONEMPTY_REPORT_PIN, "Original Nonempty report")
    check_pin(payload[NONEMPTY_ACCEPTANCE], NONEMPTY_ACCEPTANCE_PIN,
              "Original Nonempty acceptance")
    check_pin(payload[LEDGER], NONEMPTY_LEDGER_PIN, "Original Nonempty ledger")
    for name, blob in NONEMPTY_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original successful Nonempty control differs: " + name)
    original_manifest_path = NONEMPTY_PACKET + "/candidate-inputs.json"
    original_manifest = parse_json(payload[original_manifest_path], original_manifest_path)
    require(original_manifest["base_commit"] == NONEMPTY_BASE
            and original_manifest["accepted_dependencies"]
            == {module: KEYS[module] for module in PRE_NONEMPTY_MODULES}
            and original_manifest["dependency_donors"]
            == {module: DEPENDENCY_DONORS[module] for module in PRE_NONEMPTY_MODULES}
            and original_manifest["registry_key"] == NONEMPTY_PROJECT
            and [row["module"] for row in original_manifest["targets"]]
            == NONEMPTY_PRODUCER_MODULES
            and original_manifest["endpoints"] == NONEMPTY_ENDPOINTS,
            "Original successful Nonempty manifest scope mismatch")
    for row in original_manifest["targets"]:
        module = row["module"]
        wanted_blob = FOURSEVEN_SOURCE_BLOB if module == FOURSEVEN else CONTROL_SOURCE_BLOB
        require(row["source_path"] == source_path(module)
                and row["source_git_blob"] == wanted_blob
                and payload[row["source_checkpoint_path"]] == payload[source_path(module)],
                "Original Nonempty compiled source or checkpoint differs")
    return payload, binding


def transported_original_path(kind, name):
    if kind == "nonempty":
        return name
    root_names = set(CONTROLS)
    for module in [*MODULES, CONTROL_TARGET]:
        root_names.update([source_path(module), *build_paths(module)])
    if name in root_names:
        return name
    if kind == "collar" and name == BASIC_REPORT:
        return "original/original-basic-report.json"
    return "original/" + kind + "/" + name


def transport_bytes(outer_payload, kind, name):
    physical = transported_original_path(kind, name)
    require(physical in outer_payload,
            "Original Nonempty packet lacks consumed authority: " + physical)
    return outer_payload[physical]


def read_transported_donor(outer_payload, kind):
    raw = transport_bytes(outer_payload, kind, "artifact-bindings.json")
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
        data = transport_bytes(outer_payload, kind, name)
        check_record(data, binding["files"][name], kind + ": " + name)
        payload[name] = data
    payload["artifact-bindings.json"] = raw
    evidence = {"bindings": record(raw), "used_files": {
        name: record(data) for name, data in payload.items()}}
    return payload, binding, evidence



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


def validate_transported_authorities(payloads, bindings, root, state):
    product, own, collar = payloads["product"], payloads["own"], payloads["collar"]
    classification, nonempty = payloads["classification"], payloads["nonempty"]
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
    for name in CONTROLS:
        require(product[name] == own[name] == collar[name] == classification[name] == nonempty[name],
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
    for original_ledger in [*original_ledgers.values(), *historical_ledgers.values()]:
        for module, key in KEYS.items():
            if module in original_ledger:
                require(original_ledger[module] == key,
                        "Conflicting original ledger entry: " + module)
        require(all(module not in original_ledger for module in TARGET_MODULES),
                "A new target already appears in an original donor ledger")

    return {
        "reports": {
            "product": product_report, "own": own_report, "collar": collar_report,
            "classification": classification_report, "nonempty": nonempty_report,
        },
        "original_ledgers": original_ledgers,
        "historical_ledgers": historical_ledgers,
        "original_basic_report": basic_raw,
    }


def require_accepted_seven_producer_pins():
    require_seven_target_pins()
    require_seven_producer_pins()
    require(SEVEN_PRODUCER_MODULES == [SEVEN_CENTRE]
            and SEVEN_PRODUCER_SOURCE_BLOBS == TARGET_BLOBS
            and SEVEN_PRODUCER_IMPORTS == TARGET_IMPORTS
            and SEVEN_PRODUCER_ENDPOINTS == ENDPOINTS
            and SEVEN_PRODUCER_ACCEPTED_KEYS == {
                SEVEN_CENTRE: "dcce0b5ae06fcec6ebeb4cbfbf2154ea5d211e52a1a6bd1cf8ebec24e0c91561"},
            "Original accepted SevenCentre source or key differs")
    require(SEVEN_PRODUCER_COMMIT == "188cb26e44cebdc740b3bb71aabe6911da9d06ff"
            and SEVEN_PRODUCER_BASE == "e0f863c4acfcf4d877e2b192f7586d55b1d7f34d"
            and SEVEN_PRODUCER_RUN_ID == 51715837311
            and SEVEN_PRODUCER_ARTIFACT_ID == 17820594205
            and SEVEN_PRODUCER_BINDING_COUNT == 679,
            "Original successful SevenCentre provenance differs")
    require(len(SEVEN_EVEN_ACCEPTED_MODULES) == 28
            and set(SEVEN_EVEN_ACCEPTED_MODULES)
            == set(SEVEN_EVEN_ACCEPTED_KEYS) == set(SEVEN_EVEN_ACCEPTED_SOURCE_BLOBS)
            and SEVEN_EVEN_ACCEPTED_KEYS == {**SEVEN_KEYS, **SEVEN_PRODUCER_ACCEPTED_KEYS}
            and SEVEN_EVEN_OWNER_FILES == OWNER_FILES and len(OWNER_FILES) == 31,
            "SevenEven accepted closure or original ownership differs")
    metadata = SEVEN_PRODUCER_METADATA
    require(metadata["tag"] == "seven"
            and metadata["id"] == SEVEN_PRODUCER_ARTIFACT_ID
            and metadata["run_id"] == SEVEN_PRODUCER_RUN_ID
            and metadata["run_attempt"] == 1
            and metadata["name"] == SEVEN_PRODUCER_ARTIFACT_NAME
            and metadata["source_commit"] == SEVEN_PRODUCER_COMMIT
            and metadata["base_commit"] == SEVEN_PRODUCER_BASE
            and metadata["zip_bytes"] == SEVEN_PRODUCER_ZIP_BYTES
            and metadata["sha256"] == SEVEN_PRODUCER_ZIP_SHA256
            and metadata["binding_count"] == SEVEN_PRODUCER_BINDING_COUNT
            and metadata["expected_missing"] == []
            and metadata["source_git_blobs"] == SEVEN_PRODUCER_SOURCE_BLOBS
            and metadata["accepted_replay_keys"] == SEVEN_PRODUCER_ACCEPTED_KEYS
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 2,
            "Original SevenCentre producer metadata differs")
    for field, pin in (
            ("binding_pin", SEVEN_PRODUCER_BINDING_PIN),
            ("report_pin", SEVEN_PRODUCER_REPORT_PIN),
            ("acceptance_pin", SEVEN_PRODUCER_ACCEPTANCE_PIN),
            ("ledger_pin", SEVEN_PRODUCER_LEDGER_PIN)):
        require(isinstance(pin[0], int) and pin[0] > 0
                and isinstance(pin[1], str) and re.fullmatch(r"[0-9a-f]{64}", pin[1])
                and metadata[field] == {"bytes": pin[0], "sha256": pin[1]},
                "Unbound original SevenCentre receipt pin: " + field)


def require_seven_even_target_pins():
    require(SEVEN_EVEN_MODULES == [SEVEN_EVEN]
            and set(SEVEN_EVEN_BLOBS) == set(SEVEN_EVEN_MODULES)
            and all(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob)
                    for blob in SEVEN_EVEN_BLOBS.values()),
            "SevenEven target source remains unbound")
    require(SEVEN_EVEN_IMPORTS == {SEVEN_EVEN: [SEVEN_CENTRE]}
            and SEVEN_EVEN_ENDPOINTS == {SEVEN_EVEN: [
                SEVEN_EVEN + ".physical_seven_marker_even_centre_middle_cases",
                SEVEN_EVEN + ".seven_even_centre_sharp_control",
            ]} and SEVEN_EVEN_AUDITS == SEVEN_EVEN_ENDPOINTS[SEVEN_EVEN],
            "SevenEven imports or ordered public endpoints differ")


def seven_producer_metadata():
    return json.loads(json.dumps(SEVEN_PRODUCER_METADATA))


def nonempty_producer_metadata():
    return {
        **seven_donor_metadata()[0], "official_acceptance": True,
        "validated_fresh_modules": list(NONEMPTY_PRODUCER_MODULES),
        "validated_fresh_keys": dict(NONEMPTY_ACCEPTED),
        "validated_audited_endpoints": list(NONEMPTY_ENDPOINTS),
    }


def centre_producer_metadata():
    centre = load_centre_authority()
    return {
        **seven_donor_metadata()[1], "official_acceptance": True,
        "validated_fresh_modules": list(centre.PRODUCER_MODULES),
        "validated_fresh_keys": dict(centre.PRODUCER_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(centre.PRODUCER_ENDPOINTS),
    }


def seven_even_input_path(module, name):
    require(module in SEVEN_EVEN_ACCEPTED_MODULES
            and name in [source_path(module), *build_paths(module)],
            "Unexpected original SevenEven input path")
    return name


def read_accepted_seven_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, SEVEN_PRODUCER_BINDING_PIN, "Original successful SevenCentre bindings")
    binding = parse_json(raw, "Original successful SevenCentre bindings")
    require(binding["source_commit"] == SEVEN_PRODUCER_COMMIT
            and str(binding["run_id"]) == str(SEVEN_PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == SEVEN_PRODUCER_BINDING_COUNT,
            "Original SevenCentre packet identity or coverage mismatch")
    payload = {"artifact-bindings.json": raw}
    for name, identity in sorted(binding["files"].items()):
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original SevenCentre packet member: " + name)
        payload[name] = data
    for name, pin in (
            (SEVEN_PRODUCER_REPORT, SEVEN_PRODUCER_REPORT_PIN),
            (SEVEN_PRODUCER_ACCEPTANCE, SEVEN_PRODUCER_ACCEPTANCE_PIN),
            (LEDGER, SEVEN_PRODUCER_LEDGER_PIN)):
        check_pin(payload[name], pin, "Original SevenCentre receipt: " + name)
    for name, blob in SEVEN_PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original successful SevenCentre control changed: " + name)
    original_manifest = parse_json(
        payload[SEVEN_PRODUCER_PACKET + "/candidate-inputs.json"],
        "Original successful SevenCentre manifest")
    require(original_manifest["base_commit"] == SEVEN_PRODUCER_BASE
            and original_manifest["accepted_dependencies"] == SEVEN_KEYS
            and original_manifest["dependency_donors"] == SEVEN_DEPENDENCY_DONORS
            and original_manifest["donors"] == seven_donor_metadata()
            and original_manifest["ownership_file_blobs"] == OWNER_FILES
            and set(original_manifest["ownership_files"]) == set(OWNER_FILES)
            and original_manifest["registry_key"] == SEVEN_PRODUCER_PROJECT
            and original_manifest["registry_path"]
            == "lean/registry.d/" + SEVEN_PRODUCER_PROJECT + ".json"
            and original_manifest["workflow_path"]
            == ".github/workflows/research-serotine90-seven-marker-nearest-centre.yml"
            and original_manifest["expected_fresh_modules"]
            == original_manifest["expected_fresh_replays"] == 1
            and original_manifest["expected_audited_endpoints"] == 2
            and original_manifest["expected_imported_project_modules"] == 27
            and [row["module"] for row in original_manifest["targets"]]
            == SEVEN_PRODUCER_MODULES
            and original_manifest["endpoints"] == SEVEN_PRODUCER_ENDPOINTS,
            "Original successful SevenCentre manifest scope differs")
    for row in original_manifest["targets"]:
        module = row["module"]
        require(row["source_path"] == source_path(module)
                and row["source_git_blob"] == SEVEN_PRODUCER_SOURCE_BLOBS[module]
                and row["imports"] == SEVEN_PRODUCER_IMPORTS[module]
                and row["endpoints"] == TARGET_ENDPOINTS[module]
                and payload[row["source_checkpoint_path"]] == payload[source_path(module)],
                "Original SevenCentre source or checkpoint differs")
    nonempty_payload, nonempty_binding = read_nonempty_packet(
        directory / SEVEN_NONEMPTY_PREFIX)
    for name, data in nonempty_payload.items():
        require(payload[SEVEN_NONEMPTY_PREFIX + name] == data,
                "Original Nonempty bytes changed in SevenCentre transport: " + name)

    # Reuse the original successful SevenCentre ZIP-validation receipt verbatim.
    # The pinned outer binding authenticates this receipt and every original
    # extracted member. No ZIP is reconstructed, re-extracted or revalidated here.
    original_intake = parse_json(payload[SEVEN_PRODUCER_INTAKE],
                                "Original successful SevenCentre intake")
    acceptance = parse_json(payload[SEVEN_PRODUCER_ACCEPTANCE],
                            "Original successful SevenCentre acceptance")
    archive_validation = original_intake["archive_validation"]
    require(acceptance["original_centre_archive_validation"] == archive_validation,
            "Successful SevenCentre Centre archive receipt disagrees")
    centre = load_centre_authority()
    centre_payload, centre_binding = centre.read_original_packet(
        directory / SEVEN_CENTRE_PREFIX, archive_validation)
    for name, data in centre_payload.items():
        require(payload[SEVEN_CENTRE_PREFIX + name] == data,
                "Original Centre member changed in SevenCentre transport: " + name)
    originals = {"nonempty": nonempty_payload, "centre": centre_payload}
    for name in CONTROLS:
        require(payload[name] == nonempty_payload[name] == centre_payload[name],
                "Original successful producers disagree on controls: " + name)
    for module in SEVEN_MODULES:
        original = originals[SEVEN_DEPENDENCY_DONORS[module]]
        for name in [source_path(module), *build_paths(module)]:
            require(payload[name] == original[name],
                    "Original accepted input changed in SevenCentre transport: " + name)
    return (payload, binding, nonempty_payload, nonempty_binding,
            centre_payload, centre_binding, archive_validation)


def validate_accepted_seven_producer(
        payload, nonempty_payload, centre_payload, centre_binding,
        archive_validation, transport_payloads, authority, parser):
    report = parse_json(payload[SEVEN_PRODUCER_REPORT], "Original SevenCentre report")
    validate_changed_roots(
        report, SEVEN_PRODUCER_COMMIT, SEVEN_PRODUCER_PROJECT,
        SEVEN_PRODUCER_ACCEPTED_KEYS, SEVEN_PRODUCER_ENDPOINTS)
    require(report["base"] == SEVEN_PRODUCER_BASE,
            "Original SevenCentre canonical base differs")
    acceptance = parse_json(payload[SEVEN_PRODUCER_ACCEPTANCE],
                            "Original SevenCentre acceptance")
    require(acceptance["source_commit"] == SEVEN_PRODUCER_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == SEVEN_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == SEVEN_PRODUCER_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == SEVEN_PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"]
            == report["endpoint_audits"][SEVEN_PRODUCER_PROJECT]["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == 189
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["provenance_only_modules"] == [CONTROL_TARGET],
            "Original SevenCentre success receipt or exact scope differs")
    for module in SEVEN_EVEN_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == SEVEN_EVEN_ACCEPTED_SOURCE_BLOBS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original SevenCentre source binding differs: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == SEVEN_EVEN_ACCEPTED_KEYS[module],
                "Original SevenCentre accepted object/trace differs: " + module)
    for module in SEVEN_PRODUCER_MODULES:
        require(parser.imports(payload[source_path(module)].decode())
                == SEVEN_PRODUCER_IMPORTS[module],
                "Original SevenCentre import declaration differs")
    fresh_products = {
        name: record(payload[name])
        for module in SEVEN_PRODUCER_MODULES for name in build_paths(module)
    }
    require(len(fresh_products) == 7
            and acceptance["fresh_build_products"] == fresh_products,
            "Original SevenCentre accepted build products differ")
    identities = {
        module: {
            "source_sha256": sha(payload[source_path(module)]),
            "accepted_key": SEVEN_KEYS[module],
            "unchanged_file_count": 8,
            "donor": SEVEN_DEPENDENCY_DONORS[module],
        }
        for module in SEVEN_MODULES
    }
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original SevenCentre dependency identities differ")
    predecessor = authority["original_ledgers"]["nonempty"]
    ledger = parse_json(payload[LEDGER], "Original accepted SevenCentre ledger")
    require(all(module not in predecessor for module in SEVEN_PRODUCER_MODULES)
            and ledger == {**predecessor, **SEVEN_PRODUCER_ACCEPTED_KEYS}
            and MARKER_CENTRE not in predecessor and MARKER_CENTRE not in ledger,
            "Original SevenCentre ledger changed old entries or synthesized Centre")
    for module, key in SEVEN_EVEN_ACCEPTED_KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original SevenCentre ledger conflicts with accepted authority")
    require(all(module not in ledger for module in SEVEN_EVEN_MODULES),
            "The new SevenEven target already exists in the original ledger")
    require(acceptance["original_nonempty_producer"] == nonempty_producer_metadata()
            and acceptance["original_centre_producer"] == centre_producer_metadata()
            and acceptance["original_centre_archive_validation"] == archive_validation
            and acceptance["live_ledger_donor"] == "nonempty"
            and acceptance["independently_accepted_centre_key"] == CENTRE_ACCEPTED_KEY
            and acceptance["centre_key_synthesized_into_live_ledger"] is False,
            "Original SevenCentre historical success authority differs")

    intake = parse_json(payload[SEVEN_PRODUCER_INTAKE], "Original SevenCentre intake")
    require(intake["status"] == SUCCESS
            and intake["carrier_commit"] == SEVEN_PRODUCER_COMMIT
            and intake["candidate_base_commit"] == SEVEN_PRODUCER_BASE
            and intake["target_modules"] == SEVEN_PRODUCER_MODULES
            and intake["requested_new_audits"] == SEVEN_PRODUCER_ENDPOINTS
            and intake["accepted_module_keys"] == SEVEN_KEYS
            and intake["dependency_donors"] == SEVEN_DEPENDENCY_DONORS
            and intake["provenance_only_modules"] == [CONTROL_TARGET]
            and intake["target_ledger_entry_absent"] is True
            and intake["target_products_absent"] == build_paths(SEVEN_CENTRE),
            "Original SevenCentre input scope differs")
    for field in ("source_overwrites", "ledger_entries_synthesized",
                  "compiler_invocations", "lake_build_invocations",
                  "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[field] == 0,
                "Original SevenCentre intake performed an unexpected operation: " + field)
    require(intake["producer"] == nonempty_producer_metadata()
            and intake["centre_producer"] == centre_producer_metadata()
            and intake["archive_validation"] == archive_validation,
            "Original SevenCentre retained producer receipts differ")
    originals = {"nonempty": nonempty_payload, "centre": centre_payload}
    require(intake["used_original_files"] == {
                tag: {name: record(data) for name, data in original.items()}
                for tag, original in originals.items()
            }, "Original SevenCentre consumed archive bytes differ")
    require(intake["original_bindings"] == {
                tag: record(original["artifact-bindings.json"])
                for tag, original in originals.items()
            }, "Original SevenCentre original binding records differ")
    require(intake["original_authority_transports"] == {
                tag: {
                    "binding": record(original["artifact-bindings.json"]),
                    "used_logical_files": {
                        name: record(data) for name, data in original.items()},
                    "physical_paths": {
                        name: transported_original_path(tag, name) for name in original},
                }
                for tag, original in transport_payloads.items()
            }, "Original SevenCentre earlier authority transports differ")
    require(intake["dependency_original_files"] == {
                module: {
                    "donor": SEVEN_DEPENDENCY_DONORS[module],
                    "files": {name: name for name in
                              [source_path(module), *build_paths(module)]},
                } for module in SEVEN_MODULES
            }, "Original SevenCentre dependency member map differs")
    old_products = {
        name: record(payload[name])
        for module in SEVEN_MODULES for name in build_paths(module)
    }
    require(len(old_products) == 189,
            "Original SevenCentre dependency product coverage differs")
    installed = {**old_products, LEDGER: record(nonempty_payload[LEDGER])}
    require(intake["installed_original_files"] == installed
            and intake["validated_install_plan"] == installed
            and len(installed) == 190
            and set(intake["installed_dependency_fingerprints"]) == set(old_products),
            "Original SevenCentre installed inputs differ")
    for name, identity in old_products.items():
        fingerprint = intake["installed_dependency_fingerprints"][name]
        require(fingerprint["bytes"] == identity["bytes"]
                and fingerprint["size"] == identity["bytes"]
                and fingerprint["sha256"] == identity["sha256"]
                and all(isinstance(fingerprint[field], int)
                        for field in ("inode", "device", "mtime_ns", "ctime_ns")),
                "Original SevenCentre product fingerprint differs: " + name)
    require(intake["live_ledger"] == {
                "donor": "nonempty", "path": LEDGER,
                **record(nonempty_payload[LEDGER]), "entries_synthesized": 0,
            }
            and intake["provenance_centre_ledger"] == {
                "donor": "centre", "path": LEDGER,
                **record(centre_payload[LEDGER]), "installed_as_live_ledger": False,
            }
            and intake["independently_accepted_centre_absent_from_live_ledger"] is True,
            "Original SevenCentre partial-ledger policy differs")
    manifest_name = SEVEN_PRODUCER_PACKET + "/candidate-inputs.json"
    require(intake["candidate_manifest"] == record(payload[manifest_name]),
            "Original SevenCentre manifest-byte receipt differs")
    manifest = parse_json(payload[manifest_name], "Original SevenCentre manifest")
    protected_names = {
        *CONTROLS, *OWNER_FILES, *SEVEN_PRODUCER_FIXED_FILES,
        manifest["targets"][0]["source_checkpoint_path"],
        *(source_path(module) for module in SEVEN_EVEN_ACCEPTED_MODULES),
    }
    for name in protected_names:
        check_record(payload[name], intake["protected_checkout_files"][name],
                     "Original SevenCentre protected source/control: " + name)
    for name in OWNER_FILES:
        require(git_blob(payload[name]) == OWNER_FILES[name],
                "Original SevenCentre ownership bytes differ: " + name)
    registry = parse_json(payload[manifest["registry_path"]], "Original SevenCentre registry")
    require(list(registry) == [SEVEN_PRODUCER_PROJECT],
            "Original SevenCentre registry owner differs")
    entry = registry[SEVEN_PRODUCER_PROJECT]
    require(entry["roots"] == entry["modules"] == SEVEN_PRODUCER_MODULES
            and entry["endpoints"] == SEVEN_PRODUCER_ENDPOINTS
            and entry["endpoint_modules"] == {
                endpoint: SEVEN_CENTRE for endpoint in SEVEN_PRODUCER_ENDPOINTS},
            "Original SevenCentre registered audit interface differs")
    return report, acceptance, ledger


def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py DONOR RECEIPT")
    donor_arg, receipt_arg = map(Path, sys.argv[1:])
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == SEVEN_EVEN_PACKET,
            "SevenEven controller is outside its pinned packet")
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    require(not donor_arg.is_symlink() and donor_arg.is_dir(),
            "Original successful SevenCentre donor directory is invalid")
    donor = donor_arg.resolve(strict=True)
    require(donor == tmp / (SEVEN_EVEN_RUNTIME + "-donor"),
            "Original SevenCentre donor directory assignment differs")
    receipt = receipt_arg.absolute()
    require(receipt.parent.resolve(strict=True) == tmp
            and receipt.name == SEVEN_EVEN_RUNTIME + "-intake.json"
            and not receipt.exists() and not receipt.is_symlink(),
            "SevenEven receipt location is invalid or already exists")
    state = {
        "schema": "serotine90-seven-marker-even-centre-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "used_original_files": {},
        "download_integrity_scope": (
            "The pinned original SevenCentre binding/report/acceptance/ledger "
            "authenticate all consumed extracted bytes. ZIP metadata is provenance. "
            "The original successful Centre ZIP-validation receipt is reused verbatim; "
            "no ZIP reconstruction, extraction or fresh ZIP validation is performed."),
    }
    write_receipt(receipt, state)
    try:
        require_seven_even_target_pins()
        require_accepted_seven_producer_pins()
        centre = load_centre_authority()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "SevenEven candidate manifest")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]),
                "SevenEven activation base remains unresolved")
        require(manifest["accepted_dependencies"] == SEVEN_EVEN_ACCEPTED_KEYS
                and manifest["dependency_donors"] == {
                    module: "seven" for module in SEVEN_EVEN_ACCEPTED_MODULES}
                and manifest["donors"] == [seven_producer_metadata()]
                and manifest["ownership_file_blobs"] == SEVEN_EVEN_OWNER_FILES
                and set(manifest["ownership_files"]) == set(SEVEN_EVEN_OWNER_FILES),
                "SevenEven dependency, original donor or ownership metadata differs")
        require(manifest["registry_key"] == SEVEN_EVEN_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + SEVEN_EVEN_PROJECT + ".json"
                and manifest["workflow_path"]
                == ".github/workflows/research-serotine90-seven-marker-even-centre.yml",
                "SevenEven source registration or workflow differs")
        require(manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 1
                and manifest["expected_audited_endpoints"] == 2
                and manifest["expected_imported_project_modules"] == 28,
                "SevenEven requested verification scope differs")
        targets = manifest["targets"]
        require([row["module"] for row in targets] == SEVEN_EVEN_MODULES
                and manifest["endpoints"] == SEVEN_EVEN_AUDITS,
                "SevenEven target module or audit order differs")
        for row in targets:
            module = row["module"]
            require(row["source_path"] == source_path(module)
                    and row["source_git_blob"] == SEVEN_EVEN_BLOBS[module]
                    and row["imports"] == SEVEN_EVEN_IMPORTS[module]
                    and row["endpoints"] == SEVEN_EVEN_ENDPOINTS[module]
                    and row["source_checkpoint_path"]
                    == SEVEN_EVEN_PACKET + "/ZeroGapSevenMarkerEvenCentre.lean.txt",
                    "SevenEven source declaration differs")
        state["target_modules"] = list(SEVEN_EVEN_MODULES)
        state["requested_new_audits"] = list(SEVEN_EVEN_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = manifest["base_commit"]

        (payload, binding, nonempty_payload, nonempty_binding,
         centre_payload, centre_binding, archive_validation) = read_accepted_seven_packet(donor)
        state["used_original_files"] = {
            name: record(data) for name, data in payload.items()}
        payloads, bindings = {}, {}
        for tag in ("product", "own", "collar", "classification", "nonempty"):
            original, original_binding, evidence = read_transported_donor(nonempty_payload, tag)
            payloads[tag], bindings[tag] = original, original_binding
        authority = validate_transported_authorities(payloads, bindings, root, state)
        require(bindings["nonempty"] == nonempty_binding,
                "Original Nonempty binding changed in accepted SevenCentre")
        for name in CONTROLS:
            require(payload[name] == nonempty_payload[name] == centre_payload[name]
                    and regular_bytes(root, name) == payload[name],
                    "Original producers or checkout differ on a protected control: " + name)
        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None,
                "Pinned canonical source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        centre_report, centre_acceptance, centre_ledger = centre.validate_producer(
            centre_payload, parser)
        centre.validate_foundation_scope(centre_payload)
        centre.validate_foundation(centre_payload, centre_report, centre_acceptance, parser)
        for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]:
            require(nonempty_payload[name] == centre_payload[name],
                    "Original producers disagree on the shared Foundation input: " + name)
        require(payloads["own"][FULL_REPORT] == centre_payload[centre.FULL_REPORT],
                "Original producers retain different Foundation authority bytes")
        report, acceptance, original_ledger = validate_accepted_seven_producer(
            payload, nonempty_payload, centre_payload, centre_binding,
            archive_validation, payloads, authority, parser)
        require(MARKER_CENTRE not in original_ledger
                and centre_ledger[MARKER_CENTRE] == CENTRE_ACCEPTED_KEY,
                "Centre independent acceptance or partial live ledger changed")

        protected = {name: payload[name] for name in CONTROLS}
        for path in sorted(packet.rglob("*")):
            if path.is_file():
                relative = path.relative_to(root).as_posix()
                protected[relative] = regular_bytes(root, relative)
        for name in (manifest["registry_path"], manifest["workflow_path"]):
            protected[name] = regular_bytes(root, name)
        for name, blob in SEVEN_EVEN_OWNER_FILES.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original ownership changed: " + name)
            protected[name] = data
        source_imports, dependency_paths = {}, {}
        for module in SEVEN_EVEN_ACCEPTED_MODULES:
            name = source_path(module)
            data = payload[name]
            require(git_blob(data) == SEVEN_EVEN_ACCEPTED_SOURCE_BLOBS[module]
                    and regular_bytes(root, name) == data,
                    "Accepted imported source changed: " + module)
            source_imports[module] = parser.imports(data.decode())
            names = [name, *build_paths(module)]
            for original_name in names:
                check_record(payload[original_name], binding["files"][original_name],
                             "Original accepted SevenCentre input: " + original_name)
            dependency_paths[module] = {
                original_name: seven_even_input_path(module, original_name)
                for original_name in names}
            protected[name] = data
        for row in targets:
            module = row["module"]
            data = regular_bytes(root, row["source_path"])
            require(git_blob(data) == SEVEN_EVEN_BLOBS[module]
                    and parser.imports(data.decode()) == SEVEN_EVEN_IMPORTS[module]
                    and regular_bytes(root, row["source_checkpoint_path"]) == data,
                    "Fresh SevenEven source or checkpoint differs")
            audit_names = re.findall(
                r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                data.decode(), re.MULTILINE)
            qualified = [name if name.startswith(module + ".") else module + "." + name
                         for name in audit_names]
            require(qualified == SEVEN_EVEN_ENDPOINTS[module],
                    "Fresh SevenEven audit declarations differ")
            source_imports[module] = SEVEN_EVEN_IMPORTS[module]
            protected[row["source_path"]] = data
            protected[row["source_checkpoint_path"]] = data
        closure, pending = set(), list(SEVEN_EVEN_MODULES)
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            require(module in source_imports, "Missing accepted project import: " + module)
            closure.add(module)
            pending += [name for name in source_imports[module] if name.startswith("P196.")]
        require(closure == set(SEVEN_EVEN_ACCEPTED_MODULES) | set(SEVEN_EVEN_MODULES),
                "SevenEven differs from its exact28 accepted-module import closure")
        registry = parse_json(protected[manifest["registry_path"]], "SevenEven registry")
        require(list(registry) == [SEVEN_EVEN_PROJECT], "Unexpected fresh registry owner")
        entry = registry[SEVEN_EVEN_PROJECT]
        require(entry["roots"] == entry["modules"] == SEVEN_EVEN_MODULES
                and entry["endpoints"] == SEVEN_EVEN_AUDITS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in SEVEN_EVEN_MODULES
                    for endpoint in SEVEN_EVEN_ENDPOINTS[module]},
                "SevenEven registry scope differs")
        instruction_names = {"AGENTS.md"}
        for name in list(protected):
            parent = Path(name).parent
            for ancestor in (parent, *parent.parents):
                instruction_names.add((ancestor / "AGENTS.md").as_posix())
        for name in sorted(instruction_names):
            if safe_path(root, name).exists():
                protected[name] = regular_bytes(root, name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Protected checkout source or control differs: " + name)

        target_products = [
            name for module in SEVEN_EVEN_MODULES for name in build_paths(module)]
        require(len(target_products) == len(set(target_products)) == 7,
                "Unexpected fresh SevenEven product coverage")
        for name in target_products:
            require(not safe_path(root, name).exists(),
                    "Fresh SevenEven product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            previous = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in previous for module in SEVEN_EVEN_MODULES),
                    "Fresh SevenEven already has a live ledger entry")
        install = {
            name: payload[name]
            for module in SEVEN_EVEN_ACCEPTED_MODULES for name in build_paths(module)}
        require(len(install) == 196
                and all(name not in install for name in build_paths(CONTROL_TARGET)),
                "SevenEven accepted product scope differs")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 197, "Unexpected original installation count")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting original input: " + name)
        state.update({
            "producer": {
                **seven_producer_metadata(), "official_acceptance": True,
                "validated_fresh_modules": list(SEVEN_PRODUCER_MODULES),
                "validated_fresh_keys": dict(SEVEN_PRODUCER_ACCEPTED_KEYS),
                "validated_audited_endpoints": list(SEVEN_PRODUCER_ENDPOINTS),
            },
            "nonempty_producer": nonempty_producer_metadata(),
            "centre_producer": centre_producer_metadata(),
            "original_centre_archive_validation": archive_validation,
            "historical_centre_zip_receipt_reused_without_reexecution": True,
            "accepted_module_keys": dict(SEVEN_EVEN_ACCEPTED_KEYS),
            "dependency_donors": {module: "seven" for module in SEVEN_EVEN_ACCEPTED_MODULES},
            "dependency_original_files": dependency_paths,
            "provenance_only_modules": [CONTROL_TARGET],
            "original_bindings": {
                "seven": record(payload["artifact-bindings.json"]),
                "nonempty": record(nonempty_payload["artifact-bindings.json"]),
                "centre": record(centre_payload["artifact-bindings.json"]),
            },
            "live_ledger": {
                "donor": "seven", "path": LEDGER,
                **record(payload[LEDGER]), "entries_synthesized": 0,
            },
            "provenance_centre_ledger": {
                "donor": "centre", "path": SEVEN_CENTRE_PREFIX + LEDGER,
                **record(centre_payload[LEDGER]), "installed_as_live_ledger": False,
            },
            "independently_accepted_centre_absent_from_live_ledger": True,
            "protected_checkout_files": {name: record(data) for name, data in protected.items()},
            "validated_install_plan": {name: record(data) for name, data in install.items()},
            "target_products_absent": target_products,
            "target_ledger_entry_absent": True,
            "status": "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION",
        })
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data,
                    "Installed original input changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Protected checkout changed during installation: " + name)
        restored = parse_json(regular_bytes(root, LEDGER), "Restored original SevenCentre ledger")
        require(restored == original_ledger and MARKER_CENTRE not in restored
                and all(module not in restored for module in SEVEN_EVEN_MODULES),
                "Original live ledger changed or a new key appeared")
        for name in target_products:
            require(not safe_path(root, name).exists(),
                    "Intake created a fresh target product: " + name)
        products = {
            name for module in SEVEN_EVEN_ACCEPTED_MODULES for name in build_paths(module)}
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name) for name in sorted(products)}
        require(len(state["installed_dependency_fingerprints"]) == 196,
                "Original product fingerprint coverage differs")
        state["status"] = SEVEN_EVEN_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": SEVEN_EVEN_SUCCESS, "receipt": str(receipt),
            "target_modules": SEVEN_EVEN_MODULES,
            "accepted_dependency_modules": 28,
            "installed_build_products": 196, "installed_original_files": 197,
            "live_ledger_donor": "seven", "centre_success_ledger_installed": False,
            "provenance_only_modules": [CONTROL_TARGET],
            "validated_producer_modules": 1, "validated_producer_audits": 2,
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
            print("Could not preserve failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
