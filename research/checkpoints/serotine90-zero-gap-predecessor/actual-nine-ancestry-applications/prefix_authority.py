#!/usr/bin/env python3
"""Restore fourteen original Foundation/Control products plus one genuine ledger.

This inactive packet requires a completed successful Control1/1/1 producer.
All Control identities are bound only to the original successful producer.
The original Growth/Neighbour/Foundation readers are preserved unchanged.
Usage: python3 -B restore_inputs.py CONTROL_DONOR RECEIPT
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

FOUNDATION = "P196.Foundations.LychrelDigitSums"
ARITHMETIC = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic"
PHYSICAL = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
ONE_INVERSE = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse"
TWO_INVERSES = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses"
THREE_INVERSES = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsThreeInverses"
MODULES = [FOUNDATION, ONE_INVERSE]
TARGET_MODULES = [TWO_INVERSES, THREE_INVERSES]
TARGET_BLOBS = {
    TWO_INVERSES: "04845735edddd48f77c8e2bd3eda99c70fd376c1",
    THREE_INVERSES: "0ca166187be8e7c278605f100412862b18b8fec2",
}
TARGET_IMPORTS = {TWO_INVERSES: [ONE_INVERSE], THREE_INVERSES: [FOUNDATION]}
TARGET_ENDPOINTS = {
    TWO_INVERSES: [TWO_INVERSES + ".fixed_controls_have_two_nongrowth_ancestors"],
    THREE_INVERSES: [THREE_INVERSES + ".exact_three_nongrowth_controls"],
}
ENDPOINTS = [endpoint for module in TARGET_MODULES
             for endpoint in TARGET_ENDPOINTS[module]]
TARGET_PROJECT = "Actual196ZeroGapNongrowthControlAncestors"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors"
SUCCESS = "EXACT_ACCEPTED_CONTROL_ANCESTOR_IMPORTS_READY"

PRODUCER_MODULES = [ARITHMETIC, PHYSICAL, ONE_INVERSE]
# Exact sources from successful producer a270318f / run51690396111.
PRODUCER_SOURCE_BLOBS = {
    ARITHMETIC: "689bfeda04b761e5f755aa13f869c80d7e8db888",
    PHYSICAL: "18df72bbc008004b433b6c36250a613d4e5b7021",
    ONE_INVERSE: "e5e0b5e6feeaf444e3a1381efe4fa5b43afe89f0",
}
PRODUCER_IMPORTS = {
    ARITHMETIC: [FOUNDATION],
    PHYSICAL: ["P196.Actual196NongrowthAdjacency.ZeroGapNonemptyMarkerFourSeven",
               ARITHMETIC],
    ONE_INVERSE: [FOUNDATION],
}
PRODUCER_ENDPOINTS = [
    ARITHMETIC + ".marker_neighbour_restrictions",
    ARITHMETIC + ".four_marker_next_four",
    PHYSICAL + ".physical_nonempty_marker_neighbour_restrictions",
    PHYSICAL + ".physical_four_marker_next_four",
    ONE_INVERSE + ".fixed_controls_have_one_nongrowth_inverse",
]
PRODUCER_PROJECT = "Actual196ZeroGapMarkerNeighbourRestrictions"
PRODUCER_REPORT = "serotine90-marker-neighbours-verification.json"
PRODUCER_ACCEPTANCE = "serotine90-marker-neighbours-acceptance.json"
PRODUCER_INTAKE = "serotine90-marker-neighbours-intake.json"

# None means unresolved. Failed runs must never supply acceptance pins.
PRODUCER_COMMIT = "a270318fb077290b1b1790bc223e51af0c8d1291"
PRODUCER_BASE = "bf706d8bfe1ec9853db7ce75bd5c423edab9142d"
PRODUCER_RUN_ID = 51690396111
PRODUCER_RUN_ATTEMPT = 1
PRODUCER_ARTIFACT_ID = 17811200485
PRODUCER_ARTIFACT_NAME = "serotine90-marker-neighbours-evidence-51690396111-1"
PRODUCER_ZIP_BYTES = 50309992
PRODUCER_ZIP_SHA256 = "d58e5f94a1a9ebd1732ee460a622b74b233ac32cedc12b63d1182dff8e041211"
PRODUCER_BINDING_COUNT = 640
PRODUCER_BINDING_PIN = [127929,"c67289e9eea149c406afb0cabbe9371f9dd319d6ade74aac45677842de5c0c41"]
PRODUCER_REPORT_PIN = [808500,"c8ee44337fc0b9e18a1a36b7e728a5deda58c661207f6eb40ec87f82a62ffe83"]
PRODUCER_ACCEPTANCE_PIN = [10762,"bd182b6f0173950461fd5bea035f693b3534bb14259cc65d4271ee0c69694611"]
PRODUCER_LEDGER_PIN = [2747,"9fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f"]
PRODUCER_ACCEPTED_KEYS = {
    ARITHMETIC: "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f",
    PHYSICAL: "511cfb03a179725b42670e01da20ec85d833764eb009d6de18cdd0d0d6b32b41",
    ONE_INVERSE: "3c23d6846126ac5ffb73cc5e892de54abd632603afc295e13eedc4a949774f88",
}

FOUNDATION_SOURCE_BLOB = "8a865176625283648a8a20dd2411ed77670eb0a2"
FOUNDATION_SOURCE_SHA256 = "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
FOUNDATION_KEY = "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
FULL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
FULL_REPORT = "original/own/original/92af-active-verification.json"
FULL_REPORT_PIN = (
    4009636,
    "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
)
OWN_BINDING = "original/own/artifact-bindings.json"
OWN_COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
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


# Complete original Growth pair is evidence; only Foundation is installed.
GROWTH_METADATA = json.loads(r'''{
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
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "5ab04561709f040773e628adc1b136dac55ef259",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "ff8dfdfd7ac4e8658e77909b295de40429252b0e"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine": "1b372595314b30ae67adc355881d5a0b2eddc96ddebc36e171110479c21fe855",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip": "4d2b774b5e302181ea07e90f3ea3ebb75aaededad695ae31625bd694e49e50c3"
  },
  "expected_fresh_modules": 2,
  "expected_fresh_replays": 2,
  "expected_audited_endpoints": 3
}''')
GROWTH_MODULES = ["P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip","P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"]
GROWTH_KEYS = dict(GROWTH_METADATA["accepted_replay_keys"])
GROWTH_BLOBS = dict(GROWTH_METADATA["source_git_blobs"])
GROWTH_IMPORTS = {"P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip":["P196.Foundations.IncomingCarry"],"P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine":["P196.Foundations.LychrelDigitSums"]}
GROWTH_ENDPOINTS = ["P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip.physical_seven_eight_growth_nine_strip","P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip.physical_seven_eight_growth_nine_even_centre","P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine.growth_three_six_profile_mod_nine"]
GROWTH_PROJECT = "Actual196ZeroGapSevenEightGrowthNineStrip"
GROWTH_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip"
GROWTH_REPORT = "serotine90-seven-eight-growth-nine-strip-verification.json"
GROWTH_ACCEPTANCE = "serotine90-seven-eight-growth-nine-strip-acceptance.json"
GROWTH_INTAKE = "serotine90-seven-eight-growth-nine-strip-intake.json"
GROWTH_FIXED_FILES = {
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/restore_inputs.py": "bed93da82e58e43c6208898cf28814489dc92173",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/candidate-inputs.json": "1d96a1d98f32f4971fbceea52ca6f1f105e2eeb1",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/preflight.py": "c8722d279c307b611cbc0dd0b142e02afc39eac3",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/check_result.py": "262a333a5085393d25fa5491eafed434a907144a",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip/collect_evidence.py": "f3d756830b061e9372800989425fd44aeb3e312a",
  ".github/workflows/research-serotine90-seven-eight-growth-nine-strip.yml": "9450e82d9c1d414d0faba4b5a2b2b6f6518a2c12",
  "lean/registry.d/Actual196ZeroGapSevenEightGrowthNineStrip.json": "ac77e84adca46af05e4c75d14df381f7244ca05f"
}
GROWTH_IMPORT_KEYS = {
  "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
  "P196.Foundations.IncomingCarry": "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290"
}
GROWTH_IMPORT_BLOBS = {
    FOUNDATION: FOUNDATION_SOURCE_BLOB,
    "P196.Foundations.IncomingCarry": "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
}
GROWTH_IMPORTS_OF_IMPORTS = {
    FOUNDATION: ["Std"],
    "P196.Foundations.IncomingCarry": [FOUNDATION],
}
NEIGHBOUR_PREFIX = "original/neighbour/"
OWNER_PINS = {
  "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7"
}
FOUNDATION_SOURCE_PIN = (
    218799, "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57")
FOUNDATION_OUTPUT_PINS = [
    (13922984, "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),
    (19, "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"),
    (197148, "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"),
    (19, "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"),
    (24198, "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"),
    (531975, "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"),
    (20, "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"),
]

CONTROL_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl"
CONTROL_MODULES = [CONTROL_MODULE]
CONTROL_BLOBS = {CONTROL_MODULE: "c8d49502c88190a2303c140be6ecf1bf260d715d"}
CONTROL_IMPORTS = {CONTROL_MODULE: [FOUNDATION]}
CONTROL_ENDPOINTS = {CONTROL_MODULE: ["P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl.even_source_boundary_control"]}
CONTROL_AUDITS = CONTROL_ENDPOINTS[CONTROL_MODULE]
CONTROL_ACCEPTED_MODULES = [FOUNDATION]
CONTROL_ACCEPTED_KEYS = {FOUNDATION: FOUNDATION_KEY}
CONTROL_ACCEPTED_SOURCE_BLOBS = {FOUNDATION: FOUNDATION_SOURCE_BLOB}
CONTROL_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control"
CONTROL_RUNTIME = "serotine90-seven-eight-even-boundary-control"
CONTROL_PROJECT = "Actual196ZeroGapSevenEightEvenBoundaryControl"
CONTROL_WORKFLOW = ".github/workflows/research-serotine90-seven-eight-even-boundary-control.yml"
CONTROL_SUCCESS = "EXACT_ACCEPTED_F8_EVEN_BOUNDARY_CONTROL_IMPORT_READY"
CONTROL_PROVENANCE_ONLY_MODULES = ["P196.Foundations.IncomingCarry", *GROWTH_MODULES]



# The candidate Control source is preserved above as historical configuration.
# No Control acceptance, object, replay key, or original receipt is inferred.
CONTROL_PRODUCER_METADATA = json.loads(r'''{
  "tag": "control",
  "id": 17830995439,
  "run_id": 51739353897,
  "run_attempt": 1,
  "name": "serotine90-seven-eight-even-boundary-control-evidence-51739353897-1",
  "source_commit": "5eb63d8c6bcff48872f2e3c8e9b6e59866dc8b20",
  "base_commit": "33909cc64c64dd6ecaa661c98ae454b3411ba04d",
  "zip_bytes": 57114546,
  "sha256": "ac794909fa7b40eec973c1e003d52f84fbbe42648a10eaa0096a30fa4b4955ae",
  "binding_count": 588,
  "binding_pin": {
    "bytes": 137322,
    "sha256": "d6d5c69692edf878b726226a028335cb7f6b10b9336fad74d764b461b411a633"
  },
  "report_pin": {
    "bytes": 810746,
    "sha256": "d795450f8c5d33d15fe0404c42860cbdce00413880543d456234eadf4044a155"
  },
  "acceptance_pin": {
    "bytes": 11648,
    "sha256": "51d38d28b74b66a862505a121f4755a98825d919710f96c7fc9a38a96fc416a0"
  },
  "ledger_pin": {
    "bytes": 3166,
    "sha256": "42918d461a28082ac46db2bce2a84d15d59d83da40d51d91124ada75b2ba1497"
  },
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "c8d49502c88190a2303c140be6ecf1bf260d715d"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "d135a3960f7e1d8f828ac7c04f750d395b3fac3691de9722e9a7183e6d7fdf6c"
  },
  "expected_fresh_modules": 1,
  "expected_fresh_replays": 1,
  "expected_audited_endpoints": 1
}''')
CONTROL_PRODUCER_MODULES = [CONTROL_MODULE]
CONTROL_PRODUCER_SOURCE_BLOBS = dict(CONTROL_PRODUCER_METADATA["source_git_blobs"])
CONTROL_PRODUCER_KEYS = dict(CONTROL_PRODUCER_METADATA["accepted_replay_keys"])
CONTROL_PRODUCER_IMPORTS = {CONTROL_MODULE: [FOUNDATION]}
CONTROL_PRODUCER_ENDPOINTS = list(CONTROL_AUDITS)
CONTROL_PRODUCER_PROJECT = CONTROL_PROJECT
CONTROL_PRODUCER_PACKET = CONTROL_PACKET
CONTROL_PRODUCER_REPORT = CONTROL_RUNTIME + "-verification.json"
CONTROL_PRODUCER_ACCEPTANCE = CONTROL_RUNTIME + "-acceptance.json"
CONTROL_PRODUCER_INTAKE = CONTROL_RUNTIME + "-intake.json"
CONTROL_PRODUCER_FIXED_FILES = json.loads(r'''{
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control/restore_inputs.py": "1d33ae303195a72f99353528b511566254451f3b",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control/preflight.py": "98250daf61de2a8d108b44346565d1478aa35bc8",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control/check_result.py": "f208219aa1d9e96e06b6912d78481b480ffbc3d6",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control/collect_evidence.py": "8966b886b3414af8e3a717181302a994b44525b9",
  ".github/workflows/research-serotine90-seven-eight-even-boundary-control.yml": "256a4567ba72a04479d032de7822f4f736de0cbe",
  "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "6d3e33767879b82f668d8a289e7421e581564119",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control/candidate-inputs.json": "2df129ecb5d7dbfffb0a41db1390a1572f8dd679"
}''')
CONTROL_PRODUCER_SOURCE_PIN = (10514, "b87c34b4d2ce367abe0c8bfcd37cb56b2721a55befa13f72c82abbdde30ecc66")
CONTROL_PRODUCER_PRODUCT_PINS = [
  [
    404664,
    "206a38f6a69705969db51cf2331777bf4785288a4e8b1704e7b02f854f0da4b1"
  ],
  [
    19,
    "339850848efc7f309152bfb1a38d910b5ba661f7e8157b5a9ff163a4acbcdae5"
  ],
  [
    54320,
    "6cab98b10e64a0688824360811914bb4edc9a34e268ef8c1470e7f76d8881ee8"
  ],
  [
    19,
    "49226eeeda068ceaa132f59110a7c082ffaebdf30a7394f92281af1770b4ef66"
  ],
  [
    868,
    "84ea912f86d118fb8c65d54a7c653697c656670668807aad337a4a92df258845"
  ],
  [
    195635,
    "e907d92a976035f94f78cac725ad7c782c3c4ea83aa45bcb129cf1b677e884c1"
  ],
  [
    20,
    "40c6eecbf3484a0da9740c59e34af17dbfbd13a87395d87d2ac6bb2e445385fe"
  ]
]
CONTROL_PRODUCER_GROWTH_PREFIX = "original/growth/"

PREDECESSOR_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction"
PREDECESSOR_MODULES = [PREDECESSOR_MODULE]
PREDECESSOR_BLOBS = {PREDECESSOR_MODULE: "1a5c1941a5313f44ba449c4189edd970e1e39b74"}
PREDECESSOR_IMPORTS = {PREDECESSOR_MODULE: [CONTROL_MODULE]}
PREDECESSOR_ENDPOINTS = {PREDECESSOR_MODULE: ["P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction.odd_growth_inner_suffix_impossible","P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction.even_boundary_control_has_no_growth_predecessor"]}
PREDECESSOR_AUDITS = PREDECESSOR_ENDPOINTS[PREDECESSOR_MODULE]
PREDECESSOR_ACCEPTED_MODULES = [FOUNDATION, CONTROL_MODULE]
PREDECESSOR_ACCEPTED_KEYS = {FOUNDATION: FOUNDATION_KEY, **CONTROL_PRODUCER_KEYS}
PREDECESSOR_ACCEPTED_SOURCE_BLOBS = {
    FOUNDATION: FOUNDATION_SOURCE_BLOB, **CONTROL_PRODUCER_SOURCE_BLOBS}
PREDECESSOR_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction"
PREDECESSOR_RUNTIME = "serotine90-seven-eight-even-boundary-growth-obstruction"
PREDECESSOR_PROJECT = "Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction"
PREDECESSOR_WORKFLOW = ".github/workflows/research-serotine90-seven-eight-even-boundary-growth-obstruction.yml"
PREDECESSOR_SUCCESS = "EXACT_ACCEPTED_F8_EVEN_BOUNDARY_GROWTH_OBSTRUCTION_IMPORTS_READY"
PREDECESSOR_OWNER_PINS = {
    **OWNER_PINS,
    "lean/registry.d/" + CONTROL_PROJECT + ".json":
        CONTROL_PRODUCER_FIXED_FILES["lean/registry.d/" + CONTROL_PROJECT + ".json"],
}
PREDECESSOR_PROVENANCE_ONLY_MODULES = list(CONTROL_PROVENANCE_ONLY_MODULES)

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
            f"serotine90-marker-neighbours-evidence-{PRODUCER_RUN_ID}-{PRODUCER_RUN_ATTEMPT}",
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


def validate_producer(payload, parser):
    report = parse_json(payload[PRODUCER_REPORT], "Original producer report")
    validate_report(report, PRODUCER_COMMIT)
    require(report["mode"] == "changed" and report["base"] == PRODUCER_BASE,
            "Original producer selection base mismatch")
    require(report["requested_build_modules"] == sorted(PRODUCER_MODULES)
            and report["requested_audit_projects"] == [PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 3
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 5,
            "Original producer must be exactly three modules and five audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 3
            and replay["accepted_unchanged_count"] == 0
            and replay["requested_replay_count"] == 3
            and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == PRODUCER_ACCEPTED_KEYS,
            "Original three fresh SAME-object replays not established")
    audit = report["endpoint_audits"][PRODUCER_PROJECT]
    require(audit["requested"] == PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(PRODUCER_ENDPOINTS),
            "Original five endpoint audits mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Unexpected original endpoint axiom")

    ledger = parse_json(payload[LEDGER], "Original accepted producer ledger")
    for module in PRODUCER_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == PRODUCER_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == PRODUCER_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Accepted producer source identity mismatch: " + module)
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == PRODUCER_ACCEPTED_KEYS[module]
                and ledger.get(module) == key,
                "Accepted producer source/object/trace key mismatch: " + module)
    require(all(module not in ledger for module in TARGET_MODULES),
            "A fresh control-ancestor target is already in the original ledger")

    acceptance = parse_json(payload[PRODUCER_ACCEPTANCE], "Original producer acceptance")
    require(acceptance["source_commit"] == PRODUCER_COMMIT
            and acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["fresh_modules"] == PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == PRODUCER_ACCEPTED_KEYS
            and acceptance["audited_endpoints"] == PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original full three-module/five-audit acceptance mismatch")
    intake = parse_json(payload[PRODUCER_INTAKE], "Original producer intake")
    require(intake["status"] == "EXACT_ACCEPTED_NEIGHBOUR_IMPORTS_READY"
            and intake["target_modules"] == PRODUCER_MODULES
            and intake["requested_new_audits"] == PRODUCER_ENDPOINTS
            and intake["target_ledger_entry_absent"] is True
            and len(intake["installed_original_files"]) == 183
            and len(intake["accepted_module_keys"]) == 26,
            "Original accepted-import intake scope mismatch")
    identities = acceptance["dependency_identities_unchanged"]
    require(set(identities) == set(intake["accepted_module_keys"])
            and len(identities) == 26,
            "Original producer dependency identity coverage mismatch")
    for module, row in identities.items():
        require(row["accepted_key"] == intake["accepted_module_keys"][module]
                and row["source_sha256"] == report["source_modules_sha256"][module]
                and row["unchanged_file_count"] == 8,
                "Original producer dependency identity mismatch: " + module)

    pending = intake["unaccepted_compiled_target"]
    require(pending["module"] == ONE_INVERSE
            and pending["official_acceptance"] is False
            and pending["kernel_replay_pending"] is True
            and pending["imported_endpoint_audit_pending"] is True
            and pending["ledger_installed_from_failed_packet"] is False
            and pending["expected_first_replay_key"]
            == PRODUCER_ACCEPTED_KEYS[ONE_INVERSE],
            "Original pending object was not given its first accepted replay")
    plan = intake["unaccepted_target_install_plan"]
    require(plan == intake["installed_unaccepted_target_files"]
            and set(plan) == set(build_paths(ONE_INVERSE)),
            "Original pending OneInverse product coverage mismatch")
    for name, identity in plan.items():
        check_record(payload[name], identity, "Original OneInverse pending object: " + name)
    original_compile = acceptance["original_one_inverse_pending_compile"]
    require(original_compile["source_commit"] == pending["source_commit"]
            and original_compile["artifact_id"] == pending["artifact_id"]
            and original_compile["first_replay_key"] == PRODUCER_ACCEPTED_KEYS[ONE_INVERSE]
            and original_compile["seven_products_and_stat_fingerprints_unchanged"] is True,
            "Original OneInverse preservation acceptance mismatch")
    return report, acceptance, ledger


def validate_foundation(payload, producer_report, acceptance, parser):
    full = parse_json(payload[FULL_REPORT], "Original 92af canonical report")
    validate_report(full, FULL_COMMIT)
    source = payload[source_path(FOUNDATION)]
    require(git_blob(source) == FOUNDATION_SOURCE_BLOB
            and sha(source) == FOUNDATION_SOURCE_SHA256
            and parser.imports(source.decode()) == ["Std"]
            and full["source_modules_sha256"][FOUNDATION] == sha(source)
            and producer_report["source_modules_sha256"][FOUNDATION] == sha(source),
            "Original Foundation source identity mismatch")
    key = replay_key(payload[object_stem(FOUNDATION) + ".olean"],
                     payload[object_stem(FOUNDATION) + ".trace"])
    require(key == FOUNDATION_KEY
            and full["phases"]["kernel_replay"]["accepted_module_keys"][FOUNDATION] == key,
            "Foundation lacks the original accepted source/object/trace authority")
    require(acceptance["dependency_identities_unchanged"][FOUNDATION] == {
                "source_sha256": FOUNDATION_SOURCE_SHA256,
                "accepted_key": FOUNDATION_KEY,
                "unchanged_file_count": 8,
            }, "Producer did not preserve the accepted Foundation identity")
    original = parse_json(payload[OWN_BINDING], "Retained original own-artifact bindings")
    require(original["source_commit"] == OWN_COMMIT
            and str(original["run_id"]) == "51667518395"
            and str(original["run_attempt"]) == "1"
            and original["missing"] == []
            and len(original["files"]) == 88,
            "Wrong retained original Foundation transport packet")
    for name in CONTROLS + [source_path(FOUNDATION)] + build_paths(FOUNDATION):
        check_record(payload[name], original["files"][name],
                     "Original Foundation transport: " + name)
    check_record(payload[FULL_REPORT],
                 original["files"]["original/92af-active-verification.json"],
                 "Original full Foundation authority bytes")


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


def neighbour_donor_metadata():
    return {
        "tag": "neighbour", "id": PRODUCER_ARTIFACT_ID,
        "run_id": PRODUCER_RUN_ID, "run_attempt": PRODUCER_RUN_ATTEMPT,
        "name": PRODUCER_ARTIFACT_NAME, "source_commit": PRODUCER_COMMIT,
        "base_commit": PRODUCER_BASE, "zip_bytes": PRODUCER_ZIP_BYTES,
        "sha256": PRODUCER_ZIP_SHA256, "binding_count": PRODUCER_BINDING_COUNT,
        "binding_pin": {"bytes": PRODUCER_BINDING_PIN[0], "sha256": PRODUCER_BINDING_PIN[1]},
        "report_pin": {"bytes": PRODUCER_REPORT_PIN[0], "sha256": PRODUCER_REPORT_PIN[1]},
        "acceptance_pin": {"bytes": PRODUCER_ACCEPTANCE_PIN[0], "sha256": PRODUCER_ACCEPTANCE_PIN[1]},
        "ledger_pin": {"bytes": PRODUCER_LEDGER_PIN[0], "sha256": PRODUCER_LEDGER_PIN[1]},
        "source_git_blobs": dict(PRODUCER_SOURCE_BLOBS),
        "accepted_replay_keys": dict(PRODUCER_ACCEPTED_KEYS),
        "expected_fresh_modules": 3, "expected_fresh_replays": 3,
        "expected_audited_endpoints": 5,
    }


def agent_snapshots(root, file_names):
    present, absent = {}, set()
    for name in file_names:
        parent = Path(name).parent
        while True:
            relative = str(parent / "AGENTS.md")
            path = safe_path(root, relative)
            if path.exists():
                present[relative] = regular_bytes(root, relative)
            else:
                absent.add(relative)
            if parent == Path("."):
                break
            parent = parent.parent
    return present, sorted(absent)


def growth_donor_metadata():
    return json.loads(json.dumps(GROWTH_METADATA))


def require_growth_producer_pins():
    require_producer_acceptance_pins()
    metadata = growth_donor_metadata()
    require(metadata["tag"] == "growth"
            and metadata["id"] == 17827590232
            and metadata["run_id"] == 51730920159
            and metadata["run_attempt"] == 1
            and metadata["source_commit"] == "370deeac633f0bf88b18acb7d4ca673135554e57"
            and metadata["binding_count"] == 530
            and metadata["expected_fresh_modules"] == 2
            and metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 3,
            "Unresolved or changed original Growth producer scope")
    require(isinstance(metadata["zip_bytes"], int) and metadata["zip_bytes"] == 51713357
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Invalid original Growth artifact identity")
    for key in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[key]
        require(isinstance(pin["bytes"], int) and pin["bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original raw receipt pin: " + key)
    require(set(GROWTH_KEYS) == set(GROWTH_BLOBS) == set(GROWTH_IMPORTS)
            == set(GROWTH_MODULES) and len(GROWTH_MODULES) == 2
            and len(GROWTH_ENDPOINTS) == 3,
            "Incomplete original Growth module or audit metadata")
    require(GROWTH_IMPORT_KEYS == {
        FOUNDATION: FOUNDATION_KEY,
        "P196.Foundations.IncomingCarry":
            "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
    }, "Original Growth imported identities changed")


def require_control_target_pins():
    require(CONTROL_MODULES == [CONTROL_MODULE]
            and CONTROL_ACCEPTED_MODULES == [FOUNDATION]
            and CONTROL_ACCEPTED_KEYS == {FOUNDATION: FOUNDATION_KEY}
            and CONTROL_ACCEPTED_SOURCE_BLOBS == {FOUNDATION: FOUNDATION_SOURCE_BLOB}
            and CONTROL_IMPORTS == {CONTROL_MODULE: [FOUNDATION]}
            and CONTROL_ENDPOINTS == {CONTROL_MODULE: [CONTROL_MODULE + ".even_source_boundary_control"]}
            and CONTROL_AUDITS == CONTROL_ENDPOINTS[CONTROL_MODULE],
            "Control scope must be one Foundation import, one new module, one audit")
    require(set(CONTROL_BLOBS) == {CONTROL_MODULE}
            and isinstance(CONTROL_BLOBS[CONTROL_MODULE], str)
            and re.fullmatch(r"[0-9a-f]{40}", CONTROL_BLOBS[CONTROL_MODULE]) is not None,
            "Unresolved reviewed Control source pin")


def control_input_path(module, relative):
    require(module == FOUNDATION
            and relative in [source_path(FOUNDATION), *build_paths(FOUNDATION)],
            "Only original root Foundation inputs may be selected")
    return relative


def read_growth_packet(directory):
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, GROWTH_METADATA["binding_pin"], "Original Growth binding")
    binding = parse_json(raw_binding, "Original Growth binding")
    require(binding["source_commit"] == GROWTH_METADATA["source_commit"]
            and str(binding["run_id"]) == str(GROWTH_METADATA["run_id"])
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == GROWTH_METADATA["binding_count"],
            "Wrong original successful Growth packet")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential binding rejected")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original Growth payload: " + name)
        payload[name] = data
    for name, key in ((GROWTH_REPORT, "report_pin"),
                      (GROWTH_ACCEPTANCE, "acceptance_pin"),
                      (LEDGER, "ledger_pin")):
        check_record(payload[name], GROWTH_METADATA[key], "Original Growth receipt: " + name)
    for name, blob in GROWTH_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob, "Original Growth controller changed: " + name)
    for name in [source_path(CONTROL_MODULE), *build_paths(CONTROL_MODULE)]:
        require(name not in binding["files"] and not safe_path(directory, name).exists(),
                "Fresh control appears in original producer: " + name)

    neighbour = {
        name[len(NEIGHBOUR_PREFIX):]: data for name, data in payload.items()
        if name.startswith(NEIGHBOUR_PREFIX)
    }
    check_pin(neighbour["artifact-bindings.json"], PRODUCER_BINDING_PIN,
              "Retained original Neighbour binding")
    old_binding = parse_json(neighbour["artifact-bindings.json"], "Original Neighbour binding")
    require(old_binding["source_commit"] == PRODUCER_COMMIT
            and str(old_binding["run_id"]) == str(PRODUCER_RUN_ID)
            and str(old_binding["run_attempt"]) == "1"
            and old_binding["missing"] == []
            and len(old_binding["files"]) == PRODUCER_BINDING_COUNT,
            "Wrong original Neighbour authority packet")
    for name, data in neighbour.items():
        if name != "artifact-bindings.json":
            check_record(data, old_binding["files"][name],
                         "Retained original Neighbour custody: " + name)
    for name, pin in ((PRODUCER_REPORT, PRODUCER_REPORT_PIN),
                      (PRODUCER_ACCEPTANCE, PRODUCER_ACCEPTANCE_PIN),
                      (LEDGER, PRODUCER_LEDGER_PIN)):
        check_pin(neighbour[name], pin, "Original Neighbour raw receipt: " + name)
    check_pin(neighbour[FULL_REPORT], FULL_REPORT_PIN, "Original full92af authority")
    return payload, binding, neighbour, old_binding


def validate_growth_packet(payload, neighbour, parser):
    # These two original accepted reader bodies are retained byte-for-byte.
    neighbour_report, neighbour_acceptance, neighbour_ledger = validate_producer(neighbour, parser)
    validate_foundation(neighbour, neighbour_report, neighbour_acceptance, parser)
    full = parse_json(neighbour[FULL_REPORT], "Original full92af report")
    require(full["mode"] == "full" and full["base"] is None
            and full["phases"]["build"]["selected_module_count"] == 6784
            and full["phases"]["kernel_replay"]["module_count"] == 6784
            and full["phases"]["kernel_replay"]["accepted_unchanged_count"] == 6321
            and full["phases"]["kernel_replay"]["requested_replay_count"] == 463
            and full["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
            "Original full92af acceptance scope differs")
    check_pin(payload[source_path(FOUNDATION)], FOUNDATION_SOURCE_PIN,
              "Original Foundation source")
    require(len(build_paths(FOUNDATION)) == len(FOUNDATION_OUTPUT_PINS) == 7,
            "Wrong Foundation product-pin coverage")
    for name, pin in zip(build_paths(FOUNDATION), FOUNDATION_OUTPUT_PINS):
        check_pin(payload[name], pin, "Original Foundation product: " + name)
    for name in [*CONTROLS, source_path(FOUNDATION), *build_paths(FOUNDATION)]:
        require(payload[name] == neighbour[name],
                "Growth changed original Foundation/control bytes: " + name)

    report = parse_json(payload[GROWTH_REPORT], "Original Growth canonical report")
    validate_report(report, GROWTH_METADATA["source_commit"])
    require(report["mode"] == "changed" and report["base"] == GROWTH_METADATA["base_commit"]
            and report["requested_build_modules"] == sorted(GROWTH_MODULES)
            and report["requested_audit_projects"] == [GROWTH_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 3,
            "Original Growth gate was not exactly2modules/3audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == GROWTH_KEYS,
            "Original Growth first SAME-object replay scope differs")
    audit = report["endpoint_audits"][GROWTH_PROJECT]
    require(audit["requested"] == GROWTH_ENDPOINTS
            and set(audit["observed_axioms"]) == set(GROWTH_ENDPOINTS),
            "Original Growth audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original Growth audit contains a nonstandard axiom")

    acceptance = parse_json(payload[GROWTH_ACCEPTANCE], "Original Growth acceptance")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == GROWTH_METADATA["source_commit"]
            and acceptance["fresh_modules"] == GROWTH_MODULES
            and acceptance["fresh_replay_keys"] == GROWTH_KEYS
            and acceptance["audited_endpoints"] == GROWTH_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 14
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original Growth acceptance is incomplete")
    intake = parse_json(payload[GROWTH_INTAKE], "Original Growth intake")
    require(intake["status"] == "EXACT_ACCEPTED_SEVEN_EIGHT_GROWTH_NINE_IMPORTS_READY"
            and intake["carrier_commit"] == GROWTH_METADATA["source_commit"]
            and intake["target_modules"] == GROWTH_MODULES
            and intake["requested_new_audits"] == GROWTH_ENDPOINTS
            and intake["accepted_module_keys"] == GROWTH_IMPORT_KEYS
            and intake["dependency_donors"] == {m: "neighbour" for m in GROWTH_IMPORT_KEYS}
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == {
                name for module in GROWTH_MODULES for name in build_paths(module)},
            "Original Growth accepted-input scope differs")
    expected_neighbour = {
        **neighbour_donor_metadata(),
        "validated_fresh_modules": list(PRODUCER_MODULES),
        "validated_fresh_keys": dict(PRODUCER_ACCEPTED_KEYS),
        "validated_audited_endpoints": list(PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    require(intake["producer"] == acceptance["original_neighbour_producer"] == expected_neighbour
            and intake["producer_preservation"] == acceptance["original_producer_preservation"]
            and intake["early_authority_sources"] == acceptance["original_early_acceptance_authorities"],
            "Original nested authority receipts disagree")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original Growth intake performed an unauthorized action")
    for name, identity in intake["used_original_files"].items():
        require(name in neighbour, "Original consumed authority file is missing: " + name)
        check_record(neighbour[name], identity, "Original Growth consumed authority: " + name)

    product_names = {name for module in GROWTH_IMPORT_KEYS for name in build_paths(module)}
    require(len(product_names) == 14
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and set(acceptance["dependency_identities_unchanged"]) == set(GROWTH_IMPORT_KEYS),
            "Original Growth two-input custody coverage differs")
    for name in product_names:
        require(payload[name] == neighbour[name], "Original Growth input copy differs: " + name)
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Growth installed input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Growth recorded input identity: " + name)
    check_record(neighbour[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original untouched Neighbour ledger")
    for module, key in GROWTH_IMPORT_KEYS.items():
        source = payload[source_path(module)]
        require(git_blob(source) == GROWTH_IMPORT_BLOBS[module]
                and parser.imports(source.decode()) == GROWTH_IMPORTS_OF_IMPORTS[module]
                and source == neighbour[source_path(module)]
                and report["source_modules_sha256"][module] == sha(source)
                and full["source_modules_sha256"][module] == sha(source)
                and full["phases"]["kernel_replay"]["accepted_module_keys"][module] == key
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original Growth import lacks original92af source/object authority: " + module)
        require(acceptance["dependency_identities_unchanged"][module] == {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
        }, "Original Growth did not preserve its imported identity: " + module)

    ledger = parse_json(payload[LEDGER], "Original Growth live ledger")
    require(all(module not in neighbour_ledger for module in GROWTH_MODULES)
            and ledger == {**neighbour_ledger, **GROWTH_KEYS},
            "Growth ledger must be the genuine inherited ledger plus its two fresh keys")
    if FOUNDATION in ledger:
        require(ledger[FOUNDATION] == FOUNDATION_KEY, "Conflicting inherited Foundation key")
    require(CONTROL_MODULE not in ledger, "Fresh Control is already in the original ledger")
    fresh_products = {}
    for module in GROWTH_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == GROWTH_BLOBS[module]
                and parser.imports(source.decode()) == GROWTH_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == GROWTH_KEYS[module]
                and ledger[module] == GROWTH_KEYS[module],
                "Accepted Growth source/object/trace identity differs: " + module)
        for name in build_paths(module):
            fresh_products[name] = record(payload[name])
    require(acceptance["fresh_build_products"] == fresh_products,
            "Original Growth accepted-product identities differ")
    original_manifest = parse_json(payload[GROWTH_PACKET + "/candidate-inputs.json"],
                                   "Original Growth manifest")
    require(original_manifest["base_commit"] == GROWTH_METADATA["base_commit"]
            and original_manifest["accepted_dependencies"] == GROWTH_IMPORT_KEYS
            and original_manifest["endpoints"] == GROWTH_ENDPOINTS
            and original_manifest["registry_key"] == GROWTH_PROJECT
            and original_manifest["donors"] == [neighbour_donor_metadata()]
            and original_manifest["restorer_source_git_blob"]
                == GROWTH_FIXED_FILES[GROWTH_PACKET + "/restore_inputs.py"],
            "Original Growth manifest authority differs")
    require([row["module"] for row in original_manifest["targets"]] == GROWTH_MODULES,
            "Original Growth target ordering differs")
    for row in original_manifest["targets"]:
        module = row["module"]
        require(row["source_git_blob"] == GROWTH_BLOBS[module]
                and row["imports"] == GROWTH_IMPORTS[module]
                and payload[row["source_checkpoint_path"]] == payload[source_path(module)],
                "Original Growth checkpoint source differs: " + module)
    return report, acceptance, intake, ledger


def control_producer_metadata():
    return json.loads(json.dumps(CONTROL_PRODUCER_METADATA))


def require_control_producer_acceptance_pins():
    require_growth_producer_pins()
    require_control_target_pins()
    metadata = control_producer_metadata()
    require(metadata["tag"] == "control"
            and metadata["expected_fresh_modules"] == 1
            and metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 1,
            "Control producer must have exactly one first replay and one audit")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved successful Control identity: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved successful Control identity: " + field)
    require(metadata["name"] ==
            f"{CONTROL_RUNTIME}-evidence-{metadata['run_id']}-{metadata['run_attempt']}",
            "Unresolved or inconsistent successful Control artifact name")
    require(isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Unresolved original Control ZIP digest")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original successful Control receipt: " + field)
    require(CONTROL_PRODUCER_MODULES == [CONTROL_MODULE]
            and CONTROL_PRODUCER_IMPORTS == {CONTROL_MODULE: [FOUNDATION]}
            and CONTROL_PRODUCER_ENDPOINTS == CONTROL_AUDITS
            and set(CONTROL_PRODUCER_SOURCE_BLOBS) == set(CONTROL_PRODUCER_KEYS)
                == {CONTROL_MODULE}
            and CONTROL_PRODUCER_SOURCE_BLOBS
                == metadata["source_git_blobs"]
            and CONTROL_PRODUCER_KEYS == metadata["accepted_replay_keys"],
            "Successful Control scope or key coverage differs")
    source_blob = CONTROL_PRODUCER_SOURCE_BLOBS[CONTROL_MODULE]
    key = CONTROL_PRODUCER_KEYS[CONTROL_MODULE]
    require(isinstance(source_blob, str)
            and re.fullmatch(r"[0-9a-f]{40}", source_blob) is not None
            and source_blob == CONTROL_BLOBS[CONTROL_MODULE],
            "Successful Control source remains unbound or differs from the reviewed candidate")
    require(isinstance(key, str)
            and re.fullmatch(r"[0-9a-f]{64}", key) is not None,
            "Successful Control replay key remains unbound")
    require(len(CONTROL_PRODUCER_PRODUCT_PINS) == 7,
            "Control must retain all seven original product pins")
    for pin in [CONTROL_PRODUCER_SOURCE_PIN, *CONTROL_PRODUCER_PRODUCT_PINS]:
        require(isinstance(pin, (list, tuple)) and len(pin) == 2
                and type(pin[0]) is int and pin[0] > 0
                and isinstance(pin[1], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin[1]) is not None,
                "Successful Control source or product bytes remain unbound")
    require(set(CONTROL_PRODUCER_FIXED_FILES) == {
        CONTROL_PACKET + "/" + name for name in
        ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
         "check_result.py", "collect_evidence.py")} | {
            CONTROL_WORKFLOW, "lean/registry.d/" + CONTROL_PROJECT + ".json"},
        "Original successful Control wrapper coverage differs")
    for name, blob in CONTROL_PRODUCER_FIXED_FILES.items():
        require(isinstance(blob, str)
                and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Original successful Control wrapper remains unbound: " + name)


def require_predecessor_target_pins():
    require(PREDECESSOR_MODULES == [PREDECESSOR_MODULE]
            and PREDECESSOR_ACCEPTED_MODULES == [FOUNDATION, CONTROL_MODULE]
            and PREDECESSOR_ACCEPTED_KEYS == {FOUNDATION: FOUNDATION_KEY, **CONTROL_PRODUCER_KEYS}
            and PREDECESSOR_ACCEPTED_SOURCE_BLOBS == {
                FOUNDATION: FOUNDATION_SOURCE_BLOB, **CONTROL_PRODUCER_SOURCE_BLOBS}
            and PREDECESSOR_IMPORTS == {PREDECESSOR_MODULE: [CONTROL_MODULE]}
            and PREDECESSOR_ENDPOINTS == {
                PREDECESSOR_MODULE: [PREDECESSOR_MODULE + ".odd_growth_inner_suffix_impossible",
                    PREDECESSOR_MODULE + ".even_boundary_control_has_no_growth_predecessor"]}
            and PREDECESSOR_AUDITS == PREDECESSOR_ENDPOINTS[PREDECESSOR_MODULE],
            "Growth-obstruction scope must be two imports, one new module, two audits")
    require(set(PREDECESSOR_BLOBS) == {PREDECESSOR_MODULE}
            and PREDECESSOR_BLOBS[PREDECESSOR_MODULE]
                == "1a5c1941a5313f44ba449c4189edd970e1e39b74",
            "Reviewed growth-obstruction source identity differs")


def predecessor_input_path(module, relative):
    require(module in PREDECESSOR_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only the original root Foundation and Control inputs may be selected")
    return relative


def read_control_producer_packet(directory):
    require_control_producer_acceptance_pins()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, CONTROL_PRODUCER_METADATA["binding_pin"],
                 "Original successful Control binding")
    binding = parse_json(raw_binding, "Original successful Control binding")
    require(binding["source_commit"] == CONTROL_PRODUCER_METADATA["source_commit"]
            and str(binding["run_id"]) == str(CONTROL_PRODUCER_METADATA["run_id"])
            and str(binding["run_attempt"]) == str(CONTROL_PRODUCER_METADATA["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == CONTROL_PRODUCER_METADATA["binding_count"],
            "Incomplete or wrong original Control packet")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential binding rejected")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original Control payload: " + name)
        payload[name] = data
    for name, field in ((CONTROL_PRODUCER_REPORT, "report_pin"),
                        (CONTROL_PRODUCER_ACCEPTANCE, "acceptance_pin"),
                        (LEDGER, "ledger_pin")):
        check_record(payload[name], CONTROL_PRODUCER_METADATA[field],
                     "Original Control receipt: " + name)
    for name, blob in CONTROL_PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original successful Control wrapper differs: " + name)
    check_pin(payload[source_path(CONTROL_MODULE)], CONTROL_PRODUCER_SOURCE_PIN,
              "Accepted Control source bytes")
    for name, pin in zip(build_paths(CONTROL_MODULE), CONTROL_PRODUCER_PRODUCT_PINS):
        check_pin(payload[name], pin, "Accepted Control product bytes: " + name)
    for name in [source_path(PREDECESSOR_MODULE), *build_paths(PREDECESSOR_MODULE)]:
        require(name not in binding["files"] and not safe_path(directory, name).exists(),
                "Fresh predecessor appears in the original Control producer: " + name)
    growth_directory = safe_path(directory, CONTROL_PRODUCER_GROWTH_PREFIX)
    growth, growth_binding, neighbour, neighbour_binding = read_growth_packet(growth_directory)
    for name, data in growth.items():
        physical = CONTROL_PRODUCER_GROWTH_PREFIX + name
        require(physical in payload and payload[physical] == data,
                "Original nested Growth custody differs: " + physical)
    return payload, binding, growth, growth_binding, neighbour, neighbour_binding


def validate_control_producer(payload, growth, neighbour, parser):
    growth_report, growth_acceptance, growth_intake, growth_ledger = validate_growth_packet(
        growth, neighbour, parser)
    for name in [*CONTROLS, source_path(FOUNDATION), *build_paths(FOUNDATION), *OWNER_PINS]:
        require(payload[name] == growth[name],
                "Control changed its original Foundation or canonical input: " + name)
    report = parse_json(payload[CONTROL_PRODUCER_REPORT], "Original Control canonical report")
    validate_report(report, CONTROL_PRODUCER_METADATA["source_commit"])
    require(report["mode"] == "changed"
            and report["base"] == CONTROL_PRODUCER_METADATA["base_commit"]
            and report["requested_build_modules"] == CONTROL_PRODUCER_MODULES
            and report["requested_audit_projects"] == [CONTROL_PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 1,
            "Original Control gate was not exactly one module and one audit")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == CONTROL_PRODUCER_KEYS,
            "Original Control first SAME-object replay scope differs")
    audit = report["endpoint_audits"][CONTROL_PRODUCER_PROJECT]
    require(audit["requested"] == CONTROL_PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(CONTROL_PRODUCER_ENDPOINTS),
            "Original Control audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original Control audit contains a nonstandard axiom")
    acceptance = parse_json(payload[CONTROL_PRODUCER_ACCEPTANCE],
                            "Original successful Control acceptance")
    intake = parse_json(payload[CONTROL_PRODUCER_INTAKE], "Original Control intake")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == CONTROL_PRODUCER_METADATA["source_commit"]
            and acceptance["fresh_modules"] == CONTROL_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == CONTROL_PRODUCER_KEYS
            and acceptance["audited_endpoints"] == CONTROL_PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 7
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original Control acceptance is incomplete or does not preserve Foundation")
    expected_growth = {
        **growth_donor_metadata(),
        "validated_fresh_modules": list(GROWTH_MODULES),
        "validated_fresh_keys": dict(GROWTH_KEYS),
        "validated_audited_endpoints": list(GROWTH_ENDPOINTS),
        "official_acceptance": True,
    }
    expected_foundation = {
        "source_commit": FULL_COMMIT,
        "report_path": NEIGHBOUR_PREFIX + FULL_REPORT,
        "report": record(neighbour[FULL_REPORT]),
        "accepted_key": FOUNDATION_KEY,
        "source_git_blob": FOUNDATION_SOURCE_BLOB,
        "original_own_binding_path": NEIGHBOUR_PREFIX + OWN_BINDING,
        "original_own_binding": record(neighbour[OWN_BINDING]),
        "seven_original_products_pinned": True,
    }
    require(intake["status"] == CONTROL_SUCCESS
            and intake["carrier_commit"] == CONTROL_PRODUCER_METADATA["source_commit"]
            and intake["candidate_base_commit"] == CONTROL_PRODUCER_METADATA["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[CONTROL_PACKET + "/candidate-inputs.json"])
            and intake["target_modules"] == CONTROL_PRODUCER_MODULES
            and intake["requested_new_audits"] == CONTROL_PRODUCER_ENDPOINTS
            and intake["accepted_module_keys"] == {FOUNDATION: FOUNDATION_KEY}
            and intake["dependency_donors"] == {FOUNDATION: "growth"}
            and intake["producer"] == acceptance["original_growth_producer"] == expected_growth
            and intake["original_neighbour_producer"]
                == acceptance["original_neighbour_producer"] == growth_intake["producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == growth_intake["early_authority_sources"]
            and intake["foundation_authority"]
                == acceptance["original_foundation_authority"] == expected_foundation
            and intake["original_bindings"] == {
                "growth": record(growth["artifact-bindings.json"]),
                "neighbour": record(neighbour["artifact-bindings.json"])}
            and intake["acceptance_authorities"] == {FOUNDATION: NEIGHBOUR_PREFIX + FULL_REPORT}
            and intake["provenance_only_modules"]
                == acceptance["provenance_only_modules"] == CONTROL_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == set(build_paths(CONTROL_MODULE)),
            "Original Control intake or retained authority chain differs")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original Control intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(growth),
            "Original Control did not preserve its complete consumed Growth packet")
    for name, identity in intake["used_original_files"].items():
        check_record(growth[name], identity, "Original Control consumed Growth input: " + name)
    product_names = set(build_paths(FOUNDATION))
    require(len(product_names) == 7
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original Control one-input custody coverage differs")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Control installed Foundation input: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Control recorded Foundation identity: " + name)
    check_record(growth[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original untouched Growth ledger")
    require(intake["dependency_original_files"] == {
        FOUNDATION: {name: name for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]}},
        "Original Foundation source/product map differs")
    foundation_source = payload[source_path(FOUNDATION)]
    require(git_blob(foundation_source) == FOUNDATION_SOURCE_BLOB
            and parser.imports(foundation_source.decode()) == ["Std"]
            and report["source_modules_sha256"][FOUNDATION] == sha(foundation_source)
            and replay_key(payload[object_stem(FOUNDATION) + ".olean"],
                           payload[object_stem(FOUNDATION) + ".trace"]) == FOUNDATION_KEY
            and acceptance["dependency_identities_unchanged"] == {FOUNDATION: {
                "source_sha256": sha(foundation_source), "accepted_key": FOUNDATION_KEY,
                "unchanged_file_count": 8}},
            "Original Control lost the accepted Foundation identity")
    ledger = parse_json(payload[LEDGER], "Original Control live ledger")
    require(CONTROL_MODULE not in growth_ledger
            and ledger == {**growth_ledger, **CONTROL_PRODUCER_KEYS}
            and PREDECESSOR_MODULE not in ledger,
            "Original Control ledger is not the genuine prior ledger plus its one fresh key")
    expected_live_ledger = {
        "donor": "growth", "path": LEDGER, **record(growth[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live_ledger
            and intake["foundation_entry_present_in_original_ledger"]
                == acceptance["foundation_entry_present_in_original_ledger"]
                == (FOUNDATION in growth_ledger),
            "Original Control ledger preservation receipt differs")
    if FOUNDATION in ledger:
        require(ledger[FOUNDATION] == FOUNDATION_KEY, "Conflicting inherited Foundation key")
    source = payload[source_path(CONTROL_MODULE)]
    require(git_blob(source) == CONTROL_PRODUCER_SOURCE_BLOBS[CONTROL_MODULE]
            and parser.imports(source.decode()) == [FOUNDATION]
            and report["source_modules_sha256"][CONTROL_MODULE] == sha(source)
            and replay_key(payload[object_stem(CONTROL_MODULE) + ".olean"],
                           payload[object_stem(CONTROL_MODULE) + ".trace"])
                == CONTROL_PRODUCER_KEYS[CONTROL_MODULE]
            and ledger[CONTROL_MODULE] == CONTROL_PRODUCER_KEYS[CONTROL_MODULE],
            "Accepted Control source/object/trace identity differs")
    audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                        source.decode(), re.MULTILINE)
    require([name if name.startswith(CONTROL_MODULE + ".") else CONTROL_MODULE + "." + name
             for name in audits] == CONTROL_PRODUCER_ENDPOINTS,
            "Original Control source audit declaration differs")
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for name in build_paths(CONTROL_MODULE)},
        "Original Control accepted-product identities differ")
    original_manifest = parse_json(payload[CONTROL_PACKET + "/candidate-inputs.json"],
                                   "Original successful Control manifest")
    require(original_manifest["base_commit"] == CONTROL_PRODUCER_METADATA["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == CONTROL_PRODUCER_FIXED_FILES[CONTROL_PACKET + "/restore_inputs.py"]
            and original_manifest["registry_key"] == CONTROL_PRODUCER_PROJECT
            and original_manifest["registry_path"]
                == "lean/registry.d/" + CONTROL_PRODUCER_PROJECT + ".json"
            and original_manifest["workflow_path"] == CONTROL_WORKFLOW
            and original_manifest["endpoints"] == CONTROL_PRODUCER_ENDPOINTS
            and original_manifest["accepted_dependencies"] == {FOUNDATION: FOUNDATION_KEY}
            and original_manifest["dependency_donors"] == {FOUNDATION: "growth"}
            and original_manifest["donors"] == [growth_donor_metadata()]
            and original_manifest["ownership_file_blobs"] == OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(OWNER_PINS)
            and original_manifest["provenance_only_modules"] == CONTROL_PROVENANCE_ONLY_MODULES,
            "Original Control manifest authority differs")
    for name in ("expected_fresh_modules", "expected_fresh_replays",
                 "expected_audited_endpoints", "expected_imported_project_modules"):
        require(original_manifest[name] == 1, "Original Control manifest scope differs: " + name)
    require(original_manifest["targets"] == [{
        "module": CONTROL_MODULE, "source_path": source_path(CONTROL_MODULE),
        "source_git_blob": CONTROL_PRODUCER_SOURCE_BLOBS[CONTROL_MODULE],
        "source_checkpoint_path": CONTROL_PACKET + "/ZeroGapSevenEightEvenBoundaryControl.lean.txt",
        "imports": [FOUNDATION], "endpoints": CONTROL_PRODUCER_ENDPOINTS}],
        "Original Control complete target metadata differs")
    require(payload[original_manifest["targets"][0]["source_checkpoint_path"]] == source,
            "Original Control checkpoint source differs")
    registry = parse_json(payload[original_manifest["registry_path"]], "Original Control registry")
    require(list(registry) == [CONTROL_PRODUCER_PROJECT], "Original Control registry owner differs")
    entry = registry[CONTROL_PRODUCER_PROJECT]
    require(entry["roots"] == entry["modules"] == CONTROL_PRODUCER_MODULES
            and entry["endpoints"] == CONTROL_PRODUCER_ENDPOINTS
            and entry["endpoint_modules"] == {CONTROL_PRODUCER_ENDPOINTS[0]: CONTROL_MODULE},
            "Original Control registry scope differs")
    return report, acceptance, intake, ledger


# New outer layer. Every preceding constant and helper is preserved byte-for-byte.
OBSTRUCTION_PRODUCER_METADATA = json.loads(r'''{
  "tag": "obstruction",
  "id": 17832722900,
  "run_id": 51745177223,
  "run_attempt": 1,
  "name": "serotine90-seven-eight-even-boundary-growth-obstruction-evidence-51745177223-1",
  "source_commit": "1fda7d8f68c9a3b1c2dad1ddb1e254cfe9887e6f",
  "base_commit": "db3b8e7ab3c3a781a4db5dea9b7e932c3d17ea75",
  "zip_bytes": 62901810,
  "sha256": "09fbef258cfd4e6e36b128b2b38c8508b201e3da9483c6655d08577c37bb056e",
  "binding_count": 647,
  "binding_pin": {
    "bytes": 159839,
    "sha256": "0c38a7389f65fbd0545d58da8ae270e5a998ecfd358873b7790aafe048b61d85"
  },
  "report_pin": {
    "bytes": 811942,
    "sha256": "b9417e684dcdf3e8d81f9503504c0ee320fb4d9c9ffe59232f2548ecbef2e2dd"
  },
  "acceptance_pin": {
    "bytes": 14441,
    "sha256": "4156dd143b7795158038084bebb1d548d879d37cb557aab3582b67bb7846a9b0"
  },
  "ledger_pin": {
    "bytes": 3317,
    "sha256": "e04c3e84e26e41e6eca4d620b5880af9635451482734907edf8bf226de9ca7af"
  },
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "1a5c1941a5313f44ba449c4189edd970e1e39b74"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "8946635bf3e636fbff62dc9581c58eaf5d3e11f4b1b98bd87815e185c4932211"
  },
  "expected_fresh_modules": 1,
  "expected_fresh_replays": 1,
  "expected_audited_endpoints": 2
}''')
OBSTRUCTION_MODULE = PREDECESSOR_MODULE
OBSTRUCTION_PRODUCER_MODULES = [OBSTRUCTION_MODULE]
OBSTRUCTION_PRODUCER_SOURCE_BLOBS = dict(OBSTRUCTION_PRODUCER_METADATA["source_git_blobs"])
OBSTRUCTION_PRODUCER_KEYS = dict(OBSTRUCTION_PRODUCER_METADATA["accepted_replay_keys"])
OBSTRUCTION_PRODUCER_ENDPOINTS = list(PREDECESSOR_AUDITS)
OBSTRUCTION_PRODUCER_PROJECT = PREDECESSOR_PROJECT
OBSTRUCTION_PRODUCER_PACKET = PREDECESSOR_PACKET
OBSTRUCTION_PRODUCER_REPORT = PREDECESSOR_RUNTIME + "-verification.json"
OBSTRUCTION_PRODUCER_ACCEPTANCE = PREDECESSOR_RUNTIME + "-acceptance.json"
OBSTRUCTION_PRODUCER_INTAKE = PREDECESSOR_RUNTIME + "-intake.json"
OBSTRUCTION_PRODUCER_FIXED_FILES = json.loads(r'''{
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction/restore_inputs.py": "de3e39ae7cc2601292d04dea5f5fe16514f486e4",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction/candidate-inputs.json": "00f81315dc2b28bc82ddf9e00956ac37e8eb42ae",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction/preflight.py": "a755ed02b0bffdca983cae36b8aea3414dc8c41d",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction/check_result.py": "b62716b7e5731c8e37c4f70fdd8a2a3b1e13f2de",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-obstruction/collect_evidence.py": "f84cc0d571b16996824456e1d916f71018a14147",
  ".github/workflows/research-serotine90-seven-eight-even-boundary-growth-obstruction.yml": "22bbe102db1ccc932a8d803eeb31dbb4dfdd6922",
  "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "447307a614f63a42bec07e6ec89e613f53cc1f88"
}''')
OBSTRUCTION_PRODUCER_PRODUCT_PINS = json.loads(r'''{
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c": {
    "bytes": 1453,
    "sha256": "53ae5fa2a9cac25d1a142864eff7a1a7434cc440e64256a8682ac9ce8f61019c"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.c.hash": {
    "bytes": 19,
    "sha256": "54c71a2246aff316739f69a5e03d45b0d79d2401dfbb9b3d23cb624632527843"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean": {
    "bytes": 46390,
    "sha256": "1cb34ea99e8a15447f30f55a5adc123402721ebe05e2c800dbfb19a2e8dbf16e"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.ilean.hash": {
    "bytes": 19,
    "sha256": "fb97ca2a19bb81a561a33beb3aaca97ebda22052e079cf107e2f870d10ff9c94"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean": {
    "bytes": 1164000,
    "sha256": "b504b345c77fccb5872ece01a33c8d2a2969cc3281c03b50a3938780c74e2503"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.olean.hash": {
    "bytes": 20,
    "sha256": "2811e69a5a8fd898ac7e2c26fdfb91ca25f37cccf5dfef8d30690178af5da147"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightEvenBoundaryGrowthObstruction.trace": {
    "bytes": 1781,
    "sha256": "e163cc941ccb530b693663a5fd02b837655a5f66d0a227220fa06bc4bf35a9f7"
  }
}''')
OBSTRUCTION_CONTROL_PREFIX = "original/control/"

STRUCTURE_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure"
STRUCTURE_MODULES = [STRUCTURE_MODULE]
STRUCTURE_BLOBS = {STRUCTURE_MODULE: "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6"}
STRUCTURE_IMPORTS = {STRUCTURE_MODULE: [OBSTRUCTION_MODULE]}
STRUCTURE_AUDITS = [
    STRUCTURE_MODULE + ".odd_growth_correlated_suffix_predecessor_structure",
    STRUCTURE_MODULE + ".physical_growth_correlated_suffix_predecessor_structure",
]
STRUCTURE_ENDPOINTS = {STRUCTURE_MODULE: STRUCTURE_AUDITS}
STRUCTURE_ACCEPTED_MODULES = [FOUNDATION, CONTROL_MODULE, OBSTRUCTION_MODULE]
STRUCTURE_ACCEPTED_KEYS = {**PREDECESSOR_ACCEPTED_KEYS, **OBSTRUCTION_PRODUCER_KEYS}
STRUCTURE_ACCEPTED_SOURCE_BLOBS = {
    **PREDECESSOR_ACCEPTED_SOURCE_BLOBS, **OBSTRUCTION_PRODUCER_SOURCE_BLOBS}
STRUCTURE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure"
STRUCTURE_RUNTIME = "serotine90-seven-eight-growth-predecessor-structure"
STRUCTURE_PROJECT = "Actual196ZeroGapSevenEightGrowthPredecessorStructure"
STRUCTURE_WORKFLOW = ".github/workflows/research-serotine90-seven-eight-growth-predecessor-structure.yml"
STRUCTURE_SUCCESS = "EXACT_ACCEPTED_GROWTH_PREDECESSOR_STRUCTURE_IMPORTS_READY"
STRUCTURE_OWNER_PINS = {
    **PREDECESSOR_OWNER_PINS,
    "lean/registry.d/" + PREDECESSOR_PROJECT + ".json":
        OBSTRUCTION_PRODUCER_FIXED_FILES["lean/registry.d/" + PREDECESSOR_PROJECT + ".json"],
}
STRUCTURE_PROVENANCE_ONLY_MODULES = list(PREDECESSOR_PROVENANCE_ONLY_MODULES)


def obstruction_producer_metadata():
    return dict(OBSTRUCTION_PRODUCER_METADATA)


def require_obstruction_producer_pins():
    require_control_producer_acceptance_pins()
    require_predecessor_target_pins()
    meta = OBSTRUCTION_PRODUCER_METADATA
    for name in ("source_commit", "base_commit"):
        require(isinstance(meta[name], str)
                and re.fullmatch(r"[0-9a-f]{40}", meta[name]) is not None,
                "Original accepted GrowthObstruction identity is unbound: " + name)
    for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(meta[name]) is int and meta[name] > 0,
                "Original accepted GrowthObstruction counter is unbound: " + name)
    require(meta["tag"] == "obstruction"
            and meta["name"] == PREDECESSOR_RUNTIME + "-evidence-"
                + str(meta["run_id"]) + "-" + str(meta["run_attempt"])
            and isinstance(meta["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", meta["sha256"]) is not None,
            "Original GrowthObstruction artifact identity differs")
    for name in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = meta[name]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Original GrowthObstruction receipt pin is unbound: " + name)
    require(meta["expected_fresh_modules"] == meta["expected_fresh_replays"] == 1
            and meta["expected_audited_endpoints"] == 2
            and OBSTRUCTION_PRODUCER_MODULES == [PREDECESSOR_MODULE]
            and OBSTRUCTION_PRODUCER_SOURCE_BLOBS == PREDECESSOR_BLOBS
            and meta["source_git_blobs"] == OBSTRUCTION_PRODUCER_SOURCE_BLOBS
            and meta["accepted_replay_keys"] == OBSTRUCTION_PRODUCER_KEYS
            and set(OBSTRUCTION_PRODUCER_KEYS) == {OBSTRUCTION_MODULE}
            and OBSTRUCTION_PRODUCER_ENDPOINTS == PREDECESSOR_AUDITS,
            "Original GrowthObstruction1/1/2 scope differs")
    require(all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                for key in OBSTRUCTION_PRODUCER_KEYS.values()),
            "Original GrowthObstruction replay key is unbound")
    require(set(OBSTRUCTION_PRODUCER_PRODUCT_PINS) == set(build_paths(OBSTRUCTION_MODULE)),
            "Original GrowthObstruction seven-product coverage differs")
    for name, pin in OBSTRUCTION_PRODUCER_PRODUCT_PINS.items():
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Original GrowthObstruction product pin differs: " + name)
    require(set(OBSTRUCTION_PRODUCER_FIXED_FILES) == {
        PREDECESSOR_PACKET + "/" + name for name in
        ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
         "check_result.py", "collect_evidence.py")} | {
            PREDECESSOR_WORKFLOW, "lean/registry.d/" + PREDECESSOR_PROJECT + ".json"},
        "Original GrowthObstruction seven-wrapper coverage differs")
    for name, blob in OBSTRUCTION_PRODUCER_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Original GrowthObstruction wrapper is unbound: " + name)


def require_structure_target_pins():
    require(STRUCTURE_MODULES == [STRUCTURE_MODULE]
            and STRUCTURE_ACCEPTED_MODULES == [FOUNDATION, CONTROL_MODULE, OBSTRUCTION_MODULE]
            and STRUCTURE_ACCEPTED_KEYS == {
                **PREDECESSOR_ACCEPTED_KEYS, **OBSTRUCTION_PRODUCER_KEYS}
            and STRUCTURE_ACCEPTED_SOURCE_BLOBS == {
                **PREDECESSOR_ACCEPTED_SOURCE_BLOBS, **OBSTRUCTION_PRODUCER_SOURCE_BLOBS}
            and STRUCTURE_IMPORTS == {STRUCTURE_MODULE: [OBSTRUCTION_MODULE]}
            and STRUCTURE_AUDITS == [
                STRUCTURE_MODULE + ".odd_growth_correlated_suffix_predecessor_structure",
                STRUCTURE_MODULE + ".physical_growth_correlated_suffix_predecessor_structure"]
            and STRUCTURE_ENDPOINTS == {STRUCTURE_MODULE: STRUCTURE_AUDITS},
            "Precursor structure must have three accepted inputs and one target/two audits")
    require(STRUCTURE_BLOBS == {
        STRUCTURE_MODULE: "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6"},
        "Reviewed precursor-structure source identity differs")


def structure_input_path(module, relative):
    require(module in STRUCTURE_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only original root Foundation/Control/GrowthObstruction inputs may be selected")
    return relative


def read_obstruction_packet(directory):
    require_obstruction_producer_pins()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, OBSTRUCTION_PRODUCER_METADATA["binding_pin"],
                 "Original GrowthObstruction binding")
    binding = parse_json(raw_binding, "Original GrowthObstruction binding")
    require(binding["source_commit"] == OBSTRUCTION_PRODUCER_METADATA["source_commit"]
            and str(binding["run_id"]) == str(OBSTRUCTION_PRODUCER_METADATA["run_id"])
            and str(binding["run_attempt"]) == str(OBSTRUCTION_PRODUCER_METADATA["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == OBSTRUCTION_PRODUCER_METADATA["binding_count"],
            "Wrong or incomplete original GrowthObstruction packet")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential binding rejected")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original GrowthObstruction payload: " + name)
        payload[name] = data
    for name, field in ((OBSTRUCTION_PRODUCER_REPORT, "report_pin"),
                        (OBSTRUCTION_PRODUCER_ACCEPTANCE, "acceptance_pin"),
                        (LEDGER, "ledger_pin")):
        check_record(payload[name], OBSTRUCTION_PRODUCER_METADATA[field],
                     "Original GrowthObstruction receipt: " + name)
    for name, blob in OBSTRUCTION_PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original GrowthObstruction wrapper differs: " + name)
    require(git_blob(payload[source_path(OBSTRUCTION_MODULE)])
            == OBSTRUCTION_PRODUCER_SOURCE_BLOBS[OBSTRUCTION_MODULE],
            "Original GrowthObstruction source differs")
    for name, pin in OBSTRUCTION_PRODUCER_PRODUCT_PINS.items():
        check_record(payload[name], pin, "Original GrowthObstruction product: " + name)
    for name in [source_path(STRUCTURE_MODULE), *build_paths(STRUCTURE_MODULE)]:
        require(name not in binding["files"] and not safe_path(directory, name).exists(),
                "Fresh precursor structure is present in the original donor: " + name)
    control_directory = safe_path(directory, OBSTRUCTION_CONTROL_PREFIX)
    control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
        read_control_producer_packet(control_directory))
    for name, data in control.items():
        physical = OBSTRUCTION_CONTROL_PREFIX + name
        require(physical in payload and payload[physical] == data,
                "Original nested Control authority differs: " + physical)
    return (payload, binding, control, control_binding,
            growth, growth_binding, neighbour, neighbour_binding)


def validate_obstruction_producer(payload, control, growth, neighbour, parser):
    control_report, control_acceptance, control_intake, control_ledger = (
        validate_control_producer(control, growth, neighbour, parser))
    original_names = [*CONTROLS, *PREDECESSOR_OWNER_PINS]
    for module in PREDECESSOR_ACCEPTED_MODULES:
        original_names.extend([source_path(module), *build_paths(module)])
    for name in original_names:
        require(payload[name] == control[name],
                "GrowthObstruction changed its original accepted input: " + name)
    report = parse_json(payload[OBSTRUCTION_PRODUCER_REPORT],
                        "Original GrowthObstruction canonical report")
    validate_report(report, OBSTRUCTION_PRODUCER_METADATA["source_commit"])
    require(report["mode"] == "changed"
            and report["base"] == OBSTRUCTION_PRODUCER_METADATA["base_commit"]
            and report["requested_build_modules"] == OBSTRUCTION_PRODUCER_MODULES
            and report["requested_audit_projects"] == [OBSTRUCTION_PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original GrowthObstruction gate was not exactly one module/two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == OBSTRUCTION_PRODUCER_KEYS,
            "Original GrowthObstruction first SAME-object replay differs")
    audit = report["endpoint_audits"][OBSTRUCTION_PRODUCER_PROJECT]
    require(audit["requested"] == OBSTRUCTION_PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(OBSTRUCTION_PRODUCER_ENDPOINTS),
            "Original GrowthObstruction two-audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original GrowthObstruction has nonstandard axioms")
    acceptance = parse_json(payload[OBSTRUCTION_PRODUCER_ACCEPTANCE],
                            "Original GrowthObstruction acceptance")
    intake = parse_json(payload[OBSTRUCTION_PRODUCER_INTAKE],
                        "Original GrowthObstruction intake")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == OBSTRUCTION_PRODUCER_METADATA["source_commit"]
            and acceptance["fresh_modules"] == OBSTRUCTION_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == OBSTRUCTION_PRODUCER_KEYS
            and acceptance["audited_endpoints"] == OBSTRUCTION_PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 14
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original GrowthObstruction acceptance or original fourteen-product preservation differs")
    expected_control = {
        **control_producer_metadata(),
        "validated_fresh_modules": list(CONTROL_PRODUCER_MODULES),
        "validated_fresh_keys": dict(CONTROL_PRODUCER_KEYS),
        "validated_audited_endpoints": list(CONTROL_PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    require(intake["status"] == PREDECESSOR_SUCCESS
            and intake["carrier_commit"] == OBSTRUCTION_PRODUCER_METADATA["source_commit"]
            and intake["candidate_base_commit"] == OBSTRUCTION_PRODUCER_METADATA["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[PREDECESSOR_PACKET + "/candidate-inputs.json"])
            and intake["target_modules"] == OBSTRUCTION_PRODUCER_MODULES
            and intake["requested_new_audits"] == OBSTRUCTION_PRODUCER_ENDPOINTS
            and intake["accepted_module_keys"] == PREDECESSOR_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "control" for module in PREDECESSOR_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_control_producer"] == expected_control
            and intake["original_growth_producer"]
                == acceptance["original_growth_producer"] == control_intake["producer"]
            and intake["original_neighbour_producer"]
                == acceptance["original_neighbour_producer"]
                == control_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == control_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"] == control_intake["foundation_authority"]
            and intake["original_bindings"] == {
                "control": record(control["artifact-bindings.json"]),
                "growth": record(growth["artifact-bindings.json"]),
                "neighbour": record(neighbour["artifact-bindings.json"])}
            and intake["acceptance_authorities"] == {
                FOUNDATION: CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                CONTROL_MODULE: CONTROL_PRODUCER_REPORT}
            and intake["provenance_only_modules"]
                == acceptance["provenance_only_modules"] == PREDECESSOR_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == set(build_paths(OBSTRUCTION_MODULE)),
            "Original GrowthObstruction intake or complete inherited authority differs")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original GrowthObstruction intake executed or modified: " + counter)
    require(set(intake["used_original_files"]) == set(control),
            "Original GrowthObstruction did not preserve the complete consumed Control packet")
    for name, identity in intake["used_original_files"].items():
        check_record(control[name], identity, "Original consumed Control input: " + name)
    product_names = {name for module in PREDECESSOR_ACCEPTED_MODULES
                     for name in build_paths(module)}
    require(len(product_names) == 14
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original GrowthObstruction14/15 installation coverage differs")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original GrowthObstruction installed import: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original GrowthObstruction recorded import identity: " + name)
    check_record(control[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original unchanged Control ledger")
    require(intake["dependency_original_files"] == {
        module: {name: name for name in [source_path(module), *build_paths(module)]}
        for module in PREDECESSOR_ACCEPTED_MODULES},
        "Original GrowthObstruction source/product selection map differs")
    identities = {}
    original_imports = {FOUNDATION: ["Std"], CONTROL_MODULE: [FOUNDATION]}
    for module in PREDECESSOR_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == PREDECESSOR_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == original_imports[module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == PREDECESSOR_ACCEPTED_KEYS[module],
                "Original accepted input source/object identity differs: " + module)
        identities[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original GrowthObstruction two-dependency preservation differs")
    ledger = parse_json(payload[LEDGER], "Original GrowthObstruction live ledger")
    require(OBSTRUCTION_MODULE not in control_ledger
            and ledger == {**control_ledger, **OBSTRUCTION_PRODUCER_KEYS}
            and FOUNDATION not in control_ledger and FOUNDATION not in ledger
            and STRUCTURE_MODULE not in ledger,
            "Original GrowthObstruction ledger is not its genuine partial predecessor plus one key")
    expected_live_ledger = {
        "donor": "control", "path": LEDGER, **record(control[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False,
            "Original GrowthObstruction genuine ledger or Foundation absence changed")
    source = payload[source_path(OBSTRUCTION_MODULE)]
    require(len(source) == 10413
            and git_blob(source) == OBSTRUCTION_PRODUCER_SOURCE_BLOBS[OBSTRUCTION_MODULE]
            and parser.imports(source.decode()) == [CONTROL_MODULE]
            and report["source_modules_sha256"][OBSTRUCTION_MODULE] == sha(source)
            and replay_key(payload[object_stem(OBSTRUCTION_MODULE) + ".olean"],
                           payload[object_stem(OBSTRUCTION_MODULE) + ".trace"])
                == OBSTRUCTION_PRODUCER_KEYS[OBSTRUCTION_MODULE]
            and ledger[OBSTRUCTION_MODULE] == OBSTRUCTION_PRODUCER_KEYS[OBSTRUCTION_MODULE],
            "Original GrowthObstruction source/object/trace first-key identity differs")
    audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                        source.decode(), re.MULTILINE)
    require([name if name.startswith(OBSTRUCTION_MODULE + ".")
             else OBSTRUCTION_MODULE + "." + name for name in audits]
                == OBSTRUCTION_PRODUCER_ENDPOINTS,
            "Original GrowthObstruction source audit declarations differ")
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for name in build_paths(OBSTRUCTION_MODULE)}
            == OBSTRUCTION_PRODUCER_PRODUCT_PINS,
            "Original accepted GrowthObstruction seven-product identities differ")
    original_manifest = parse_json(payload[PREDECESSOR_PACKET + "/candidate-inputs.json"],
                                   "Original GrowthObstruction manifest")
    require(original_manifest["base_commit"] == OBSTRUCTION_PRODUCER_METADATA["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == OBSTRUCTION_PRODUCER_FIXED_FILES[PREDECESSOR_PACKET + "/restore_inputs.py"]
            and original_manifest["registry_key"] == PREDECESSOR_PROJECT
            and original_manifest["registry_path"] == "lean/registry.d/" + PREDECESSOR_PROJECT + ".json"
            and original_manifest["workflow_path"] == PREDECESSOR_WORKFLOW
            and original_manifest["endpoints"] == PREDECESSOR_AUDITS
            and original_manifest["accepted_dependencies"] == PREDECESSOR_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "control" for module in PREDECESSOR_ACCEPTED_MODULES}
            and original_manifest["donors"] == [control_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == PREDECESSOR_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(PREDECESSOR_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == PREDECESSOR_PROVENANCE_ONLY_MODULES,
            "Original GrowthObstruction manifest authority differs")
    for name, expected in (
            ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
            ("expected_audited_endpoints", 2), ("expected_imported_project_modules", 2)):
        require(original_manifest[name] == expected,
                "Original GrowthObstruction manifest scope differs: " + name)
    require(original_manifest["targets"] == [{
        "module": OBSTRUCTION_MODULE, "source_path": source_path(OBSTRUCTION_MODULE),
        "source_git_blob": OBSTRUCTION_PRODUCER_SOURCE_BLOBS[OBSTRUCTION_MODULE],
        "source_checkpoint_path":
            PREDECESSOR_PACKET + "/ZeroGapSevenEightEvenBoundaryGrowthObstruction.lean.txt",
        "imports": [CONTROL_MODULE], "endpoints": PREDECESSOR_AUDITS}],
        "Original GrowthObstruction complete target metadata differs")
    require(payload[original_manifest["targets"][0]["source_checkpoint_path"]] == source,
            "Original GrowthObstruction checkpoint source differs")
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original GrowthObstruction registry")
    require(list(registry) == [PREDECESSOR_PROJECT], "Original GrowthObstruction registry owner differs")
    entry = registry[PREDECESSOR_PROJECT]
    require(entry["roots"] == entry["modules"] == OBSTRUCTION_PRODUCER_MODULES
            and entry["endpoints"] == PREDECESSOR_AUDITS
            and entry["endpoint_modules"] == {
                name: OBSTRUCTION_MODULE for name in PREDECESSOR_AUDITS},
            "Original GrowthObstruction registry scope differs")
    return report, acceptance, intake, ledger


# New guarded outer layer. All earlier constants and helpers remain byte-for-byte.
# Original Precursor acceptance identities are deliberately unbound until its
# successful canonical producer has been preserved and independently reviewed.
PRECURSOR_PRODUCER_METADATA = json.loads(r'''{
  "tag": "precursor",
  "id": 17836625862,
  "run_id": 51754939987,
  "run_attempt": 1,
  "name": "serotine90-seven-eight-growth-predecessor-structure-evidence-51754939987-1",
  "source_commit": "ecbbb29b0ffb661ef0add77a741dc1c3f5eec8ba",
  "base_commit": "1855d1630267dfa3aed2ad6e677f7008cd9b8d5e",
  "zip_bytes": 69662749,
  "sha256": "ac6a82e5380a1bce8f2a4b1f96a5aeff9ac7b75028c8d485c42db1ab3bbcb63e",
  "binding_count": 728,
  "binding_pin": {
    "bytes": 190996,
    "sha256": "9e9b644caeb5b2f85790e63fa40abcab1f059c6b9db25960ec12b841e442a09b"
  },
  "report_pin": {
    "bytes": 812556,
    "sha256": "83d6a6c13d33201db89efc42b7bd8baaae900c8b9d93d82025c8c0e06b379c51"
  },
  "acceptance_pin": {
    "bytes": 16994,
    "sha256": "2bcd2922b21f13e16a63fd95676d910914b7700c89f5cf37aad59d046797a2cf"
  },
  "ledger_pin": {
    "bytes": 3465,
    "sha256": "d2f96137d9de497a9a7b682bc6ec1079cfef2578d4ea8f0d65518eb63f1b96c3"
  },
  "source_git_blobs": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6"
  },
  "accepted_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "727b2379ff324e08754be51a7a2808d58d82113dbe0555f11e9e1e3e50c50465"
  },
  "expected_fresh_modules": 1,
  "expected_fresh_replays": 1,
  "expected_audited_endpoints": 2
}''')
PRECURSOR_MODULE = STRUCTURE_MODULE
PRECURSOR_PRODUCER_MODULES = [PRECURSOR_MODULE]
PRECURSOR_PRODUCER_SOURCE_BLOBS = dict(PRECURSOR_PRODUCER_METADATA["source_git_blobs"])
PRECURSOR_PRODUCER_KEYS = dict(PRECURSOR_PRODUCER_METADATA["accepted_replay_keys"])
PRECURSOR_PRODUCER_ENDPOINTS = list(STRUCTURE_AUDITS)
PRECURSOR_PRODUCER_PROJECT = STRUCTURE_PROJECT
PRECURSOR_PRODUCER_PACKET = STRUCTURE_PACKET
PRECURSOR_PRODUCER_REPORT = STRUCTURE_RUNTIME + "-verification.json"
PRECURSOR_PRODUCER_ACCEPTANCE = STRUCTURE_RUNTIME + "-acceptance.json"
PRECURSOR_PRODUCER_INTAKE = STRUCTURE_RUNTIME + "-intake.json"
PRECURSOR_PRODUCER_FIXED_FILES = json.loads(r'''{
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure/restore_inputs.py": "fdb8ad5cdbc215c6e792fb1591ac9072f6faf37c",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure/candidate-inputs.json": "a626c775913ef29bcf941d9c621ab4a3a5f737e3",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure/preflight.py": "bbe0fa40ea7e9840233337fd9a55f2e90ffa5b06",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure/check_result.py": "c26a9250deb16d6c0978c539aa20b83b8335958a",
  "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure/collect_evidence.py": "f49039b43982605f5de637d1fa6720dc79bbe2ad",
  ".github/workflows/research-serotine90-seven-eight-growth-predecessor-structure.yml": "62a7b847700234dee7db6d52b81e3c99adb79d0f",
  "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "685d669195a877d2e1369327cc5bb94c6dc9ec2c"
}''')
PRECURSOR_PRODUCER_PRODUCT_PINS = json.loads(r'''{
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean": {
    "bytes": 2474784,
    "sha256": "c66f8a91483553c9b09b36787c85919f248c846300e8f4bea0582ea3e048e1f9"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean": {
    "bytes": 128958,
    "sha256": "3bbff5c15494968317e351c5a02d2521f4d404fe20a1552e5f85c052fabce2bd"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.trace": {
    "bytes": 3993,
    "sha256": "2a1d475b820cd17d47bfd0792400233edbd32b60c0d2588925d1204a925ee8d9"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.olean.hash": {
    "bytes": 19,
    "sha256": "43be2d4488cb644ad75bf657d96f5125c7f36c8b617876e736a8ce45bb161b91"
  },
  "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.ilean.hash": {
    "bytes": 19,
    "sha256": "05cd7928304cf6ed67732f8a8f46af7a4630f361e0312ad5b15b1f76f0366a61"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c": {
    "bytes": 1477,
    "sha256": "35227423a4202d2673e1bde9f81987dc2588b52ea2f4a17859e8a9d442c71ca7"
  },
  "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapSevenEightGrowthPredecessorStructure.c.hash": {
    "bytes": 19,
    "sha256": "79aae62292e6d5fda50efdd2f56b7a122a641abea9195a26583dcc45c3449d4b"
  }
}''')
PRECURSOR_OBSTRUCTION_PREFIX = "original/obstruction/"

PREFIX_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure"
PREFIX_MODULES = [PREFIX_MODULE]
PREFIX_BLOBS = {PREFIX_MODULE: "f5227207442af11eecd6af5382d06e75acb740b6"}
PREFIX_IMPORTS = {PREFIX_MODULE: [PRECURSOR_MODULE]}
PREFIX_AUDITS = [
    PREFIX_MODULE + ".growth_predecessor_nine_prefix_four_entry",
    PREFIX_MODULE + ".physical_growth_f8_seventh_prefix_predecessor",
]
PREFIX_ENDPOINTS = {PREFIX_MODULE: PREFIX_AUDITS}
PREFIX_ACCEPTED_MODULES = [*STRUCTURE_ACCEPTED_MODULES, PRECURSOR_MODULE]
PREFIX_ACCEPTED_KEYS = {**STRUCTURE_ACCEPTED_KEYS, **PRECURSOR_PRODUCER_KEYS}
PREFIX_ACCEPTED_SOURCE_BLOBS = {
    **STRUCTURE_ACCEPTED_SOURCE_BLOBS, **PRECURSOR_PRODUCER_SOURCE_BLOBS}
PREFIX_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure"
PREFIX_RUNTIME = "serotine90-seven-eight-growth-prefix-structure"
PREFIX_PROJECT = "Actual196ZeroGapSevenEightGrowthPrefixStructure"
PREFIX_WORKFLOW = ".github/workflows/research-serotine90-seven-eight-growth-prefix-structure.yml"
PREFIX_SUCCESS = "EXACT_ACCEPTED_GROWTH_PREFIX_STRUCTURE_IMPORTS_READY"
PREFIX_OWNER_PINS = {
    **STRUCTURE_OWNER_PINS,
    "lean/registry.d/" + STRUCTURE_PROJECT + ".json":
        PRECURSOR_PRODUCER_FIXED_FILES["lean/registry.d/" + STRUCTURE_PROJECT + ".json"],
}
PREFIX_PROVENANCE_ONLY_MODULES = list(STRUCTURE_PROVENANCE_ONLY_MODULES)

def precursor_producer_metadata():
    return dict(PRECURSOR_PRODUCER_METADATA)


def require_precursor_producer_pins():
    require_obstruction_producer_pins()
    require_structure_target_pins()
    meta = PRECURSOR_PRODUCER_METADATA
    for name in ("source_commit", "base_commit"):
        require(isinstance(meta[name], str)
                and re.fullmatch(r"[0-9a-f]{40}", meta[name]) is not None,
                "Original accepted Precursor identity is unbound: " + name)
    for name in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(meta[name]) is int and meta[name] > 0,
                "Original accepted Precursor counter is unbound: " + name)
    require(meta["tag"] == "precursor"
            and meta["name"] == STRUCTURE_RUNTIME + "-evidence-"
                + str(meta["run_id"]) + "-" + str(meta["run_attempt"])
            and isinstance(meta["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", meta["sha256"]) is not None,
            "Original Precursor artifact identity is unbound or differs")
    for name in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = meta[name]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Original Precursor receipt pin is unbound: " + name)
    require(meta["expected_fresh_modules"] == meta["expected_fresh_replays"] == 1
            and meta["expected_audited_endpoints"] == 2
            and PRECURSOR_PRODUCER_MODULES == [STRUCTURE_MODULE]
            and PRECURSOR_PRODUCER_SOURCE_BLOBS == STRUCTURE_BLOBS
            and meta["source_git_blobs"] == PRECURSOR_PRODUCER_SOURCE_BLOBS
            and meta["accepted_replay_keys"] == PRECURSOR_PRODUCER_KEYS
            and set(PRECURSOR_PRODUCER_KEYS) == {PRECURSOR_MODULE}
            and PRECURSOR_PRODUCER_ENDPOINTS == STRUCTURE_AUDITS,
            "Original Precursor1/1/2 source or scope is unbound or differs")
    require(all(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob)
                for blob in PRECURSOR_PRODUCER_SOURCE_BLOBS.values()),
            "Original Precursor accepted source identity is unbound")
    require(all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                for key in PRECURSOR_PRODUCER_KEYS.values()),
            "Original Precursor replay key is unbound")
    require(set(PRECURSOR_PRODUCER_PRODUCT_PINS) == set(build_paths(PRECURSOR_MODULE)),
            "Original Precursor seven-product coverage differs")
    for name, pin in PRECURSOR_PRODUCER_PRODUCT_PINS.items():
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Original Precursor product pin is unbound: " + name)
    require(set(PRECURSOR_PRODUCER_FIXED_FILES) == {
        STRUCTURE_PACKET + "/" + name for name in
        ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
         "check_result.py", "collect_evidence.py")} | {
            STRUCTURE_WORKFLOW, "lean/registry.d/" + STRUCTURE_PROJECT + ".json"},
        "Original Precursor seven-wrapper coverage differs")
    for name, blob in PRECURSOR_PRODUCER_FIXED_FILES.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Original Precursor wrapper is unbound: " + name)


def require_prefix_target_pins():
    require(PREFIX_MODULES == [PREFIX_MODULE]
            and PREFIX_ACCEPTED_MODULES == [
                FOUNDATION, CONTROL_MODULE, OBSTRUCTION_MODULE, PRECURSOR_MODULE]
            and PREFIX_ACCEPTED_KEYS == {
                **STRUCTURE_ACCEPTED_KEYS, **PRECURSOR_PRODUCER_KEYS}
            and PREFIX_ACCEPTED_SOURCE_BLOBS == {
                **STRUCTURE_ACCEPTED_SOURCE_BLOBS, **PRECURSOR_PRODUCER_SOURCE_BLOBS}
            and PREFIX_IMPORTS == {PREFIX_MODULE: [PRECURSOR_MODULE]}
            and PREFIX_AUDITS == [
                PREFIX_MODULE + ".growth_predecessor_nine_prefix_four_entry",
                PREFIX_MODULE + ".physical_growth_f8_seventh_prefix_predecessor"]
            and PREFIX_ENDPOINTS == {PREFIX_MODULE: PREFIX_AUDITS},
            "Prefix structure must have four accepted inputs and one target/two audits")
    require(PREFIX_BLOBS == {
        PREFIX_MODULE: "f5227207442af11eecd6af5382d06e75acb740b6"},
        "Reviewed growth-prefix source identity differs")


def prefix_input_path(module, relative):
    require(module in PREFIX_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only original root Foundation/Control/GrowthObstruction/Precursor inputs may be selected")
    return relative


def read_precursor_packet(directory):
    require_precursor_producer_pins()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, PRECURSOR_PRODUCER_METADATA["binding_pin"],
                 "Original Precursor binding")
    binding = parse_json(raw_binding, "Original Precursor binding")
    require(binding["source_commit"] == PRECURSOR_PRODUCER_METADATA["source_commit"]
            and str(binding["run_id"]) == str(PRECURSOR_PRODUCER_METADATA["run_id"])
            and str(binding["run_attempt"]) == str(PRECURSOR_PRODUCER_METADATA["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == PRECURSOR_PRODUCER_METADATA["binding_count"],
            "Wrong or incomplete original Precursor packet")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential binding rejected")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original Precursor payload: " + name)
        payload[name] = data
    for name, field in ((PRECURSOR_PRODUCER_REPORT, "report_pin"),
                        (PRECURSOR_PRODUCER_ACCEPTANCE, "acceptance_pin"),
                        (LEDGER, "ledger_pin")):
        check_record(payload[name], PRECURSOR_PRODUCER_METADATA[field],
                     "Original Precursor receipt: " + name)
    for name, blob in PRECURSOR_PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original Precursor wrapper differs: " + name)
    require(git_blob(payload[source_path(PRECURSOR_MODULE)])
            == PRECURSOR_PRODUCER_SOURCE_BLOBS[PRECURSOR_MODULE],
            "Original Precursor source differs")
    for name, pin in PRECURSOR_PRODUCER_PRODUCT_PINS.items():
        check_record(payload[name], pin, "Original Precursor product: " + name)
    for name in [source_path(PREFIX_MODULE), *build_paths(PREFIX_MODULE)]:
        require(name not in binding["files"] and not safe_path(directory, name).exists(),
                "Fresh growth prefix is present in the original donor: " + name)
    obstruction_directory = safe_path(directory, PRECURSOR_OBSTRUCTION_PREFIX)
    obstruction, obstruction_binding, control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
        read_obstruction_packet(obstruction_directory))
    for name, data in obstruction.items():
        physical = PRECURSOR_OBSTRUCTION_PREFIX + name
        require(physical in payload and payload[physical] == data,
                "Original nested GrowthObstruction authority differs: " + physical)
    return (payload, binding, obstruction, obstruction_binding,
            control, control_binding, growth, growth_binding, neighbour, neighbour_binding)


def validate_precursor_producer(payload, obstruction, control, growth, neighbour, parser):
    obstruction_report, obstruction_acceptance, obstruction_intake, obstruction_ledger = (
        validate_obstruction_producer(obstruction, control, growth, neighbour, parser))
    original_names = [*CONTROLS, *STRUCTURE_OWNER_PINS]
    for module in STRUCTURE_ACCEPTED_MODULES:
        original_names.extend([source_path(module), *build_paths(module)])
    for name in original_names:
        require(payload[name] == obstruction[name],
                "Precursor changed its original accepted input: " + name)
    report = parse_json(payload[PRECURSOR_PRODUCER_REPORT],
                        "Original Precursor canonical report")
    validate_report(report, PRECURSOR_PRODUCER_METADATA["source_commit"])
    require(report["mode"] == "changed"
            and report["base"] == PRECURSOR_PRODUCER_METADATA["base_commit"]
            and report["requested_build_modules"] == PRECURSOR_PRODUCER_MODULES
            and report["requested_audit_projects"] == [PRECURSOR_PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original Precursor gate was not exactly one module/two audits")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == PRECURSOR_PRODUCER_KEYS,
            "Original Precursor first SAME-object replay differs")
    audit = report["endpoint_audits"][PRECURSOR_PRODUCER_PROJECT]
    require(audit["requested"] == PRECURSOR_PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(PRECURSOR_PRODUCER_ENDPOINTS),
            "Original Precursor two-audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original Precursor has nonstandard axioms")
    acceptance = parse_json(payload[PRECURSOR_PRODUCER_ACCEPTANCE],
                            "Original Precursor acceptance")
    intake = parse_json(payload[PRECURSOR_PRODUCER_INTAKE],
                        "Original Precursor intake")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == PRECURSOR_PRODUCER_METADATA["source_commit"]
            and acceptance["fresh_modules"] == PRECURSOR_PRODUCER_MODULES
            and acceptance["fresh_replay_keys"] == PRECURSOR_PRODUCER_KEYS
            and acceptance["audited_endpoints"] == PRECURSOR_PRODUCER_ENDPOINTS
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 21
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original Precursor acceptance or original twenty-one-product preservation differs")
    expected_obstruction = {
        **obstruction_producer_metadata(),
        "validated_fresh_modules": list(OBSTRUCTION_PRODUCER_MODULES),
        "validated_fresh_keys": dict(OBSTRUCTION_PRODUCER_KEYS),
        "validated_audited_endpoints": list(OBSTRUCTION_PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    require(intake["status"] == STRUCTURE_SUCCESS
            and intake["carrier_commit"] == PRECURSOR_PRODUCER_METADATA["source_commit"]
            and intake["candidate_base_commit"] == PRECURSOR_PRODUCER_METADATA["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[STRUCTURE_PACKET + "/candidate-inputs.json"])
            and intake["target_modules"] == PRECURSOR_PRODUCER_MODULES
            and intake["requested_new_audits"] == PRECURSOR_PRODUCER_ENDPOINTS
            and intake["accepted_module_keys"] == STRUCTURE_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "obstruction" for module in STRUCTURE_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_obstruction_producer"] == expected_obstruction
            and intake["original_control_producer"]
                == acceptance["original_control_producer"] == obstruction_intake["producer"]
            and intake["original_growth_producer"]
                == acceptance["original_growth_producer"] == obstruction_intake["original_growth_producer"]
            and intake["original_neighbour_producer"]
                == acceptance["original_neighbour_producer"]
                == obstruction_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == obstruction_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == obstruction_intake["original_foundation_authority"]
            and intake["original_bindings"] == {
                "obstruction": record(obstruction["artifact-bindings.json"]),
                "control": record(control["artifact-bindings.json"]),
                "growth": record(growth["artifact-bindings.json"]),
                "neighbour": record(neighbour["artifact-bindings.json"])}
            and intake["acceptance_authorities"] == {
                FOUNDATION: OBSTRUCTION_CONTROL_PREFIX + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                CONTROL_MODULE: OBSTRUCTION_CONTROL_PREFIX + CONTROL_PRODUCER_REPORT,
                OBSTRUCTION_MODULE: OBSTRUCTION_PRODUCER_REPORT}
            and intake["provenance_only_modules"]
                == acceptance["provenance_only_modules"] == STRUCTURE_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == set(build_paths(PRECURSOR_MODULE)),
            "Original Precursor intake or complete inherited authority differs")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original Precursor intake executed or modified: " + counter)
    require(set(intake["used_original_files"]) == set(obstruction),
            "Original Precursor did not preserve the complete consumed GrowthObstruction packet")
    for name, identity in intake["used_original_files"].items():
        check_record(obstruction[name], identity, "Original consumed GrowthObstruction input: " + name)
    product_names = {name for module in STRUCTURE_ACCEPTED_MODULES
                     for name in build_paths(module)}
    require(len(product_names) == 21
            and set(intake["installed_original_files"]) == product_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names,
            "Original Precursor21/22 installation coverage differs")
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Precursor installed import: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Precursor recorded import identity: " + name)
    check_record(obstruction[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original unchanged GrowthObstruction ledger")
    require(intake["dependency_original_files"] == {
        module: {name: name for name in [source_path(module), *build_paths(module)]}
        for module in STRUCTURE_ACCEPTED_MODULES},
        "Original Precursor source/product selection map differs")
    identities = {}
    original_imports = {
        FOUNDATION: ["Std"], CONTROL_MODULE: [FOUNDATION], OBSTRUCTION_MODULE: [CONTROL_MODULE]}
    for module in STRUCTURE_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == STRUCTURE_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == original_imports[module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == STRUCTURE_ACCEPTED_KEYS[module],
                "Original accepted input source/object identity differs: " + module)
        identities[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original Precursor three-dependency preservation differs")
    ledger = parse_json(payload[LEDGER], "Original Precursor live ledger")
    require(PRECURSOR_MODULE not in obstruction_ledger
            and ledger == {**obstruction_ledger, **PRECURSOR_PRODUCER_KEYS}
            and FOUNDATION not in obstruction_ledger and FOUNDATION not in ledger
            and PREFIX_MODULE not in ledger,
            "Original Precursor ledger is not its genuine partial predecessor plus one key")
    expected_live_ledger = {
        "donor": "obstruction", "path": LEDGER,
        **record(obstruction[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False,
            "Original Precursor genuine ledger or Foundation absence changed")
    source = payload[source_path(PRECURSOR_MODULE)]
    require(git_blob(source) == PRECURSOR_PRODUCER_SOURCE_BLOBS[PRECURSOR_MODULE]
            and parser.imports(source.decode()) == [OBSTRUCTION_MODULE]
            and report["source_modules_sha256"][PRECURSOR_MODULE] == sha(source)
            and replay_key(payload[object_stem(PRECURSOR_MODULE) + ".olean"],
                           payload[object_stem(PRECURSOR_MODULE) + ".trace"])
                == PRECURSOR_PRODUCER_KEYS[PRECURSOR_MODULE]
            and ledger[PRECURSOR_MODULE] == PRECURSOR_PRODUCER_KEYS[PRECURSOR_MODULE],
            "Original Precursor source/object/trace first-key identity differs")
    audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                        source.decode(), re.MULTILINE)
    require([name if name.startswith(PRECURSOR_MODULE + ".")
             else PRECURSOR_MODULE + "." + name for name in audits]
                == PRECURSOR_PRODUCER_ENDPOINTS,
            "Original Precursor source audit declarations differ")
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for name in build_paths(PRECURSOR_MODULE)}
            == PRECURSOR_PRODUCER_PRODUCT_PINS,
            "Original accepted Precursor seven-product identities differ")
    original_manifest = parse_json(payload[STRUCTURE_PACKET + "/candidate-inputs.json"],
                                   "Original Precursor manifest")
    require(original_manifest["base_commit"] == PRECURSOR_PRODUCER_METADATA["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == PRECURSOR_PRODUCER_FIXED_FILES[STRUCTURE_PACKET + "/restore_inputs.py"]
            and original_manifest["registry_key"] == STRUCTURE_PROJECT
            and original_manifest["registry_path"] == "lean/registry.d/" + STRUCTURE_PROJECT + ".json"
            and original_manifest["workflow_path"] == STRUCTURE_WORKFLOW
            and original_manifest["endpoints"] == STRUCTURE_AUDITS
            and original_manifest["accepted_dependencies"] == STRUCTURE_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "obstruction" for module in STRUCTURE_ACCEPTED_MODULES}
            and original_manifest["donors"] == [obstruction_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == STRUCTURE_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(STRUCTURE_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == STRUCTURE_PROVENANCE_ONLY_MODULES,
            "Original Precursor manifest authority differs")
    for name, expected in (
            ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
            ("expected_audited_endpoints", 2), ("expected_imported_project_modules", 3)):
        require(original_manifest[name] == expected,
                "Original Precursor manifest scope differs: " + name)
    require(original_manifest["targets"] == [{
        "module": PRECURSOR_MODULE, "source_path": source_path(PRECURSOR_MODULE),
        "source_git_blob": PRECURSOR_PRODUCER_SOURCE_BLOBS[PRECURSOR_MODULE],
        "source_checkpoint_path":
            STRUCTURE_PACKET + "/ZeroGapSevenEightGrowthPredecessorStructure.lean.txt",
        "imports": [OBSTRUCTION_MODULE], "endpoints": STRUCTURE_AUDITS}],
        "Original Precursor complete target metadata differs")
    require(payload[original_manifest["targets"][0]["source_checkpoint_path"]] == source,
            "Original Precursor checkpoint source differs")
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original Precursor registry")
    require(list(registry) == [STRUCTURE_PROJECT], "Original Precursor registry owner differs")
    entry = registry[STRUCTURE_PROJECT]
    require(entry["roots"] == entry["modules"] == PRECURSOR_PRODUCER_MODULES
            and entry["endpoints"] == STRUCTURE_AUDITS
            and entry["endpoint_modules"] == {
                name: PRECURSOR_MODULE for name in STRUCTURE_AUDITS},
            "Original Precursor registry scope differs")
    return report, acceptance, intake, ledger


def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py PRECURSOR_DONOR RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    donor = donor_arg.resolve(strict=True)
    require(donor.is_dir(), "Extracted original accepted Precursor artifact required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == PREFIX_PACKET, "Wrong growth-prefix packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-seven-eight-growth-prefix-structure-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_precursor_producer_pins()
        require_prefix_target_pins()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "Growth-prefix manifest")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        require(manifest["restorer_source_git_blob"] == git_blob(Path(__file__).read_bytes()),
                "Candidate restorer identity differs")
        require(manifest["registry_key"] == PREFIX_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + PREFIX_PROJECT + ".json"
                and manifest["workflow_path"] == PREFIX_WORKFLOW
                and manifest["accepted_dependencies"] == PREFIX_ACCEPTED_KEYS
                and manifest["dependency_donors"] == {
                    module: "precursor" for module in PREFIX_ACCEPTED_MODULES}
                and manifest["donors"] == [precursor_producer_metadata()]
                and manifest["provenance_only_modules"] == PREFIX_PROVENANCE_ONLY_MODULES
                and manifest["endpoints"] == PREFIX_AUDITS,
                "Candidate scope or original successful producer metadata differs")
        for name, expected in (
                ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
                ("expected_audited_endpoints", 2), ("expected_imported_project_modules", 4)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        targets = manifest["targets"]
        require(isinstance(targets, list) and len(targets) == 1,
                "Exactly one fresh growth-prefix target is required")
        target = targets[0]
        require(target == {
            "module": PREFIX_MODULE,
            "source_path": source_path(PREFIX_MODULE),
            "source_git_blob": PREFIX_BLOBS[PREFIX_MODULE],
            "source_checkpoint_path":
                PREFIX_PACKET + "/ZeroGapSevenEightGrowthPrefixStructure.lean.txt",
            "imports": [PRECURSOR_MODULE], "endpoints": PREFIX_AUDITS,
        }, "Target source, import or endpoint metadata differs")
        state["target_modules"] = list(PREFIX_MODULES)
        state["requested_new_audits"] = list(PREFIX_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = manifest["base_commit"]

        payload, binding, obstruction, obstruction_binding, control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
            read_precursor_packet(donor))
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from an original canonical control: " + name)
            if name in CONTROL_PINS:
                require(sha(payload[name]) == CONTROL_PINS[name],
                        "Canonical control pin differs: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain differs")
        spec = importlib.util.spec_from_file_location(
            "serotine90_predecessor_pinned_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned parser unavailable")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        report, acceptance, producer_intake, original_ledger = validate_precursor_producer(
            payload, obstruction, control, growth, neighbour, parser)

        protected = {name: payload[name] for name in CONTROLS}
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        imports_of_imports = {
            FOUNDATION: ["Std"], CONTROL_MODULE: [FOUNDATION],
            OBSTRUCTION_MODULE: [CONTROL_MODULE], PRECURSOR_MODULE: [OBSTRUCTION_MODULE]}
        for module in PREFIX_ACCEPTED_MODULES:
            name = source_path(module)
            data = regular_bytes(root, name)
            require(data == payload[name]
                    and git_blob(data) == PREFIX_ACCEPTED_SOURCE_BLOBS[module]
                    and parser.imports(data.decode()) == imports_of_imports[module],
                    "Checkout differs from the exact accepted source closure: " + module)
            protected[name] = data
        source = regular_bytes(root, target["source_path"])
        require(git_blob(source) == PREFIX_BLOBS[PREFIX_MODULE]
                and parser.imports(source.decode()) == [PRECURSOR_MODULE],
                "Fresh growth prefix must directly import only accepted Precursor")
        audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                            source.decode(), re.MULTILINE)
        qualified = [name if name.startswith(PREFIX_MODULE + ".")
                     else PREFIX_MODULE + "." + name for name in audits]
        require(qualified == PREFIX_AUDITS, "Fresh source audit declaration differs")
        require(regular_bytes(root, target["source_checkpoint_path"]) == source,
                "Fresh growth-prefix source/checkpoint mismatch")
        protected[target["source_path"]] = source
        protected[target["source_checkpoint_path"]] = source
        registry_raw = regular_bytes(root, manifest["registry_path"])
        registry = parse_json(registry_raw, "Fresh growth-prefix registry")
        require(list(registry) == [PREFIX_PROJECT], "Unexpected registry owner")
        entry = registry[PREFIX_PROJECT]
        require(entry["roots"] == entry["modules"] == PREFIX_MODULES
                and entry["endpoints"] == PREFIX_AUDITS
                and entry["endpoint_modules"] == {name: PREFIX_MODULE for name in PREFIX_AUDITS},
                "Registry must contain exactly one fresh root and two endpoints")
        protected[manifest["registry_path"]] = registry_raw
        protected[PREFIX_WORKFLOW] = regular_bytes(root, PREFIX_WORKFLOW)
        require(manifest["ownership_file_blobs"] == PREFIX_OWNER_PINS
                and set(manifest["ownership_files"]) == set(PREFIX_OWNER_PINS),
                "Original ownership pin coverage differs")
        for name, blob in PREFIX_OWNER_PINS.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original ownership file changed: " + name)
            protected[name] = data

        target_products = build_paths(PREFIX_MODULE)
        require(len(target_products) == 7 and len(set(target_products)) == 7,
                "Fresh target product coverage differs")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target output exists: " + name)
        require(PREFIX_MODULE not in original_ledger, "Fresh key exists in original ledger")
        if safe_path(root, LEDGER).exists():
            current_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting ledger")
            require(PREFIX_MODULE not in current_ledger, "Fresh target already has a live key")
        install = {name: payload[name] for module in PREFIX_ACCEPTED_MODULES
                   for name in build_paths(module)}
        require(len(install) == 28, "Only the four accepted modules and their28 products may be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 29, "Exactly28 products plus one genuine ledger required")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting installation destination: " + name)
        agents, absent_agents = agent_snapshots(
            root, list(protected) + list(install) + target_products)
        protected.update(agents)
        state["accepted_module_keys"] = dict(PREFIX_ACCEPTED_KEYS)
        state["dependency_donors"] = {
            module: "precursor" for module in PREFIX_ACCEPTED_MODULES}
        state["acceptance_authorities"] = {
            FOUNDATION: PRECURSOR_OBSTRUCTION_PREFIX + OBSTRUCTION_CONTROL_PREFIX + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
            CONTROL_MODULE: PRECURSOR_OBSTRUCTION_PREFIX + OBSTRUCTION_CONTROL_PREFIX + CONTROL_PRODUCER_REPORT,
            OBSTRUCTION_MODULE: PRECURSOR_OBSTRUCTION_PREFIX + OBSTRUCTION_PRODUCER_REPORT,
            PRECURSOR_MODULE: PRECURSOR_PRODUCER_REPORT,
        }
        state["producer"] = {
            **precursor_producer_metadata(),
            "validated_fresh_modules": list(PRECURSOR_PRODUCER_MODULES),
            "validated_fresh_keys": dict(PRECURSOR_PRODUCER_KEYS),
            "validated_audited_endpoints": list(PRECURSOR_PRODUCER_ENDPOINTS),
            "official_acceptance": True,
        }
        state["original_obstruction_producer"] = producer_intake["producer"]
        state["original_control_producer"] = producer_intake["original_control_producer"]
        state["original_growth_producer"] = producer_intake["original_growth_producer"]
        state["original_neighbour_producer"] = producer_intake["original_neighbour_producer"]
        state["original_early_acceptance_authorities"] = (
            producer_intake["original_early_acceptance_authorities"])
        state["original_foundation_authority"] = producer_intake["original_foundation_authority"]
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["original_bindings"] = {
            "precursor": record(payload["artifact-bindings.json"]),
            "obstruction": record(obstruction["artifact-bindings.json"]),
            "control": record(control["artifact-bindings.json"]),
            "growth": record(growth["artifact-bindings.json"]),
            "neighbour": record(neighbour["artifact-bindings.json"]),
        }
        state["dependency_original_files"] = {
            module: {name: prefix_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in PREFIX_ACCEPTED_MODULES
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "precursor", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(PREFIX_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "The original accepted Precursor artifact ID/run/name and ZIP digest are pinned. "
            "This directory reader authenticates its original binding and every bound file, "
            "including the complete retained GrowthObstruction/Control/Growth/Neighbour/Foundation authority chain. "
            "It does not claim to rehash an unavailable ZIP.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Installed original bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Intake created an instruction file: " + name)
        require(parse_json(regular_bytes(root, LEDGER), "Preserved original ledger") == original_ledger,
                "Original Precursor partial ledger changed")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in PREFIX_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 28,
                "Original four-module fingerprint coverage differs")
        state["status"] = PREFIX_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": PREFIX_SUCCESS, "receipt": str(receipt),
            "target_modules": PREFIX_MODULES, "accepted_dependency_modules": 4,
            "installed_build_products": 28, "installed_original_files": 29,
            "live_ledger_donor": "precursor",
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
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
