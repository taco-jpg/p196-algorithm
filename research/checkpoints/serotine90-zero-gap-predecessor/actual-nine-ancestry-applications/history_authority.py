#!/usr/bin/env python3
"""Restore seven original Foundation products and the genuine Control83 ledger.

Two independent odd/even ancestry exclusions share the accepted Foundation input.
The complete original Control/Growth/Neighbour/Foundation authority is retained.
The Odd source is fixed; the Even source and candidate base remain guarded.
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

PREDECESSOR_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor"
PREDECESSOR_MODULES = [PREDECESSOR_MODULE]
PREDECESSOR_BLOBS = {PREDECESSOR_MODULE: "f406d3189883c30c1caf71ea2e3b80e8d7a7722e"}
PREDECESSOR_IMPORTS = {PREDECESSOR_MODULE: [CONTROL_MODULE]}
PREDECESSOR_ENDPOINTS = {PREDECESSOR_MODULE: ["P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryPredecessor.even_boundary_control_has_nongrowth_predecessor"]}
PREDECESSOR_AUDITS = PREDECESSOR_ENDPOINTS[PREDECESSOR_MODULE]
PREDECESSOR_ACCEPTED_MODULES = [FOUNDATION, CONTROL_MODULE]
PREDECESSOR_ACCEPTED_KEYS = {FOUNDATION: FOUNDATION_KEY, **CONTROL_PRODUCER_KEYS}
PREDECESSOR_ACCEPTED_SOURCE_BLOBS = {
    FOUNDATION: FOUNDATION_SOURCE_BLOB, **CONTROL_PRODUCER_SOURCE_BLOBS}
PREDECESSOR_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-predecessor"
PREDECESSOR_RUNTIME = "serotine90-seven-eight-even-boundary-predecessor"
PREDECESSOR_PROJECT = "Actual196ZeroGapSevenEightEvenBoundaryPredecessor"
PREDECESSOR_WORKFLOW = ".github/workflows/research-serotine90-seven-eight-even-boundary-predecessor.yml"
PREDECESSOR_SUCCESS = "EXACT_ACCEPTED_F8_EVEN_BOUNDARY_PREDECESSOR_IMPORTS_READY"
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
                PREDECESSOR_MODULE: [PREDECESSOR_MODULE
                    + ".even_boundary_control_has_nongrowth_predecessor"]}
            and PREDECESSOR_AUDITS == PREDECESSOR_ENDPOINTS[PREDECESSOR_MODULE],
            "Predecessor scope must be two imports, one new module, one audit")
    require(set(PREDECESSOR_BLOBS) == {PREDECESSOR_MODULE}
            and PREDECESSOR_BLOBS[PREDECESSOR_MODULE]
                == "f406d3189883c30c1caf71ea2e3b80e8d7a7722e",
            "Reviewed predecessor source identity differs")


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

# Current selected packet: two fresh roots over the single original Foundation.
# The historical producer configuration and all readers above remain unchanged.
ODD_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion"
EVEN_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion"
ODD_EVEN_MODULES = [ODD_MODULE, EVEN_MODULE]
ODD_EVEN_BLOBS = {
    ODD_MODULE: "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
    EVEN_MODULE: "25fafd5194feab2ba6af379010c430c5c16188fd",
}
ODD_EVEN_IMPORTS = {
    ODD_MODULE: [FOUNDATION],
    EVEN_MODULE: [FOUNDATION],
}
ODD_EVEN_ENDPOINTS = {
    ODD_MODULE: [ODD_MODULE + ".ten_ten_eighteen_zero_or_nine_has_no_four_predecessors"],
    EVEN_MODULE: [EVEN_MODULE + ".ten_one_nine_zero_has_no_seven_predecessors"],
}
ODD_EVEN_AUDIT_COUNT = 2
ODD_EVEN_AUDITS = (
    [name for module in ODD_EVEN_MODULES for name in ODD_EVEN_ENDPOINTS[module]]
    if all(isinstance(ODD_EVEN_ENDPOINTS[module], list)
           for module in ODD_EVEN_MODULES) else None)
ODD_EVEN_ACCEPTED_MODULES = [FOUNDATION]
ODD_EVEN_ACCEPTED_KEYS = {FOUNDATION: FOUNDATION_KEY}
ODD_EVEN_ACCEPTED_SOURCE_BLOBS = {FOUNDATION: FOUNDATION_SOURCE_BLOB}
ODD_EVEN_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions"
ODD_EVEN_RUNTIME = "serotine90-odd-even-ancestry-exclusions"
ODD_EVEN_PROJECT = "Actual196ZeroGapOddEvenAncestryExclusions"
ODD_EVEN_WORKFLOW = ".github/workflows/research-serotine90-odd-even-ancestry-exclusions.yml"
ODD_EVEN_SUCCESS = "EXACT_ACCEPTED_ODD_EVEN_ANCESTRY_EXCLUSIONS_IMPORT_READY"
ODD_EVEN_OWNER_PINS = dict(OWNER_PINS)
ODD_EVEN_PROVENANCE_ONLY_MODULES = [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES]


def require_odd_even_target_pins():
    require(ODD_EVEN_MODULES == [ODD_MODULE, EVEN_MODULE]
            and ODD_EVEN_ACCEPTED_MODULES == [FOUNDATION]
            and ODD_EVEN_ACCEPTED_KEYS == {FOUNDATION: FOUNDATION_KEY}
            and ODD_EVEN_ACCEPTED_SOURCE_BLOBS == {FOUNDATION: FOUNDATION_SOURCE_BLOB}
            and ODD_EVEN_IMPORTS == {
                ODD_MODULE: [FOUNDATION], EVEN_MODULE: [FOUNDATION]}
            and ODD_EVEN_OWNER_PINS == OWNER_PINS and len(ODD_EVEN_OWNER_PINS) == 1
            and ODD_EVEN_PROVENANCE_ONLY_MODULES
                == [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES],
            "Odd/even ancestry scope must be two fresh roots and one accepted Foundation")
    require(set(ODD_EVEN_BLOBS) == set(ODD_EVEN_MODULES),
            "Fresh source pin coverage differs")
    for module, blob in ODD_EVEN_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved reviewed fresh source pin: " + module)
    require(ODD_EVEN_ENDPOINTS == {
        ODD_MODULE: [ODD_MODULE + ".ten_ten_eighteen_zero_or_nine_has_no_four_predecessors"],
        EVEN_MODULE: [EVEN_MODULE + ".ten_one_nine_zero_has_no_seven_predecessors"],
    }, "Different reviewed odd/even ancestry audit ordering")
    require(ODD_EVEN_AUDIT_COUNT == 2
            and isinstance(ODD_EVEN_AUDITS, list)
            and ODD_EVEN_AUDITS == [
                name for module in ODD_EVEN_MODULES
                for name in ODD_EVEN_ENDPOINTS[module]]
            and len(ODD_EVEN_AUDITS) == len(set(ODD_EVEN_AUDITS)) == 2,
            "Exactly two reviewed fresh audits are required")


def odd_even_input_path(module, relative):
    require(module == FOUNDATION
            and relative in [source_path(FOUNDATION), *build_paths(FOUNDATION)],
            "Only the original Foundation source and seven products may be selected")
    return relative



# Current gate: two new roots; six original inputs from three genuine producers.
# Future Odd/Even success identities remain unresolved and must fail closed.
TWELVE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion"

TWELVE_RUNTIME = "serotine90-eighteen-zero-nine-nine-ancestry-exclusion"

TWELVE_PROJECT = "Actual196ZeroGapEighteenZeroNineNineAncestryExclusion"

TWELVE_WORKFLOW = ".github/workflows/research-serotine90-eighteen-zero-nine-nine-ancestry-exclusion.yml"

TWELVE_SUCCESS = "EXACT_ACCEPTED_TWELVE_EDGE_CLASSIFIER_EXCLUSION_IMPORT_READY"

TWELVE_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
]

TWELVE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "76ea90f39386625e12bb06852308315df4fed6c1",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99",
}

TWELVE_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
    ],
}

TWELVE_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases.five_predecessors_of_eighteen_zero_nine_nine_cases",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion.eighteen_zero_nine_nine_has_no_twelve_predecessors",
    ],
}

TWELVE_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases.five_predecessors_of_eighteen_zero_nine_nine_cases",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion.eighteen_zero_nine_nine_has_no_twelve_predecessors",
]

TWELVE_ACCEPTED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
]

TWELVE_ACCEPTED_KEYS = {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
}

TWELVE_ACCEPTED_SOURCE_BLOBS = {
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "be2c8f0ab9e5c1969882fe4f3014ea721692a2b1",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "25fafd5194feab2ba6af379010c430c5c16188fd",
}

TWELVE_ACCEPTED_IMPORTS = {
    "P196.Foundations.LychrelDigitSums": [
        "Std",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
}

TWELVE_MODULE_DONORS = {
    "P196.Foundations.LychrelDigitSums": "entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "ten",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "odd_even",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "odd_even",
}

TWELVE_OWNER_PINS = {
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
    "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "c824bdc87528b85216fa2a11e5f6d2e975b07974",
    "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "935f5d333a6d3e6301619ff02b2f913916dbea08",
    "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "0200d403a4ec4da59829fe121df1ebe79f0df1f2",
}

TWELVE_PROVENANCE_ONLY_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "P196.Foundations.IncomingCarry",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
]

TWELVE_ABSENT_IMPORTS = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
]

TWELVE_PRODUCER_TAGS = [
    "entry",
    "ten",
    "odd_even",
]

TWELVE_CONTROL_PREFIX = "original/control/"

TWELVE_LIVE_LEDGER_TAG = "entry"

TWELVE_PRODUCERS = {
    "entry": {
        "metadata": {
            "tag": "entry",
            "id": 17840670710,
            "run_id": 51764129055,
            "run_attempt": 1,
            "name": "serotine90-predecessor-entry-parity-evidence-51764129055-1",
            "source_commit": "683b616a1d3166c87ac34bfbdb1424f6d38560de",
            "base_commit": "a19ea7ecb630d8ef81a3d4fdd1ce1b92df365b94",
            "zip_bytes": 63084002,
            "sha256": "77786fcee5a088b0a64cadf5c7cec62f76121148889c0dc012bfacaba478c35b",
            "binding_count": 654,
            "binding_pin": {
                "bytes": 160753,
                "sha256": "1c91a92e8a79aa2dac1dbdb76b3b553e91db2fadd653e372c4cea319032abecf",
            },
            "report_pin": {
                "bytes": 815299,
                "sha256": "127b2f2d35553e8604e7e9f9b8aff7d916071cfbcdcf16458d5e4312336c5d42",
            },
            "acceptance_pin": {
                "bytes": 19114,
                "sha256": "5b77efd453910f3734575d7ac0ac061352c39d3fc103da3a9b356ca6a7ce66e9",
            },
            "ledger_pin": {
                "bytes": 3563,
                "sha256": "213194440feeb4d32b8bc8f8c0d2e42b5c0aaf99927598aacef9d9e2c243112e",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
                "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": "9afc88b0d3d0cfcb1ecdd254e5018a51147716e0",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
                "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": "90a2798984cc2b742ce3f76a76fd72b02e672763ac4a841a7a82bbbd112eff86",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
            },
            "expected_fresh_modules": 3,
            "expected_fresh_replays": 3,
            "expected_audited_endpoints": 8,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": "9afc88b0d3d0cfcb1ecdd254e5018a51147716e0",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": "90a2798984cc2b742ce3f76a76fd72b02e672763ac4a841a7a82bbbd112eff86",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor.nine_zero_four_predecessor_entry",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity.six_window_nongrowth_predecessor_carry_parity",
                "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity.physical_six_predecessor_port_parity",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.eighteen_zero_nine_predecessor_entry",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.four_ten_one_predecessor_entry",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.two_five_zero_predecessor_entry",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.four_predecessors_of_eighteen_zero_nine_are_nongrowth",
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.eighteen_zero_nine_predecessor_not_low",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor.nine_zero_four_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity.six_window_nongrowth_predecessor_carry_parity",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity.physical_six_predecessor_port_parity",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.eighteen_zero_nine_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.four_ten_one_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.two_five_zero_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.four_predecessors_of_eighteen_zero_nine_are_nongrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.eighteen_zero_nine_predecessor_not_low",
        ],
        "project": "Actual196ZeroGapPredecessorEntryParity",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity",
        "runtime": "serotine90-predecessor-entry-parity",
        "workflow": ".github/workflows/research-serotine90-predecessor-entry-parity.yml",
        "report": "serotine90-predecessor-entry-parity-verification.json",
        "acceptance": "serotine90-predecessor-entry-parity-acceptance.json",
        "intake": "serotine90-predecessor-entry-parity-intake.json",
        "log": "serotine90-predecessor-entry-parity-verification.log",
        "success": "EXACT_ACCEPTED_PREDECESSOR_ENTRY_PARITY_IMPORT_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/restore_inputs.py": "8de3e98120b8cd3dc7e854ab7bb6a07622ef7855",
            "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/candidate-inputs.json": "129f9d38323120b2588d5ff26dcc3a19c2db4ab5",
            "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/preflight.py": "3b9d85f878ae172d295dcd678866625e5f01adb6",
            "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/check_result.py": "dff3d21e511db200684ca29347d580b31e73d92d",
            "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/collect_evidence.py": "7b12823c2934882d5da7206dca9468605bd50ba7",
            ".github/workflows/research-serotine90-predecessor-entry-parity.yml": "a382595f78b2b900ba32193f69476ddf7170dd98",
            "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "c824bdc87528b85216fa2a11e5f6d2e975b07974",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/ZeroGapNineZeroFourPredecessor.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity": "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/ZeroGapSixPredecessorParity.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "research/checkpoints/serotine90-zero-gap-predecessor/predecessor-entry-parity/ZeroGapSmallPrefixDescent.lean.txt",
        },
    },
    "ten": {
        "metadata": {
            "tag": "ten",
            "id": 17840738653,
            "run_id": 51767170812,
            "run_attempt": 1,
            "name": "serotine90-ten-one-eighteen-exclusion-evidence-51767170812-1",
            "source_commit": "6a50209b7ae1c8e4430db9e18ef3bd628fe0ad24",
            "base_commit": "526989f8ae5c0949523991138855843026bb1e71",
            "zip_bytes": 62540860,
            "sha256": "b697a947deccb087e2279f70a38d0b5f638474afccec9702a17b31cf9cb236f2",
            "binding_count": 637,
            "binding_pin": {
                "bytes": 157041,
                "sha256": "3fb004dada744c7aac6d8bebb997aa6a9027dd6a4f84aae587857725ee79293d",
            },
            "report_pin": {
                "bytes": 812911,
                "sha256": "e142d861106386ce13f06ee6ba42dee69a6f6e20e7b9f94c9d22da161e54d8d7",
            },
            "acceptance_pin": {
                "bytes": 13753,
                "sha256": "ccd78714bd0148bd896f0932219135cd327e89eda410843a4fcdeb68a0b5a632",
            },
            "ledger_pin": {
                "bytes": 3301,
                "sha256": "1fe5d989e6942f8c2c91cecf0d05980231afe27f6fb0381197464abd217d6ed6",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "be2c8f0ab9e5c1969882fe4f3014ea721692a2b1",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 1,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "be2c8f0ab9e5c1969882fe4f3014ea721692a2b1",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion.ten_one_eighteen_not_next_columns",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion.ten_one_eighteen_not_next_columns",
        ],
        "project": "Actual196ZeroGapTenOneEighteenExclusion",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion",
        "runtime": "serotine90-ten-one-eighteen-exclusion",
        "workflow": ".github/workflows/research-serotine90-ten-one-eighteen-exclusion.yml",
        "report": "serotine90-ten-one-eighteen-exclusion-verification.json",
        "acceptance": "serotine90-ten-one-eighteen-exclusion-acceptance.json",
        "intake": "serotine90-ten-one-eighteen-exclusion-intake.json",
        "log": "serotine90-ten-one-eighteen-exclusion-verification.log",
        "success": "EXACT_ACCEPTED_TEN_ONE_EIGHTEEN_EXCLUSION_IMPORT_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/restore_inputs.py": "447b5267a611c77a409b6a440146ae1ff327faf2",
            "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/candidate-inputs.json": "79fb090375be89ef14e013bc4a86e0731724dc51",
            "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/preflight.py": "7ab8e5e5f425cabd5d1846bbcf610085b3b8e387",
            "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/check_result.py": "79f51655d7e810a22e647624819942a182b5cf93",
            "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/collect_evidence.py": "a12899f2e8ae9e20a109522e333615150721e672",
            ".github/workflows/research-serotine90-ten-one-eighteen-exclusion.yml": "cac5523262564aa0354d30283c59c37639187134",
            "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "935f5d333a6d3e6301619ff02b2f913916dbea08",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/ten-one-eighteen-exclusion/ZeroGapTenOneEighteenExclusion.lean.txt",
        },
    },
    "odd_even": {
        "metadata": {
            "tag": "odd_even",
            "id": 17848181748,
            "run_id": 51784575344,
            "run_attempt": 1,
            "name": "serotine90-odd-even-ancestry-exclusions-evidence-51784575344-1",
            "source_commit": "bb5fbb1c735efb3955941b99a5e91d6aee6278f9",
            "base_commit": "86acad3e7f4a7846d32541b184962e10e0e985e3",
            "zip_bytes": 67048163,
            "sha256": "95236ed98662e48609a389294b253c3c06ac2e0cdb1960f952311efab3043959",
            "binding_count": 755,
            "binding_pin": {
                "bytes": 184960,
                "sha256": "49e5e2d72621a4178d41cd425a8355f06284b1596733500de7d050553be2b90d",
            },
            "report_pin": {
                "bytes": 814276,
                "sha256": "a2b03bb5371e09303f8fddb32ef62dcc0983f97acf73dc473a5ab007d6f86dff",
            },
            "acceptance_pin": {
                "bytes": 16004,
                "sha256": "dfa51d2cce79f513a7e35371f5fc8122d1da3eb46055a9ff345c4500b805aa87",
            },
            "ledger_pin": {
                "bytes": 3448,
                "sha256": "b906a8c06039b69a1b17df410eca8240215c29b6741e1bb590ee5022425b2a35",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "25fafd5194feab2ba6af379010c430c5c16188fd",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
            },
            "expected_fresh_modules": 2,
            "expected_fresh_replays": 2,
            "expected_audited_endpoints": 2,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "25fafd5194feab2ba6af379010c430c5c16188fd",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion.ten_ten_eighteen_zero_or_nine_has_no_four_predecessors",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion.ten_one_nine_zero_has_no_seven_predecessors",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion.ten_ten_eighteen_zero_or_nine_has_no_four_predecessors",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion.ten_one_nine_zero_has_no_seven_predecessors",
        ],
        "project": "Actual196ZeroGapOddEvenAncestryExclusions",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions",
        "runtime": "serotine90-odd-even-ancestry-exclusions",
        "workflow": ".github/workflows/research-serotine90-odd-even-ancestry-exclusions.yml",
        "report": "serotine90-odd-even-ancestry-exclusions-verification.json",
        "acceptance": "serotine90-odd-even-ancestry-exclusions-acceptance.json",
        "intake": "serotine90-odd-even-ancestry-exclusions-intake.json",
        "log": "serotine90-odd-even-ancestry-exclusions-verification.log",
        "success": "EXACT_ACCEPTED_ODD_EVEN_ANCESTRY_EXCLUSIONS_IMPORT_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/restore_inputs.py": "e3dd2a61fff49b34999d94af55e2f2cfa9e059f9",
            "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/candidate-inputs.json": "a76ee8a5c83bc8ebc7567f32b4895019bcdbef4d",
            "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/preflight.py": "c1bbe9a8c872cdae77991d22145e00f0ebb5f3e7",
            "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/check_result.py": "f746453b00096b0980439680319820f354128ffd",
            "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/collect_evidence.py": "b7b6ee56a91de74b2d03e59e01772279ba6db6ec",
            ".github/workflows/research-serotine90-odd-even-ancestry-exclusions.yml": "f77185a8489e73363f3bdc10ee8fa4389228895b",
            "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "0200d403a4ec4da59829fe121df1ebe79f0df1f2",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/ZeroGapTenTenEighteenAncestryExclusion.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions/ZeroGapTenOneNineAncestryExclusion.lean.txt",
        },
    },
}


def twelve_donor_metadata(tag):
    require(tag in TWELVE_PRODUCER_TAGS, "Unknown original producer tag")
    return dict(TWELVE_PRODUCERS[tag]["metadata"])


def twelve_producer_receipt(tag):
    spec = TWELVE_PRODUCERS[tag]
    return {
        **twelve_donor_metadata(tag),
        "validated_fresh_modules": list(spec["modules"]),
        "validated_fresh_keys": dict(spec["keys"]),
        "validated_audited_endpoints": list(spec["audits"]),
        "official_acceptance": True,
    }


def require_twelve_producer_pins():
    require_control_producer_acceptance_pins()
    require(TWELVE_PRODUCER_TAGS == ["entry", "ten", "odd_even"]
            and set(TWELVE_PRODUCERS) == set(TWELVE_PRODUCER_TAGS)
            and TWELVE_LIVE_LEDGER_TAG == "entry",
            "Exactly the original Entry, Ten and successful Odd/Even producers are required")
    scopes = {"entry": (3, 8), "ten": (1, 1), "odd_even": (2, 2)}
    for tag in TWELVE_PRODUCER_TAGS:
        spec = TWELVE_PRODUCERS[tag]
        metadata = twelve_donor_metadata(tag)
        fresh_count, audit_count = scopes[tag]
        require(metadata["tag"] == tag
                and metadata["expected_fresh_modules"]
                    == metadata["expected_fresh_replays"] == len(spec["modules"]) == fresh_count
                and metadata["expected_audited_endpoints"] == len(spec["audits"]) == audit_count
                and len(set(spec["modules"])) == fresh_count
                and len(set(spec["audits"])) == audit_count
                and set(spec["modules"]) == set(spec["blobs"]) == set(spec["keys"])
                == set(spec["imports"]) == set(spec["endpoints"])
                == set(spec["source_checkpoints"])
                and spec["audits"] == [
                    name for module in spec["modules"] for name in spec["endpoints"][module]]
                and spec["blobs"] == metadata["source_git_blobs"]
                and spec["keys"] == metadata["accepted_replay_keys"],
                "Original producer module/audit/key coverage differs: " + tag)
        for field in ("source_commit", "base_commit"):
            require(isinstance(metadata[field], str)
                    and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                    "Unresolved actual producer commit: " + tag + "/" + field)
        for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
            require(type(metadata[field]) is int and metadata[field] > 0,
                    "Unresolved actual producer identity: " + tag + "/" + field)
        require(metadata["name"] ==
                f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}",
                "Unresolved or inconsistent actual producer artifact name: " + tag)
        require(isinstance(metadata["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
                "Unresolved actual producer ZIP identity: " + tag)
        for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
            pin = metadata[field]
            require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                    and type(pin["bytes"]) is int and pin["bytes"] > 0
                    and isinstance(pin["sha256"], str)
                    and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                    "Unresolved original raw receipt: " + tag + "/" + field)
        for module in spec["modules"]:
            require(isinstance(spec["blobs"][module], str)
                    and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module]) is not None
                    and isinstance(spec["keys"][module], str)
                    and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None,
                    "Unresolved actual producer source/replay key: " + module)
            require(spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                    "Original producer source-checkpoint path differs: " + module)
        expected_fixed = {
            spec["packet"] + "/" + name for name in
            ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
             "check_result.py", "collect_evidence.py")}
        expected_fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
        require(set(spec["fixed_files"]) == expected_fixed and len(expected_fixed) == 7,
                "Original producer wrapper coverage differs: " + tag)
        for name, blob in spec["fixed_files"].items():
            require(isinstance(blob, str)
                    and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                    "Unresolved original accepted producer wrapper: " + tag + "/" + name)
    expected_keys = {FOUNDATION: FOUNDATION_KEY}
    expected_sources = {FOUNDATION: FOUNDATION_SOURCE_BLOB}
    for module in TWELVE_ACCEPTED_MODULES:
        if module == FOUNDATION:
            continue
        spec = TWELVE_PRODUCERS[TWELVE_MODULE_DONORS[module]]
        expected_keys[module] = spec["keys"][module]
        expected_sources[module] = spec["blobs"][module]
    require(len(TWELVE_ACCEPTED_MODULES) == len(set(TWELVE_ACCEPTED_MODULES)) == 6
            and set(TWELVE_MODULE_DONORS) == set(TWELVE_ACCEPTED_MODULES)
            and TWELVE_ACCEPTED_KEYS == expected_keys
            and TWELVE_ACCEPTED_SOURCE_BLOBS == expected_sources
            and [TWELVE_MODULE_DONORS[m] for m in TWELVE_ACCEPTED_MODULES]
                == ["entry", "entry", "entry", "ten", "odd_even", "odd_even"],
            "Exactly the original six-module,3/1/2 donor split is required")
    expected_owners = dict(OWNER_PINS)
    for tag in TWELVE_PRODUCER_TAGS:
        spec = TWELVE_PRODUCERS[tag]
        name = "lean/registry.d/" + spec["project"] + ".json"
        expected_owners[name] = spec["fixed_files"][name]
    require(TWELVE_OWNER_PINS == expected_owners and len(expected_owners) == 4,
            "Original owner registry identities differ")


def require_twelve_target_pins():
    require(len(TWELVE_MODULES) == len(set(TWELVE_MODULES)) == 2
            and set(TWELVE_BLOBS) == set(TWELVE_MODULES)
            and set(TWELVE_IMPORTS) == set(TWELVE_MODULES)
            and set(TWELVE_ENDPOINTS) == set(TWELVE_MODULES)
            and TWELVE_AUDITS == [
                name for module in TWELVE_MODULES for name in TWELVE_ENDPOINTS[module]]
            and all(len(TWELVE_ENDPOINTS[module]) == 1 for module in TWELVE_MODULES)
            and len(TWELVE_AUDITS) == len(set(TWELVE_AUDITS)) == 2,
            "Exactly the classifier and12-edge roots with one audit each are required")
    for module, blob in TWELVE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved reviewed fresh source: " + module)
    require(TWELVE_IMPORTS[TWELVE_MODULES[0]] == [TWELVE_ACCEPTED_MODULES[2]]
            and TWELVE_IMPORTS[TWELVE_MODULES[1]]
                == [TWELVE_MODULES[0], *TWELVE_ACCEPTED_MODULES[3:]]
            and TWELVE_AUDITS == [
                TWELVE_MODULES[0] + ".five_predecessors_of_eighteen_zero_nine_nine_cases",
                TWELVE_MODULES[1] + ".eighteen_zero_nine_nine_has_no_twelve_predecessors"],
            "Fresh direct imports or audit order differ")
    require(TWELVE_ABSENT_IMPORTS == [FOUNDATION, *TWELVE_ACCEPTED_MODULES[3:]]
            and set(TWELVE_ACCEPTED_IMPORTS) == set(TWELVE_ACCEPTED_MODULES)
            and set(TWELVE_PROVENANCE_ONLY_MODULES).isdisjoint(TWELVE_ACCEPTED_MODULES)
            and set(TWELVE_MODULES).isdisjoint(TWELVE_ACCEPTED_MODULES),
            "Accepted/provenance/fresh scopes overlap or differ")
    seen = set()
    todo = list(TWELVE_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in TWELVE_IMPORTS:
            imports = TWELVE_IMPORTS[module]
        else:
            require(module in TWELVE_ACCEPTED_IMPORTS, "Unexpected project dependency: " + module)
            imports = TWELVE_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(TWELVE_MODULES) | set(TWELVE_ACCEPTED_MODULES),
            "Exact two-fresh/six-original import closure differs")


def twelve_input_path(module, relative):
    require(module in TWELVE_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only a selected original source or seven-product member may be mapped")
    return relative


def twelve_producer_history(intake):
    return {
        "original_control_producer": intake["producer"],
        "original_growth_producer": intake["original_growth_producer"],
        "original_neighbour_producer": intake["original_neighbour_producer"],
        "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
        "original_foundation_authority": intake["original_foundation_authority"],
        "original_bindings": intake["original_bindings"],
        "original_live_ledger": intake["live_ledger"],
    }


def read_twelve_producer_packet(directory, tag):
    require_twelve_producer_pins()
    spec = TWELVE_PRODUCERS[tag]
    metadata = twelve_donor_metadata(tag)
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original producer binding: " + tag)
    binding = parse_json(raw_binding, "Original producer binding: " + tag)
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Incomplete or wrong original successful producer packet: " + tag)
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential original binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original producer file: " + tag + "/" + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"), (spec["acceptance"], "acceptance_pin"),
                        (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original raw receipt: " + tag + "/" + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob,
                "Original successful producer wrapper differs: " + tag + "/" + name)
    control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
        read_control_producer_packet(safe_path(directory, TWELVE_CONTROL_PREFIX)))
    for name, data in control.items():
        physical = TWELVE_CONTROL_PREFIX + name
        require(physical in payload and payload[physical] == data,
                "Outer binding lost exact original Control authority: " + tag + "/" + physical)
    return {
        "payload": payload, "binding": binding,
        "control": control, "control_binding": control_binding,
        "growth": growth, "growth_binding": growth_binding,
        "neighbour": neighbour, "neighbour_binding": neighbour_binding,
    }


def validate_twelve_producer(bundle, tag, parser):
    spec = TWELVE_PRODUCERS[tag]
    metadata = twelve_donor_metadata(tag)
    payload = bundle["payload"]
    control = bundle["control"]
    growth = bundle["growth"]
    neighbour = bundle["neighbour"]
    control_report, control_acceptance, control_intake, control_ledger = (
        validate_control_producer(control, growth, neighbour, parser))
    for name in [*CONTROLS, source_path(FOUNDATION), *build_paths(FOUNDATION), *OWNER_PINS]:
        require(payload[name] == control[name],
                "Producer changed an original Foundation/canonical input: " + tag + "/" + name)
    report = parse_json(payload[spec["report"]], "Original successful canonical report: " + tag)
    validate_report(report, metadata["source_commit"])
    count = len(spec["modules"])
    audit_count = len(spec["audits"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == count
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original producer canonical scope differs: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == count
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original producer first SAME-object replay scope differs: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original producer audit coverage differs: " + tag)
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original producer used a nonstandard axiom: " + tag)
    acceptance = parse_json(payload[spec["acceptance"]], "Original successful acceptance: " + tag)
    intake = parse_json(payload[spec["intake"]], "Original successful intake: " + tag)
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == spec["modules"]
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 7
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_control = {
        **control_producer_metadata(),
        "validated_fresh_modules": list(CONTROL_PRODUCER_MODULES),
        "validated_fresh_keys": dict(CONTROL_PRODUCER_KEYS),
        "validated_audited_endpoints": list(CONTROL_PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    expected_bindings = {
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = set(build_paths(FOUNDATION))
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES]
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == {FOUNDATION: FOUNDATION_KEY}
            and intake["dependency_donors"] == {FOUNDATION: "control"}
            and intake["producer"] == acceptance["original_control_producer"] == expected_control
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == control_intake["producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == control_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == control_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == control_intake["foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(control),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(control[name], identity, "Original consumed Control file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 8
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                FOUNDATION: {name: name
                             for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]}},
            "Original producer one-Foundation custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Foundation product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Foundation fingerprint byte identity: " + tag + "/" + name)
    check_record(control[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine Control ledger: " + tag)
    expected_live = {"donor": "control", "path": LEDGER,
                     **record(control[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in control_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False,
            "Original producer partial-ledger preservation differs: " + tag)
    source = payload[source_path(FOUNDATION)]
    require(git_blob(source) == FOUNDATION_SOURCE_BLOB
            and parser.imports(source.decode()) == ["Std"]
            and report["source_modules_sha256"][FOUNDATION] == sha(source)
            and replay_key(payload[object_stem(FOUNDATION) + ".olean"],
                           payload[object_stem(FOUNDATION) + ".trace"]) == FOUNDATION_KEY
            and acceptance["dependency_identities_unchanged"] == {FOUNDATION: {
                "source_sha256": sha(source), "accepted_key": FOUNDATION_KEY,
                "unchanged_file_count": 8}},
            "Original producer lost the accepted Foundation identity: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in control_ledger for module in spec["modules"])
            and ledger == {**control_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine Control ledger plus its fresh keys: " + tag)
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for module in spec["modules"] for name in build_paths(module)},
        "Original accepted fresh-product records differ: " + tag)
    for module in spec["modules"]:
        data = payload[source_path(module)]
        require(git_blob(data) == spec["blobs"][module]
                and parser.imports(data.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(data)
                and payload[spec["source_checkpoints"][module]] == data,
                "Original accepted source/import/checkpoint differs: " + module)
        names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                           data.decode(), re.MULTILINE)
        require([name if name.startswith(module + ".") else module + "." + name
                 for name in names] == spec["endpoints"][module],
                "Original source audit declaration differs: " + module)
        stem = object_stem(module)
        require(replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
                == spec["keys"][module] == ledger[module],
                "Original accepted SAME-object/trace key differs: " + module)
    original_manifest = parse_json(payload[spec["packet"] + "/candidate-inputs.json"],
                                   "Original successful manifest: " + tag)
    require(original_manifest["base_commit"] == metadata["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and original_manifest["registry_key"] == spec["project"]
            and original_manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and original_manifest["workflow_path"] == spec["workflow"]
            and original_manifest["endpoints"] == spec["audits"]
            and original_manifest["expected_fresh_modules"]
                == original_manifest["expected_fresh_replays"] == count
            and original_manifest["expected_audited_endpoints"] == audit_count
            and original_manifest["expected_imported_project_modules"] == 1
            and original_manifest["accepted_dependencies"] == {FOUNDATION: FOUNDATION_KEY}
            and original_manifest["dependency_donors"] == {FOUNDATION: "control"}
            and original_manifest["donors"] == [control_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance,
            "Original producer manifest authority/scope differs: " + tag)
    require(original_manifest["targets"] == [{
        "module": module, "source_path": source_path(module),
        "source_git_blob": spec["blobs"][module],
        "source_checkpoint_path": spec["source_checkpoints"][module],
        "imports": spec["imports"][module], "endpoints": spec["endpoints"][module],
    } for module in spec["modules"]], "Original complete target metadata differs: " + tag)
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original producer registry: " + tag)
    require(list(registry) == [spec["project"]], "Original registry owner differs: " + tag)
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == spec["modules"]
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                name: module for module in spec["modules"] for name in spec["endpoints"][module]},
            "Original producer registry scope differs: " + tag)
    return report, acceptance, intake, ledger




# Future successful Twelve producer; no acceptance identity is inferred from its candidate.
NUMERIC_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion"

NUMERIC_RUNTIME = "serotine90-eighteen-zero-nine-nine-numeric-exclusion"

NUMERIC_PROJECT = "Actual196ZeroGapEighteenZeroNineNineNumericExclusion"

NUMERIC_WORKFLOW = ".github/workflows/research-serotine90-eighteen-zero-nine-nine-numeric-exclusion.yml"

NUMERIC_SUCCESS = "EXACT_ACCEPTED_NUMERIC_TWELVE_IMPORTS_READY"

NUMERIC_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion"

NUMERIC_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion"
]

NUMERIC_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "6926d9a0a563d3d69a6952f218630cbed41a0456"
}

NUMERIC_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion"
    ]
}

NUMERIC_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.canonical_after_twelve_not_eighteen_zero_nine_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.actual196_after_fifty_not_eighteen_zero_nine_nine"
    ]
}

NUMERIC_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.canonical_after_twelve_not_eighteen_zero_nine_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.actual196_after_fifty_not_eighteen_zero_nine_nine"
]

NUMERIC_PRODUCER = {
    "metadata": {
        "tag": "twelve",
        "id": 17849817454,
        "run_id": 51788332817,
        "run_attempt": 1,
        "name": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-evidence-51788332817-1",
        "source_commit": "806cdcd4c5770146980718908c1d4a45ec636172",
        "base_commit": "a09f1ab9732597d8aefe1df0fd83e705f14cdb40",
        "zip_bytes": 202788965,
        "sha256": "059d2e1740dc07c298cd2a19ef55b8b83d99bf726de1dc963c5aae18f056fda8",
        "binding_count": 2198,
        "binding_pin": {
            "bytes": 567092,
            "sha256": "c72da0829ab1d6d33825839ccb207b7369c1e70529c160c8822f622a6ba22946"
        },
        "report_pin": {
            "bytes": 814671,
            "sha256": "8cdbf6909973f0d673e513b499512b1ce9f1fabd14502daf7b1d2684f90c93e0"
        },
        "acceptance_pin": {
            "bytes": 53372,
            "sha256": "9c68fb0d876eabe6e06910826da66ec70123ff89d50e88502bad4bc56975a8a3"
        },
        "ledger_pin": {
            "bytes": 3860,
            "sha256": "f5037fb86e8c7ed1da2ce1096a0b72652d9e0934525395f9d9b744ed4bb3aeef"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "76ea90f39386625e12bb06852308315df4fed6c1",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "b185f009948a29984fdec0ca3832a9b8ab74a814bb9274e250dd4cfc0dc16de9",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "efd2cfd85986f25107a381ffb0a2aa086bc6167758690b21d55a8fd03a470f76"
        },
        "expected_fresh_modules": 2,
        "expected_fresh_replays": 2,
        "expected_audited_endpoints": 2
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "76ea90f39386625e12bb06852308315df4fed6c1",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "b185f009948a29984fdec0ca3832a9b8ab74a814bb9274e250dd4cfc0dc16de9",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "efd2cfd85986f25107a381ffb0a2aa086bc6167758690b21d55a8fd03a470f76"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases.five_predecessors_of_eighteen_zero_nine_nine_cases"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion.eighteen_zero_nine_nine_has_no_twelve_predecessors"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases.five_predecessors_of_eighteen_zero_nine_nine_cases",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion.eighteen_zero_nine_nine_has_no_twelve_predecessors"
    ],
    "project": "Actual196ZeroGapEighteenZeroNineNineAncestryExclusion",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion",
    "runtime": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion",
    "workflow": ".github/workflows/research-serotine90-eighteen-zero-nine-nine-ancestry-exclusion.yml",
    "report": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-verification.json",
    "acceptance": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-acceptance.json",
    "intake": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-intake.json",
    "log": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-verification.log",
    "success": "EXACT_ACCEPTED_TWELVE_EDGE_CLASSIFIER_EXCLUSION_IMPORT_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/restore_inputs.py": "0f1069594947bd0e96c7bfdb9b691df7e25981b6",
        "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/candidate-inputs.json": "e5d21122395885da42f78819120a64dd59ca907e",
        "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/preflight.py": "72563b1962d37d8bcf1bc387cf703673c866b505",
        "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/check_result.py": "3170cfb186faa4a632b77b06c671950641725291",
        "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/collect_evidence.py": "ee76da99c2d360b18f256310963280be1e8deb52",
        ".github/workflows/research-serotine90-eighteen-zero-nine-nine-ancestry-exclusion.yml": "b26d301829ee639b53a2c21d69b92e7791e7bfd4",
        "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "70407cd7a0d5756357865864e9912554d150bf39"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/ZeroGapEighteenZeroNineNinePredecessorCases.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion/ZeroGapEighteenZeroNineNineAncestryExclusion.lean.txt"
    }
}

NUMERIC_ACCEPTED_MODULES = [*TWELVE_ACCEPTED_MODULES, *TWELVE_MODULES]
NUMERIC_ACCEPTED_KEYS = {**TWELVE_ACCEPTED_KEYS, **NUMERIC_PRODUCER["keys"]}
NUMERIC_ACCEPTED_SOURCE_BLOBS = {**TWELVE_ACCEPTED_SOURCE_BLOBS, **NUMERIC_PRODUCER["blobs"]}
NUMERIC_ACCEPTED_IMPORTS = {**TWELVE_ACCEPTED_IMPORTS, **TWELVE_IMPORTS}
NUMERIC_MODULE_DONORS = {module: "twelve" for module in NUMERIC_ACCEPTED_MODULES}
NUMERIC_OWNER_PINS = {
    **TWELVE_OWNER_PINS,
    "lean/registry.d/" + TWELVE_PROJECT + ".json":
        NUMERIC_PRODUCER["fixed_files"]["lean/registry.d/" + TWELVE_PROJECT + ".json"],
}
NUMERIC_PROVENANCE_ONLY_MODULES = list(TWELVE_PROVENANCE_ONLY_MODULES)
NUMERIC_ABSENT_IMPORTS = list(TWELVE_ABSENT_IMPORTS)
NUMERIC_ORIGINAL_PREFIXES = {tag: "original/" + tag + "/" for tag in TWELVE_PRODUCER_TAGS}


def numeric_donor_metadata():
    return dict(NUMERIC_PRODUCER["metadata"])


def numeric_producer_receipt():
    return {
        **numeric_donor_metadata(),
        "validated_fresh_modules": list(NUMERIC_PRODUCER["modules"]),
        "validated_fresh_keys": dict(NUMERIC_PRODUCER["keys"]),
        "validated_audited_endpoints": list(NUMERIC_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_completed_twelve_pins():
    require_twelve_producer_pins()
    require_twelve_target_pins()
    spec = NUMERIC_PRODUCER
    metadata = numeric_donor_metadata()
    require(metadata["tag"] == "twelve"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 2
            and spec["modules"] == TWELVE_MODULES
            and spec["imports"] == TWELVE_IMPORTS
            and spec["endpoints"] == TWELVE_ENDPOINTS
            and spec["audits"] == TWELVE_AUDITS
            and spec["project"] == TWELVE_PROJECT
            and spec["packet"] == TWELVE_PACKET
            and spec["runtime"] == TWELVE_RUNTIME
            and spec["workflow"] == TWELVE_WORKFLOW
            and spec["success"] == TWELVE_SUCCESS
            and set(spec["blobs"]) == set(spec["keys"]) == set(spec["source_checkpoints"])
                == set(spec["modules"])
            and spec["blobs"] == metadata["source_git_blobs"] == TWELVE_BLOBS
            and spec["keys"] == metadata["accepted_replay_keys"],
            "Future successful Twelve producer scope or source identities differ")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved actual Twelve producer commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved actual Twelve producer identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}",
            "Unresolved actual Twelve artifact name")
    require(isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Unresolved actual Twelve ZIP identity")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved actual Twelve raw receipt: " + field)
    for module in spec["modules"]:
        require(isinstance(spec["blobs"][module], str)
                and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module]) is not None
                and isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None,
                "Unresolved actual Twelve source/replay key: " + module)
        require(spec["source_checkpoints"][module]
                == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original Twelve source-checkpoint path differs")
    fixed = {
        spec["packet"] + "/" + name for name in
        ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
         "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original Twelve wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str)
                and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original successful Twelve wrapper: " + name)
    require(NUMERIC_ACCEPTED_MODULES == [*TWELVE_ACCEPTED_MODULES, *TWELVE_MODULES]
            and len(set(NUMERIC_ACCEPTED_MODULES)) == 8
            and NUMERIC_ACCEPTED_KEYS == {**TWELVE_ACCEPTED_KEYS, **spec["keys"]}
            and NUMERIC_ACCEPTED_SOURCE_BLOBS == {
                **TWELVE_ACCEPTED_SOURCE_BLOBS, **spec["blobs"]}
            and NUMERIC_ACCEPTED_IMPORTS == {**TWELVE_ACCEPTED_IMPORTS, **TWELVE_IMPORTS}
            and NUMERIC_MODULE_DONORS == {module: "twelve" for module in NUMERIC_ACCEPTED_MODULES},
            "Exactly eight original accepted modules are required")
    owner = "lean/registry.d/" + spec["project"] + ".json"
    require(NUMERIC_OWNER_PINS == {**TWELVE_OWNER_PINS, owner: spec["fixed_files"][owner]}
            and len(NUMERIC_OWNER_PINS) == 5,
            "Original five-owner identity map differs")


def require_numeric_target_pins():
    require(NUMERIC_MODULES == [NUMERIC_MODULE]
            and set(NUMERIC_BLOBS) == set(NUMERIC_IMPORTS) == set(NUMERIC_ENDPOINTS)
                == {NUMERIC_MODULE}
            and NUMERIC_IMPORTS[NUMERIC_MODULE] == [TWELVE_MODULES[1]]
            and NUMERIC_AUDITS == NUMERIC_ENDPOINTS[NUMERIC_MODULE]
            and NUMERIC_AUDITS == [
                NUMERIC_MODULE + ".canonical_after_twelve_not_eighteen_zero_nine_nine",
                NUMERIC_MODULE + ".actual196_after_fifty_not_eighteen_zero_nine_nine"],
            "Exactly one numeric root with its two ordered audits is required")
    require(isinstance(NUMERIC_BLOBS[NUMERIC_MODULE], str)
            and re.fullmatch(r"[0-9a-f]{40}", NUMERIC_BLOBS[NUMERIC_MODULE]) is not None,
            "Unresolved reviewed numeric source")
    require(NUMERIC_ABSENT_IMPORTS == TWELVE_ABSENT_IMPORTS
            and len(NUMERIC_ABSENT_IMPORTS) == 4
            and NUMERIC_PROVENANCE_ONLY_MODULES == TWELVE_PROVENANCE_ONLY_MODULES
            and set(NUMERIC_MODULES).isdisjoint(NUMERIC_ACCEPTED_MODULES)
            and set(NUMERIC_PROVENANCE_ONLY_MODULES).isdisjoint(NUMERIC_ACCEPTED_MODULES),
            "Fresh, accepted and provenance scopes differ")
    seen = set()
    todo = list(NUMERIC_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in NUMERIC_IMPORTS:
            imports = NUMERIC_IMPORTS[module]
        else:
            require(module in NUMERIC_ACCEPTED_IMPORTS,
                    "Unexpected numeric project dependency: " + module)
            imports = NUMERIC_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(NUMERIC_MODULES) | set(NUMERIC_ACCEPTED_MODULES),
            "Exact one-fresh/eight-original numeric import closure differs")


def numeric_input_path(module, relative):
    require(module in NUMERIC_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only an original selected source or seven-product member may be mapped")
    return relative


def numeric_producer_history(intake):
    return {
        "twelve_original_producers": intake["producers"],
        "twelve_producer_authority_histories": intake["producer_authority_histories"],
        "twelve_original_bindings": intake["original_bindings"],
        "twelve_preserved_original_ledgers": intake["preserved_original_ledgers"],
        "twelve_shared_original_source_product_sets": intake["shared_original_source_product_sets"],
        "twelve_preserved_live_ledger": intake["live_ledger"],
        "twelve_dependency_donors": intake["dependency_donors"],
    }


def read_numeric_original_packet(directory):
    require_completed_twelve_pins()
    spec = NUMERIC_PRODUCER
    metadata = numeric_donor_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful Twelve binding")
    binding = parse_json(raw_binding, "Original successful Twelve binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Incomplete or wrong successful Twelve artifact")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential Twelve binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original Twelve member: " + name)
        payload[name] = data
    for name, pin in ((spec["report"], "report_pin"),
                      (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[pin], "Original Twelve raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob,
                "Original successful Twelve wrapper differs: " + name)
    originals = {}
    for tag in TWELVE_PRODUCER_TAGS:
        prefix = NUMERIC_ORIGINAL_PREFIXES[tag]
        originals[tag] = read_twelve_producer_packet(safe_path(directory, prefix), tag)
        for name, data in originals[tag]["payload"].items():
            physical = prefix + name
            require(physical in payload and payload[physical] == data,
                    "Outer Twelve binding lost an original producer member: " + physical)
    return {"payload": payload, "binding": binding, "originals": originals}


def validate_numeric_producer(bundle, parser):
    spec = NUMERIC_PRODUCER
    metadata = numeric_donor_metadata()
    payload = bundle["payload"]
    originals = bundle["originals"]
    validated = {
        tag: validate_twelve_producer(originals[tag], tag, parser)
        for tag in TWELVE_PRODUCER_TAGS}
    for name in CONTROLS:
        require(all(payload[name] == originals[tag]["payload"][name]
                    for tag in TWELVE_PRODUCER_TAGS),
                "Original Twelve canonical control differs: " + name)
    foundation_names = [source_path(FOUNDATION), *build_paths(FOUNDATION)]
    for name in foundation_names:
        require(all(payload[name] == originals[tag]["payload"][name]
                    for tag in TWELVE_PRODUCER_TAGS),
                "Shared original Foundation source/product differs: " + name)
    for tag in TWELVE_PRODUCER_TAGS:
        require(set(originals[tag]["control"]) == set(originals["entry"]["control"])
                and all(originals[tag]["control"][name] == data
                        for name, data in originals["entry"]["control"].items()),
                "Retained complete original Control authority differs: " + tag)
    report = parse_json(payload[spec["report"]], "Original successful Twelve report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original Twelve canonical2/2 scope differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original Twelve first SAME-object replay scope differs")
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original Twelve audit coverage differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original Twelve used a nonstandard axiom")
    acceptance = parse_json(payload[spec["acceptance"]], "Original successful Twelve acceptance")
    intake = parse_json(payload[spec["intake"]], "Original successful Twelve intake")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == spec["modules"]
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 42
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original Twelve acceptance is incomplete")
    producers = {tag: twelve_producer_receipt(tag) for tag in TWELVE_PRODUCER_TAGS}
    histories = {
        tag: twelve_producer_history(validated[tag][2]) for tag in TWELVE_PRODUCER_TAGS}
    bindings = {
        tag: record(originals[tag]["payload"]["artifact-bindings.json"])
        for tag in TWELVE_PRODUCER_TAGS}
    preserved_ledgers = {
        tag: {"path": LEDGER, **record(originals[tag]["payload"][LEDGER]),
              "installed_live": tag == "entry"}
        for tag in TWELVE_PRODUCER_TAGS}
    shared = {FOUNDATION: {
        "donors": list(TWELVE_PRODUCER_TAGS),
        "files": {name: record(payload[name]) for name in foundation_names},
    }}
    original_ledger_raw = originals["entry"]["payload"][LEDGER]
    original_ledger = validated["entry"][3]
    expected_live = {
        "donor": "entry", "path": LEDGER, **record(original_ledger_raw),
        "entries_synthesized": 0,
    }
    expected_products = {
        name: originals[TWELVE_MODULE_DONORS[module]]["payload"][name]
        for module in TWELVE_ACCEPTED_MODULES for name in build_paths(module)}
    expected_install = {**{name: record(data) for name, data in expected_products.items()},
                        LEDGER: record(original_ledger_raw)}
    require(len(expected_products) == 42 and len(expected_install) == 43,
            "Original Twelve input product coverage differs")
    fresh_products = {name for module in spec["modules"] for name in build_paths(module)}
    require(len(fresh_products) == 14
            and intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == TWELVE_ACCEPTED_KEYS
            and intake["dependency_donors"] == TWELVE_MODULE_DONORS
            and intake["producers"] == acceptance["original_producers"] == producers
            and intake["producer_authority_histories"]
                == acceptance["original_producer_authority_histories"] == histories
            and intake["original_bindings"] == bindings
            and intake["preserved_original_ledgers"]
                == acceptance["preserved_original_ledgers"] == preserved_ledgers
            and intake["shared_original_source_product_sets"]
                == acceptance["original_shared_source_product_sets"] == shared
            and intake["live_ledger"] == expected_live
            and acceptance["live_ledger_donor"] == "entry"
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == TWELVE_ABSENT_IMPORTS
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == TWELVE_PROVENANCE_ONLY_MODULES
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_products
            and len(intake["target_products_absent"]) == 14,
            "Original Twelve complete intake/history/ledger schema differs")
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original Twelve intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(TWELVE_PRODUCER_TAGS),
            "Original Twelve consumed donor tags differ")
    for tag in TWELVE_PRODUCER_TAGS:
        consumed = intake["used_original_files"][tag]
        original_payload = originals[tag]["payload"]
        require(consumed == {name: record(data) for name, data in original_payload.items()},
                "Original Twelve consumed-file coverage/identities differ: " + tag)
    require(intake["installed_original_files"] == intake["validated_install_plan"] == expected_install
            and set(intake["installed_dependency_fingerprints"]) == set(expected_products)
            and intake["dependency_original_files"] == {
                module: {name: twelve_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in TWELVE_ACCEPTED_MODULES},
            "Original Twelve installed43-file custody scope differs")
    for name, data in expected_products.items():
        require(payload[name] == data, "Original Twelve changed imported product: " + name)
        check_record(data, intake["installed_dependency_fingerprints"][name],
                     "Original Twelve imported fingerprint bytes: " + name)
    records = {}
    for module in TWELVE_ACCEPTED_MODULES:
        tag = TWELVE_MODULE_DONORS[module]
        source = payload[source_path(module)]
        require(source == originals[tag]["payload"][source_path(module)]
                and git_blob(source) == TWELVE_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == TWELVE_ACCEPTED_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original Twelve accepted source identity differs: " + module)
        stem = object_stem(module)
        key = replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
        require(key == TWELVE_ACCEPTED_KEYS[module],
                "Original Twelve imported SAME-object key differs: " + module)
        if module in original_ledger:
            require(original_ledger[module] == key, "Original Entry key changed: " + module)
        records[module] = {
            "source_sha256": sha(source), "accepted_key": key,
            "donor": tag, "unchanged_file_count": 8,
        }
    require(acceptance["dependency_identities_unchanged"] == records,
            "Original Twelve six-source identity receipt differs")
    require(all(module not in original_ledger for module in TWELVE_ABSENT_IMPORTS)
            and all(module not in original_ledger for module in spec["modules"]),
            "Original Entry ledger contains an absent accepted or fresh key")
    ledger = parse_json(payload[LEDGER], "Original successful Twelve live ledger")
    require(ledger == {**original_ledger, **spec["keys"]}
            and all(module not in ledger for module in TWELVE_ABSENT_IMPORTS),
            "Successful Twelve ledger is not genuine Entry plus only its two fresh keys")
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for name in fresh_products},
        "Original Twelve fourteen fresh-product records differ")
    for module in spec["modules"]:
        source = payload[source_path(module)]
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and payload[spec["source_checkpoints"][module]] == source,
                "Original Twelve fresh source/import/checkpoint differs: " + module)
        names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                           source.decode(), re.MULTILINE)
        require([name if name.startswith(module + ".") else module + "." + name
                 for name in names] == spec["endpoints"][module],
                "Original Twelve source audit declaration differs: " + module)
        stem = object_stem(module)
        require(replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
                == spec["keys"][module] == ledger[module],
                "Original Twelve accepted SAME-object replay key differs: " + module)

    original_manifest = parse_json(payload[spec["packet"] + "/candidate-inputs.json"],
                                   "Original successful Twelve manifest")
    require(original_manifest["base_commit"] == metadata["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and original_manifest["registry_key"] == spec["project"]
            and original_manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and original_manifest["workflow_path"] == spec["workflow"]
            and original_manifest["endpoints"] == spec["audits"]
            and original_manifest["expected_fresh_modules"]
                == original_manifest["expected_fresh_replays"] == 2
            and original_manifest["expected_audited_endpoints"] == 2
            and original_manifest["expected_imported_project_modules"] == 6
            and original_manifest["accepted_dependencies"] == TWELVE_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == TWELVE_MODULE_DONORS
            and original_manifest["donors"] == [
                twelve_donor_metadata(tag) for tag in TWELVE_PRODUCER_TAGS]
            and original_manifest["ownership_file_blobs"] == TWELVE_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(TWELVE_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == TWELVE_PROVENANCE_ONLY_MODULES
            and original_manifest["live_ledger_donor"] == "entry"
            and original_manifest["absent_accepted_ledger_keys"] == TWELVE_ABSENT_IMPORTS,
            "Original Twelve manifest scope/authority differs")
    require(original_manifest["targets"] == [{
        "module": module, "source_path": source_path(module),
        "source_git_blob": spec["blobs"][module],
        "source_checkpoint_path": spec["source_checkpoints"][module],
        "imports": spec["imports"][module], "endpoints": spec["endpoints"][module],
    } for module in spec["modules"]], "Original Twelve complete target metadata differs")
    for name, blob in TWELVE_OWNER_PINS.items():
        require(git_blob(payload[name]) == blob, "Original Twelve owner registry differs: " + name)
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original Twelve registry")
    require(list(registry) == [spec["project"]], "Original Twelve registry owner differs")
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == spec["modules"]
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                name: module for module in spec["modules"] for name in spec["endpoints"][module]},
            "Original Twelve registry scope differs")
    return report, acceptance, intake, ledger


# Joint actual23ed/history7dc gate. The preceding Numeric authority is unchanged.
# Future Twelve and Numeric acceptance identities intentionally remain guarded.
ACTUAL_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history"
ACTUAL_PROJECT = "Actual196ZeroGapActualNinePrefixFourHistory"
ACTUAL_RUNTIME = "serotine90-actual-nine-prefix-four-history"
ACTUAL_WORKFLOW = ".github/workflows/research-serotine90-actual-nine-prefix-four-history.yml"
ACTUAL_SUCCESS = "EXACT_ACCEPTED_ACTUAL_NINE_PREFIX_FOUR_HISTORY_IMPORTS_READY"
ACTUAL_PREFIX_AUTHORITY_FILE = "prefix_authority.py"
ACTUAL_PREFIX_AUTHORITY_BLOB = "29669c967b10018b902b630efaf36e2d460505d7"
ACTUAL_PRODUCER_TAGS = ["prefix98", "ng333", "numeric"]
ACTUAL_LIVE_LEDGER_TAG = "prefix98"
ACTUAL_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
]
ACTUAL_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "23ed44734c21f96d0a3ebb1c8d9878bdc8536dcf",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "7dc6968db72710efce361513510b972d366f8537",
}
ACTUAL_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    ],
}
ACTUAL_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth.actual196_nine_prefix_four_output_is_nongrowth",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory.actual196_nine_prefix_four_predecessor_history",
    ],
}
ACTUAL_AUDITS = [name for module in ACTUAL_MODULES for name in ACTUAL_ENDPOINTS[module]]
ACTUAL_PRODUCERS = {
    "prefix98": {
        "metadata": {
            "tag": "prefix98",
            "id": 17838356221,
            "run_id": 51759552440,
            "run_attempt": 1,
            "name": "serotine90-seven-eight-growth-prefix-structure-evidence-51759552440-1",
            "source_commit": "5832788fdf2785df301872d4f54e7a85d18c4782",
            "base_commit": "d1a230b4687e9dc7e37eeff3c9842425c3724c04",
            "zip_bytes": 77101148,
            "sha256": "7816377ff1a365cef968940703411661057ff4f3221aca4c28ff938d451e9591",
            "binding_count": 833,
            "binding_pin": {
                "bytes": 227821,
                "sha256": "257580ad810769eeffa01a7b7b92665b0bc0d395e6d8312e328ba1c7f917d627",
            },
            "report_pin": {
                "bytes": 812625,
                "sha256": "9e87b785f6c1323c40ab21a7d772c69c2c3c1dee165009bd8ce5567842e046fd",
            },
            "acceptance_pin": {
                "bytes": 19497,
                "sha256": "53e5de69ceddbc82b008d02257f92583b39ce0f59bdbb13ae34c1c842533a15c",
            },
            "ledger_pin": {
                "bytes": 3608,
                "sha256": "5b580fc55be5559e827ca382a13d556586f979b00f4c8665dcf8e22fec8fade9",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "f5227207442af11eecd6af5382d06e75acb740b6",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 2,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "f5227207442af11eecd6af5382d06e75acb740b6",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure.growth_predecessor_nine_prefix_four_entry",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure.physical_growth_f8_seventh_prefix_predecessor",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure.growth_predecessor_nine_prefix_four_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure.physical_growth_f8_seventh_prefix_predecessor",
        ],
        "project": "Actual196ZeroGapSevenEightGrowthPrefixStructure",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure",
        "runtime": "serotine90-seven-eight-growth-prefix-structure",
        "workflow": ".github/workflows/research-serotine90-seven-eight-growth-prefix-structure.yml",
        "report": "serotine90-seven-eight-growth-prefix-structure-verification.json",
        "acceptance": "serotine90-seven-eight-growth-prefix-structure-acceptance.json",
        "intake": "serotine90-seven-eight-growth-prefix-structure-intake.json",
        "log": "serotine90-seven-eight-growth-prefix-structure-verification.log",
        "success": "EXACT_ACCEPTED_GROWTH_PREFIX_STRUCTURE_IMPORTS_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/restore_inputs.py": "29669c967b10018b902b630efaf36e2d460505d7",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/candidate-inputs.json": "acb622d12082619ab7d0649577e1bb17c9b93c33",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/preflight.py": "724d510e4060e121b755bc162f122ee5e8c9b3be",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/check_result.py": "2801010bbb0a605aef8edaa07ee353bcaab138a9",
            "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/collect_evidence.py": "d44b289899c163324693e357949f9a6091a60cbd",
            ".github/workflows/research-serotine90-seven-eight-growth-prefix-structure.yml": "d6d8193c60dfd2f87d31b4840b0358148fc165fd",
            "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "242abf747bde90e503044a6aff8e41bfa45a9bf8",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure/ZeroGapSevenEightGrowthPrefixStructure.lean.txt",
        },
    },
    "ng333": {
        "metadata": {
            "tag": "ng333",
            "id": 17844940323,
            "run_id": 51775428889,
            "run_attempt": 1,
            "name": "serotine90-nongrowth-predecessor-history-evidence-51775428889-1",
            "source_commit": "fb47878abb19d971c2d75ea063bda790594bad90",
            "base_commit": "a290285986a24c4af63118232992304107fa2981",
            "zip_bytes": 63252982,
            "sha256": "77f15ac74575c5e47300ac1374368da0374ec8537d3ae0f0c321e0dc819a7d71",
            "binding_count": 653,
            "binding_pin": {
                "bytes": 160836,
                "sha256": "a3ec24e64438ce08afd79bced1b0b5fdd92757f67b0f9e4c7058bee2817aa772",
            },
            "report_pin": {
                "bytes": 814553,
                "sha256": "b668995e31bc3526fb137243338bb0b0ec96864e8b3bdecc641f703f8828f9ae",
            },
            "acceptance_pin": {
                "bytes": 18259,
                "sha256": "8e8371dd3f81d2acc22e51daab6bef8f60415845757dcff82e67b63d82127660",
            },
            "ledger_pin": {
                "bytes": 3596,
                "sha256": "cd3939f726b059fbe786b6982141b79221d5b4dab97cfa53be841195f6efa3fa",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
                "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
                "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
            },
            "expected_fresh_modules": 3,
            "expected_fresh_replays": 3,
            "expected_audited_endpoints": 3,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry",
        ],
        "project": "Actual196ZeroGapNongrowthPredecessorHistory",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history",
        "runtime": "serotine90-nongrowth-predecessor-history",
        "workflow": ".github/workflows/research-serotine90-nongrowth-predecessor-history.yml",
        "report": "serotine90-nongrowth-predecessor-history-verification.json",
        "acceptance": "serotine90-nongrowth-predecessor-history-acceptance.json",
        "intake": "serotine90-nongrowth-predecessor-history-intake.json",
        "log": "serotine90-nongrowth-predecessor-history-verification.log",
        "success": "EXACT_ACCEPTED_NONGROWTH_PREDECESSOR_HISTORY_IMPORT_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/restore_inputs.py": "ba8c5d624d236d89ac3b590009836f40329a5b83",
            "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/candidate-inputs.json": "1ceef826c0b2f665cdd390ffa896b6d0f27ed45c",
            "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/preflight.py": "9ecc64d19c08f0d13f60e438cabe9235306b953e",
            "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/check_result.py": "faea1c48156ed3e7e614d00a0b6209d217f99f46",
            "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/collect_evidence.py": "0783980c43fc258cf609dbc88f4f285cc58ef58d",
            ".github/workflows/research-serotine90-nongrowth-predecessor-history.yml": "e62dbd9c6b006958e9d1a88be769f47444c6d605",
            "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineNongrowthPredecessor.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineSecondPredecessor.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapThirteenFiveNinePredecessor.lean.txt",
        },
    },
    "numeric": {
        "metadata": {
            "tag": "numeric",
            "id": 17850252686,
            "run_id": 51790534375,
            "run_attempt": 1,
            "name": "serotine90-eighteen-zero-nine-nine-numeric-exclusion-evidence-51790534375-1",
            "source_commit": "a9e0eeb3b400eeb41a4e61a7fdaec911e605ab1c",
            "base_commit": "20d9be693a6b42994833a2d3fe87d3978771b250",
            "zip_bytes": 211967660,
            "sha256": "9957bc091d5f3c165f7720e982fffe428abc648c4d8649274807c5704f9234f7",
            "binding_count": 2321,
            "binding_pin": {
                "bytes": 628235,
                "sha256": "0d205675c79e5923eba29aeb145dd849e3d5436bb8de55e655d4c9a8ab22cf80",
            },
            "report_pin": {
                "bytes": 814575,
                "sha256": "323b918377696fa3bdb40a2df4bbd5bce9f4116d1929cde949e70d28e7f5bf3b",
            },
            "acceptance_pin": {
                "bytes": 58296,
                "sha256": "1080cf3e3484f223ae7ddffb8de727a8cff908b49d4e93bdb936b44ac2ea4c57",
            },
            "ledger_pin": {
                "bytes": 4008,
                "sha256": "c440e7786b4214b203f4d06b354fe66d8260511c7c4a69825c72a62b948d9369",
            },
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "6926d9a0a563d3d69a6952f218630cbed41a0456",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "082d2e0b6f94cd5733f723217e787a074fb97791dc5d812609c716a2c94bf807",
            },
            "expected_fresh_modules": 1,
            "expected_fresh_replays": 1,
            "expected_audited_endpoints": 2,
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "6926d9a0a563d3d69a6952f218630cbed41a0456",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "082d2e0b6f94cd5733f723217e787a074fb97791dc5d812609c716a2c94bf807",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.canonical_after_twelve_not_eighteen_zero_nine_nine",
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.actual196_after_fifty_not_eighteen_zero_nine_nine",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.canonical_after_twelve_not_eighteen_zero_nine_nine",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion.actual196_after_fifty_not_eighteen_zero_nine_nine",
        ],
        "project": "Actual196ZeroGapEighteenZeroNineNineNumericExclusion",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion",
        "runtime": "serotine90-eighteen-zero-nine-nine-numeric-exclusion",
        "workflow": ".github/workflows/research-serotine90-eighteen-zero-nine-nine-numeric-exclusion.yml",
        "report": "serotine90-eighteen-zero-nine-nine-numeric-exclusion-verification.json",
        "acceptance": "serotine90-eighteen-zero-nine-nine-numeric-exclusion-acceptance.json",
        "intake": "serotine90-eighteen-zero-nine-nine-numeric-exclusion-intake.json",
        "log": "serotine90-eighteen-zero-nine-nine-numeric-exclusion-verification.log",
        "success": "EXACT_ACCEPTED_NUMERIC_TWELVE_IMPORTS_READY",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/restore_inputs.py": "b69d38c71631b4f2dd33ee76b80a1973b9d9b4d9",
            "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/candidate-inputs.json": "884b09e8f9c7255b22285699e452375391a4923b",
            "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/preflight.py": "8551cecb8e8586171ac3ee16b2b39159a6400c0c",
            "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/check_result.py": "c858d707e5a787c4d6ba0ebca8c5b96ebc7649b1",
            "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/collect_evidence.py": "48dcde47de7432db9cb46848691bfd05bf220aff",
            ".github/workflows/research-serotine90-eighteen-zero-nine-nine-numeric-exclusion.yml": "e18854d67be21555b06f40175a65b440cd2507a8",
            "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "193aa54abd7495f143f5fc14bc127dd77643803a",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion/ZeroGapEighteenZeroNineNineNumericExclusion.lean.txt",
        },
    },
}
ACTUAL_ACCEPTED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
]
ACTUAL_ACCEPTED_KEYS = {
    **{
        "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "d135a3960f7e1d8f828ac7c04f750d395b3fac3691de9722e9a7183e6d7fdf6c",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "8946635bf3e636fbff62dc9581c58eaf5d3e11f4b1b98bd87815e185c4932211",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "727b2379ff324e08754be51a7a2808d58d82113dbe0555f11e9e1e3e50c50465",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
    },
    **NUMERIC_ACCEPTED_KEYS,
    **ACTUAL_PRODUCERS["numeric"]["keys"],
}
ACTUAL_ACCEPTED_SOURCE_BLOBS = {
    **{
        "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "c8d49502c88190a2303c140be6ecf1bf260d715d",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "1a5c1941a5313f44ba449c4189edd970e1e39b74",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "f5227207442af11eecd6af5382d06e75acb740b6",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
    },
    **NUMERIC_ACCEPTED_SOURCE_BLOBS,
    **ACTUAL_PRODUCERS["numeric"]["blobs"],
}
ACTUAL_ACCEPTED_IMPORTS = {
    "P196.Foundations.LychrelDigitSums": [
        "Std",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
    ],
}
ACTUAL_MODULE_DONORS = {
    "P196.Foundations.LychrelDigitSums": "prefix98",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "prefix98",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "prefix98",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "prefix98",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "prefix98",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "ng333",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "ng333",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "ng333",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "numeric",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "numeric",
}
ACTUAL_PRODUCER_ROOT_MODULES = {
    "prefix98": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
    ],
    "ng333": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    ],
    "numeric": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
    ],
}
ACTUAL_OWNER_PINS = {
    **NUMERIC_OWNER_PINS,
    **{
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "6d3e33767879b82f668d8a289e7421e581564119",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "447307a614f63a42bec07e6ec89e613f53cc1f88",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "685d669195a877d2e1369327cc5bb94c6dc9ec2c",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "242abf747bde90e503044a6aff8e41bfa45a9bf8",
        "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
    },
    "lean/registry.d/" + NUMERIC_PROJECT + ".json":
        ACTUAL_PRODUCERS["numeric"]["fixed_files"]["lean/registry.d/" + NUMERIC_PROJECT + ".json"],
}
ACTUAL_ABSENT_IMPORTS = [
    module for module in ACTUAL_ACCEPTED_MODULES
    if module == FOUNDATION or ACTUAL_MODULE_DONORS[module] != ACTUAL_LIVE_LEDGER_TAG
]
ACTUAL_PROVENANCE_ONLY_MODULES = [
    module for module in dict.fromkeys([*NUMERIC_PROVENANCE_ONLY_MODULES, *CONTROL_PROVENANCE_ONLY_MODULES])
    if module not in ACTUAL_ACCEPTED_MODULES
]
ACTUAL_ORIGINAL_PREFIXES = {tag: "original/" + tag + "/" for tag in ACTUAL_PRODUCER_TAGS}

def actual_donor_metadata(tag):
    require(tag in ACTUAL_PRODUCER_TAGS, "Unexpected actual-history donor")
    return dict(ACTUAL_PRODUCERS[tag]["metadata"])


def actual_producer_receipt(tag):
    spec = ACTUAL_PRODUCERS[tag]
    return {
        **actual_donor_metadata(tag),
        "validated_fresh_modules": list(spec["modules"]),
        "validated_fresh_keys": dict(spec["keys"]),
        "validated_audited_endpoints": list(spec["audits"]),
        "official_acceptance": True,
    }


def require_actual_producer_pins():
    require_completed_twelve_pins()
    require_numeric_target_pins()
    require(ACTUAL_PRODUCER_TAGS == ["prefix98", "ng333", "numeric"],
            "Exactly the three original actual-history providers are required")
    for tag in ACTUAL_PRODUCER_TAGS:
        spec = ACTUAL_PRODUCERS[tag]
        metadata = actual_donor_metadata(tag)
        require(metadata["tag"] == tag
                and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"]
                    == len(spec["modules"])
                and metadata["expected_audited_endpoints"] == len(spec["audits"])
                and set(spec["modules"]) == set(spec["blobs"]) == set(spec["keys"])
                    == set(spec["imports"]) == set(spec["endpoints"])
                    == set(spec["source_checkpoints"])
                and spec["blobs"] == metadata["source_git_blobs"]
                and spec["keys"] == metadata["accepted_replay_keys"]
                and spec["audits"] == [
                    endpoint for module in spec["modules"] for endpoint in spec["endpoints"][module]],
                "Original actual-history producer source/scope maps differ: " + tag)
        for field in ("source_commit", "base_commit"):
            require(isinstance(metadata[field], str)
                    and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                    "Unresolved original producer commit: " + tag + "/" + field)
        for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
            require(type(metadata[field]) is int and metadata[field] > 0,
                    "Unresolved original producer identity: " + tag + "/" + field)
        require(metadata["name"] ==
                f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}",
                "Original actual-history artifact name differs: " + tag)
        require(isinstance(metadata["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
                "Unresolved original producer ZIP identity: " + tag)
        for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
            pin = metadata[field]
            require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                    and type(pin["bytes"]) is int and pin["bytes"] > 0
                    and isinstance(pin["sha256"], str)
                    and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                    "Unresolved original raw receipt: " + tag + "/" + field)
        for module in spec["modules"]:
            require(isinstance(spec["blobs"][module], str)
                    and re.fullmatch(r"[0-9a-f]{40}", spec["blobs"][module]) is not None
                    and isinstance(spec["keys"][module], str)
                    and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                    and spec["source_checkpoints"][module]
                        == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                    "Unresolved original source/key/checkpoint: " + module)
        fixed = {spec["packet"] + "/" + name for name in
                 ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
                  "check_result.py", "collect_evidence.py")}
        fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
        require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
                "Original producer seven-wrapper coverage differs: " + tag)
        for name, blob in spec["fixed_files"].items():
            require(isinstance(blob, str)
                    and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                    "Unresolved original successful wrapper: " + tag + "/" + name)
    spec = ACTUAL_PRODUCERS["numeric"]
    require(spec["modules"] == NUMERIC_MODULES
            and spec["blobs"] == NUMERIC_BLOBS
            and spec["imports"] == NUMERIC_IMPORTS
            and spec["endpoints"] == NUMERIC_ENDPOINTS
            and spec["audits"] == NUMERIC_AUDITS
            and spec["project"] == NUMERIC_PROJECT and spec["packet"] == NUMERIC_PACKET
            and spec["workflow"] == NUMERIC_WORKFLOW and spec["success"] == NUMERIC_SUCCESS,
            "Original Numeric producer must be the reviewed separate1/1/2 gate")


def require_actual_target_pins():
    require(len(ACTUAL_MODULES) == len(set(ACTUAL_MODULES)) == 2
            and set(ACTUAL_BLOBS) == set(ACTUAL_IMPORTS) == set(ACTUAL_ENDPOINTS)
                == set(ACTUAL_MODULES)
            and len(ACTUAL_AUDITS) == len(set(ACTUAL_AUDITS)) == 2
            and ACTUAL_AUDITS == [
                ACTUAL_MODULES[0] + ".actual196_nine_prefix_four_output_is_nongrowth",
                ACTUAL_MODULES[1] + ".actual196_nine_prefix_four_predecessor_history"]
            and all(len(ACTUAL_ENDPOINTS[module]) == 1 for module in ACTUAL_MODULES),
            "Exactly two actual-history roots and their ordered audits are required")
    for blob in ACTUAL_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved reviewed actual-history source")
    require(len(ACTUAL_ACCEPTED_MODULES) == len(set(ACTUAL_ACCEPTED_MODULES)) == 16
            and set(ACTUAL_ACCEPTED_KEYS) == set(ACTUAL_ACCEPTED_SOURCE_BLOBS)
                == set(ACTUAL_ACCEPTED_IMPORTS) == set(ACTUAL_MODULE_DONORS)
                == set(ACTUAL_ACCEPTED_MODULES)
            and len(ACTUAL_OWNER_PINS) == 11
            and ACTUAL_LIVE_LEDGER_TAG == "prefix98"
            and ACTUAL_ABSENT_IMPORTS == [
                module for module in ACTUAL_ACCEPTED_MODULES
                if module == FOUNDATION or ACTUAL_MODULE_DONORS[module] != "prefix98"]
            and len(ACTUAL_ABSENT_IMPORTS) == 12
            and set(ACTUAL_PROVENANCE_ONLY_MODULES).isdisjoint(ACTUAL_ACCEPTED_MODULES)
            and set(ACTUAL_MODULES).isdisjoint(ACTUAL_ACCEPTED_MODULES),
            "Exact16-input/11-owner/12-absent-key scope differs")
    for module in ACTUAL_ACCEPTED_MODULES:
        require(isinstance(ACTUAL_ACCEPTED_SOURCE_BLOBS[module], str)
                and re.fullmatch(r"[0-9a-f]{40}", ACTUAL_ACCEPTED_SOURCE_BLOBS[module]) is not None
                and isinstance(ACTUAL_ACCEPTED_KEYS[module], str)
                and re.fullmatch(r"[0-9a-f]{64}", ACTUAL_ACCEPTED_KEYS[module]) is not None,
                "Unresolved selected original source/key: " + module)
    for path, blob in ACTUAL_OWNER_PINS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved selected original owner: " + path)
    seen = set()
    todo = list(ACTUAL_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in ACTUAL_IMPORTS:
            imports = ACTUAL_IMPORTS[module]
        else:
            require(module in ACTUAL_ACCEPTED_IMPORTS,
                    "Unexpected actual-history project dependency: " + module)
            imports = ACTUAL_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(ACTUAL_MODULES) | set(ACTUAL_ACCEPTED_MODULES),
            "Exact two-fresh/sixteen-original closure differs")


def actual_input_path(module, relative):
    require(module in ACTUAL_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Only a selected original source or seven-product member may be mapped")
    return relative


def load_actual_prefix_authority(packet):
    path = safe_path(packet, ACTUAL_PREFIX_AUTHORITY_FILE)
    raw = regular_bytes(packet, ACTUAL_PREFIX_AUTHORITY_FILE)
    require(git_blob(raw) == ACTUAL_PREFIX_AUTHORITY_BLOB,
            "Original accepted Prefix98 authority helper differs")
    spec = importlib.util.spec_from_file_location("serotine90_original_prefix98_authority", path)
    require(spec is not None and spec.loader is not None, "Original Prefix authority unavailable")
    authority = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(authority)
    require(authority.FOUNDATION == FOUNDATION and authority.LEDGER == LEDGER
            and authority.CONTROLS == CONTROLS and authority.CONTROL_PINS == CONTROL_PINS
            and authority.TOOLCHAIN == TOOLCHAIN
            and authority.PREFIX_MODULES == ACTUAL_PRODUCERS["prefix98"]["modules"]
            and authority.PREFIX_BLOBS == ACTUAL_PRODUCERS["prefix98"]["blobs"]
            and authority.PREFIX_AUDITS == ACTUAL_PRODUCERS["prefix98"]["audits"],
            "Pinned Prefix98 helper exposes different original authority")
    return authority


def actual_producer_history(tag, intake):
    if tag == "prefix98":
        fields = [
            "original_obstruction_producer", "original_control_producer",
            "original_growth_producer", "original_neighbour_producer",
            "original_early_acceptance_authorities", "original_foundation_authority",
        ]
        return {
            "original_precursor_producer": intake["producer"],
            **{field: intake[field] for field in fields},
            "original_bindings": intake["original_bindings"],
            "original_live_ledger": intake["live_ledger"],
        }
    if tag == "ng333":
        return twelve_producer_history(intake)
    require(tag == "numeric", "Unexpected original history tag")
    fields = [
        "twelve_original_producers", "twelve_producer_authority_histories",
        "twelve_original_bindings", "twelve_preserved_original_ledgers",
        "twelve_shared_original_source_product_sets", "twelve_preserved_live_ledger",
        "twelve_dependency_donors",
    ]
    return {
        "original_twelve_producer": intake["producer"],
        **{field: intake[field] for field in fields},
        "original_binding": intake["original_binding"],
        "original_live_ledger": intake["live_ledger"],
    }


def read_actual_original_packet(directory, tag, prefix_authority):
    require_actual_producer_pins()
    spec = ACTUAL_PRODUCERS[tag]
    metadata = actual_donor_metadata(tag)
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original actual-history binding: " + tag)
    binding = parse_json(raw_binding, "Original actual-history binding: " + tag)
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original actual-history producer: " + tag)
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential original binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original actual-history member: " + tag + "/" + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original raw receipt: " + tag + "/" + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original producer wrapper differs: " + name)
    if tag == "prefix98":
        prefix = "original/precursor/"
        parts = prefix_authority.read_precursor_packet(safe_path(directory, prefix))
        old_payload, old_binding, obstruction, obstruction_binding, control, control_binding, growth, growth_binding, neighbour, neighbour_binding = parts
        nested = {
            "payload": old_payload, "binding": old_binding,
            "obstruction": obstruction, "obstruction_binding": obstruction_binding,
            "control": control, "control_binding": control_binding,
            "growth": growth, "growth_binding": growth_binding,
            "neighbour": neighbour, "neighbour_binding": neighbour_binding,
        }
    elif tag == "ng333":
        prefix = "original/control/"
        control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
            read_control_producer_packet(safe_path(directory, prefix)))
        old_payload = control
        nested = {
            "payload": control, "binding": control_binding,
            "growth": growth, "growth_binding": growth_binding,
            "neighbour": neighbour, "neighbour_binding": neighbour_binding,
        }
    else:
        require(tag == "numeric", "Unexpected actual-history donor")
        prefix = "original/twelve/"
        nested = read_numeric_original_packet(safe_path(directory, prefix))
        old_payload = nested["payload"]
    for name, data in old_payload.items():
        physical = prefix + name
        require(physical in payload and payload[physical] == data,
                "Outer producer lost exact nested original authority: " + tag + "/" + physical)
    return {"payload": payload, "binding": binding, "nested": nested}


def validate_actual_ng_producer(bundle, parser):
    tag = "ng333"
    spec = ACTUAL_PRODUCERS[tag]
    metadata = actual_donor_metadata(tag)
    payload = bundle["payload"]
    control = bundle["nested"]["payload"]
    growth = bundle["nested"]["growth"]
    neighbour = bundle["nested"]["neighbour"]
    control_report, control_acceptance, control_intake, control_ledger = (
        validate_control_producer(control, growth, neighbour, parser))
    for name in [*CONTROLS, source_path(FOUNDATION), *build_paths(FOUNDATION), *OWNER_PINS]:
        require(payload[name] == control[name],
                "Producer changed an original Foundation/canonical input: " + tag + "/" + name)
    report = parse_json(payload[spec["report"]], "Original successful canonical report: " + tag)
    validate_report(report, metadata["source_commit"])
    count = len(spec["modules"])
    audit_count = len(spec["audits"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == count
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original producer canonical scope differs: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == count
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original producer first SAME-object replay scope differs: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original producer audit coverage differs: " + tag)
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original producer used a nonstandard axiom: " + tag)
    acceptance = parse_json(payload[spec["acceptance"]], "Original successful acceptance: " + tag)
    intake = parse_json(payload[spec["intake"]], "Original successful intake: " + tag)
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == spec["modules"]
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == 7
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_control = {
        **control_producer_metadata(),
        "validated_fresh_modules": list(CONTROL_PRODUCER_MODULES),
        "validated_fresh_keys": dict(CONTROL_PRODUCER_KEYS),
        "validated_audited_endpoints": list(CONTROL_PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    expected_bindings = {
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = set(build_paths(FOUNDATION))
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES]
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == {FOUNDATION: FOUNDATION_KEY}
            and intake["dependency_donors"] == {FOUNDATION: "control"}
            and intake["producer"] == acceptance["original_control_producer"] == expected_control
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == control_intake["producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == control_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == control_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == control_intake["foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(control),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(control[name], identity, "Original consumed Control file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 8
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                FOUNDATION: {name: name
                             for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]}},
            "Original producer one-Foundation custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Foundation product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original Foundation fingerprint byte identity: " + tag + "/" + name)
    check_record(control[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine Control ledger: " + tag)
    expected_live = {"donor": "control", "path": LEDGER,
                     **record(control[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in control_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False,
            "Original producer partial-ledger preservation differs: " + tag)
    source = payload[source_path(FOUNDATION)]
    require(git_blob(source) == FOUNDATION_SOURCE_BLOB
            and parser.imports(source.decode()) == ["Std"]
            and report["source_modules_sha256"][FOUNDATION] == sha(source)
            and replay_key(payload[object_stem(FOUNDATION) + ".olean"],
                           payload[object_stem(FOUNDATION) + ".trace"]) == FOUNDATION_KEY
            and acceptance["dependency_identities_unchanged"] == {FOUNDATION: {
                "source_sha256": sha(source), "accepted_key": FOUNDATION_KEY,
                "unchanged_file_count": 8}},
            "Original producer lost the accepted Foundation identity: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in control_ledger for module in spec["modules"])
            and ledger == {**control_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine Control ledger plus its fresh keys: " + tag)
    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for module in spec["modules"] for name in build_paths(module)},
        "Original accepted fresh-product records differ: " + tag)
    for module in spec["modules"]:
        data = payload[source_path(module)]
        require(git_blob(data) == spec["blobs"][module]
                and parser.imports(data.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(data)
                and payload[spec["source_checkpoints"][module]] == data,
                "Original accepted source/import/checkpoint differs: " + module)
        names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                           data.decode(), re.MULTILINE)
        require([name if name.startswith(module + ".") else module + "." + name
                 for name in names] == spec["endpoints"][module],
                "Original source audit declaration differs: " + module)
        stem = object_stem(module)
        require(replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
                == spec["keys"][module] == ledger[module],
                "Original accepted SAME-object/trace key differs: " + module)
    original_manifest = parse_json(payload[spec["packet"] + "/candidate-inputs.json"],
                                   "Original successful manifest: " + tag)
    require(original_manifest["base_commit"] == metadata["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and original_manifest["registry_key"] == spec["project"]
            and original_manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and original_manifest["workflow_path"] == spec["workflow"]
            and original_manifest["endpoints"] == spec["audits"]
            and original_manifest["expected_fresh_modules"]
                == original_manifest["expected_fresh_replays"] == count
            and original_manifest["expected_audited_endpoints"] == audit_count
            and original_manifest["expected_imported_project_modules"] == 1
            and original_manifest["accepted_dependencies"] == {FOUNDATION: FOUNDATION_KEY}
            and original_manifest["dependency_donors"] == {FOUNDATION: "control"}
            and original_manifest["donors"] == [control_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance,
            "Original producer manifest authority/scope differs: " + tag)
    require(original_manifest["targets"] == [{
        "module": module, "source_path": source_path(module),
        "source_git_blob": spec["blobs"][module],
        "source_checkpoint_path": spec["source_checkpoints"][module],
        "imports": spec["imports"][module], "endpoints": spec["endpoints"][module],
    } for module in spec["modules"]], "Original complete target metadata differs: " + tag)
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original producer registry: " + tag)
    require(list(registry) == [spec["project"]], "Original registry owner differs: " + tag)
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == spec["modules"]
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                name: module for module in spec["modules"] for name in spec["endpoints"][module]},
            "Original producer registry scope differs: " + tag)
    return report, acceptance, intake, ledger



def validate_actual_outer_common(bundle, tag, parser, old_payload, old_ledger,
                                 old_modules, old_keys, old_blobs, old_imports,
                                 old_owners, old_donor, old_provenance):
    spec = ACTUAL_PRODUCERS[tag]
    metadata = actual_donor_metadata(tag)
    payload = bundle["payload"]
    for name in [*CONTROLS, *old_owners]:
        require(payload[name] == old_payload[name],
                "Original producer changed an inherited control/owner: " + tag + "/" + name)
    report = parse_json(payload[spec["report"]], "Original complete producer report: " + tag)
    validate_report(report, metadata["source_commit"])
    count, audit_count = len(spec["modules"]), len(spec["audits"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == count
            and report["phases"]["axioms"]["endpoint_entries_checked"] == audit_count,
            "Original canonical producer scope differs: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == count
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original first SAME-object replay differs: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original audit coverage differs: " + tag)
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original producer has a nonstandard axiom: " + tag)
    acceptance = parse_json(payload[spec["acceptance"]], "Original complete acceptance: " + tag)
    intake = parse_json(payload[spec["intake"]], "Original complete intake: " + tag)
    require(isinstance(payload[spec["log"]], bytes) and len(payload[spec["log"]]) > 0,
            "Original verification log is missing: " + tag)
    product_names = {name for module in old_modules for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    require(len(product_names) == 7 * len(old_modules) and len(fresh_names) == 7 * count,
            "Original source/product coverage differs: " + tag)
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == spec["modules"]
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_product_count"] == len(product_names)
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer complete acceptance differs: " + tag)

    expected_install = {name: record(old_payload[name]) for name in product_names}
    expected_install[LEDGER] = record(old_payload[LEDGER])
    expected_live = {"donor": old_donor, "path": LEDGER,
                     **record(old_payload[LEDGER]), "entries_synthesized": 0}
    live_field = "preserved_original_live_ledger" if tag == "numeric" else "original_live_ledger"
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == old_keys
            and intake["dependency_donors"] == {module: old_donor for module in old_modules}
            and intake["installed_original_files"] == intake["validated_install_plan"]
                == expected_install
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: name for name in [source_path(module), *build_paths(module)]}
                for module in old_modules}
            and intake["used_original_files"] == {
                name: record(data) for name, data in old_payload.items()}
            and intake["live_ledger"] == acceptance[live_field] == expected_live
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == old_provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and FOUNDATION not in old_ledger,
            "Original complete input/custody/partial-ledger receipt differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original intake performed an unauthorized action: " + tag)
    for name in product_names:
        require(payload[name] == old_payload[name], "Original imported product changed: " + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original imported product fingerprint bytes: " + name)
    identities = {}
    for module in old_modules:
        source = payload[source_path(module)]
        stem = object_stem(module)
        key = replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
        require(source == old_payload[source_path(module)]
                and git_blob(source) == old_blobs[module]
                and parser.imports(source.decode()) == old_imports[module]
                and report["source_modules_sha256"][module] == sha(source)
                and key == old_keys[module],
                "Original inherited source/object/trace identity differs: " + module)
        identities[module] = {"source_sha256": sha(source), "accepted_key": key,
                              "unchanged_file_count": 8}
        if tag == "numeric":
            identities[module]["donor"] = old_donor
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original complete dependency identity receipt differs: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful live ledger: " + tag)
    require(all(module not in old_ledger for module in spec["modules"])
            and ledger == {**old_ledger, **spec["keys"]} and FOUNDATION not in ledger,
            "Original ledger is not genuine earlier ledger plus only fresh keys: " + tag)

    require(acceptance["fresh_build_products"] == {
        name: record(payload[name]) for name in fresh_names},
        "Original fresh seven-product sets differ: " + tag)
    for module in spec["modules"]:
        source = payload[source_path(module)]
        require(git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and report["source_modules_sha256"][module] == sha(source)
                and payload[spec["source_checkpoints"][module]] == source,
                "Original source/import/checkpoint differs: " + module)
        names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                           source.decode(), re.MULTILINE)
        require([name if name.startswith(module + ".") else module + "." + name
                 for name in names] == spec["endpoints"][module],
                "Original source audit declaration differs: " + module)
        stem = object_stem(module)
        require(replay_key(payload[stem + ".olean"], payload[stem + ".trace"])
                == spec["keys"][module] == ledger[module],
                "Original fresh SAME-object key differs: " + module)
    original_manifest = parse_json(payload[spec["packet"] + "/candidate-inputs.json"],
                                   "Original successful manifest: " + tag)
    require(original_manifest["base_commit"] == metadata["base_commit"]
            and original_manifest["restorer_source_git_blob"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and original_manifest["registry_key"] == spec["project"]
            and original_manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and original_manifest["workflow_path"] == spec["workflow"]
            and original_manifest["endpoints"] == spec["audits"]
            and original_manifest["expected_fresh_modules"]
                == original_manifest["expected_fresh_replays"] == count
            and original_manifest["expected_audited_endpoints"] == audit_count
            and original_manifest["expected_imported_project_modules"] == len(old_modules)
            and original_manifest["accepted_dependencies"] == old_keys
            and original_manifest["dependency_donors"] == {module: old_donor for module in old_modules}
            and original_manifest["ownership_file_blobs"] == old_owners
            and set(original_manifest["ownership_files"]) == set(old_owners)
            and original_manifest["provenance_only_modules"] == old_provenance
            and original_manifest["targets"] == [{
                "module": module, "source_path": source_path(module),
                "source_git_blob": spec["blobs"][module],
                "source_checkpoint_path": spec["source_checkpoints"][module],
                "imports": spec["imports"][module], "endpoints": spec["endpoints"][module],
            } for module in spec["modules"]],
            "Original manifest complete source/scope metadata differs: " + tag)
    for name, blob in old_owners.items():
        require(git_blob(payload[name]) == blob, "Original old ownership differs: " + name)
    registry = parse_json(payload[original_manifest["registry_path"]],
                          "Original successful registry: " + tag)
    require(list(registry) == [spec["project"]], "Original registry owner differs: " + tag)
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == spec["modules"]
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                name: module for module in spec["modules"] for name in spec["endpoints"][module]},
            "Original registry complete root/audit coverage differs: " + tag)
    return report, acceptance, intake, ledger



def validate_actual_prefix_producer(bundle, parser, authority):
    nested = bundle["nested"]
    old_payload = nested["payload"]
    old_report, old_acceptance, old_intake, old_ledger = authority.validate_precursor_producer(
        old_payload, nested["obstruction"], nested["control"],
        nested["growth"], nested["neighbour"], parser)
    old_modules = authority.PREFIX_ACCEPTED_MODULES
    old_imports = {
        FOUNDATION: ["Std"], authority.CONTROL_MODULE: [FOUNDATION],
        authority.OBSTRUCTION_MODULE: [authority.CONTROL_MODULE],
        authority.PRECURSOR_MODULE: [authority.OBSTRUCTION_MODULE],
    }
    report, acceptance, intake, ledger = validate_actual_outer_common(
        bundle, "prefix98", parser, old_payload, old_ledger,
        old_modules, authority.PREFIX_ACCEPTED_KEYS, authority.PREFIX_ACCEPTED_SOURCE_BLOBS,
        old_imports, authority.PREFIX_OWNER_PINS, "precursor", authority.PREFIX_PROVENANCE_ONLY_MODULES)
    expected_producer = {
        **authority.precursor_producer_metadata(),
        "validated_fresh_modules": list(authority.PRECURSOR_PRODUCER_MODULES),
        "validated_fresh_keys": dict(authority.PRECURSOR_PRODUCER_KEYS),
        "validated_audited_endpoints": list(authority.PRECURSOR_PRODUCER_ENDPOINTS),
        "official_acceptance": True,
    }
    require(intake["producer"] == acceptance["original_precursor_producer"] == expected_producer
            and intake["original_obstruction_producer"]
                == acceptance["original_obstruction_producer"] == old_intake["producer"],
            "Original Prefix98 immediate producer authorities differ")
    for field in ("original_control_producer", "original_growth_producer",
                  "original_neighbour_producer", "original_early_acceptance_authorities",
                  "original_foundation_authority"):
        require(intake[field] == acceptance[field] == old_intake[field],
                "Original Prefix98 inherited authority differs: " + field)
    require(intake["original_bindings"] == {
        "precursor": record(old_payload["artifact-bindings.json"]),
        "obstruction": record(nested["obstruction"]["artifact-bindings.json"]),
        "control": record(nested["control"]["artifact-bindings.json"]),
        "growth": record(nested["growth"]["artifact-bindings.json"]),
        "neighbour": record(nested["neighbour"]["artifact-bindings.json"]),
    }, "Original Prefix98 full raw binding chain differs")
    require(intake["acceptance_authorities"] == {
        FOUNDATION: authority.PRECURSOR_OBSTRUCTION_PREFIX + authority.OBSTRUCTION_CONTROL_PREFIX
            + authority.CONTROL_PRODUCER_GROWTH_PREFIX + authority.NEIGHBOUR_PREFIX + authority.FULL_REPORT,
        authority.CONTROL_MODULE: authority.PRECURSOR_OBSTRUCTION_PREFIX
            + authority.OBSTRUCTION_CONTROL_PREFIX + authority.CONTROL_PRODUCER_REPORT,
        authority.OBSTRUCTION_MODULE: authority.PRECURSOR_OBSTRUCTION_PREFIX
            + authority.OBSTRUCTION_PRODUCER_REPORT,
        authority.PRECURSOR_MODULE: authority.PRECURSOR_PRODUCER_REPORT,
    }, "Original Prefix98 complete acceptance authority paths differ")
    spec = ACTUAL_PRODUCERS["prefix98"]
    manifest = parse_json(bundle["payload"][spec["packet"] + "/candidate-inputs.json"],
                          "Original Prefix98 manifest")
    require(manifest["donors"] == [authority.precursor_producer_metadata()],
            "Original Prefix98 donor metadata differs")
    require(ACTUAL_PRODUCER_ROOT_MODULES["prefix98"]
                == [*old_modules, *spec["modules"]]
            and all(ACTUAL_ACCEPTED_KEYS[module]
                    == (authority.PREFIX_ACCEPTED_KEYS if module in old_modules else spec["keys"])[module]
                    for module in ACTUAL_PRODUCER_ROOT_MODULES["prefix98"]),
            "Selected complete Prefix98 closure differs")
    return report, acceptance, intake, ledger



def validate_actual_numeric_producer(bundle, parser):
    nested = bundle["nested"]
    old_report, old_acceptance, old_intake, old_ledger = validate_numeric_producer(nested, parser)
    old_payload = nested["payload"]
    report, acceptance, intake, ledger = validate_actual_outer_common(
        bundle, "numeric", parser, old_payload, old_ledger,
        NUMERIC_ACCEPTED_MODULES, NUMERIC_ACCEPTED_KEYS, NUMERIC_ACCEPTED_SOURCE_BLOBS,
        NUMERIC_ACCEPTED_IMPORTS, NUMERIC_OWNER_PINS, "twelve", NUMERIC_PROVENANCE_ONLY_MODULES)
    expected_producer = numeric_producer_receipt()
    history = numeric_producer_history(old_intake)
    require(intake["producer"] == acceptance["original_producer"] == expected_producer
            and acceptance["original_twelve_authority_history"] == history
            and all(intake[field] == value for field, value in history.items())
            and intake["original_binding"] == record(old_payload["artifact-bindings.json"])
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == NUMERIC_ABSENT_IMPORTS
            and acceptance["live_ledger_donor"] == "twelve"
            and all(module not in old_ledger and module not in ledger
                    for module in NUMERIC_ABSENT_IMPORTS),
            "Original Numeric full Twelve authority or partial-ledger preservation differs")
    spec = ACTUAL_PRODUCERS["numeric"]
    manifest = parse_json(bundle["payload"][spec["packet"] + "/candidate-inputs.json"],
                          "Original Numeric manifest")
    require(manifest["donors"] == [numeric_donor_metadata()]
            and manifest["live_ledger_donor"] == "twelve"
            and manifest["absent_accepted_ledger_keys"] == NUMERIC_ABSENT_IMPORTS
            and ACTUAL_PRODUCER_ROOT_MODULES["numeric"]
                == [*NUMERIC_ACCEPTED_MODULES, *spec["modules"]],
            "Original Numeric donor or complete nine-root closure differs")
    return report, acceptance, intake, ledger

def main():
    require(len(sys.argv) == 5,
            "Usage: restore_inputs.py PREFIX98_DONOR NG333_DONOR NUMERIC_DONOR RECEIPT")
    donor_args = list(map(Path, sys.argv[1:4]))
    receipt = Path(sys.argv[4]).absolute()
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == ACTUAL_PACKET, "Wrong actual-history packet path")
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-actual-nine-prefix-four-history-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_actual_producer_pins()
        require_actual_target_pins()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "Current actual-history manifest")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved clean candidate base")
        require(manifest["restorer_source_git_blob"] == git_blob(Path(__file__).read_bytes()),
                "Current restorer identity differs")
        require(manifest["registry_key"] == ACTUAL_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + ACTUAL_PROJECT + ".json"
                and manifest["workflow_path"] == ACTUAL_WORKFLOW
                and manifest["endpoints"] == ACTUAL_AUDITS
                and manifest["accepted_dependencies"] == ACTUAL_ACCEPTED_KEYS
                and manifest["dependency_donors"] == ACTUAL_MODULE_DONORS
                and manifest["donors"] == [
                    actual_donor_metadata(tag) for tag in ACTUAL_PRODUCER_TAGS]
                and manifest["ownership_file_blobs"] == ACTUAL_OWNER_PINS
                and set(manifest["ownership_files"]) == set(ACTUAL_OWNER_PINS)
                and manifest["provenance_only_modules"] == ACTUAL_PROVENANCE_ONLY_MODULES
                and manifest["live_ledger_donor"] == ACTUAL_LIVE_LEDGER_TAG
                and manifest["absent_accepted_ledger_keys"] == ACTUAL_ABSENT_IMPORTS,
                "Current scope, ownership, genuine ledger or producer metadata differs")
        for field, value in (("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                             ("expected_audited_endpoints", 2),
                             ("expected_imported_project_modules", 16)):
            require(manifest[field] == value, "Current gate scope differs: " + field)
        require(manifest["targets"] == [{
            "module": module, "source_path": source_path(module),
            "source_git_blob": ACTUAL_BLOBS[module],
            "source_checkpoint_path": ACTUAL_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
            "imports": ACTUAL_IMPORTS[module], "endpoints": ACTUAL_ENDPOINTS[module],
        } for module in ACTUAL_MODULES], "Current complete target metadata differs")
        state["target_modules"] = list(ACTUAL_MODULES)
        state["requested_new_audits"] = list(ACTUAL_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = manifest["base_commit"]
        require(manifest["authority_helpers"] == {
                    ACTUAL_PREFIX_AUTHORITY_FILE: ACTUAL_PREFIX_AUTHORITY_BLOB},
                "Original Prefix98 authority helper manifest differs")
        prefix_authority = load_actual_prefix_authority(packet)
        directories = {}
        for tag, arg in zip(ACTUAL_PRODUCER_TAGS, donor_args):
            require(not arg.is_symlink(), "Original donor directory is a symlink: " + tag)
            directories[tag] = arg.resolve(strict=True)
            require(directories[tag].is_dir(), "Original donor is not a directory: " + tag)
        bundles = {
            tag: read_actual_original_packet(directories[tag], tag, prefix_authority)
            for tag in ACTUAL_PRODUCER_TAGS}

        payloads = {tag: bundles[tag]["payload"] for tag in ACTUAL_PRODUCER_TAGS}
        for name in CONTROLS:
            checkout = regular_bytes(root, name)
            require(all(payloads[tag][name] == checkout for tag in ACTUAL_PRODUCER_TAGS),
                    "Canonical control differs across checkout/original producers: " + name)
            if name in CONTROL_PINS:
                require(sha(checkout) == CONTROL_PINS[name],
                        "Canonical control pin differs: " + name)
        require(regular_bytes(root, "lean/lean-toolchain").decode().strip() == TOOLCHAIN,
                "Pinned toolchain differs")
        parser_spec = importlib.util.spec_from_file_location(
            "serotine90_actual_history_pinned_parser", safe_path(root, "tools/lean_source.py"))
        require(parser_spec is not None and parser_spec.loader is not None,
                "Pinned source parser unavailable")
        parser = importlib.util.module_from_spec(parser_spec)
        parser_spec.loader.exec_module(parser)
        validated = {
            "prefix98": validate_actual_prefix_producer(bundles["prefix98"], parser, prefix_authority),
            "ng333": validate_actual_ng_producer(bundles["ng333"], parser),
            "numeric": validate_actual_numeric_producer(bundles["numeric"], parser),
        }

        foundation_names = [source_path(FOUNDATION), *build_paths(FOUNDATION)]
        prefix_payload = payloads["prefix98"]
        for name in foundation_names:
            require(all(payloads[tag][name] == prefix_payload[name] for tag in ACTUAL_PRODUCER_TAGS),
                    "Shared original Foundation source/product differs: " + name)
        shared = {FOUNDATION: {
            "donors": list(ACTUAL_PRODUCER_TAGS),
            "files": {name: record(prefix_payload[name]) for name in foundation_names},
        }}
        controls = {
            "prefix98": bundles["prefix98"]["nested"]["control"],
            "ng333": bundles["ng333"]["nested"]["payload"],
            "numeric": bundles["numeric"]["nested"]["originals"]["entry"]["control"],
        }
        for tag in ACTUAL_PRODUCER_TAGS:
            require(set(controls[tag]) == set(controls["prefix98"])
                    and all(controls[tag][name] == data
                            for name, data in controls["prefix98"].items()),
                    "Shared complete original Control authority differs: " + tag)
        require(len(ACTUAL_PRODUCER_ROOT_MODULES["prefix98"]) == 5
                and len(ACTUAL_PRODUCER_ROOT_MODULES["ng333"]) == 4
                and len(ACTUAL_PRODUCER_ROOT_MODULES["numeric"]) == 9,
                "Original full root closure sizes differ")
        for tag in ACTUAL_PRODUCER_TAGS:
            for module in ACTUAL_PRODUCER_ROOT_MODULES[tag]:
                source = payloads[tag][source_path(module)]
                stem = object_stem(module)
                require(git_blob(source) == ACTUAL_ACCEPTED_SOURCE_BLOBS[module]
                        and parser.imports(source.decode()) == ACTUAL_ACCEPTED_IMPORTS[module]
                        and replay_key(payloads[tag][stem + ".olean"], payloads[tag][stem + ".trace"])
                            == ACTUAL_ACCEPTED_KEYS[module],
                        "Original complete producer root identity differs: " + tag + "/" + module)

        original_ledger = validated["prefix98"][3]
        require(all(module not in original_ledger for module in ACTUAL_ABSENT_IMPORTS),
                "A separately authenticated absent import key appears in the genuine Prefix98 ledger")
        require(all(module not in original_ledger for module in ACTUAL_MODULES),
                "A fresh target key already appears in the genuine Prefix98 ledger")
        for module, key in ACTUAL_ACCEPTED_KEYS.items():
            if module in ACTUAL_ABSENT_IMPORTS:
                require(module not in original_ledger,
                        "A separately accepted key was inserted into the Prefix98 ledger: " + module)
            else:
                require(module in original_ledger and original_ledger[module] == key,
                        "A genuine Prefix98 selected key is missing or changed: " + module)

        protected = {name: regular_bytes(root, name) for name in CONTROLS}
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        for module in ACTUAL_ACCEPTED_MODULES:
            name = source_path(module)
            data = regular_bytes(root, name)
            tag = ACTUAL_MODULE_DONORS[module]
            require(data == payloads[tag][name]
                    and git_blob(data) == ACTUAL_ACCEPTED_SOURCE_BLOBS[module]
                    and parser.imports(data.decode()) == ACTUAL_ACCEPTED_IMPORTS[module],
                    "Accepted source or exact minimal closure differs: " + module)
            protected[name] = data
        for target in manifest["targets"]:
            module = target["module"]
            source = regular_bytes(root, target["source_path"])
            require(git_blob(source) == ACTUAL_BLOBS[module]
                    and parser.imports(source.decode()) == ACTUAL_IMPORTS[module],
                    "Fresh source or exact direct imports differ: " + module)
            names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                               source.decode(), re.MULTILINE)
            require([name if name.startswith(module + ".") else module + "." + name
                     for name in names] == ACTUAL_ENDPOINTS[module],
                    "Fresh source audit declaration differs: " + module)
            require(regular_bytes(root, target["source_checkpoint_path"]) == source,
                    "Fresh source/checkpoint bytes differ: " + module)
            protected[target["source_path"]] = source
            protected[target["source_checkpoint_path"]] = source
        registry_raw = regular_bytes(root, manifest["registry_path"])
        registry = parse_json(registry_raw, "Fresh actual-history registry")
        require(list(registry) == [ACTUAL_PROJECT], "Unexpected fresh registry owner")
        registry_entry = registry[ACTUAL_PROJECT]
        require(registry_entry["roots"] == registry_entry["modules"] == ACTUAL_MODULES
                and registry_entry["endpoints"] == ACTUAL_AUDITS
                and registry_entry["endpoint_modules"] == {
                    name: module for module in ACTUAL_MODULES for name in ACTUAL_ENDPOINTS[module]},
                "Fresh registry must contain exactly two roots and two audits")
        protected[manifest["registry_path"]] = registry_raw
        protected[ACTUAL_WORKFLOW] = regular_bytes(root, ACTUAL_WORKFLOW)
        for name, blob in ACTUAL_OWNER_PINS.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original owner registry changed: " + name)
            protected[name] = data
        target_products = [name for module in ACTUAL_MODULES for name in build_paths(module)]
        require(len(target_products) == len(set(target_products)) == 14,
                "Fresh two-module output coverage differs")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            existing = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in existing for module in ACTUAL_MODULES),
                    "A fresh target already has a live replay key")
        install = {
            name: payloads[ACTUAL_MODULE_DONORS[module]][actual_input_path(module, name)]
            for module in ACTUAL_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(install) == 112, "Exactly112 original build products must be selected")
        install[LEDGER] = prefix_payload[LEDGER]
        require(len(install) == 113, "Exactly112 products plus one genuine Prefix98 ledger required")
        for name, data in install.items():
            destination = safe_path(root, name)
            if destination.exists():
                require(destination.is_file() and destination.read_bytes() == data,
                        "Different preexisting installation destination: " + name)
        agents, absent_agents = agent_snapshots(
            root, list(protected) + list(install) + target_products)
        protected.update(agents)
        state["accepted_module_keys"] = dict(ACTUAL_ACCEPTED_KEYS)
        state["dependency_donors"] = dict(ACTUAL_MODULE_DONORS)
        state["producers"] = {
            tag: actual_producer_receipt(tag) for tag in ACTUAL_PRODUCER_TAGS}
        state["producer_authority_histories"] = {
            tag: actual_producer_history(tag, validated[tag][2]) for tag in ACTUAL_PRODUCER_TAGS}
        state["used_original_files"] = {
            tag: {name: record(data) for name, data in payloads[tag].items()}
            for tag in ACTUAL_PRODUCER_TAGS}
        state["original_bindings"] = {
            tag: record(payloads[tag]["artifact-bindings.json"])
            for tag in ACTUAL_PRODUCER_TAGS}
        state["preserved_original_ledgers"] = {
            tag: {"path": LEDGER, **record(payloads[tag][LEDGER]), "installed_live": tag == "prefix98"}
            for tag in ACTUAL_PRODUCER_TAGS}
        state["shared_original_source_product_sets"] = shared
        state["dependency_original_files"] = {
            module: {name: actual_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in ACTUAL_ACCEPTED_MODULES}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "prefix98", "path": LEDGER, **record(prefix_payload[LEDGER]),
            "entries_synthesized": 0,
        }
        state["absent_accepted_ledger_keys"] = list(ACTUAL_ABSENT_IMPORTS)
        state["foundation_entry_present_in_original_ledger"] = False
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(ACTUAL_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "All three genuine successful producer artifact identities and recorded ZIP digests "
            "are pinned. Each extracted directory is authenticated by its original binding and "
            "every bound file, including the complete Prefix/Precursor/Obstruction, "
            "NG and Numeric/Twelve/Entry/Ten/OddEven authorities and their earlier chains. "
            "This reader does not claim to rehash unavailable ZIP transport bytes.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data,
                    "Installed original bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(),
                    "Intake created an instruction file: " + name)
        require(regular_bytes(root, LEDGER) == prefix_payload[LEDGER]
                and parse_json(regular_bytes(root, LEDGER), "Preserved genuine Prefix98 ledger")
                    == original_ledger,
                "Original Prefix98 ledger bytes changed")
        for name in target_products:
            require(not safe_path(root, name).exists(),
                    "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in ACTUAL_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 112,
                "Original product fingerprint coverage differs")
        state["status"] = ACTUAL_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": ACTUAL_SUCCESS, "receipt": str(receipt),
            "target_modules": ACTUAL_MODULES, "accepted_dependency_modules": 16,
            "installed_build_products": 112, "installed_original_files": 113,
            "live_ledger_donor": "prefix98",
            "validated_original_producers": {
                tag: {
                    "modules": len(ACTUAL_PRODUCERS[tag]["modules"]),
                    "audits": len(ACTUAL_PRODUCERS[tag]["audits"]),
                } for tag in ACTUAL_PRODUCER_TAGS
            },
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
