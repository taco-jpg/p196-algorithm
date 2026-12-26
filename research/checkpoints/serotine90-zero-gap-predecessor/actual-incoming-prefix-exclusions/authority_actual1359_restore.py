#!/usr/bin/env python3
"""Restore seven original Foundation products and the genuine Control83 ledger.

Three fresh entry/parity/descent roots share the accepted Foundation input.
The complete original Control/Growth/Neighbour/Foundation authority is retained.
Pending fresh sources, Descent audits and the candidate base fail closed.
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

# Current selected packet: three fresh roots over the single original Foundation.
# The historical producer configuration and all readers above remain unchanged.
NG_FIRST_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
NG_SECOND_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
NG_THIRD_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
NG_HISTORY_MODULES = [NG_FIRST_MODULE, NG_SECOND_MODULE, NG_THIRD_MODULE]
NG_HISTORY_BLOBS = {
    NG_FIRST_MODULE: "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
    NG_SECOND_MODULE: "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
    NG_THIRD_MODULE: "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
}
NG_HISTORY_IMPORTS = {
    NG_FIRST_MODULE: [FOUNDATION],
    NG_SECOND_MODULE: [NG_FIRST_MODULE],
    NG_THIRD_MODULE: [FOUNDATION],
}
NG_HISTORY_ENDPOINTS = {
    NG_FIRST_MODULE: [NG_FIRST_MODULE + ".nine_nine_ten_nine_nongrowth_predecessor_entry"],
    NG_SECOND_MODULE: [NG_SECOND_MODULE + ".nine_nine_ten_nine_two_predecessor_structure"],
    NG_THIRD_MODULE: [NG_THIRD_MODULE + ".thirteen_five_nine_predecessor_entry"],
}
NG_HISTORY_AUDIT_COUNT = 3
NG_HISTORY_AUDITS = (
    [name for module in NG_HISTORY_MODULES for name in NG_HISTORY_ENDPOINTS[module]]
    if all(isinstance(NG_HISTORY_ENDPOINTS[module], list)
           for module in NG_HISTORY_MODULES) else None)
NG_HISTORY_ACCEPTED_MODULES = [FOUNDATION]
NG_HISTORY_ACCEPTED_KEYS = {FOUNDATION: FOUNDATION_KEY}
NG_HISTORY_ACCEPTED_SOURCE_BLOBS = {FOUNDATION: FOUNDATION_SOURCE_BLOB}
NG_HISTORY_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history"
NG_HISTORY_RUNTIME = "serotine90-nongrowth-predecessor-history"
NG_HISTORY_PROJECT = "Actual196ZeroGapNongrowthPredecessorHistory"
NG_HISTORY_WORKFLOW = ".github/workflows/research-serotine90-nongrowth-predecessor-history.yml"
NG_HISTORY_SUCCESS = "EXACT_ACCEPTED_NONGROWTH_PREDECESSOR_HISTORY_IMPORT_READY"
NG_HISTORY_OWNER_PINS = dict(OWNER_PINS)
NG_HISTORY_PROVENANCE_ONLY_MODULES = [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES]


def require_ng_history_target_pins():
    require(NG_HISTORY_MODULES == [NG_FIRST_MODULE, NG_SECOND_MODULE, NG_THIRD_MODULE]
            and NG_HISTORY_ACCEPTED_MODULES == [FOUNDATION]
            and NG_HISTORY_ACCEPTED_KEYS == {FOUNDATION: FOUNDATION_KEY}
            and NG_HISTORY_ACCEPTED_SOURCE_BLOBS == {FOUNDATION: FOUNDATION_SOURCE_BLOB}
            and NG_HISTORY_IMPORTS == {
                NG_FIRST_MODULE: [FOUNDATION], NG_SECOND_MODULE: [NG_FIRST_MODULE],
                NG_THIRD_MODULE: [FOUNDATION]}
            and NG_HISTORY_OWNER_PINS == OWNER_PINS and len(NG_HISTORY_OWNER_PINS) == 1
            and NG_HISTORY_PROVENANCE_ONLY_MODULES
                == [CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES],
            "NG-history scope must be three fresh roots and one accepted Foundation")
    require(set(NG_HISTORY_BLOBS) == set(NG_HISTORY_MODULES),
            "Fresh source pin coverage differs")
    for module, blob in NG_HISTORY_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved reviewed fresh source pin: " + module)
    require(NG_HISTORY_ENDPOINTS == {
        NG_FIRST_MODULE: [NG_FIRST_MODULE + ".nine_nine_ten_nine_nongrowth_predecessor_entry"],
        NG_SECOND_MODULE: [NG_SECOND_MODULE + ".nine_nine_ten_nine_two_predecessor_structure"],
        NG_THIRD_MODULE: [NG_THIRD_MODULE + ".thirteen_five_nine_predecessor_entry"],
    }, "Different reviewed NG-history audit ordering")
    require(NG_HISTORY_AUDIT_COUNT == 3
            and isinstance(NG_HISTORY_AUDITS, list)
            and NG_HISTORY_AUDITS == [
                name for module in NG_HISTORY_MODULES
                for name in NG_HISTORY_ENDPOINTS[module]]
            and len(NG_HISTORY_AUDITS) == len(set(NG_HISTORY_AUDITS)) == 3,
            "Exactly three reviewed fresh audits are required")


def ng_history_input_path(module, relative):
    require(module == FOUNDATION
            and relative in [source_path(FOUNDATION), *build_paths(FOUNDATION)],
            "Only the original Foundation source and seven products may be selected")
    return relative



# Five fresh roots over three original NG-history inputs; no historical helper changes.
PROFILE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles"

PROFILE_RUNTIME = "serotine90-two-seven-seven-seven-profiles"

PROFILE_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenProfiles"

PROFILE_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-profiles.yml"

PROFILE_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_PROFILE_INPUTS_READY"

PROFILE_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl"
]

PROFILE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "09d0e18f70409665b785a93f207a719415849616",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "a86f79d4e85c89f8a25bddd596549ba0df740cc0",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "5b01f47ef064b512d81d55d26cb0eff29bd5b8d4",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "9edc5a1a82576d795245f45dd58c701c52ddf4cf"
}

PROFILE_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": [
        "Std"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

PROFILE_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor.two_seven_seven_seven_nongrowth_predecessor_entry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor.two_seven_seven_seven_growth_predecessor_entry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth.nongrowth_fourth_five_affine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical.nongrowth_fourth_five_affine_actual_cuts"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl.growing_two_seven_seven_seven_second_fourteen_control"
    ]
}

PROFILE_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor.two_seven_seven_seven_nongrowth_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor.two_seven_seven_seven_growth_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth.nongrowth_fourth_five_affine",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical.nongrowth_fourth_five_affine_actual_cuts",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl.growing_two_seven_seven_seven_second_fourteen_control"
]

PROFILE_ACCEPTED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
]

PROFILE_ACCEPTED_KEYS = {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0"
}

PROFILE_ACCEPTED_SOURCE_BLOBS = {
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729"
}

PROFILE_ACCEPTED_IMPORTS = {
    "P196.Foundations.LychrelDigitSums": [
        "Std"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
    ]
}

PROFILE_OWNER_PINS = {
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
    "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174"
}

PROFILE_PROVENANCE_ONLY_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "P196.Foundations.IncomingCarry",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
]

PROFILE_ABSENT_IMPORTS = [
    "P196.Foundations.LychrelDigitSums"
]

PROFILE_PRODUCT_PINS = {
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean": {
        "bytes": 13922984,
        "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean.hash": {
        "bytes": 19,
        "sha256": "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean": {
        "bytes": 197148,
        "sha256": "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.ilean.hash": {
        "bytes": 19,
        "sha256": "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"
    },
    "lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.trace": {
        "bytes": 24198,
        "sha256": "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"
    },
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c": {
        "bytes": 531975,
        "sha256": "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"
    },
    "lean/.lake/build/ir/P196/Foundations/LychrelDigitSums.c.hash": {
        "bytes": 20,
        "sha256": "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean": {
        "bytes": 593600,
        "sha256": "c727db22fd0e0aca4e227bc3c20b4eff13af86eb629a285c3c70a7f4371462d3"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.olean.hash": {
        "bytes": 19,
        "sha256": "ae004631c9a5782615d5c6bb20390d760f03a666182da6c17816e1bc73db943c"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean": {
        "bytes": 27884,
        "sha256": "f3be6acc8abc7b8ef2989505667dbd1dacfc2a3b06ecf3187a54f1f00a800354"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.ilean.hash": {
        "bytes": 20,
        "sha256": "8b923ad81fe544f5e5d63fb8ce7a67ee3fb322b55ebdb395e46d28bbf7021433"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.trace": {
        "bytes": 943,
        "sha256": "18f36f50d362ede1af1687091d413553190a2831b01656bbb212a077b09f7292"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c": {
        "bytes": 1337,
        "sha256": "03d0b59865721af36bdafb2b714d38528eb3c3748ec0988ec18d5146e2b5d905"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.c.hash": {
        "bytes": 20,
        "sha256": "8485282c2c03ba7faea6a96af03ed3b6b6d70327ab1bf055139159eacffd1f30"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean": {
        "bytes": 1384760,
        "sha256": "ae8be9f3349d8d1740e1a094e0190a42300707181483c0f326edcb9de9d89f99"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.olean.hash": {
        "bytes": 20,
        "sha256": "3eaacae3eeb177f77825db85512f3eb91b3a8ddf792238fa8dc9e503cc869dd9"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean": {
        "bytes": 80253,
        "sha256": "d0f3d4f216fd60af8ff41d2aad1401dedb1f4d6d2ef1148aa9932efbd6210e98"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.ilean.hash": {
        "bytes": 19,
        "sha256": "65a2b7a4326ad8eabbcdb940fc60a39a65bf3d06f4e08f272da5abccd6c1ef9a"
    },
    "lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.trace": {
        "bytes": 922,
        "sha256": "cc484a67007e7de82c9fb5ed26bec73fd57d29d17a2fe3d629eb429bf98d76cb"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c": {
        "bytes": 1457,
        "sha256": "e4cb45fce2d5fcbf5c5927632f89d935dbcc90e827bc9abe2401ebb14b9d8ee7"
    },
    "lean/.lake/build/ir/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.c.hash": {
        "bytes": 19,
        "sha256": "92fc3b56e75b2b60852a45a9bfbf950b4942fd313694d04013c95bc3b90f64be"
    }
}

NG_PRODUCER = {
    "metadata": {
        "tag": "ng_history",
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
            "sha256": "a3ec24e64438ce08afd79bced1b0b5fdd92757f67b0f9e4c7058bee2817aa772"
        },
        "report_pin": {
            "bytes": 814553,
            "sha256": "b668995e31bc3526fb137243338bb0b0ec96864e8b3bdecc641f703f8828f9ae"
        },
        "acceptance_pin": {
            "bytes": 18259,
            "sha256": "8e8371dd3f81d2acc22e51daab6bef8f60415845757dcff82e67b63d82127660"
        },
        "ledger_pin": {
            "bytes": 3596,
            "sha256": "cd3939f726b059fbe786b6982141b79221d5b4dab97cfa53be841195f6efa3fa"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237"
        },
        "expected_fresh_modules": 3,
        "expected_fresh_replays": 3,
        "expected_audited_endpoints": 3
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
            "P196.Foundations.LychrelDigitSums"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry"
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
        "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineNongrowthPredecessor.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineSecondPredecessor.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapThirteenFiveNinePredecessor.lean.txt"
    }
}

def ng_producer_metadata():
    return dict(NG_PRODUCER["metadata"])


def ng_producer_receipt():
    return {
        **ng_producer_metadata(),
        "validated_fresh_modules": list(NG_PRODUCER["modules"]),
        "validated_fresh_keys": dict(NG_PRODUCER["keys"]),
        "validated_audited_endpoints": list(NG_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_ng_producer_pins():
    require_control_producer_acceptance_pins()
    require_ng_history_target_pins()
    spec = NG_PRODUCER
    metadata = ng_producer_metadata()
    require(spec["modules"] == NG_HISTORY_MODULES
            and spec["blobs"] == NG_HISTORY_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == NG_HISTORY_IMPORTS
            and spec["endpoints"] == NG_HISTORY_ENDPOINTS
            and spec["audits"] == NG_HISTORY_AUDITS
            and spec["project"] == NG_HISTORY_PROJECT
            and spec["packet"] == NG_HISTORY_PACKET
            and spec["runtime"] == NG_HISTORY_RUNTIME
            and spec["workflow"] == NG_HISTORY_WORKFLOW
            and spec["success"] == NG_HISTORY_SUCCESS,
            "Original accepted NG-history source or scope differs")
    require(metadata["tag"] == "ng_history"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 3
            and metadata["expected_audited_endpoints"] == 3
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original NG3/3/3 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original NG commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original NG identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original NG artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original NG raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original NG wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original NG wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original NG key or checkpoint path differs: " + module)


def require_profile_target_pins():
    require(len(PROFILE_MODULES) == len(set(PROFILE_MODULES)) == 5
            and set(PROFILE_BLOBS) == set(PROFILE_IMPORTS) == set(PROFILE_ENDPOINTS)
                == set(PROFILE_MODULES)
            and len(PROFILE_AUDITS) == len(set(PROFILE_AUDITS)) == 5
            and PROFILE_AUDITS == [
                name for module in PROFILE_MODULES for name in PROFILE_ENDPOINTS[module]]
            and all(len(PROFILE_ENDPOINTS[module]) == 1 for module in PROFILE_MODULES),
            "Exactly five profile/fourth/control roots and five ordered audits are required")
    for blob in PROFILE_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved fresh profile source")
    require(PROFILE_ACCEPTED_MODULES == [FOUNDATION, NG_FIRST_MODULE, NG_SECOND_MODULE]
            and PROFILE_ACCEPTED_KEYS == {
                FOUNDATION: FOUNDATION_KEY,
                **{module: NG_PRODUCER["keys"][module]
                   for module in (NG_FIRST_MODULE, NG_SECOND_MODULE)}}
            and PROFILE_ACCEPTED_SOURCE_BLOBS == {
                FOUNDATION: FOUNDATION_SOURCE_BLOB,
                **{module: NG_PRODUCER["blobs"][module]
                   for module in (NG_FIRST_MODULE, NG_SECOND_MODULE)}}
            and PROFILE_ACCEPTED_IMPORTS == {
                FOUNDATION: ["Std"], NG_FIRST_MODULE: [FOUNDATION],
                NG_SECOND_MODULE: [NG_FIRST_MODULE]}
            and PROFILE_OWNER_PINS == {
                **OWNER_PINS,
                "lean/registry.d/" + NG_PRODUCER["project"] + ".json":
                    NG_PRODUCER["fixed_files"]["lean/registry.d/" + NG_PRODUCER["project"] + ".json"]}
            and len(PROFILE_OWNER_PINS) == 2
            and PROFILE_ABSENT_IMPORTS == [FOUNDATION]
            and PROFILE_PROVENANCE_ONLY_MODULES
                == [NG_THIRD_MODULE, CONTROL_MODULE, *CONTROL_PROVENANCE_ONLY_MODULES],
            "Exact three-input/two-owner original scope differs")
    require(set(PROFILE_PRODUCT_PINS) == {
                name for module in PROFILE_ACCEPTED_MODULES for name in build_paths(module)}
            and len(PROFILE_PRODUCT_PINS) == 21,
            "Exactly21 original product identities are required")
    for name, pin in PROFILE_PRODUCT_PINS.items():
        require(set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Invalid original product pin: " + name)
    seen = set()
    todo = list(PROFILE_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in PROFILE_IMPORTS:
            imports = PROFILE_IMPORTS[module]
        else:
            require(module in PROFILE_ACCEPTED_IMPORTS,
                    "Unexpected project dependency: " + module)
            imports = PROFILE_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(PROFILE_MODULES) | set(PROFILE_ACCEPTED_MODULES),
            "Fresh five/original three dependency closure differs")


def profile_input_path(module, relative):
    require(module in PROFILE_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected selected original input path")
    return relative


def read_ng_producer_packet(directory):
    require_ng_producer_pins()
    spec = NG_PRODUCER
    metadata = ng_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful NG binding")
    binding = parse_json(raw_binding, "Original successful NG binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original NG producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential NG binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original NG member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original NG raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original NG wrapper differs: " + name)
    prefix = "original/control/"
    control, control_binding, growth, growth_binding, neighbour, neighbour_binding = (
        read_control_producer_packet(safe_path(directory, prefix)))
    for name, data in control.items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer NG binding lost nested original authority: " + prefix + name)
    return {
        "payload": payload, "binding": binding,
        "nested": {
            "payload": control, "binding": control_binding,
            "growth": growth, "growth_binding": growth_binding,
            "neighbour": neighbour, "neighbour_binding": neighbour_binding,
        },
    }

def validate_ng_producer(bundle, parser):
    tag = "ng_history"
    spec = NG_PRODUCER
    metadata = ng_producer_metadata()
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



# One fresh continuation over four accepted inputs from the complete original PROFILE producer.
CONTINUATION_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation"

CONTINUATION_RUNTIME = "serotine90-two-seven-seven-seven-nine-continuation"

CONTINUATION_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenNineContinuation"

CONTINUATION_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-nine-continuation.yml"

CONTINUATION_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_NINE_CONTINUATION_INPUTS_READY"

CONTINUATION_G_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor"

CONTINUATION_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"
]

CONTINUATION_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30"
}

CONTINUATION_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor"
    ]
}

CONTINUATION_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation.growth_two_nongrowth_nine_fifth_entry"
    ]
}

CONTINUATION_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation.growth_two_nongrowth_nine_fifth_entry"
]

PROFILE_PRODUCER = {
    "metadata": {
        "tag": "profiles",
        "id": 17852460183,
        "run_id": 51793894447,
        "run_attempt": 1,
        "name": "serotine90-two-seven-seven-seven-profiles-evidence-51793894447-1",
        "source_commit": "025faf2dfaa4ee9560bcbc4c6577b56ae3ec592d",
        "base_commit": "326c8459d1610e8ce630832cb685310debf66e17",
        "zip_bytes": 69945863,
        "sha256": "39eb8d5bd3a0b47508ee23b0f8d2b663a741e183d9bb0b16d7fbd91cdd4c86d4",
        "binding_count": 758,
        "binding_pin": {
            "bytes": 196408,
            "sha256": "b7b3d5f42b36ba40bb2d5a9cbbd3f1ae3842a582b060123d9355ab645f2045b2"
        },
        "report_pin": {
            "bytes": 817527,
            "sha256": "76e28f9fe371bc358b4989dadc30263d8976365d4bda1d81d23a18b2021dcc79"
        },
        "acceptance_pin": {
            "bytes": 26804,
            "sha256": "1f4c3a6132592d4ef1af71cd91ed99f07b20bfce6faa2f5dc8511190170498e2"
        },
        "ledger_pin": {
            "bytes": 4329,
            "sha256": "f3e4979ce461cdfa6b71e83779d27d440ea17e8bccfe4ff923795d9e373eb2c3"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "09d0e18f70409665b785a93f207a719415849616",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "a86f79d4e85c89f8a25bddd596549ba0df740cc0",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "5b01f47ef064b512d81d55d26cb0eff29bd5b8d4",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "9edc5a1a82576d795245f45dd58c701c52ddf4cf"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "01f7f6c52b097588b782cc8d489b1e165679b9974aecaacd0643917a4a46ea2a",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "72c0a36d14f809b611748d16a6e7151b34e46f63e823749273bba8d4e2b779cc",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "c215a8e47be6e34374cdd411a3265f07f245f19ce2537cdb62264e2b3573a425",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "06d8214487f1a21832b52930b58384877166b941d24ed61823200f8143272c45"
        },
        "expected_fresh_modules": 5,
        "expected_fresh_replays": 5,
        "expected_audited_endpoints": 5
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "09d0e18f70409665b785a93f207a719415849616",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "a86f79d4e85c89f8a25bddd596549ba0df740cc0",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "5b01f47ef064b512d81d55d26cb0eff29bd5b8d4",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "9edc5a1a82576d795245f45dd58c701c52ddf4cf"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "01f7f6c52b097588b782cc8d489b1e165679b9974aecaacd0643917a4a46ea2a",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "72c0a36d14f809b611748d16a6e7151b34e46f63e823749273bba8d4e2b779cc",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "c215a8e47be6e34374cdd411a3265f07f245f19ce2537cdb62264e2b3573a425",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "06d8214487f1a21832b52930b58384877166b941d24ed61823200f8143272c45"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": [
            "Std"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor.two_seven_seven_seven_nongrowth_predecessor_entry"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor.two_seven_seven_seven_growth_predecessor_entry"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth.nongrowth_fourth_five_affine"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical.nongrowth_fourth_five_affine_actual_cuts"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl.growing_two_seven_seven_seven_second_fourteen_control"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor.two_seven_seven_seven_nongrowth_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor.two_seven_seven_seven_growth_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth.nongrowth_fourth_five_affine",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical.nongrowth_fourth_five_affine_actual_cuts",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl.growing_two_seven_seven_seven_second_fourteen_control"
    ],
    "project": "Actual196ZeroGapTwoSevenSevenSevenProfiles",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles",
    "runtime": "serotine90-two-seven-seven-seven-profiles",
    "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-profiles.yml",
    "report": "serotine90-two-seven-seven-seven-profiles-verification.json",
    "acceptance": "serotine90-two-seven-seven-seven-profiles-acceptance.json",
    "intake": "serotine90-two-seven-seven-seven-profiles-intake.json",
    "log": "serotine90-two-seven-seven-seven-profiles-verification.log",
    "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_PROFILE_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/restore_inputs.py": "0ccd4dac076e45e89474f75b7345fc6651e704bf",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/candidate-inputs.json": "f03c8430cc71ae8e52aab865863fc6bc53b68b70",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/preflight.py": "4f36092789a4ff8432843ed362d8fcc9c85aa6b5",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/check_result.py": "0c82f7e9da3719fee1bada8eb47851165107411b",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/collect_evidence.py": "93c6ba69ab1e9142fd6b5ab5054b0460dad51e8e",
        ".github/workflows/research-serotine90-two-seven-seven-seven-profiles.yml": "931548c540be0a1db3df4fa9f1abf0b9c6d3989e",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/ZeroGapTwoSevenSevenSevenPredecessor.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/ZeroGapTwoSevenSevenSevenGrowthPredecessor.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/ZeroGapTwoSevenSevenSevenEarlierFourth.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/ZeroGapTwoSevenSevenSevenEarlierFourthPhysical.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-profiles/ZeroGapTwoSevenSevenSevenSecondFourteenControl.lean.txt"
    }
}

CONTINUATION_ACCEPTED_MODULES = [*PROFILE_ACCEPTED_MODULES, CONTINUATION_G_MODULE]
CONTINUATION_ACCEPTED_KEYS = {
    **PROFILE_ACCEPTED_KEYS,
    CONTINUATION_G_MODULE: PROFILE_PRODUCER["keys"][CONTINUATION_G_MODULE],
}
CONTINUATION_ACCEPTED_SOURCE_BLOBS = {
    **PROFILE_ACCEPTED_SOURCE_BLOBS,
    CONTINUATION_G_MODULE: PROFILE_PRODUCER["blobs"][CONTINUATION_G_MODULE],
}
CONTINUATION_ACCEPTED_IMPORTS = {
    **PROFILE_ACCEPTED_IMPORTS,
    CONTINUATION_G_MODULE: [NG_SECOND_MODULE],
}
CONTINUATION_OWNER_PINS = {
    **PROFILE_OWNER_PINS,
    "lean/registry.d/" + PROFILE_PROJECT + ".json":
        PROFILE_PRODUCER["fixed_files"]["lean/registry.d/" + PROFILE_PROJECT + ".json"],
}
CONTINUATION_PROVENANCE_ONLY_MODULES = [
    module for module in [*PROFILE_MODULES, *PROFILE_PROVENANCE_ONLY_MODULES]
    if module not in CONTINUATION_ACCEPTED_MODULES
]
CONTINUATION_ABSENT_IMPORTS = [FOUNDATION]

def profile_producer_metadata():
    return dict(PROFILE_PRODUCER["metadata"])



def profile_producer_receipt():
    return {
        **profile_producer_metadata(),
        "validated_fresh_modules": list(PROFILE_PRODUCER["modules"]),
        "validated_fresh_keys": dict(PROFILE_PRODUCER["keys"]),
        "validated_audited_endpoints": list(PROFILE_PRODUCER["audits"]),
        "official_acceptance": True,
    }



def require_profile_producer_pins():
    require_ng_producer_pins()
    require_profile_target_pins()
    spec = PROFILE_PRODUCER
    metadata = profile_producer_metadata()
    require(spec["modules"] == PROFILE_MODULES
            and spec["blobs"] == PROFILE_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == PROFILE_IMPORTS
            and spec["endpoints"] == PROFILE_ENDPOINTS
            and spec["audits"] == PROFILE_AUDITS
            and spec["project"] == PROFILE_PROJECT
            and spec["packet"] == PROFILE_PACKET
            and spec["runtime"] == PROFILE_RUNTIME
            and spec["workflow"] == PROFILE_WORKFLOW
            and spec["success"] == PROFILE_SUCCESS,
            "Original accepted PROFILE source or scope differs")
    require(metadata["tag"] == "profiles"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 5
            and metadata["expected_audited_endpoints"] == 5
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original PROFILE5/5/5 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original PROFILE commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original PROFILE identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original PROFILE artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original PROFILE raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original PROFILE wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original PROFILE wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original PROFILE key or checkpoint path differs: " + module)


def require_continuation_target_pins():
    require(CONTINUATION_MODULES == [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"]
            and set(CONTINUATION_BLOBS) == set(CONTINUATION_IMPORTS)
                == set(CONTINUATION_ENDPOINTS) == set(CONTINUATION_MODULES)
            and CONTINUATION_IMPORTS == {
                CONTINUATION_MODULES[0]: [CONTINUATION_G_MODULE]}
            and CONTINUATION_ENDPOINTS == {
                CONTINUATION_MODULES[0]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation.growth_two_nongrowth_nine_fifth_entry"]}
            and CONTINUATION_AUDITS == CONTINUATION_ENDPOINTS[CONTINUATION_MODULES[0]],
            "Exactly one continuation root and one ordered audit are required")
    for blob in CONTINUATION_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved fresh continuation source")
    require(CONTINUATION_G_MODULE == PROFILE_MODULES[1]
            and CONTINUATION_ACCEPTED_MODULES
                == [*PROFILE_ACCEPTED_MODULES, CONTINUATION_G_MODULE]
            and len(CONTINUATION_ACCEPTED_MODULES)
                == len(set(CONTINUATION_ACCEPTED_MODULES)) == 4
            and CONTINUATION_ACCEPTED_KEYS == {
                **PROFILE_ACCEPTED_KEYS,
                CONTINUATION_G_MODULE: PROFILE_PRODUCER["keys"][CONTINUATION_G_MODULE]}
            and CONTINUATION_ACCEPTED_SOURCE_BLOBS == {
                **PROFILE_ACCEPTED_SOURCE_BLOBS,
                CONTINUATION_G_MODULE: PROFILE_PRODUCER["blobs"][CONTINUATION_G_MODULE]}
            and CONTINUATION_ACCEPTED_IMPORTS == {
                **PROFILE_ACCEPTED_IMPORTS,
                CONTINUATION_G_MODULE: [NG_SECOND_MODULE]}
            and CONTINUATION_OWNER_PINS == {
                **PROFILE_OWNER_PINS,
                "lean/registry.d/" + PROFILE_PROJECT + ".json":
                    PROFILE_PRODUCER["fixed_files"]["lean/registry.d/" + PROFILE_PROJECT + ".json"]}
            and len(CONTINUATION_OWNER_PINS) == 3
            and CONTINUATION_ABSENT_IMPORTS == [FOUNDATION]
            and CONTINUATION_PROVENANCE_ONLY_MODULES == [
                module for module in [*PROFILE_MODULES, *PROFILE_PROVENANCE_ONLY_MODULES]
                if module not in CONTINUATION_ACCEPTED_MODULES]
            and len(CONTINUATION_PROVENANCE_ONLY_MODULES)
                == len(set(CONTINUATION_PROVENANCE_ONLY_MODULES)) == 9,
            "Exact four-input/three-owner original continuation scope differs")
    seen = set()
    todo = list(CONTINUATION_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in CONTINUATION_IMPORTS:
            imports = CONTINUATION_IMPORTS[module]
        else:
            require(module in CONTINUATION_ACCEPTED_IMPORTS,
                    "Unexpected continuation dependency: " + module)
            imports = CONTINUATION_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(CONTINUATION_MODULES) | set(CONTINUATION_ACCEPTED_MODULES),
            "Fresh one/original four dependency closure differs")


def continuation_input_path(module, relative):
    require(module in CONTINUATION_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected continuation original input path")
    return relative


def read_profile_producer_packet(directory):
    require_profile_producer_pins()
    spec = PROFILE_PRODUCER
    metadata = profile_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful PROFILE binding")
    binding = parse_json(raw_binding, "Original successful PROFILE binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original PROFILE producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential PROFILE binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original PROFILE member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original PROFILE raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original PROFILE wrapper differs: " + name)
    prefix = "original/ng_history/"
    nested = read_ng_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer PROFILE binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}

def validate_profile_producer(bundle, parser):
    tag = "profiles"
    spec = PROFILE_PRODUCER
    metadata = profile_producer_metadata()
    payload = bundle["payload"]
    ng_bundle = bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    ng_report, ng_acceptance, ng_intake, ng_ledger = validate_ng_producer(ng_bundle, parser)
    original_names = [*CONTROLS, *PROFILE_OWNER_PINS]
    for module in PROFILE_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == ng_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 21
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_ng = ng_producer_receipt()
    expected_bindings = {
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in PROFILE_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(PROFILE_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == PROFILE_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "ng_history" for module in PROFILE_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_ng_history_producer"] == expected_ng
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == ng_intake["producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == ng_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == ng_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == ng_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == ng_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: "original/control/" + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                NG_FIRST_MODULE: NG_PRODUCER["report"],
                NG_SECOND_MODULE: NG_PRODUCER["report"]}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(ng_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(ng_payload[name], identity, "Original consumed NG file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 22
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: profile_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in PROFILE_ACCEPTED_MODULES},
            "Original producer three-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(ng_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine NG ledger: " + tag)
    expected_live = {"donor": "ng_history", "path": LEDGER,
                     **record(ng_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in ng_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == PROFILE_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in PROFILE_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = PROFILE_ACCEPTED_KEYS[module]
        require(git_blob(source) == PROFILE_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == PROFILE_ACCEPTED_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in ng_ledger for module in spec["modules"])
            and ledger == {**ng_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine NG ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 3
            and original_manifest["accepted_dependencies"] == PROFILE_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "ng_history" for module in PROFILE_ACCEPTED_MODULES}
            and original_manifest["donors"] == [ng_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == PROFILE_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(PROFILE_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "ng_history"
            and original_manifest["absent_accepted_ledger_keys"] == PROFILE_ABSENT_IMPORTS,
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


# One fresh sixth/lookahead source over the complete original NineContinuation authority.
SIXTH_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation"

SIXTH_RUNTIME = "serotine90-two-seven-seven-seven-sixth-continuation"

SIXTH_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenSixthContinuation"

SIXTH_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-sixth-continuation.yml"

SIXTH_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_SIXTH_CONTINUATION_INPUTS_READY"

SIXTH_NINE_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"

SIXTH_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"
]

SIXTH_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c"
}

SIXTH_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

SIXTH_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_step",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_two_nines_sixth_cases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_lookahead"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_nine_strip_four_marker",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_no_four_after_two_exit"
    ]
}

SIXTH_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_step",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_two_nines_sixth_cases",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_lookahead",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_nine_strip_four_marker",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_no_four_after_two_exit"
]

CONTINUATION_PRODUCER = {
    "metadata": {
        "tag": "continuation",
        "id": 17852063119,
        "run_id": 51796185368,
        "run_attempt": 1,
        "name": "serotine90-two-seven-seven-seven-nine-continuation-evidence-51796185368-1",
        "source_commit": "322f1e9450bb1cb1744d59d3c9005bbe96b0c550",
        "base_commit": "85c4bf368e79456f6ecdcc100c29222ff335be7b",
        "zip_bytes": 76672860,
        "sha256": "d1446061af460e89c055695a7565e88392d4b28ee0e4e3915fa7444fd5ca8b75",
        "binding_count": 839,
        "binding_pin": {
            "bytes": 227423,
            "sha256": "60bcbeae07f8abec4c038eb1e2c1264261c66733281bd4feb7c44c203ced99bf"
        },
        "report_pin": {
            "bytes": 815365,
            "sha256": "75bf852744db06d0ff38b7ccb2723c608d73b91033f0548b93aa286b18f96ade"
        },
        "acceptance_pin": {
            "bytes": 23395,
            "sha256": "5ea07274f87e67eec44af3b5e3d8b53930c8644738055f8bdbb0ee2f4641335f"
        },
        "ledger_pin": {
            "bytes": 4475,
            "sha256": "373cf55c8dd51a09e430507e43ee8f7de5880b25a6dc3a7d62a54cb8af804259"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 1
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation.growth_two_nongrowth_nine_fifth_entry"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation.growth_two_nongrowth_nine_fifth_entry"
    ],
    "project": "Actual196ZeroGapTwoSevenSevenSevenNineContinuation",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation",
    "runtime": "serotine90-two-seven-seven-seven-nine-continuation",
    "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-nine-continuation.yml",
    "report": "serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    "acceptance": "serotine90-two-seven-seven-seven-nine-continuation-acceptance.json",
    "intake": "serotine90-two-seven-seven-seven-nine-continuation-intake.json",
    "log": "serotine90-two-seven-seven-seven-nine-continuation-verification.log",
    "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_NINE_CONTINUATION_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/restore_inputs.py": "6e899a704873394fc099faafd04827e057eaf47b",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/candidate-inputs.json": "40dee5bb3aa89915efe15232037e399e9270e717",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/preflight.py": "be52bd0b5fe28f59b5470c222cca8e34880186a4",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/check_result.py": "906a31682b7f267dc1c0b622f1f69e9348c20241",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/collect_evidence.py": "97d6f2da48dcdb0b9a2b464ce1ab19e9df6685e3",
        ".github/workflows/research-serotine90-two-seven-seven-seven-nine-continuation.yml": "6ede4ac5d4ea718fb9f1f7e5992c60136dc3e7a6",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-nine-continuation/ZeroGapTwoSevenSevenSevenNineContinuation.lean.txt"
    }
}

SIXTH_ACCEPTED_MODULES = [*CONTINUATION_ACCEPTED_MODULES, SIXTH_NINE_MODULE]
SIXTH_ACCEPTED_KEYS = {
    **CONTINUATION_ACCEPTED_KEYS,
    SIXTH_NINE_MODULE: CONTINUATION_PRODUCER["keys"][SIXTH_NINE_MODULE],
}
SIXTH_ACCEPTED_SOURCE_BLOBS = {
    **CONTINUATION_ACCEPTED_SOURCE_BLOBS,
    SIXTH_NINE_MODULE: CONTINUATION_PRODUCER["blobs"][SIXTH_NINE_MODULE],
}
SIXTH_ACCEPTED_IMPORTS = {
    **CONTINUATION_ACCEPTED_IMPORTS,
    SIXTH_NINE_MODULE: [CONTINUATION_G_MODULE],
}
SIXTH_OWNER_PINS = {
    **CONTINUATION_OWNER_PINS,
    "lean/registry.d/" + CONTINUATION_PROJECT + ".json":
        CONTINUATION_PRODUCER["fixed_files"]["lean/registry.d/" + CONTINUATION_PROJECT + ".json"],
}
SIXTH_PROVENANCE_ONLY_MODULES = [
    module for module in [*CONTINUATION_MODULES, *CONTINUATION_PROVENANCE_ONLY_MODULES]
    if module not in SIXTH_ACCEPTED_MODULES
]
SIXTH_ABSENT_IMPORTS = [FOUNDATION]

def continuation_producer_metadata():
    return dict(CONTINUATION_PRODUCER["metadata"])



def continuation_producer_receipt():
    return {
        **continuation_producer_metadata(),
        "validated_fresh_modules": list(CONTINUATION_PRODUCER["modules"]),
        "validated_fresh_keys": dict(CONTINUATION_PRODUCER["keys"]),
        "validated_audited_endpoints": list(CONTINUATION_PRODUCER["audits"]),
        "official_acceptance": True,
    }



def require_continuation_producer_pins():
    require_profile_producer_pins()
    require_continuation_target_pins()
    spec = CONTINUATION_PRODUCER
    metadata = continuation_producer_metadata()
    require(spec["modules"] == CONTINUATION_MODULES
            and spec["blobs"] == CONTINUATION_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == CONTINUATION_IMPORTS
            and spec["endpoints"] == CONTINUATION_ENDPOINTS
            and spec["audits"] == CONTINUATION_AUDITS
            and spec["project"] == CONTINUATION_PROJECT
            and spec["packet"] == CONTINUATION_PACKET
            and spec["runtime"] == CONTINUATION_RUNTIME
            and spec["workflow"] == CONTINUATION_WORKFLOW
            and spec["success"] == CONTINUATION_SUCCESS,
            "Original accepted NineContinuation source or scope differs")
    require(metadata["tag"] == "continuation"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 1
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original NineContinuation1/1/1 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original NineContinuation commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original NineContinuation identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original NineContinuation artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original NineContinuation raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original NineContinuation wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original NineContinuation wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original NineContinuation key or checkpoint path differs: " + module)


def require_sixth_target_pins():
    require(SIXTH_MODULES == [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"]
            and set(SIXTH_BLOBS) == set(SIXTH_IMPORTS)
                == set(SIXTH_ENDPOINTS) == set(SIXTH_MODULES)
            and SIXTH_IMPORTS == {
                SIXTH_MODULES[0]: [SIXTH_NINE_MODULE],
                SIXTH_MODULES[1]: [FOUNDATION]}
            and SIXTH_ENDPOINTS == {
                SIXTH_MODULES[0]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_step",
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_two_nines_sixth_cases",
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_lookahead"],
                SIXTH_MODULES[1]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_nine_strip_four_marker",
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_no_four_after_two_exit"]}
            and SIXTH_AUDITS == [
                name for module in SIXTH_MODULES for name in SIXTH_ENDPOINTS[module]]
            and len(SIXTH_AUDITS) == 5,
            "Exactly two continuation/transport roots and five ordered audits are required")
    for blob in SIXTH_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved fresh sixth/lookahead source")
    require(SIXTH_NINE_MODULE == CONTINUATION_MODULES[0]
            and SIXTH_ACCEPTED_MODULES
                == [*CONTINUATION_ACCEPTED_MODULES, SIXTH_NINE_MODULE]
            and len(SIXTH_ACCEPTED_MODULES)
                == len(set(SIXTH_ACCEPTED_MODULES)) == 5
            and SIXTH_ACCEPTED_KEYS == {
                **CONTINUATION_ACCEPTED_KEYS,
                SIXTH_NINE_MODULE: CONTINUATION_PRODUCER["keys"][SIXTH_NINE_MODULE]}
            and SIXTH_ACCEPTED_SOURCE_BLOBS == {
                **CONTINUATION_ACCEPTED_SOURCE_BLOBS,
                SIXTH_NINE_MODULE: CONTINUATION_PRODUCER["blobs"][SIXTH_NINE_MODULE]}
            and SIXTH_ACCEPTED_IMPORTS == {
                **CONTINUATION_ACCEPTED_IMPORTS,
                SIXTH_NINE_MODULE: [CONTINUATION_G_MODULE]}
            and SIXTH_OWNER_PINS == {
                **CONTINUATION_OWNER_PINS,
                "lean/registry.d/" + CONTINUATION_PROJECT + ".json":
                    CONTINUATION_PRODUCER["fixed_files"]["lean/registry.d/" + CONTINUATION_PROJECT + ".json"]}
            and len(SIXTH_OWNER_PINS) == 4
            and SIXTH_ABSENT_IMPORTS == [FOUNDATION]
            and SIXTH_PROVENANCE_ONLY_MODULES == [
                module for module in [*CONTINUATION_MODULES, *CONTINUATION_PROVENANCE_ONLY_MODULES]
                if module not in SIXTH_ACCEPTED_MODULES]
            and len(SIXTH_PROVENANCE_ONLY_MODULES)
                == len(set(SIXTH_PROVENANCE_ONLY_MODULES)) == 9,
            "Exact five-input/four-owner original sixth/lookahead scope differs")
    seen = set()
    todo = list(SIXTH_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in SIXTH_IMPORTS:
            imports = SIXTH_IMPORTS[module]
        else:
            require(module in SIXTH_ACCEPTED_IMPORTS,
                    "Unexpected sixth/lookahead dependency: " + module)
            imports = SIXTH_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(SIXTH_MODULES) | set(SIXTH_ACCEPTED_MODULES),
            "Fresh two/original five dependency closure differs")


def sixth_input_path(module, relative):
    require(module in SIXTH_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected sixth/lookahead original input path")
    return relative


def read_continuation_producer_packet(directory):
    require_continuation_producer_pins()
    spec = CONTINUATION_PRODUCER
    metadata = continuation_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful NineContinuation binding")
    binding = parse_json(raw_binding, "Original successful NineContinuation binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original NineContinuation producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential NineContinuation binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original NineContinuation member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original NineContinuation raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original NineContinuation wrapper differs: " + name)
    prefix = "original/profiles/"
    nested = read_profile_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer NineContinuation binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}

def validate_continuation_producer(bundle, parser):
    tag = "continuation"
    spec = CONTINUATION_PRODUCER
    metadata = continuation_producer_metadata()
    payload = bundle["payload"]
    profile_bundle = bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    profile_report, profile_acceptance, profile_intake, profile_ledger = validate_profile_producer(profile_bundle, parser)
    original_names = [*CONTROLS, *CONTINUATION_OWNER_PINS]
    for module in CONTINUATION_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == profile_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 28
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_profile = profile_producer_receipt()
    expected_bindings = {
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in CONTINUATION_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(CONTINUATION_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == CONTINUATION_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "profiles" for module in CONTINUATION_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_profiles_producer"] == expected_profile
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == profile_intake["producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == profile_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == profile_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == profile_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == profile_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == profile_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: "original/ng_history/original/control/" + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                NG_FIRST_MODULE: "original/ng_history/" + NG_PRODUCER["report"],
                NG_SECOND_MODULE: "original/ng_history/" + NG_PRODUCER["report"],
                CONTINUATION_G_MODULE: PROFILE_PRODUCER["report"]}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(profile_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(profile_payload[name], identity, "Original consumed PROFILE file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 29
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: continuation_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in CONTINUATION_ACCEPTED_MODULES},
            "Original producer four-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(profile_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine PROFILE ledger: " + tag)
    expected_live = {"donor": "profiles", "path": LEDGER,
                     **record(profile_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in profile_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == CONTINUATION_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in CONTINUATION_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = CONTINUATION_ACCEPTED_KEYS[module]
        require(git_blob(source) == CONTINUATION_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == CONTINUATION_ACCEPTED_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in profile_ledger for module in spec["modules"])
            and ledger == {**profile_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine PROFILE ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 4
            and original_manifest["accepted_dependencies"] == CONTINUATION_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "profiles" for module in CONTINUATION_ACCEPTED_MODULES}
            and original_manifest["donors"] == [profile_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == CONTINUATION_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(CONTINUATION_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "profiles"
            and original_manifest["absent_accepted_ledger_keys"] == CONTINUATION_ABSENT_IMPORTS,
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


# Complete future original sixth/lookahead and four-marker authority; no predicted identity.
EXIT_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit"
]

EXIT_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91"
}

EXIT_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

EXIT_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit.growth_two_nongrowth_nine_prefix_first_exit_or_marker"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit.growth_two_nongrowth_after_four_exit_cases"
    ]
}

EXIT_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit.growth_two_nongrowth_nine_prefix_first_exit_or_marker",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit.growth_two_nongrowth_after_four_exit_cases"
]

SIXTH_PRODUCER = {
    "metadata": {
        "tag": "sixth",
        "id": 17855210558,
        "run_id": 51800978345,
        "run_attempt": 1,
        "name": "serotine90-two-seven-seven-seven-sixth-continuation-evidence-51800978345-1",
        "source_commit": "071cdbafba74a87bc518c30cd1c73eca9b1d8a70",
        "base_commit": "101ca1e732810d010083763f2015851acc26c1a8",
        "zip_bytes": 85552238,
        "sha256": "ee5ee193eed1c25eadb813fac2593a1d02ea662b40a5164b0a5506983c2a6587",
        "binding_count": 954,
        "binding_pin": {
            "bytes": 271494,
            "sha256": "53fd6c4e174d5e283b6c3d51b0d237728193842067a93c832aa5709a17c95e9d"
        },
        "report_pin": {
            "bytes": 817253,
            "sha256": "1dd70b65e0c81c2a09f362260d5a0141918f219f4a2d71083280933b2e7cf1d9"
        },
        "acceptance_pin": {
            "bytes": 29160,
            "sha256": "2bcd556250f19deaa3fc9eeab9a448c9fea175b931228731c4a448930efe1b8e"
        },
        "ledger_pin": {
            "bytes": 4771,
            "sha256": "cb4674f058657b8fa9a7f0ddcae25615b907ac61a272d32f46f3cc6b4b23c2ba"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "545e929e83a1a7d3cefb01571671e2842123c1653f41217b02f66a3b16d27327",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "d62fb75db517eae0849e4791d4c88fa4b3c5bcf3e2a89a1894d1ee3a63404114"
        },
        "expected_fresh_modules": 2,
        "expected_fresh_replays": 2,
        "expected_audited_endpoints": 5
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "545e929e83a1a7d3cefb01571671e2842123c1653f41217b02f66a3b16d27327",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "d62fb75db517eae0849e4791d4c88fa4b3c5bcf3e2a89a1894d1ee3a63404114"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_step",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_two_nines_sixth_cases",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_lookahead"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_nine_strip_four_marker",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_no_four_after_two_exit"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_step",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_two_nines_sixth_cases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation.growth_two_nongrowth_nine_strip_lookahead",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_nine_strip_four_marker",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport.growth_two_nongrowth_no_four_after_two_exit"
    ],
    "project": "Actual196ZeroGapTwoSevenSevenSevenSixthContinuation",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation",
    "runtime": "serotine90-two-seven-seven-seven-sixth-continuation",
    "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-sixth-continuation.yml",
    "report": "serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "acceptance": "serotine90-two-seven-seven-seven-sixth-continuation-acceptance.json",
    "intake": "serotine90-two-seven-seven-seven-sixth-continuation-intake.json",
    "log": "serotine90-two-seven-seven-seven-sixth-continuation-verification.log",
    "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_SIXTH_CONTINUATION_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/restore_inputs.py": "6dfc136f065fb1cab744a88c27f8b6b005b16885",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/candidate-inputs.json": "312a85f358d19010fb8c45be84d8b546423175f1",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/preflight.py": "19d3b3ab69ad08f5d70d8c7816ca0f16f859dfe8",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/check_result.py": "d9a40f746d287c90a9bb611733c09679f54b6e38",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/collect_evidence.py": "982589db9405bb57afc1ecb820cf7cd5791f7bd4",
        ".github/workflows/research-serotine90-two-seven-seven-seven-sixth-continuation.yml": "98819d01bc739c717995eb310f75d6786dbf52a6",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/ZeroGapTwoSevenSevenSevenSixthContinuation.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-sixth-continuation/ZeroGapTwoSevenSevenSevenFourMarkerTransport.lean.txt"
    }
}

EXIT_ACCEPTED_MODULES = [*SIXTH_ACCEPTED_MODULES, *SIXTH_MODULES]
EXIT_ACCEPTED_KEYS = {**SIXTH_ACCEPTED_KEYS, **SIXTH_PRODUCER["keys"]}
EXIT_ACCEPTED_SOURCE_BLOBS = {**SIXTH_ACCEPTED_SOURCE_BLOBS, **SIXTH_PRODUCER["blobs"]}
EXIT_ACCEPTED_IMPORTS = {**SIXTH_ACCEPTED_IMPORTS, **SIXTH_IMPORTS}
EXIT_OWNER_PINS = {
    **SIXTH_OWNER_PINS,
    "lean/registry.d/" + SIXTH_PROJECT + ".json":
        SIXTH_PRODUCER["fixed_files"]["lean/registry.d/" + SIXTH_PROJECT + ".json"],
}
EXIT_PROVENANCE_ONLY_MODULES = [
    module for module in [*SIXTH_MODULES, *SIXTH_PROVENANCE_ONLY_MODULES]
    if module not in EXIT_ACCEPTED_MODULES
]
EXIT_ABSENT_IMPORTS = [FOUNDATION]
EXIT_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation"
EXIT_RUNTIME = "serotine90-two-seven-seven-seven-exit-continuation"
EXIT_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenExitContinuation"
EXIT_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-exit-continuation.yml"
EXIT_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_EXIT_CONTINUATION_INPUTS_READY"

def sixth_producer_metadata():
    return dict(SIXTH_PRODUCER["metadata"])



def sixth_producer_receipt():
    return {
        **sixth_producer_metadata(),
        "validated_fresh_modules": list(SIXTH_PRODUCER["modules"]),
        "validated_fresh_keys": dict(SIXTH_PRODUCER["keys"]),
        "validated_audited_endpoints": list(SIXTH_PRODUCER["audits"]),
        "official_acceptance": True,
    }



def require_sixth_producer_pins():
    require_continuation_producer_pins()
    require_sixth_target_pins()
    spec = SIXTH_PRODUCER
    metadata = sixth_producer_metadata()
    require(spec["modules"] == SIXTH_MODULES
            and spec["blobs"] == SIXTH_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == SIXTH_IMPORTS
            and spec["endpoints"] == SIXTH_ENDPOINTS
            and spec["audits"] == SIXTH_AUDITS
            and spec["project"] == SIXTH_PROJECT
            and spec["packet"] == SIXTH_PACKET
            and spec["runtime"] == SIXTH_RUNTIME
            and spec["workflow"] == SIXTH_WORKFLOW
            and spec["success"] == SIXTH_SUCCESS,
            "Original accepted SixthTransport source or scope differs")
    require(metadata["tag"] == "sixth"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 5
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original SixthTransport2/2/5 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original SixthTransport commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original SixthTransport identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original SixthTransport artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original SixthTransport raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original SixthTransport wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original SixthTransport wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original SixthTransport key or checkpoint path differs: " + module)


def require_exit_target_pins():
    require(EXIT_MODULES == [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit"]
            and set(EXIT_BLOBS) == set(EXIT_IMPORTS)
                == set(EXIT_ENDPOINTS) == set(EXIT_MODULES)
            and EXIT_IMPORTS == {
                EXIT_MODULES[0]: list(SIXTH_MODULES),
                EXIT_MODULES[1]: [FOUNDATION]}
            and EXIT_ENDPOINTS == {
                EXIT_MODULES[0]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit.growth_two_nongrowth_nine_prefix_first_exit_or_marker"],
                EXIT_MODULES[1]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit.growth_two_nongrowth_after_four_exit_cases"]}
            and EXIT_AUDITS == [
                name for module in EXIT_MODULES for name in EXIT_ENDPOINTS[module]]
            and len(EXIT_AUDITS) == 2,
            "Exactly two exit roots and two ordered audits are required")
    for blob in EXIT_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved fresh exit-continuation source")
    require(EXIT_ACCEPTED_MODULES == [*SIXTH_ACCEPTED_MODULES, *SIXTH_MODULES]
            and len(EXIT_ACCEPTED_MODULES) == len(set(EXIT_ACCEPTED_MODULES)) == 7
            and EXIT_ACCEPTED_KEYS == {
                **SIXTH_ACCEPTED_KEYS, **SIXTH_PRODUCER["keys"]}
            and EXIT_ACCEPTED_SOURCE_BLOBS == {
                **SIXTH_ACCEPTED_SOURCE_BLOBS, **SIXTH_PRODUCER["blobs"]}
            and EXIT_ACCEPTED_IMPORTS == {
                **SIXTH_ACCEPTED_IMPORTS, **SIXTH_IMPORTS}
            and EXIT_OWNER_PINS == {
                **SIXTH_OWNER_PINS,
                "lean/registry.d/" + SIXTH_PROJECT + ".json":
                    SIXTH_PRODUCER["fixed_files"]["lean/registry.d/" + SIXTH_PROJECT + ".json"]}
            and len(EXIT_OWNER_PINS) == 5
            and EXIT_ABSENT_IMPORTS == [FOUNDATION]
            and EXIT_PROVENANCE_ONLY_MODULES == [
                module for module in [*SIXTH_MODULES, *SIXTH_PROVENANCE_ONLY_MODULES]
                if module not in EXIT_ACCEPTED_MODULES]
            and len(EXIT_PROVENANCE_ONLY_MODULES)
                == len(set(EXIT_PROVENANCE_ONLY_MODULES)) == 9,
            "Exact seven-input/five-owner original exit-continuation scope differs")
    seen = set()
    todo = list(EXIT_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in EXIT_IMPORTS:
            imports = EXIT_IMPORTS[module]
        else:
            require(module in EXIT_ACCEPTED_IMPORTS,
                    "Unexpected exit-continuation dependency: " + module)
            imports = EXIT_ACCEPTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(EXIT_MODULES) | set(EXIT_ACCEPTED_MODULES),
            "Fresh two/original seven dependency closure differs")


def exit_input_path(module, relative):
    require(module in EXIT_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected exit-continuation original input path")
    return relative


def read_sixth_producer_packet(directory):
    require_sixth_producer_pins()
    spec = SIXTH_PRODUCER
    metadata = sixth_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful SixthTransport binding")
    binding = parse_json(raw_binding, "Original successful SixthTransport binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original SixthTransport producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential SixthTransport binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original SixthTransport member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original SixthTransport raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original SixthTransport wrapper differs: " + name)
    prefix = "original/continuation/"
    nested = read_continuation_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer SixthTransport binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}

def validate_sixth_producer(bundle, parser):
    tag = "sixth"
    spec = SIXTH_PRODUCER
    metadata = sixth_producer_metadata()
    payload = bundle["payload"]
    continuation_bundle = bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    continuation_report, continuation_acceptance, continuation_intake, continuation_ledger = validate_continuation_producer(continuation_bundle, parser)
    original_names = [*CONTROLS, *SIXTH_OWNER_PINS]
    for module in SIXTH_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == continuation_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 35
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_continuation = continuation_producer_receipt()
    expected_bindings = {
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in SIXTH_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(SIXTH_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == SIXTH_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "continuation" for module in SIXTH_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_continuation_producer"] == expected_continuation
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == continuation_intake["producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == continuation_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == continuation_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == continuation_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == continuation_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == continuation_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == continuation_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: "original/profiles/original/ng_history/original/control/" + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                NG_FIRST_MODULE: "original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                NG_SECOND_MODULE: "original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                CONTINUATION_G_MODULE: "original/profiles/" + PROFILE_PRODUCER["report"],
                SIXTH_NINE_MODULE: CONTINUATION_PRODUCER["report"]}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(continuation_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(continuation_payload[name], identity, "Original consumed NineContinuation file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 36
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: sixth_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in SIXTH_ACCEPTED_MODULES},
            "Original producer five-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(continuation_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine NineContinuation ledger: " + tag)
    expected_live = {"donor": "continuation", "path": LEDGER,
                     **record(continuation_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in continuation_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == SIXTH_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in SIXTH_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = SIXTH_ACCEPTED_KEYS[module]
        require(git_blob(source) == SIXTH_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == SIXTH_ACCEPTED_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in continuation_ledger for module in spec["modules"])
            and ledger == {**continuation_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine NineContinuation ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 5
            and original_manifest["accepted_dependencies"] == SIXTH_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "continuation" for module in SIXTH_ACCEPTED_MODULES}
            and original_manifest["donors"] == [continuation_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == SIXTH_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(SIXTH_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "continuation"
            and original_manifest["absent_accepted_ledger_keys"] == SIXTH_ABSENT_IMPORTS,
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


LOOKAHEAD_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl"
]

LOOKAHEAD_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "1b3e147fb60beddef88754bbf02179536955214d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "32ed386168aab7dff3e6ef83125b60d881bb85f1"
}

LOOKAHEAD_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

LOOKAHEAD_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl.physical_long_strip_divisible_eleven_control"
    ]
}

LOOKAHEAD_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl.physical_long_strip_divisible_eleven_control"
]

EXIT_PRODUCER = {
    "metadata": {
        "tag": "exit",
        "id": 17854463941,
        "run_id": 51803140715,
        "run_attempt": 1,
        "name": "serotine90-two-seven-seven-seven-exit-continuation-evidence-51803140715-1",
        "source_commit": "3030e4dbaee6166c840bbe00ba9262aee9a47b6b",
        "base_commit": "f9eab02050633c5767f49703d3ea055940bbd80c",
        "zip_bytes": 94983221,
        "sha256": "1146f39bcd9cdf64f7635d4e76933624c17c06442a42674d530025f0eb55accb",
        "binding_count": 1068,
        "binding_pin": {
            "bytes": 310371,
            "sha256": "6e6975697cfe4cb90b5a4cfc7a2ec39c2a5a281449d83bba94e792561c363d6a"
        },
        "report_pin": {
            "bytes": 816532,
            "sha256": "b58f2ec627dbd3fc3214b9a200442b05120a4a407c015069ce180d00c282979f"
        },
        "acceptance_pin": {
            "bytes": 31780,
            "sha256": "3478f910e20506b78aed1a6f19a9ac43c2974e441866372860f9e7ba622d7724"
        },
        "ledger_pin": {
            "bytes": 5053,
            "sha256": "cbf721c2a3bcebd5454ca231b26b7308404e46335d562b588dd8b960124ec978"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "29426d9db6e6195a20e25088846ff529ab72351ab4b058ef61e3737d3b8cfa1b",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "90306b4d5992d9857a7db62926f3ce1ddb3e8a48eb4890fd352d294113b229a4"
        },
        "expected_fresh_modules": 2,
        "expected_fresh_replays": 2,
        "expected_audited_endpoints": 2
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "29426d9db6e6195a20e25088846ff529ab72351ab4b058ef61e3737d3b8cfa1b",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "90306b4d5992d9857a7db62926f3ce1ddb3e8a48eb4890fd352d294113b229a4"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit.growth_two_nongrowth_nine_prefix_first_exit_or_marker"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit.growth_two_nongrowth_after_four_exit_cases"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit.growth_two_nongrowth_nine_prefix_first_exit_or_marker",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit.growth_two_nongrowth_after_four_exit_cases"
    ],
    "project": "Actual196ZeroGapTwoSevenSevenSevenExitContinuation",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation",
    "runtime": "serotine90-two-seven-seven-seven-exit-continuation",
    "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-exit-continuation.yml",
    "report": "serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "acceptance": "serotine90-two-seven-seven-seven-exit-continuation-acceptance.json",
    "intake": "serotine90-two-seven-seven-seven-exit-continuation-intake.json",
    "log": "serotine90-two-seven-seven-seven-exit-continuation-verification.log",
    "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_EXIT_CONTINUATION_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/restore_inputs.py": "81520b79a7cf8f69b237577aef33a3502df6e987",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/candidate-inputs.json": "df2a6c7bd63b7bb2ab64ac8380bcfbdb8fb44180",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/preflight.py": "754e3988525cea4612dbbe35a8416a5b72091fb2",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/check_result.py": "029a330b82173701e0d641a4c1da397c9e83b486",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/collect_evidence.py": "799b5db74c90fe3216d6a90b93e2652b6ea37805",
        ".github/workflows/research-serotine90-two-seven-seven-seven-exit-continuation.yml": "420a29e88f621cb429b362902ee5a3b9b7e34f5e",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/ZeroGapTwoSevenSevenSevenFirstExit.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation/ZeroGapTwoSevenSevenSevenAfterFourExit.lean.txt"
    }
}

LOOKAHEAD_ACCEPTED_MODULES = [*EXIT_ACCEPTED_MODULES, *EXIT_MODULES]
LOOKAHEAD_ACCEPTED_KEYS = {**EXIT_ACCEPTED_KEYS, **EXIT_PRODUCER["keys"]}
LOOKAHEAD_ACCEPTED_SOURCE_BLOBS = {**EXIT_ACCEPTED_SOURCE_BLOBS, **EXIT_PRODUCER["blobs"]}
LOOKAHEAD_ACCEPTED_IMPORTS = {**EXIT_ACCEPTED_IMPORTS, **EXIT_IMPORTS}
LOOKAHEAD_OWNER_PINS = {
    **EXIT_OWNER_PINS,
    "lean/registry.d/" + EXIT_PROJECT + ".json":
        EXIT_PRODUCER["fixed_files"]["lean/registry.d/" + EXIT_PROJECT + ".json"],
}
LOOKAHEAD_PROVENANCE_ONLY_MODULES = [
    module for module in [*EXIT_MODULES, *EXIT_PROVENANCE_ONLY_MODULES]
    if module not in LOOKAHEAD_ACCEPTED_MODULES
]
LOOKAHEAD_ABSENT_IMPORTS = [FOUNDATION]
# Nine modules retain original custody; the fresh roots import all except AfterFourExit.
LOOKAHEAD_IMPORTED_MODULES = [
    module for module in LOOKAHEAD_ACCEPTED_MODULES if module != EXIT_MODULES[1]
]
LOOKAHEAD_IMPORTED_KEYS = {
    module: LOOKAHEAD_ACCEPTED_KEYS[module] for module in LOOKAHEAD_IMPORTED_MODULES
}
LOOKAHEAD_IMPORTED_SOURCE_BLOBS = {
    module: LOOKAHEAD_ACCEPTED_SOURCE_BLOBS[module] for module in LOOKAHEAD_IMPORTED_MODULES
}
LOOKAHEAD_IMPORTED_IMPORTS = {
    module: LOOKAHEAD_ACCEPTED_IMPORTS[module] for module in LOOKAHEAD_IMPORTED_MODULES
}
LOOKAHEAD_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control"
LOOKAHEAD_RUNTIME = "serotine90-two-seven-seven-seven-zero-marker-control"
LOOKAHEAD_PROJECT = "Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl"
LOOKAHEAD_WORKFLOW = ".github/workflows/research-serotine90-two-seven-seven-seven-zero-marker-control.yml"
LOOKAHEAD_SUCCESS = "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_ZERO_MARKER_CONTROL_INPUTS_READY"

def exit_producer_metadata():
    return dict(EXIT_PRODUCER["metadata"])



def exit_producer_receipt():
    return {
        **exit_producer_metadata(),
        "validated_fresh_modules": list(EXIT_PRODUCER["modules"]),
        "validated_fresh_keys": dict(EXIT_PRODUCER["keys"]),
        "validated_audited_endpoints": list(EXIT_PRODUCER["audits"]),
        "official_acceptance": True,
    }



def require_exit_producer_pins():
    require_sixth_producer_pins()
    require_exit_target_pins()
    spec = EXIT_PRODUCER
    metadata = exit_producer_metadata()
    require(spec["modules"] == EXIT_MODULES
            and spec["blobs"] == EXIT_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == EXIT_IMPORTS
            and spec["endpoints"] == EXIT_ENDPOINTS
            and spec["audits"] == EXIT_AUDITS
            and spec["project"] == EXIT_PROJECT
            and spec["packet"] == EXIT_PACKET
            and spec["runtime"] == EXIT_RUNTIME
            and spec["workflow"] == EXIT_WORKFLOW
            and spec["success"] == EXIT_SUCCESS,
            "Original accepted ExitContinuation source or scope differs")
    require(metadata["tag"] == "exit"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 2
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original ExitContinuation2/2/2 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original ExitContinuation commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original ExitContinuation identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original ExitContinuation artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original ExitContinuation raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original ExitContinuation wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original ExitContinuation wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original ExitContinuation key or checkpoint path differs: " + module)


def require_lookahead_target_pins():
    require(LOOKAHEAD_MODULES == [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl"]
            and set(LOOKAHEAD_BLOBS) == set(LOOKAHEAD_IMPORTS)
                == set(LOOKAHEAD_ENDPOINTS) == set(LOOKAHEAD_MODULES)
            and LOOKAHEAD_IMPORTS == {
                LOOKAHEAD_MODULES[0]: [
                    FOUNDATION,
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
                    EXIT_MODULES[0]],
                LOOKAHEAD_MODULES[1]: [FOUNDATION]}
            and LOOKAHEAD_ENDPOINTS == {
                LOOKAHEAD_MODULES[0]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit"],
                LOOKAHEAD_MODULES[1]: [
                    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl.physical_long_strip_divisible_eleven_control"]}
            and LOOKAHEAD_AUDITS == [
                name for module in LOOKAHEAD_MODULES for name in LOOKAHEAD_ENDPOINTS[module]]
            and len(LOOKAHEAD_AUDITS) == 3,
            "Exactly two zero-marker/control roots and three ordered audits are required")
    for blob in LOOKAHEAD_BLOBS.values():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved fresh zero-marker/control source")
    require(LOOKAHEAD_ACCEPTED_MODULES == [*EXIT_ACCEPTED_MODULES, *EXIT_MODULES]
            and len(LOOKAHEAD_ACCEPTED_MODULES) == len(set(LOOKAHEAD_ACCEPTED_MODULES)) == 9
            and LOOKAHEAD_ACCEPTED_KEYS == {
                **EXIT_ACCEPTED_KEYS, **EXIT_PRODUCER["keys"]}
            and LOOKAHEAD_ACCEPTED_SOURCE_BLOBS == {
                **EXIT_ACCEPTED_SOURCE_BLOBS, **EXIT_PRODUCER["blobs"]}
            and LOOKAHEAD_ACCEPTED_IMPORTS == {
                **EXIT_ACCEPTED_IMPORTS, **EXIT_IMPORTS}
            and LOOKAHEAD_OWNER_PINS == {
                **EXIT_OWNER_PINS,
                "lean/registry.d/" + EXIT_PROJECT + ".json":
                    EXIT_PRODUCER["fixed_files"]["lean/registry.d/" + EXIT_PROJECT + ".json"]}
            and len(LOOKAHEAD_OWNER_PINS) == 6
            and LOOKAHEAD_ABSENT_IMPORTS == [FOUNDATION]
            and LOOKAHEAD_PROVENANCE_ONLY_MODULES == [
                module for module in [*EXIT_MODULES, *EXIT_PROVENANCE_ONLY_MODULES]
                if module not in LOOKAHEAD_ACCEPTED_MODULES]
            and len(LOOKAHEAD_PROVENANCE_ONLY_MODULES)
                == len(set(LOOKAHEAD_PROVENANCE_ONLY_MODULES)) == 9,
            "Exact nine-restored/six-owner original custody scope differs")
    require(LOOKAHEAD_IMPORTED_MODULES == [
                module for module in LOOKAHEAD_ACCEPTED_MODULES if module != EXIT_MODULES[1]]
            and len(LOOKAHEAD_IMPORTED_MODULES) == 8
            and LOOKAHEAD_IMPORTED_KEYS == {
                module: LOOKAHEAD_ACCEPTED_KEYS[module] for module in LOOKAHEAD_IMPORTED_MODULES}
            and LOOKAHEAD_IMPORTED_SOURCE_BLOBS == {
                module: LOOKAHEAD_ACCEPTED_SOURCE_BLOBS[module] for module in LOOKAHEAD_IMPORTED_MODULES}
            and LOOKAHEAD_IMPORTED_IMPORTS == {
                module: LOOKAHEAD_ACCEPTED_IMPORTS[module] for module in LOOKAHEAD_IMPORTED_MODULES},
            "Exact eight-module imported subset differs from restored custody")
    seen = set()
    todo = list(LOOKAHEAD_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in LOOKAHEAD_IMPORTS:
            imports = LOOKAHEAD_IMPORTS[module]
        else:
            require(module in LOOKAHEAD_IMPORTED_IMPORTS,
                    "Unexpected zero-marker/control dependency: " + module)
            imports = LOOKAHEAD_IMPORTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(LOOKAHEAD_MODULES) | set(LOOKAHEAD_IMPORTED_MODULES),
            "Fresh two/imported eight dependency closure differs")


def lookahead_input_path(module, relative):
    require(module in LOOKAHEAD_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected lookahead/state original custody path")
    return relative


def read_exit_producer_packet(directory):
    require_exit_producer_pins()
    spec = EXIT_PRODUCER
    metadata = exit_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful ExitContinuation binding")
    binding = parse_json(raw_binding, "Original successful ExitContinuation binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original ExitContinuation producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential ExitContinuation binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original ExitContinuation member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original ExitContinuation raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original ExitContinuation wrapper differs: " + name)
    prefix = "original/sixth/"
    nested = read_sixth_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer ExitContinuation binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}

def validate_exit_producer(bundle, parser):
    tag = "exit"
    spec = EXIT_PRODUCER
    metadata = exit_producer_metadata()
    payload = bundle["payload"]
    sixth_bundle = bundle["nested"]
    sixth_payload = sixth_bundle["payload"]
    continuation_bundle = sixth_bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    sixth_report, sixth_acceptance, sixth_intake, sixth_ledger = validate_sixth_producer(sixth_bundle, parser)
    original_names = [*CONTROLS, *EXIT_OWNER_PINS]
    for module in EXIT_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == sixth_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 49
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == [],
            "Original producer acceptance is incomplete: " + tag)
    expected_sixth = sixth_producer_receipt()
    expected_bindings = {
        "sixth": record(sixth_payload["artifact-bindings.json"]),
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in EXIT_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(EXIT_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == EXIT_ACCEPTED_KEYS
            and intake["dependency_donors"] == {
                module: "sixth" for module in EXIT_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_sixth_producer"] == expected_sixth
            and intake["original_continuation_producer"] == acceptance["original_continuation_producer"]
                == sixth_intake["producer"]
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == sixth_intake["original_profiles_producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == sixth_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == sixth_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == sixth_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == sixth_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == sixth_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == sixth_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: "original/continuation/original/profiles/original/ng_history/original/control/" + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                NG_FIRST_MODULE: "original/continuation/original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                NG_SECOND_MODULE: "original/continuation/original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                CONTINUATION_G_MODULE: "original/continuation/original/profiles/" + PROFILE_PRODUCER["report"],
                SIXTH_NINE_MODULE: "original/continuation/" + CONTINUATION_PRODUCER["report"],
                SIXTH_MODULES[0]: SIXTH_PRODUCER["report"],
                SIXTH_MODULES[1]: SIXTH_PRODUCER["report"]}
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(sixth_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(sixth_payload[name], identity, "Original consumed SixthContinuation file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 50
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: exit_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in EXIT_ACCEPTED_MODULES},
            "Original producer seven-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(sixth_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine SixthContinuation ledger: " + tag)
    expected_live = {"donor": "sixth", "path": LEDGER,
                     **record(sixth_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in sixth_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == EXIT_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in EXIT_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = EXIT_ACCEPTED_KEYS[module]
        require(git_blob(source) == EXIT_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == EXIT_ACCEPTED_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source)
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in sixth_ledger for module in spec["modules"])
            and ledger == {**sixth_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine SixthContinuation ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 7
            and original_manifest["accepted_dependencies"] == EXIT_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "sixth" for module in EXIT_ACCEPTED_MODULES}
            and original_manifest["donors"] == [sixth_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == EXIT_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(EXIT_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "sixth"
            and original_manifest["absent_accepted_ledger_keys"] == EXIT_ABSENT_IMPORTS,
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


ZERO_CONTROL_PRODUCER = {
    "metadata": {
        "tag": "zero_control",
        "id": 17858871403,
        "run_id": 51811010783,
        "run_attempt": 1,
        "name": "serotine90-two-seven-seven-seven-zero-marker-control-evidence-51811010783-1",
        "source_commit": "bc9497393a22656b1b2f9918a3b7795314166cef",
        "base_commit": "270800cbb470a0de51c4ad36de927c018b6fb050",
        "zip_bytes": 104908632,
        "sha256": "704d5d23d9d38a7925da8d4322aebff3a941270d4d020c6e375d08c8f233651c",
        "binding_count": 1192,
        "binding_pin": {
            "bytes": 351962,
            "sha256": "e749e7236bc5b77978e6998c09228b369bbba43b2c56286e4faa00040e1e420a"
        },
        "report_pin": {
            "bytes": 817503,
            "sha256": "c1a9178713f3feff64edad2606daa2e4703ce2d0e5405927e33ad35f3dbf2d53"
        },
        "acceptance_pin": {
            "bytes": 36760,
            "sha256": "c7850cb7ae1d735cf164f0411246f90e8c753864d266c719c07432e7207f0d73"
        },
        "ledger_pin": {
            "bytes": 5350,
            "sha256": "837b60de0ec5eec549f4e35783c025b4e684184265f11ae82c9f5853883b2968"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "1b3e147fb60beddef88754bbf02179536955214d",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "32ed386168aab7dff3e6ef83125b60d881bb85f1"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "e9135fa7fec0fd142de6e0d6e69c2e81d93f52c7d19956d6efe67a0695d1a738",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "eb940bbdc5071b345fad51262641b1d65a8078c5a3a0cc57a84f96d8f6e274d2"
        },
        "expected_fresh_modules": 2,
        "expected_fresh_replays": 2,
        "expected_audited_endpoints": 3
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "1b3e147fb60beddef88754bbf02179536955214d",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "32ed386168aab7dff3e6ef83125b60d881bb85f1"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "e9135fa7fec0fd142de6e0d6e69c2e81d93f52c7d19956d6efe67a0695d1a738",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "eb940bbdc5071b345fad51262641b1d65a8078c5a3a0cc57a84f96d8f6e274d2"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl.physical_long_strip_divisible_eleven_control"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl.physical_long_strip_divisible_eleven_control"
    ],
    "project": "Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control",
    "runtime": "serotine90-two-seven-seven-seven-zero-marker-control",
    "workflow": ".github/workflows/research-serotine90-two-seven-seven-seven-zero-marker-control.yml",
    "report": "serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "acceptance": "serotine90-two-seven-seven-seven-zero-marker-control-acceptance.json",
    "intake": "serotine90-two-seven-seven-seven-zero-marker-control-intake.json",
    "log": "serotine90-two-seven-seven-seven-zero-marker-control-verification.log",
    "success": "EXACT_ACCEPTED_TWO_SEVEN_SEVEN_SEVEN_ZERO_MARKER_CONTROL_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/candidate-inputs.json": "d4908513e5e24305c6f056ce5740cb2955d0d51c",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/check_result.py": "29407a537299f3073085af4099b9db9941490f5b",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/collect_evidence.py": "c77ccfdc20b4eb855e66437fffec5bb7c7fd27a1",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/preflight.py": "26216340051e9b9c1ed85ae16b87ab6ce680d6cc",
        "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/restore_inputs.py": "6b536f2aa12eda1758d7f6f9874b9c74054c66e1",
        ".github/workflows/research-serotine90-two-seven-seven-seven-zero-marker-control.yml": "c2c25c99fb6fa1e94d70736f6a488591216b0aae",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "ce0197a4db03c7713d4f57b35626f7b2adbc325f"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control/ZeroGapTwoSevenSevenSevenLongStripControl.lean.txt"
    }
}

INCOMING_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl"
]
INCOMING_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "1e03ee21a779074500e8306462c797a8c8b69c81"
}
INCOMING_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}
INCOMING_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"
    ]
}
INCOMING_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"
]
INCOMING_ACCEPTED_MODULES = [*LOOKAHEAD_ACCEPTED_MODULES, *LOOKAHEAD_MODULES]
INCOMING_ACCEPTED_KEYS = {**LOOKAHEAD_ACCEPTED_KEYS, **ZERO_CONTROL_PRODUCER["keys"]}
INCOMING_ACCEPTED_SOURCE_BLOBS = {**LOOKAHEAD_ACCEPTED_SOURCE_BLOBS, **ZERO_CONTROL_PRODUCER["blobs"]}
INCOMING_ACCEPTED_IMPORTS = {**LOOKAHEAD_ACCEPTED_IMPORTS, **LOOKAHEAD_IMPORTS}
INCOMING_OWNER_PINS = {
    **LOOKAHEAD_OWNER_PINS,
    "lean/registry.d/" + LOOKAHEAD_PROJECT + ".json":
        ZERO_CONTROL_PRODUCER["fixed_files"]["lean/registry.d/" + LOOKAHEAD_PROJECT + ".json"],
}
INCOMING_PROVENANCE_ONLY_MODULES = list(LOOKAHEAD_PROVENANCE_ONLY_MODULES)
INCOMING_ABSENT_IMPORTS = [FOUNDATION]
INCOMING_IMPORTED_MODULES = [FOUNDATION]
INCOMING_IMPORTED_KEYS = {
    module: INCOMING_ACCEPTED_KEYS[module] for module in INCOMING_IMPORTED_MODULES
}
INCOMING_IMPORTED_SOURCE_BLOBS = {
    module: INCOMING_ACCEPTED_SOURCE_BLOBS[module] for module in INCOMING_IMPORTED_MODULES
}
INCOMING_IMPORTED_IMPORTS = {
    module: INCOMING_ACCEPTED_IMPORTS[module] for module in INCOMING_IMPORTED_MODULES
}
INCOMING_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control"
INCOMING_RUNTIME = "serotine90-nine-fifteen-minimum-gap-history-control"
INCOMING_PROJECT = "Actual196ZeroGapNineFifteenMinimumGapHistoryControl"
INCOMING_WORKFLOW = ".github/workflows/research-serotine90-nine-fifteen-minimum-gap-history-control.yml"
INCOMING_SUCCESS = "EXACT_ACCEPTED_NINE_FIFTEEN_MINIMUM_GAP_HISTORY_CONTROL_INPUTS_READY"

INCOMING_PUBLIC_TYPE = "theorem nine_fifteen_minimum_gap_two_predecessor_controls (choice : Bool) :\n    let a := controlRow choice 0\n    let b := controlRow choice 1\n    let p := controlRow choice 2\n    let T := nextColumns p 48\n    let g := nextColumns T 48\n    let e := nextColumns g 49\n    let h := nextColumns e 50\n    let k := nextColumns h 50\n    let m := nextColumns k 50\n    (∀ t, t < 9 → Canonical (controlNumber choice t)\n      (controlDigit choice t) (controlWidth t)) ∧\n    (∀ t, t < 9 → ∀ i, i < controlWidth t →\n      columnSum (controlDigit choice t) (controlWidth t) i = controlRow choice t i) ∧\n    (∀ t, t < 9 → Admissible (controlWidth t) (controlRow choice t)) ∧\n    (∀ t, t < 8 →\n      carry (controlRow choice t) (controlWidth t) = controlClock t ∧\n      nextWidth (controlRow choice t) (controlWidth t) = controlWidth (t+1) ∧\n      ∀ i, i < controlWidth (t+1) →\n        nextColumns (controlRow choice t) (controlWidth t) i = controlRow choice (t+1) i) ∧\n    (∀ t, t < 8 → step (controlNumber choice t) = controlNumber choice (t+1)) ∧\n    (∀ t, t < 9 → orbit (controlNumber choice 0) t = controlNumber choice t) ∧\n    (∀ t, t < 9 → controlNumber choice t % 11 = 0 ∧ ¬ 3 ∣ controlNumber choice t) ∧\n    carry a 48 = 0 ∧\n    carry b 48 = 0 ∧\n    carry p 48 = 0 ∧\n    nextWidth p 48 = 48 ∧\n    p 0 = 4 ∧\n    p 1 = 9 ∧\n    p 2 = 15 ∧\n    p 3 = (if choice then 9 else 4) ∧\n    carry p 1 = 0 ∧\n    carry p 2 = 0 ∧\n    carry p 3 = 1 ∧\n    carry p 4 = (if choice then 1 else 0) ∧\n    carry p 47 = 1 ∧\n    carry p 46 = 1 ∧\n    carry p 45 = 0 ∧\n    carry p 44 = 0 ∧\n    b 0 = 2 ∧\n    b 1 = 4 ∧\n    b 2 = 17 ∧\n    b 3 = (if choice then 14 else 11) ∧\n    carry b 1 = 0 ∧\n    carry b 2 = 0 ∧\n    carry b 3 = 1 ∧\n    carry b 4 = 1 ∧\n    carry b 47 = 0 ∧\n    carry b 46 = 1 ∧\n    carry b 45 = 1 ∧\n    carry b 44 = (if choice then 0 else 1) ∧\n    carry T 48 = 1 ∧\n    nextWidth T 48 = 49 ∧\n    carry g 49 = 1 ∧\n    nextWidth g 49 = 50 ∧\n    carry e 50 = 0 ∧\n    nextWidth e 50 = 50 ∧\n    carry h 50 = 0 ∧\n    nextWidth h 50 = 50 ∧\n    carry k 50 = 0 ∧\n    nextWidth k 50 = 50 ∧\n    T 0 = 9 ∧\n    T 1 = 9 ∧\n    T 2 = 10 ∧\n    (∀ i, 3 ≤ i → i < 17 → T i = 9) ∧\n    T 17 = 4 ∧\n    e 18 = 8 ∧\n    e 19 = 9 ∧\n    (∀ i, 19 ≤ i → i < 24 → e i = 9) ∧\n    e 24 = 10 ∧\n    h 24 = 1 ∧\n    k 24 = 3 ∧\n    m 24 = 7 ∧\n    (∀ i, i < 50 → m i ≤ 9) ∧\n    (∀ i, i < 48 → T i = sharedRow 0 i) ∧\n    (∀ i, i < 49 → g i = sharedRow 1 i) ∧\n    (∀ i, i < 50 → e i = sharedRow 2 i) ∧\n    (∀ i, i < 50 → h i = sharedRow 3 i) ∧\n    (∀ i, i < 50 → k i = sharedRow 4 i) ∧\n    (∀ i, i < 50 → m i = sharedRow 5 i) ∧\n    (47 : Nat) ≤ 48 ∧\n    (6 : Nat) ≤ 17 ∧\n    (48 : Nat) = 2*24 ∧\n    (24 : Nat) = 17+7 ∧\n    (let X := nextWidth T 48\n     let E := nextColumns g X\n     let N := nextWidth g X\n     carry E N = 0 ∧\n       carry (nextColumns E N) N = 0 ∧\n       carry (nextColumns (nextColumns E N) N) N = 0 ∧\n       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧\n       E (17+1) = 8 ∧ E (17+2) = 9 ∧\n       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10)"
INCOMING_EXPLICIT_ARGUMENTS = {INCOMING_AUDITS[0]: 1}
INCOMING_OUTPUT_FIELDS = {INCOMING_AUDITS[0]: 69}


def require_nine_control_audit_contract(manifest, source):
    text = source.decode("utf-8")
    head = "theorem nine_fifteen_minimum_gap_two_predecessor_controls (choice : Bool) :"
    require(text.count(head) == 1, "One complete Bool argument is required")
    start = text.index(head)
    end = text.index(" := by", start)
    require(text[start:end].rstrip() == INCOMING_PUBLIC_TYPE,
            "The complete69-field public statement changed")
    require(manifest["audit_explicit_argument_counts"] == INCOMING_EXPLICIT_ARGUMENTS
            and manifest["audit_top_level_field_counts"] == INCOMING_OUTPUT_FIELDS
            and manifest["audit_public_types"] == {INCOMING_AUDITS[0]: INCOMING_PUBLIC_TYPE},
            "The complete public audit contract changed")


def zero_control_producer_metadata():
    return dict(ZERO_CONTROL_PRODUCER["metadata"])


def zero_control_producer_receipt():
    return {
        **zero_control_producer_metadata(),
        "validated_fresh_modules": list(ZERO_CONTROL_PRODUCER["modules"]),
        "validated_fresh_keys": dict(ZERO_CONTROL_PRODUCER["keys"]),
        "validated_audited_endpoints": list(ZERO_CONTROL_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_zero_control_producer_pins():
    require_exit_producer_pins()
    require_lookahead_target_pins()
    spec = ZERO_CONTROL_PRODUCER
    metadata = zero_control_producer_metadata()
    require(spec["modules"] == LOOKAHEAD_MODULES
            and spec["blobs"] == LOOKAHEAD_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == LOOKAHEAD_IMPORTS
            and spec["endpoints"] == LOOKAHEAD_ENDPOINTS
            and spec["audits"] == LOOKAHEAD_AUDITS
            and spec["project"] == LOOKAHEAD_PROJECT
            and spec["packet"] == LOOKAHEAD_PACKET
            and spec["runtime"] == LOOKAHEAD_RUNTIME
            and spec["workflow"] == LOOKAHEAD_WORKFLOW
            and spec["success"] == LOOKAHEAD_SUCCESS,
            "Original accepted ZeroMarkerControl source or scope differs")
    require(metadata["tag"] == "zero_control"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 3
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original ZeroMarkerControl2/2/3 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original ZeroMarkerControl commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original ZeroMarkerControl identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original ZeroMarkerControl artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original ZeroMarkerControl raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original ZeroMarkerControl wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original ZeroMarkerControl wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original ZeroMarkerControl key or checkpoint path differs: " + module)


def require_incoming_target_pins():
    require(INCOMING_MODULES == ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl"]
            and INCOMING_BLOBS == {INCOMING_MODULES[0]: "1e03ee21a779074500e8306462c797a8c8b69c81"}
            and INCOMING_IMPORTS == {INCOMING_MODULES[0]: [FOUNDATION]}
            and INCOMING_ENDPOINTS == {INCOMING_MODULES[0]: ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"]}
            and INCOMING_AUDITS == ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"],
            "Exactly one fixed nine15control root and one complete public endpoint are required")
    require(INCOMING_ACCEPTED_MODULES == [*LOOKAHEAD_ACCEPTED_MODULES, *LOOKAHEAD_MODULES]
            and len(INCOMING_ACCEPTED_MODULES) == len(set(INCOMING_ACCEPTED_MODULES)) == 11
            and INCOMING_ACCEPTED_KEYS == {
                **LOOKAHEAD_ACCEPTED_KEYS, **ZERO_CONTROL_PRODUCER["keys"]}
            and INCOMING_ACCEPTED_SOURCE_BLOBS == {
                **LOOKAHEAD_ACCEPTED_SOURCE_BLOBS, **ZERO_CONTROL_PRODUCER["blobs"]}
            and INCOMING_ACCEPTED_IMPORTS == {
                **LOOKAHEAD_ACCEPTED_IMPORTS, **LOOKAHEAD_IMPORTS}
            and INCOMING_OWNER_PINS == {
                **LOOKAHEAD_OWNER_PINS,
                "lean/registry.d/" + LOOKAHEAD_PROJECT + ".json":
                    ZERO_CONTROL_PRODUCER["fixed_files"]["lean/registry.d/" + LOOKAHEAD_PROJECT + ".json"]}
            and len(INCOMING_OWNER_PINS) == 7
            and INCOMING_ABSENT_IMPORTS == [FOUNDATION]
            and INCOMING_PROVENANCE_ONLY_MODULES == LOOKAHEAD_PROVENANCE_ONLY_MODULES,
            "Exact eleven-restored/seven-owner original custody scope differs")
    require(INCOMING_IMPORTED_MODULES == [FOUNDATION]
            and len(INCOMING_IMPORTED_MODULES) == 1
            and INCOMING_IMPORTED_KEYS == {
                module: INCOMING_ACCEPTED_KEYS[module] for module in INCOMING_IMPORTED_MODULES}
            and INCOMING_IMPORTED_SOURCE_BLOBS == {
                module: INCOMING_ACCEPTED_SOURCE_BLOBS[module] for module in INCOMING_IMPORTED_MODULES}
            and INCOMING_IMPORTED_IMPORTS == {
                module: INCOMING_ACCEPTED_IMPORTS[module] for module in INCOMING_IMPORTED_MODULES},
            "Exact Foundation-only imported subset differs from restored custody")
    seen = set()
    todo = list(INCOMING_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in INCOMING_IMPORTS:
            imports = INCOMING_IMPORTS[module]
        else:
            require(module in INCOMING_IMPORTED_IMPORTS,
                    "Unexpected nine15control dependency: " + module)
            imports = INCOMING_IMPORTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(INCOMING_MODULES) | set(INCOMING_IMPORTED_MODULES),
            "Fresh one/imported one dependency closure differs")


def incoming_input_path(module, relative):
    require(module in INCOMING_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected nine15control original custody path")
    return relative


def read_zero_control_producer_packet(directory):
    require_zero_control_producer_pins()
    spec = ZERO_CONTROL_PRODUCER
    metadata = zero_control_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful ZeroMarkerControl binding")
    binding = parse_json(raw_binding, "Original successful ZeroMarkerControl binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original ZeroMarkerControl producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential ZeroMarkerControl binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original ZeroMarkerControl member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original ZeroMarkerControl raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original ZeroMarkerControl wrapper differs: " + name)
    prefix = "original/exit/"
    nested = read_exit_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer ZeroMarkerControl binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def validate_zero_control_producer(bundle, parser):
    tag = "zero_control"
    spec = ZERO_CONTROL_PRODUCER
    metadata = zero_control_producer_metadata()
    payload = bundle["payload"]
    exit_bundle = bundle["nested"]
    exit_payload = exit_bundle["payload"]
    sixth_bundle = exit_bundle["nested"]
    sixth_payload = sixth_bundle["payload"]
    continuation_bundle = sixth_bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    exit_report, exit_acceptance, exit_intake, exit_ledger = validate_exit_producer(exit_bundle, parser)
    original_names = [*CONTROLS, *LOOKAHEAD_OWNER_PINS]
    for module in LOOKAHEAD_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == exit_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 63
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["imported_module_keys"] == LOOKAHEAD_IMPORTED_KEYS,
            "Original producer acceptance is incomplete: " + tag)
    expected_exit = exit_producer_receipt()
    expected_bindings = {
        "exit": record(exit_payload["artifact-bindings.json"]),
        "sixth": record(sixth_payload["artifact-bindings.json"]),
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in LOOKAHEAD_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(LOOKAHEAD_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == LOOKAHEAD_ACCEPTED_KEYS
            and intake["imported_module_keys"] == LOOKAHEAD_IMPORTED_KEYS
            and intake["dependency_donors"] == {
                module: "exit" for module in LOOKAHEAD_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_exit_producer"] == expected_exit
            and intake["original_sixth_producer"] == acceptance["original_sixth_producer"]
                == exit_intake["producer"]
            and intake["original_continuation_producer"] == acceptance["original_continuation_producer"]
                == exit_intake["original_continuation_producer"]
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == exit_intake["original_profiles_producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == exit_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == exit_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == exit_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == exit_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == exit_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == exit_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == {
                FOUNDATION: "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + CONTROL_PRODUCER_GROWTH_PREFIX + NEIGHBOUR_PREFIX + FULL_REPORT,
                NG_FIRST_MODULE: "original/sixth/original/continuation/original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                NG_SECOND_MODULE: "original/sixth/original/continuation/original/profiles/original/ng_history/" + NG_PRODUCER["report"],
                CONTINUATION_G_MODULE: "original/sixth/original/continuation/original/profiles/" + PROFILE_PRODUCER["report"],
                SIXTH_NINE_MODULE: "original/sixth/original/continuation/" + CONTINUATION_PRODUCER["report"],
                SIXTH_MODULES[0]: "original/sixth/" + SIXTH_PRODUCER["report"],
                SIXTH_MODULES[1]: "original/sixth/" + SIXTH_PRODUCER["report"],
                EXIT_MODULES[0]: EXIT_PRODUCER["report"],
                EXIT_MODULES[1]: EXIT_PRODUCER["report"],
            }
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(exit_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(exit_payload[name], identity, "Original consumed ExitContinuation file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 64
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: lookahead_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in LOOKAHEAD_ACCEPTED_MODULES},
            "Original producer nine-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(exit_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine ExitContinuation ledger: " + tag)
    expected_live = {"donor": "exit", "path": LEDGER,
                     **record(exit_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in exit_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == LOOKAHEAD_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in LOOKAHEAD_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = LOOKAHEAD_ACCEPTED_KEYS[module]
        require(git_blob(source) == LOOKAHEAD_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == LOOKAHEAD_ACCEPTED_IMPORTS[module]
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        if module in LOOKAHEAD_IMPORTED_MODULES:
            require(report["source_modules_sha256"][module] == sha(source),
                    "Original imported source report identity differs: " + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in exit_ledger for module in spec["modules"])
            and ledger == {**exit_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine ExitContinuation ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 8
            and original_manifest["expected_restored_project_modules"] == 9
            and original_manifest["imported_dependencies"] == LOOKAHEAD_IMPORTED_KEYS
            and original_manifest["accepted_dependencies"] == LOOKAHEAD_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "exit" for module in LOOKAHEAD_ACCEPTED_MODULES}
            and original_manifest["donors"] == [exit_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == LOOKAHEAD_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(LOOKAHEAD_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "exit"
            and original_manifest["absent_accepted_ledger_keys"] == LOOKAHEAD_ABSENT_IMPORTS,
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



NINE15_PRODUCER = {
    "metadata": {
        "tag": "nine15_control",
        "id": 17864298397,
        "run_id": 51827193900,
        "run_attempt": 1,
        "name": "serotine90-nine-fifteen-minimum-gap-history-control-evidence-51827193900-1",
        "source_commit": "a99d08e5bfa7e811e3ca769a5d9b8f4932e0f227",
        "base_commit": "2c80319a6b3925c7d1cf29dc41931626e4730042",
        "zip_bytes": 115939872,
        "sha256": "96805ea686cf757e2811cec7717b2c22b746dbb8d23ebcf0291015b599d4be68",
        "binding_count": 1348,
        "binding_pin": {
            "bytes": 412795,
            "sha256": "571aa9d6f2cf95cd1ae0d2452ba9de0438822684d81f45ed69633c3ec51b99a1"
        },
        "report_pin": {
            "bytes": 817650,
            "sha256": "88a3732169d35b0409aa197699c89f2df77d9a97b7912fdb628c83f538725178"
        },
        "acceptance_pin": {
            "bytes": 40553,
            "sha256": "8f070a3d31c00e745d8ae02a81752ab8033e50e8531fa549dde4fa316d23716a"
        },
        "ledger_pin": {
            "bytes": 5497,
            "sha256": "f46576e34f5d96a00e30462856b78020aeffd3cb3f729a50bc301c7df1695092"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "1e03ee21a779074500e8306462c797a8c8b69c81"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "00fb8c4eddaeb8dbc10c753872cd136f077bbf89b7a0b082f520f986bddff2c6"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 1
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "1e03ee21a779074500e8306462c797a8c8b69c81"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "00fb8c4eddaeb8dbc10c753872cd136f077bbf89b7a0b082f520f986bddff2c6"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
            "P196.Foundations.LychrelDigitSums"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl.nine_fifteen_minimum_gap_two_predecessor_controls"
    ],
    "project": "Actual196ZeroGapNineFifteenMinimumGapHistoryControl",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control",
    "runtime": "serotine90-nine-fifteen-minimum-gap-history-control",
    "workflow": ".github/workflows/research-serotine90-nine-fifteen-minimum-gap-history-control.yml",
    "success": "EXACT_ACCEPTED_NINE_FIFTEEN_MINIMUM_GAP_HISTORY_CONTROL_INPUTS_READY",
    "report": "serotine90-nine-fifteen-minimum-gap-history-control-verification.json",
    "acceptance": "serotine90-nine-fifteen-minimum-gap-history-control-acceptance.json",
    "intake": "serotine90-nine-fifteen-minimum-gap-history-control-intake.json",
    "log": "serotine90-nine-fifteen-minimum-gap-history-control-verification.log",
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/ZeroGapNineFifteenMinimumGapHistoryControl.lean.txt"
    },
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/restore_inputs.py": "b9508b384da6ee69b1e702ee14c8a045fa65f08f",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/preflight.py": "2950943d4edc5c708e9bdba719ca4769915a0268",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/check_result.py": "42fbc483294e22933c03f08a9fcdeb3b9c091bc9",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/collect_evidence.py": "d96f14f059432c275eb93e5d2369f6812426e4a9",
        ".github/workflows/research-serotine90-nine-fifteen-minimum-gap-history-control.yml": "6aa1e72f7138bae71a17313ccbca2e1d49a338c3",
        "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "397aa5d3e4238e9776eff9e8891d03d30ff839d4",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control/candidate-inputs.json": "2709e6b43b690d5c657a7726df860e383500b052"
    }
}

FOURTH_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"
]

FOURTH_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "bc77d04006e03060f8fab059d34d42fcdcacf78b"
}

FOURTH_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ]
}

FOURTH_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"
    ]
}

FOURTH_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"
]

FOURTH_ACCEPTED_MODULES = [*INCOMING_ACCEPTED_MODULES, *INCOMING_MODULES]
FOURTH_ACCEPTED_KEYS = {**INCOMING_ACCEPTED_KEYS, **NINE15_PRODUCER["keys"]}
FOURTH_ACCEPTED_SOURCE_BLOBS = {**INCOMING_ACCEPTED_SOURCE_BLOBS, **NINE15_PRODUCER["blobs"]}
FOURTH_ACCEPTED_IMPORTS = {**INCOMING_ACCEPTED_IMPORTS, **INCOMING_IMPORTS}
FOURTH_OWNER_PINS = {
    **INCOMING_OWNER_PINS,
    "lean/registry.d/" + INCOMING_PROJECT + ".json":
        NINE15_PRODUCER["fixed_files"]["lean/registry.d/" + INCOMING_PROJECT + ".json"],
}
FOURTH_PROVENANCE_ONLY_MODULES = list(INCOMING_PROVENANCE_ONLY_MODULES)
FOURTH_ABSENT_IMPORTS = list(INCOMING_ABSENT_IMPORTS)

FOURTH_IMPORTED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
]

FOURTH_IMPORTED_KEYS = {
    module: FOURTH_ACCEPTED_KEYS[module] for module in FOURTH_IMPORTED_MODULES
}
FOURTH_IMPORTED_SOURCE_BLOBS = {
    module: FOURTH_ACCEPTED_SOURCE_BLOBS[module] for module in FOURTH_IMPORTED_MODULES
}
FOURTH_IMPORTED_IMPORTS = {
    module: FOURTH_ACCEPTED_IMPORTS[module] for module in FOURTH_IMPORTED_MODULES
}

FOURTH_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five"

FOURTH_RUNTIME = "serotine90-nine-fifteen-growing-four-eight-seven-five"

FOURTH_PROJECT = "Actual196ZeroGapNineFifteenGrowingFourEightSevenFive"

FOURTH_WORKFLOW = ".github/workflows/research-serotine90-nine-fifteen-growing-four-eight-seven-five.yml"

FOURTH_SUCCESS = "EXACT_ACCEPTED_NINE_FIFTEEN_GROWING_FOUR_EIGHT_SEVEN_FIVE_INPUTS_READY"

FOURTH_PUBLIC_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible": "theorem growing_nine_entry_four_eight_seven_five_impossible\n    (b p : Nat → Nat) (L j : Nat)\n    (hb : Admissible L b)\n    (hj : 4 ≤ j) (hroom : j+3 < L)\n    (hbG : carry b L = 1) (hpNG : carry p (L+1) = 0)\n    (hbp : ∀ i, i < L+1 → nextColumns b L i = p i)\n    (hpNine : p 1 = 9)\n    (h0 : nextColumns p (L+1) 0 = 9)\n    (h1 : nextColumns p (L+1) 1 = 9)\n    (h2 : nextColumns p (L+1) 2 = 10)\n    (hNine : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)\n    (hFour : nextColumns p (L+1) j = 4)\n    (hEight : nextColumns p (L+1) (j+1) = 8)\n    (hSeven : nextColumns p (L+1) (j+2) = 7)\n    (hFive : nextColumns p (L+1) (j+3) = 5) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth": "theorem nine_entry_four_eight_seven_five_predecessor_nongrowth\n    (b p : Nat → Nat) (B W j : Nat)\n    (hb : Admissible B b)\n    (hj : 4 ≤ j) (hroom : j+3 < B)\n    (hw : nextWidth b B = W)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hpNG : carry p W = 0) (hpNine : p 1 = 9)\n    (h0 : nextColumns p W 0 = 9)\n    (h1 : nextColumns p W 1 = 9)\n    (h2 : nextColumns p W 2 = 10)\n    (hNine : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hFour : nextColumns p W j = 4)\n    (hEight : nextColumns p W (j+1) = 8)\n    (hSeven : nextColumns p W (j+2) = 7)\n    (hFive : nextColumns p W (j+3) = 5) : carry b B = 0"
}

FOURTH_EXPLICIT_ARGUMENTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible": 19,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth": 20
}

FOURTH_RESULT_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth": "carry b B = 0"
}

FOURTH_ORIGINAL_BINDING_PATHS = {
    "nine15_control": "artifact-bindings.json",
    "zero_control": "original/zero_control/artifact-bindings.json",
    "exit": "original/zero_control/original/exit/artifact-bindings.json",
    "sixth": "original/zero_control/original/exit/original/sixth/artifact-bindings.json",
    "continuation": "original/zero_control/original/exit/original/sixth/original/continuation/artifact-bindings.json",
    "profiles": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/artifact-bindings.json",
    "ng_history": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/artifact-bindings.json",
    "control": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json",
    "growth": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/artifact-bindings.json",
    "neighbour": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/artifact-bindings.json"
}

FOURTH_AUTHORITY_PATHS = {
    "P196.Foundations.LychrelDigitSums": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/original/own/original/92af-active-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "original/zero_control/original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "serotine90-nine-fifteen-minimum-gap-history-control-verification.json"
}

NINE15_ORIGINAL_AUTHORITY_PATHS = {
    "P196.Foundations.LychrelDigitSums": "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/original/own/original/92af-active-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "serotine90-two-seven-seven-seven-zero-marker-control-verification.json"
}


def require_fourth_audit_contract(manifest, source):
    text = source.decode("utf-8")
    require(list(FOURTH_PUBLIC_TYPES) == FOURTH_AUDITS
            and FOURTH_EXPLICIT_ARGUMENTS == {
                FOURTH_AUDITS[0]: 19, FOURTH_AUDITS[1]: 20}
            and FOURTH_RESULT_TYPES == {
                FOURTH_AUDITS[0]: "False", FOURTH_AUDITS[1]: "carry b B = 0"},
            "Both complete unspecialized public audit types are required")
    for endpoint in FOURTH_AUDITS:
        head = "theorem " + endpoint.rsplit(".", 1)[1] + "\n"
        require(text.count(head) == 1,
                "Exactly one complete public declaration is required: " + endpoint)
        start = text.index(head)
        end = text.index(" := by", start)
        require(text[start:end].rstrip() == FOURTH_PUBLIC_TYPES[endpoint],
                "The complete arbitrary-parameter public statement changed: " + endpoint)
    require(manifest["audit_explicit_argument_counts"] == FOURTH_EXPLICIT_ARGUMENTS
            and manifest["audit_result_types"] == FOURTH_RESULT_TYPES
            and manifest["audit_public_types"] == FOURTH_PUBLIC_TYPES,
            "The complete19/20-argument audit contract changed")


def nine15_producer_metadata():
    return dict(NINE15_PRODUCER["metadata"])


def nine15_producer_receipt():
    return {
        **nine15_producer_metadata(),
        "validated_fresh_modules": list(NINE15_PRODUCER["modules"]),
        "validated_fresh_keys": dict(NINE15_PRODUCER["keys"]),
        "validated_audited_endpoints": list(NINE15_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_nine15_producer_pins():
    require_zero_control_producer_pins()
    require_incoming_target_pins()
    spec = NINE15_PRODUCER
    metadata = nine15_producer_metadata()
    require(spec["modules"] == INCOMING_MODULES
            and spec["blobs"] == INCOMING_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == INCOMING_IMPORTS
            and spec["endpoints"] == INCOMING_ENDPOINTS
            and spec["audits"] == INCOMING_AUDITS
            and spec["project"] == INCOMING_PROJECT
            and spec["packet"] == INCOMING_PACKET
            and spec["runtime"] == INCOMING_RUNTIME
            and spec["workflow"] == INCOMING_WORKFLOW
            and spec["success"] == INCOMING_SUCCESS,
            "Original accepted NineFifteenControl source or scope differs")
    require(metadata["tag"] == "nine15_control"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 1
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original NineFifteenControl1/1/1 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original NineFifteenControl commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original NineFifteenControl identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original NineFifteenControl artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original NineFifteenControl raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original NineFifteenControl wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original NineFifteenControl wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original NineFifteenControl key or checkpoint path differs: " + module)


def read_nine15_producer_packet(directory):
    require_nine15_producer_pins()
    spec = NINE15_PRODUCER
    metadata = nine15_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful NineFifteenControl binding")
    binding = parse_json(raw_binding, "Original successful NineFifteenControl binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original NineFifteenControl producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential NineFifteenControl binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original NineFifteenControl member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original NineFifteenControl raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original NineFifteenControl wrapper differs: " + name)
    prefix = "original/zero_control/"
    nested = read_zero_control_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer NineFifteenControl binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def require_fourth_target_pins():
    require(FOURTH_MODULES == ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"]
            and FOURTH_BLOBS == {FOURTH_MODULES[0]: "bc77d04006e03060f8fab059d34d42fcdcacf78b"}
            and FOURTH_IMPORTS == {FOURTH_MODULES[0]: ["P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"]}
            and FOURTH_ENDPOINTS == {FOURTH_MODULES[0]: ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible","P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"]}
            and FOURTH_AUDITS == ["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible","P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"],
            "Exactly one uniform4875 root and two complete nineteen/twenty-argument endpoints are required")
    require(FOURTH_ACCEPTED_MODULES == [*INCOMING_ACCEPTED_MODULES, *INCOMING_MODULES]
            and len(FOURTH_ACCEPTED_MODULES) == len(set(FOURTH_ACCEPTED_MODULES)) == 12
            and FOURTH_ACCEPTED_KEYS == {
                **INCOMING_ACCEPTED_KEYS, **NINE15_PRODUCER["keys"]}
            and FOURTH_ACCEPTED_SOURCE_BLOBS == {
                **INCOMING_ACCEPTED_SOURCE_BLOBS, **NINE15_PRODUCER["blobs"]}
            and FOURTH_ACCEPTED_IMPORTS == {
                **INCOMING_ACCEPTED_IMPORTS, **INCOMING_IMPORTS}
            and FOURTH_OWNER_PINS == {
                **INCOMING_OWNER_PINS,
                "lean/registry.d/" + INCOMING_PROJECT + ".json":
                    NINE15_PRODUCER["fixed_files"]["lean/registry.d/" + INCOMING_PROJECT + ".json"]}
            and len(FOURTH_OWNER_PINS) == 8
            and FOURTH_ABSENT_IMPORTS == [FOUNDATION]
            and FOURTH_PROVENANCE_ONLY_MODULES == INCOMING_PROVENANCE_ONLY_MODULES,
            "Exact twelve-restored/eight-owner original custody scope differs")
    require(FOURTH_IMPORTED_MODULES == [FOUNDATION, NG_FIRST_MODULE, NG_SECOND_MODULE]
            and len(FOURTH_IMPORTED_MODULES) == 3
            and FOURTH_IMPORTED_KEYS == {
                module: FOURTH_ACCEPTED_KEYS[module] for module in FOURTH_IMPORTED_MODULES}
            and FOURTH_IMPORTED_SOURCE_BLOBS == {
                module: FOURTH_ACCEPTED_SOURCE_BLOBS[module] for module in FOURTH_IMPORTED_MODULES}
            and FOURTH_IMPORTED_IMPORTS == {
                module: FOURTH_ACCEPTED_IMPORTS[module] for module in FOURTH_IMPORTED_MODULES},
            "Exact three-module imported subset differs from restored custody")
    seen = set()
    todo = list(FOURTH_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in FOURTH_IMPORTS:
            imports = FOURTH_IMPORTS[module]
        else:
            require(module in FOURTH_IMPORTED_IMPORTS,
                    "Unexpected uniform4875 dependency: " + module)
            imports = FOURTH_IMPORTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(FOURTH_MODULES) | set(FOURTH_IMPORTED_MODULES),
            "Fresh one/imported three dependency closure differs")


def fourth_input_path(module, relative):
    require(module in FOURTH_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected fixed fourth-ancestor original custody path")
    return relative


def validate_nine15_producer(bundle, parser):
    tag = "nine15_control"
    spec = NINE15_PRODUCER
    metadata = nine15_producer_metadata()
    payload = bundle["payload"]
    zero_bundle = bundle["nested"]
    zero_payload = zero_bundle["payload"]
    exit_bundle = zero_bundle["nested"]
    exit_payload = exit_bundle["payload"]
    sixth_bundle = exit_bundle["nested"]
    sixth_payload = sixth_bundle["payload"]
    continuation_bundle = sixth_bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    zero_report, zero_acceptance, zero_intake, zero_ledger = validate_zero_control_producer(zero_bundle, parser)
    original_names = [*CONTROLS, *INCOMING_OWNER_PINS]
    for module in INCOMING_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == zero_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 77
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["imported_module_keys"] == INCOMING_IMPORTED_KEYS
            and acceptance["explicit_argument_counts"] == INCOMING_EXPLICIT_ARGUMENTS
            and acceptance["top_level_field_counts"] == INCOMING_OUTPUT_FIELDS
            and acceptance["complete_source_public_types"]
                == {INCOMING_AUDITS[0]: INCOMING_PUBLIC_TYPE},
            "Original producer acceptance is incomplete: " + tag)
    expected_zero = zero_control_producer_receipt()
    expected_bindings = {
        "zero_control": record(zero_payload["artifact-bindings.json"]),
        "exit": record(exit_payload["artifact-bindings.json"]),
        "sixth": record(sixth_payload["artifact-bindings.json"]),
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in INCOMING_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(INCOMING_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == INCOMING_ACCEPTED_KEYS
            and intake["imported_module_keys"] == INCOMING_IMPORTED_KEYS
            and intake["dependency_donors"] == {
                module: "zero_control" for module in INCOMING_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_zero_control_producer"] == expected_zero
            and intake["original_exit_producer"] == acceptance["original_exit_producer"]
                == zero_intake["producer"]
            and intake["original_sixth_producer"] == acceptance["original_sixth_producer"]
                == zero_intake["original_sixth_producer"]
            and intake["original_continuation_producer"] == acceptance["original_continuation_producer"]
                == zero_intake["original_continuation_producer"]
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == zero_intake["original_profiles_producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == zero_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == zero_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == zero_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == zero_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == zero_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == zero_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == NINE15_ORIGINAL_AUTHORITY_PATHS
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(zero_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(zero_payload[name], identity, "Original consumed ZeroMarkerControl file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 78
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: incoming_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in INCOMING_ACCEPTED_MODULES},
            "Original producer eleven-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(zero_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine ZeroMarkerControl ledger: " + tag)
    expected_live = {"donor": "zero_control", "path": LEDGER,
                     **record(zero_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in zero_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == INCOMING_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in INCOMING_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = INCOMING_ACCEPTED_KEYS[module]
        require(git_blob(source) == INCOMING_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == INCOMING_ACCEPTED_IMPORTS[module]
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        if module in INCOMING_IMPORTED_MODULES:
            require(report["source_modules_sha256"][module] == sha(source),
                    "Original imported source report identity differs: " + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in zero_ledger for module in spec["modules"])
            and ledger == {**zero_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine ZeroMarkerControl ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_restored_project_modules"] == 11
            and original_manifest["imported_dependencies"] == INCOMING_IMPORTED_KEYS
            and original_manifest["accepted_dependencies"] == INCOMING_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "zero_control" for module in INCOMING_ACCEPTED_MODULES}
            and original_manifest["donors"] == [zero_control_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == INCOMING_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(INCOMING_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "zero_control"
            and original_manifest["absent_accepted_ledger_keys"] == INCOMING_ABSENT_IMPORTS,
            "Original producer manifest authority/scope differs: " + tag)
    require_nine_control_audit_contract(
        original_manifest, payload[source_path(INCOMING_MODULES[0])])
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


UNIFORM_BC77_PRODUCER = {
    "metadata": {
        "tag": "bc77",
        "id": 17866693644,
        "run_id": 51833547228,
        "run_attempt": 1,
        "name": "serotine90-nine-fifteen-growing-four-eight-seven-five-evidence-51833547228-1",
        "source_commit": "00e39aa581624cbf9139f7c2e10a88c4908a6e10",
        "base_commit": "0b081833ab7fe6ab26d3453739bfc109bd143efb",
        "zip_bytes": 127144144,
        "sha256": "a2e473fbe60c624e0e41921d2e7644864a8493a35f311b8f1fa5b520c9361bf1",
        "binding_count": 1511,
        "binding_pin": {
            "bytes": 481449,
            "sha256": "fb948b52b18bb4ba22a114733ca9e963314de40cf133b586040006d7fbea19f1"
        },
        "report_pin": {
            "bytes": 818537,
            "sha256": "0e6b20f991a8dd16bb7fd38ffd84cc9208a78b754973e8e560d1fab714591e9a"
        },
        "acceptance_pin": {
            "bytes": 41837,
            "sha256": "480146089f5fbfc765c59e101b71d4dc526dd445fcef32089bdfd97c0bb9b108"
        },
        "ledger_pin": {
            "bytes": 5645,
            "sha256": "771b97d1d652bc004afa2098cec202f45ff30639b60a340bb7783736416b15de"
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "bc77d04006e03060f8fab059d34d42fcdcacf78b"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "ace33483e3ab52aea958df7a1f64782c98ada5be18d07fb2617d3997d32e4878"
        },
        "expected_fresh_modules": 1,
        "expected_fresh_replays": 1,
        "expected_audited_endpoints": 2
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "bc77d04006e03060f8fab059d34d42fcdcacf78b"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "ace33483e3ab52aea958df7a1f64782c98ada5be18d07fb2617d3997d32e4878"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.growing_nine_entry_four_eight_seven_five_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive.nine_entry_four_eight_seven_five_predecessor_nongrowth"
    ],
    "project": "Actual196ZeroGapNineFifteenGrowingFourEightSevenFive",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five",
    "runtime": "serotine90-nine-fifteen-growing-four-eight-seven-five",
    "workflow": ".github/workflows/research-serotine90-nine-fifteen-growing-four-eight-seven-five.yml",
    "success": "EXACT_ACCEPTED_NINE_FIFTEEN_GROWING_FOUR_EIGHT_SEVEN_FIVE_INPUTS_READY",
    "report": "serotine90-nine-fifteen-growing-four-eight-seven-five-verification.json",
    "acceptance": "serotine90-nine-fifteen-growing-four-eight-seven-five-acceptance.json",
    "intake": "serotine90-nine-fifteen-growing-four-eight-seven-five-intake.json",
    "log": "serotine90-nine-fifteen-growing-four-eight-seven-five-verification.log",
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/ZeroGapNineFifteenGrowingFourEightSevenFive.lean.txt"
    },
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/candidate-inputs.json": "692ffa88f4523d1ffd2cf893c8d41e4f3efdd24d",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/restore_inputs.py": "a327f48669da33e7e50055b90bd347b5a20334ca",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/preflight.py": "0437a332b55adfc488d2ff168cb3e77ed2e56b23",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/check_result.py": "190f9434cac7ad8573f5f6d1df3351c6673e1849",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five/collect_evidence.py": "b0c52071fde9eb3d4867b0333e2beb328b9a6732",
        ".github/workflows/research-serotine90-nine-fifteen-growing-four-eight-seven-five.yml": "2b0bb0228e9b136ec7b05e44961713b5eb4dc3a7",
        "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "dd1ca35d1cb9bd2aa7de59b9fef42cad30f0b6b0"
    }
}

UNIFORM_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl"
]

UNIFORM_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "c6803ad942f1e040e96d03c60a584b9e66b3fa50",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "24ec3badcde53b602d69d5ec73d7bfe30dabacfa",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd"
}

UNIFORM_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

UNIFORM_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control"
    ]
}

UNIFORM_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control"
]

UNIFORM_PUBLIC_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile": "theorem growing_six_twelve_fourteen_prefix_profile\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)\n    (hqG : carry q L = 1)\n    (h0 : nextColumns q L 0 = 6)\n    (h1 : nextColumns q L 1 = 12)\n    (h2 : nextColumns q L 2 = 14) :\n    q 0 = 15 ∧ carry q 1 = 1 ∧\n    ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨\n     (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧\n    ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨\n     (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧\n    7 ≤ nextColumns q L 3 ∧\n    (nextColumns q L 3 = 9 →\n      ((q 3 = 1 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨\n       (q 3 = 10 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1)))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split": "theorem thirteen_five_nine_incoming_clock_split\n    (q a : Nat → Nat) (Q A : Nat)\n    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)\n    (hw : nextWidth q Q = A)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (h0 : nextColumns a A 0 = 13)\n    (h1 : nextColumns a A 1 = 5)\n    (h2 : nextColumns a A 2 = 9)\n    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :\n    ThirteenFiveNinePredecessorEntry a A ∧\n    (carry q Q = 0 ∨\n      (carry q Q = 1 ∧ a 3 = 9 ∧ nextColumns a A 3 = 9 ∧\n        carry a 4 = 1 ∧ carry a (A-4) = 0))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry": "theorem nongrowth_six_twelve_fourteen_predecessor_entry\n    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)\n    (hqNG : carry q L = 0)\n    (h0 : nextColumns q L 0 = 6)\n    (h1 : nextColumns q L 1 = 12)\n    (h2 : nextColumns q L 2 = 14)\n    (h3 : nextColumns q L 3 = 6 ∨ nextColumns q L 3 = 4 ∨\n      nextColumns q L 3 = 9) :\n    SixTwelveFourteenNongrowthEntry q L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry": "theorem growing_three_six_seven_predecessor_entry\n    (h : Nat → Nat) (L : Nat) (hh : Admissible L h) (hL : 4 ≤ L)\n    (hhG : carry h L = 1)\n    (h0 : nextColumns h L 0 = 3)\n    (h1 : nextColumns h L 1 = 6)\n    (h2 : nextColumns h L 2 = 7) :\n    ThreeSixSevenGrowingEntry h L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry": "theorem thirteen_five_nine_nongrowth_ancestry_entry\n    (r h q a : Nat → Nat) (R H Q A : Nat)\n    (hr : Admissible R r) (hh : Admissible H h)\n    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)\n    (hwRH : nextWidth r R = H)\n    (hrh : ∀ i, i < H → nextColumns r R i = h i)\n    (hwHQ : nextWidth h H = Q)\n    (hhq : ∀ i, i < Q → nextColumns h H i = q i)\n    (hwQA : nextWidth q Q = A)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (hqNG : carry q Q = 0)\n    (h0 : nextColumns a A 0 = 13)\n    (h1 : nextColumns a A 1 = 5)\n    (h2 : nextColumns a A 2 = 9)\n    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :\n    ThirteenFiveNinePredecessorEntry a A ∧\n    SixTwelveFourteenNongrowthEntry q Q ∧\n    ThreeSixSevenGrowingEntry h H ∧ carry r R = 0 ∧\n    R = H ∧ A = Q ∧ Q = H+1 ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧ q 3 = 4 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0 ∧\n    carry q 4 = 0 ∧ carry q (Q-4) = 1",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control": "theorem immediate_nongrowth_three_row_control :\n    Admissible 10 immediateControlH ∧\n    Admissible 10 immediateControlQ ∧\n    Admissible 10 immediateControlA ∧\n    carry immediateControlH 10 = 0 ∧\n    carry immediateControlQ 10 = 0 ∧\n    carry immediateControlA 10 = 0 ∧\n    nextWidth immediateControlH 10 = 10 ∧\n    nextWidth immediateControlQ 10 = 10 ∧\n    nextWidth immediateControlA 10 = 10 ∧\n    (∀ i, i < 10 → nextColumns immediateControlH 10 i = immediateControlQ i) ∧\n    (∀ i, i < 10 → nextColumns immediateControlQ 10 i = immediateControlA i) ∧\n    ThirteenFiveNinePredecessorEntry immediateControlA 10 ∧\n    SixTwelveFourteenNongrowthEntry immediateControlQ 10 ∧\n    immediateControlH 0 = 1 ∧ immediateControlH 1 = 13 ∧\n    immediateControlQ 3 = 3 ∧ immediateControlA 3 = 6 ∧\n    nextColumns immediateControlA 10 3 = 14",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine": "theorem thirteen_five_nine_four_row_entry_has_fourth_nine\n    (r h q a : Nat → Nat) (R H Q A : Nat)\n    (hr : Admissible R r) (hh : Admissible H h)\n    (hq : Admissible Q q) (ha : Admissible A a) (hA : 5 ≤ A)\n    (hwRH : nextWidth r R = H)\n    (hrh : ∀ i, i < H → nextColumns r R i = h i)\n    (hwHQ : nextWidth h H = Q)\n    (hhq : ∀ i, i < Q → nextColumns h H i = q i)\n    (hwQA : nextWidth q Q = A)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (h0 : nextColumns a A 0 = 13)\n    (h1 : nextColumns a A 1 = 5)\n    (h2 : nextColumns a A 2 = 9)\n    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :\n    ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control": "theorem physical_surviving_nine_div11_control :\n    Admissible 12 residualR ∧\n    Admissible 12 residualH ∧\n    Admissible 13 residualQ ∧\n    Admissible 13 residualA ∧\n    Admissible 13 residualB ∧\n    carry residualR 12 = 0 ∧\n    carry residualH 12 = 1 ∧\n    carry residualQ 13 = 0 ∧\n    carry residualA 13 = 0 ∧\n    nextWidth residualR 12 = 12 ∧\n    nextWidth residualH 12 = 13 ∧\n    nextWidth residualQ 13 = 13 ∧\n    nextWidth residualA 13 = 13 ∧\n    (∀ i, i < 12 → nextColumns residualR 12 i = residualH i) ∧\n    (∀ i, i < 13 → nextColumns residualH 12 i = residualQ i) ∧\n    (∀ i, i < 13 → nextColumns residualQ 13 i = residualA i) ∧\n    (∀ i, i < 13 → nextColumns residualA 13 i = residualB i) ∧\n    residualA 0 = 6 ∧\n    residualA 1 = 12 ∧\n    residualA 2 = 14 ∧\n    residualA 3 = 9 ∧\n    residualQ 0 = 3 ∧\n    residualQ 1 = 6 ∧\n    residualQ 2 = 7 ∧\n    residualQ 3 = 4 ∧\n    nextColumns residualA 13 0 = 13 ∧\n    nextColumns residualA 13 1 = 5 ∧\n    nextColumns residualA 13 2 = 9 ∧\n    nextColumns residualA 13 3 = 9 ∧\n    carry residualA 4 = 1 ∧\n    carry residualA 9 = 0 ∧\n    carry residualQ 4 = 0 ∧\n    carry residualQ 9 = 1 ∧\n    residualH 0 = 12 ∧\n    value residualR 12 = 627092290616 ∧\n    value residualH 12 = 1243184581342 ∧\n    value residualQ 13 = 3675039394763 ∧\n    value residualA 13 = 7349978700526 ∧\n    value residualB 13 = 13600057499963 ∧\n    value residualR 12 % 11 = 0 ∧\n    value residualH 12 % 11 = 0 ∧\n    value residualQ 13 % 11 = 0 ∧\n    value residualA 13 % 11 = 0 ∧\n    value residualB 13 % 11 = 0 ∧\n    value residualR 12 % 3 = 2 ∧\n    value residualH 12 % 3 = 1 ∧\n    value residualQ 13 % 3 = 2 ∧\n    value residualA 13 % 3 = 1 ∧\n    value residualB 13 % 3 = 2 ∧\n    Canonical 519999290701 residualSeedDigits 12 ∧\n    (∀ i, i < 12 → columnSum residualSeedDigits 12 i = residualR i) ∧\n    Lychrel196.step 519999290701 = 627092290616 ∧\n    Lychrel196.step 627092290616 = 1243184581342 ∧\n    Lychrel196.step 1243184581342 = 3675039394763 ∧\n    Lychrel196.step 3675039394763 = 7349978700526 ∧\n    Lychrel196.step 7349978700526 = 13600057499963 ∧\n    519999290701 % 11 = 0 ∧\n    519999290701 % 3 = 1"
}

UNIFORM_EXPLICIT_ARGUMENTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control": 0,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine": 23,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control": 0
}

UNIFORM_RESULT_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile": "q 0 = 15 ∧ carry q 1 = 1 ∧\n    ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨\n     (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧\n    ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨\n     (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧\n    7 ≤ nextColumns q L 3 ∧\n    (nextColumns q L 3 = 9 →\n      ((q 3 = 1 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨\n       (q 3 = 10 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1)))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split": "ThirteenFiveNinePredecessorEntry a A ∧\n    (carry q Q = 0 ∨\n      (carry q Q = 1 ∧ a 3 = 9 ∧ nextColumns a A 3 = 9 ∧\n        carry a 4 = 1 ∧ carry a (A-4) = 0))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry": "SixTwelveFourteenNongrowthEntry q L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry": "ThreeSixSevenGrowingEntry h L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry": "ThirteenFiveNinePredecessorEntry a A ∧\n    SixTwelveFourteenNongrowthEntry q Q ∧\n    ThreeSixSevenGrowingEntry h H ∧ carry r R = 0 ∧\n    R = H ∧ A = Q ∧ Q = H+1 ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧ q 3 = 4 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0 ∧\n    carry q 4 = 0 ∧ carry q (Q-4) = 1",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control": "Admissible 10 immediateControlH ∧\n    Admissible 10 immediateControlQ ∧\n    Admissible 10 immediateControlA ∧\n    carry immediateControlH 10 = 0 ∧\n    carry immediateControlQ 10 = 0 ∧\n    carry immediateControlA 10 = 0 ∧\n    nextWidth immediateControlH 10 = 10 ∧\n    nextWidth immediateControlQ 10 = 10 ∧\n    nextWidth immediateControlA 10 = 10 ∧\n    (∀ i, i < 10 → nextColumns immediateControlH 10 i = immediateControlQ i) ∧\n    (∀ i, i < 10 → nextColumns immediateControlQ 10 i = immediateControlA i) ∧\n    ThirteenFiveNinePredecessorEntry immediateControlA 10 ∧\n    SixTwelveFourteenNongrowthEntry immediateControlQ 10 ∧\n    immediateControlH 0 = 1 ∧ immediateControlH 1 = 13 ∧\n    immediateControlQ 3 = 3 ∧ immediateControlA 3 = 6 ∧\n    nextColumns immediateControlA 10 3 = 14",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine": "ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control": "Admissible 12 residualR ∧\n    Admissible 12 residualH ∧\n    Admissible 13 residualQ ∧\n    Admissible 13 residualA ∧\n    Admissible 13 residualB ∧\n    carry residualR 12 = 0 ∧\n    carry residualH 12 = 1 ∧\n    carry residualQ 13 = 0 ∧\n    carry residualA 13 = 0 ∧\n    nextWidth residualR 12 = 12 ∧\n    nextWidth residualH 12 = 13 ∧\n    nextWidth residualQ 13 = 13 ∧\n    nextWidth residualA 13 = 13 ∧\n    (∀ i, i < 12 → nextColumns residualR 12 i = residualH i) ∧\n    (∀ i, i < 13 → nextColumns residualH 12 i = residualQ i) ∧\n    (∀ i, i < 13 → nextColumns residualQ 13 i = residualA i) ∧\n    (∀ i, i < 13 → nextColumns residualA 13 i = residualB i) ∧\n    residualA 0 = 6 ∧\n    residualA 1 = 12 ∧\n    residualA 2 = 14 ∧\n    residualA 3 = 9 ∧\n    residualQ 0 = 3 ∧\n    residualQ 1 = 6 ∧\n    residualQ 2 = 7 ∧\n    residualQ 3 = 4 ∧\n    nextColumns residualA 13 0 = 13 ∧\n    nextColumns residualA 13 1 = 5 ∧\n    nextColumns residualA 13 2 = 9 ∧\n    nextColumns residualA 13 3 = 9 ∧\n    carry residualA 4 = 1 ∧\n    carry residualA 9 = 0 ∧\n    carry residualQ 4 = 0 ∧\n    carry residualQ 9 = 1 ∧\n    residualH 0 = 12 ∧\n    value residualR 12 = 627092290616 ∧\n    value residualH 12 = 1243184581342 ∧\n    value residualQ 13 = 3675039394763 ∧\n    value residualA 13 = 7349978700526 ∧\n    value residualB 13 = 13600057499963 ∧\n    value residualR 12 % 11 = 0 ∧\n    value residualH 12 % 11 = 0 ∧\n    value residualQ 13 % 11 = 0 ∧\n    value residualA 13 % 11 = 0 ∧\n    value residualB 13 % 11 = 0 ∧\n    value residualR 12 % 3 = 2 ∧\n    value residualH 12 % 3 = 1 ∧\n    value residualQ 13 % 3 = 2 ∧\n    value residualA 13 % 3 = 1 ∧\n    value residualB 13 % 3 = 2 ∧\n    Canonical 519999290701 residualSeedDigits 12 ∧\n    (∀ i, i < 12 → columnSum residualSeedDigits 12 i = residualR i) ∧\n    Lychrel196.step 519999290701 = 627092290616 ∧\n    Lychrel196.step 627092290616 = 1243184581342 ∧\n    Lychrel196.step 1243184581342 = 3675039394763 ∧\n    Lychrel196.step 3675039394763 = 7349978700526 ∧\n    Lychrel196.step 7349978700526 = 13600057499963 ∧\n    519999290701 % 11 = 0 ∧\n    519999290701 % 3 = 1"
}

UNIFORM_ORIGINAL_BINDING_PATHS = {
    "bc77": "artifact-bindings.json",
    "nine15_control": "original/nine15_control/artifact-bindings.json",
    "zero_control": "original/nine15_control/original/zero_control/artifact-bindings.json",
    "exit": "original/nine15_control/original/zero_control/original/exit/artifact-bindings.json",
    "sixth": "original/nine15_control/original/zero_control/original/exit/original/sixth/artifact-bindings.json",
    "continuation": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/artifact-bindings.json",
    "profiles": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/artifact-bindings.json",
    "ng_history": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/artifact-bindings.json",
    "control": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json",
    "growth": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/artifact-bindings.json",
    "neighbour": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/artifact-bindings.json"
}

UNIFORM_AUTHORITY_PATHS = {
    "P196.Foundations.LychrelDigitSums": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/original/own/original/92af-active-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "original/nine15_control/serotine90-nine-fifteen-minimum-gap-history-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "serotine90-nine-fifteen-growing-four-eight-seven-five-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json"
}

UNIFORM_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry"

UNIFORM_RUNTIME = "serotine90-thirteen-five-nine-ancestry"

UNIFORM_PROJECT = "Actual196ZeroGapThirteenFiveNineAncestry"

UNIFORM_WORKFLOW = ".github/workflows/research-serotine90-thirteen-five-nine-ancestry.yml"

UNIFORM_SUCCESS = "EXACT_ACCEPTED_THIRTEEN_FIVE_NINE_ANCESTRY_INPUTS_READY"

UNIFORM_BC77_ORIGINAL_AUTHORITY_PATHS = dict(FOURTH_AUTHORITY_PATHS)
UNIFORM_ACCEPTED_MODULES = [*FOURTH_ACCEPTED_MODULES, *FOURTH_MODULES, NG_THIRD_MODULE]
UNIFORM_ACCEPTED_KEYS = {
    **FOURTH_ACCEPTED_KEYS, **UNIFORM_BC77_PRODUCER["keys"],
    NG_THIRD_MODULE: NG_PRODUCER["keys"][NG_THIRD_MODULE],
}
UNIFORM_ACCEPTED_SOURCE_BLOBS = {
    **FOURTH_ACCEPTED_SOURCE_BLOBS, **UNIFORM_BC77_PRODUCER["blobs"],
    NG_THIRD_MODULE: NG_HISTORY_BLOBS[NG_THIRD_MODULE],
}
UNIFORM_ACCEPTED_IMPORTS = {
    **FOURTH_ACCEPTED_IMPORTS, **FOURTH_IMPORTS,
    NG_THIRD_MODULE: NG_HISTORY_IMPORTS[NG_THIRD_MODULE],
}
UNIFORM_IMPORTED_MODULES = [FOUNDATION, NG_THIRD_MODULE]
UNIFORM_IMPORTED_KEYS = {module: UNIFORM_ACCEPTED_KEYS[module] for module in UNIFORM_IMPORTED_MODULES}
UNIFORM_IMPORTED_SOURCE_BLOBS = {module: UNIFORM_ACCEPTED_SOURCE_BLOBS[module] for module in UNIFORM_IMPORTED_MODULES}
UNIFORM_IMPORTED_IMPORTS = {module: UNIFORM_ACCEPTED_IMPORTS[module] for module in UNIFORM_IMPORTED_MODULES}
UNIFORM_OWNER_PINS = {
    **FOURTH_OWNER_PINS,
    "lean/registry.d/" + FOURTH_PROJECT + ".json":
        UNIFORM_BC77_PRODUCER["fixed_files"]["lean/registry.d/" + FOURTH_PROJECT + ".json"],
}
UNIFORM_PROVENANCE_ONLY_MODULES = [
    module for module in FOURTH_PROVENANCE_ONLY_MODULES if module != NG_THIRD_MODULE
]
UNIFORM_ABSENT_IMPORTS = list(FOURTH_ABSENT_IMPORTS)


def bc77_producer_metadata():
    return dict(UNIFORM_BC77_PRODUCER["metadata"])


def bc77_producer_receipt():
    return {
        **bc77_producer_metadata(),
        "validated_fresh_modules": list(UNIFORM_BC77_PRODUCER["modules"]),
        "validated_fresh_keys": dict(UNIFORM_BC77_PRODUCER["keys"]),
        "validated_audited_endpoints": list(UNIFORM_BC77_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_bc77_producer_pins():
    require_nine15_producer_pins()
    require_fourth_target_pins()
    spec = UNIFORM_BC77_PRODUCER
    metadata = bc77_producer_metadata()
    require(spec["modules"] == FOURTH_MODULES
            and spec["blobs"] == FOURTH_BLOBS == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == FOURTH_IMPORTS
            and spec["endpoints"] == FOURTH_ENDPOINTS
            and spec["audits"] == FOURTH_AUDITS
            and spec["project"] == FOURTH_PROJECT
            and spec["packet"] == FOURTH_PACKET
            and spec["runtime"] == FOURTH_RUNTIME
            and spec["workflow"] == FOURTH_WORKFLOW
            and spec["success"] == FOURTH_SUCCESS,
            "Original accepted NineFifteenGrowing4875 source or scope differs")
    require(metadata["tag"] == "bc77"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 1
            and metadata["expected_audited_endpoints"] == 2
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original NineFifteenGrowing4875 1/1/2 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original NineFifteenGrowing4875 commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original NineFifteenGrowing4875 identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original NineFifteenGrowing4875 artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original NineFifteenGrowing4875 raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original NineFifteenGrowing4875 wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original NineFifteenGrowing4875 wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original NineFifteenGrowing4875 key or checkpoint path differs: " + module)


def read_bc77_producer_packet(directory):
    require_bc77_producer_pins()
    spec = UNIFORM_BC77_PRODUCER
    metadata = bc77_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful NineFifteenGrowing4875 binding")
    binding = parse_json(raw_binding, "Original successful NineFifteenGrowing4875 binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original NineFifteenGrowing4875 producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential NineFifteenGrowing4875 binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original NineFifteenGrowing4875 member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original NineFifteenGrowing4875 raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original NineFifteenGrowing4875 wrapper differs: " + name)
    prefix = "original/nine15_control/"
    nested = read_nine15_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer NineFifteenGrowing4875 binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def uniform_input_path(module, relative):
    require(module in UNIFORM_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected thirteen-five-nine original custody path")
    if module == NG_THIRD_MODULE:
        prefix = UNIFORM_ORIGINAL_BINDING_PATHS["ng_history"].rsplit("/", 1)[0] + "/"
        return prefix + relative
    return relative


def require_uniform_audit_contract(manifest, module, source):
    require(module in UNIFORM_MODULES, "Unexpected fresh thirteen-five-nine module")
    text = source.decode("utf-8")
    require(list(UNIFORM_PUBLIC_TYPES) == UNIFORM_AUDITS
            and UNIFORM_EXPLICIT_ARGUMENTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry": 9,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry": 8,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry": 24,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control": 0,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine": 23,
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control": 0
}
            and UNIFORM_RESULT_TYPES == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile": "q 0 = 15 ∧ carry q 1 = 1 ∧\n    ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨\n     (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧\n    ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨\n     (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧\n    7 ≤ nextColumns q L 3 ∧\n    (nextColumns q L 3 = 9 →\n      ((q 3 = 1 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨\n       (q 3 = 10 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1)))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split": "ThirteenFiveNinePredecessorEntry a A ∧\n    (carry q Q = 0 ∨\n      (carry q Q = 1 ∧ a 3 = 9 ∧ nextColumns a A 3 = 9 ∧\n        carry a 4 = 1 ∧ carry a (A-4) = 0))",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry": "SixTwelveFourteenNongrowthEntry q L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry": "ThreeSixSevenGrowingEntry h L",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry": "ThirteenFiveNinePredecessorEntry a A ∧\n    SixTwelveFourteenNongrowthEntry q Q ∧\n    ThreeSixSevenGrowingEntry h H ∧ carry r R = 0 ∧\n    R = H ∧ A = Q ∧ Q = H+1 ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧ q 3 = 4 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0 ∧\n    carry q 4 = 0 ∧ carry q (Q-4) = 1",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control": "Admissible 10 immediateControlH ∧\n    Admissible 10 immediateControlQ ∧\n    Admissible 10 immediateControlA ∧\n    carry immediateControlH 10 = 0 ∧\n    carry immediateControlQ 10 = 0 ∧\n    carry immediateControlA 10 = 0 ∧\n    nextWidth immediateControlH 10 = 10 ∧\n    nextWidth immediateControlQ 10 = 10 ∧\n    nextWidth immediateControlA 10 = 10 ∧\n    (∀ i, i < 10 → nextColumns immediateControlH 10 i = immediateControlQ i) ∧\n    (∀ i, i < 10 → nextColumns immediateControlQ 10 i = immediateControlA i) ∧\n    ThirteenFiveNinePredecessorEntry immediateControlA 10 ∧\n    SixTwelveFourteenNongrowthEntry immediateControlQ 10 ∧\n    immediateControlH 0 = 1 ∧ immediateControlH 1 = 13 ∧\n    immediateControlQ 3 = 3 ∧ immediateControlA 3 = 6 ∧\n    nextColumns immediateControlA 10 3 = 14",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine": "ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control": "Admissible 12 residualR ∧\n    Admissible 12 residualH ∧\n    Admissible 13 residualQ ∧\n    Admissible 13 residualA ∧\n    Admissible 13 residualB ∧\n    carry residualR 12 = 0 ∧\n    carry residualH 12 = 1 ∧\n    carry residualQ 13 = 0 ∧\n    carry residualA 13 = 0 ∧\n    nextWidth residualR 12 = 12 ∧\n    nextWidth residualH 12 = 13 ∧\n    nextWidth residualQ 13 = 13 ∧\n    nextWidth residualA 13 = 13 ∧\n    (∀ i, i < 12 → nextColumns residualR 12 i = residualH i) ∧\n    (∀ i, i < 13 → nextColumns residualH 12 i = residualQ i) ∧\n    (∀ i, i < 13 → nextColumns residualQ 13 i = residualA i) ∧\n    (∀ i, i < 13 → nextColumns residualA 13 i = residualB i) ∧\n    residualA 0 = 6 ∧\n    residualA 1 = 12 ∧\n    residualA 2 = 14 ∧\n    residualA 3 = 9 ∧\n    residualQ 0 = 3 ∧\n    residualQ 1 = 6 ∧\n    residualQ 2 = 7 ∧\n    residualQ 3 = 4 ∧\n    nextColumns residualA 13 0 = 13 ∧\n    nextColumns residualA 13 1 = 5 ∧\n    nextColumns residualA 13 2 = 9 ∧\n    nextColumns residualA 13 3 = 9 ∧\n    carry residualA 4 = 1 ∧\n    carry residualA 9 = 0 ∧\n    carry residualQ 4 = 0 ∧\n    carry residualQ 9 = 1 ∧\n    residualH 0 = 12 ∧\n    value residualR 12 = 627092290616 ∧\n    value residualH 12 = 1243184581342 ∧\n    value residualQ 13 = 3675039394763 ∧\n    value residualA 13 = 7349978700526 ∧\n    value residualB 13 = 13600057499963 ∧\n    value residualR 12 % 11 = 0 ∧\n    value residualH 12 % 11 = 0 ∧\n    value residualQ 13 % 11 = 0 ∧\n    value residualA 13 % 11 = 0 ∧\n    value residualB 13 % 11 = 0 ∧\n    value residualR 12 % 3 = 2 ∧\n    value residualH 12 % 3 = 1 ∧\n    value residualQ 13 % 3 = 2 ∧\n    value residualA 13 % 3 = 1 ∧\n    value residualB 13 % 3 = 2 ∧\n    Canonical 519999290701 residualSeedDigits 12 ∧\n    (∀ i, i < 12 → columnSum residualSeedDigits 12 i = residualR i) ∧\n    Lychrel196.step 519999290701 = 627092290616 ∧\n    Lychrel196.step 627092290616 = 1243184581342 ∧\n    Lychrel196.step 1243184581342 = 3675039394763 ∧\n    Lychrel196.step 3675039394763 = 7349978700526 ∧\n    Lychrel196.step 7349978700526 = 13600057499963 ∧\n    519999290701 % 11 = 0 ∧\n    519999290701 % 3 = 1"
},
            "All eight complete public types, including both zero-argument controls, are required")
    for endpoint in UNIFORM_ENDPOINTS[module]:
        short = endpoint.rsplit(".", 1)[1]
        declarations = list(re.finditer(
            r"^theorem " + re.escape(short) + r"(?=\s|:)", text, re.MULTILINE))
        require(len(declarations) == 1,
                "Exactly one complete public declaration is required: " + endpoint)
        start = declarations[0].start()
        end = text.index(" := by", start)
        require(text[start:end].rstrip() == UNIFORM_PUBLIC_TYPES[endpoint],
                "The complete public statement changed: " + endpoint)
    require(manifest["audit_explicit_argument_counts"] == UNIFORM_EXPLICIT_ARGUMENTS
            and manifest["audit_result_types"] == UNIFORM_RESULT_TYPES
            and manifest["audit_public_types"] == UNIFORM_PUBLIC_TYPES,
            "The complete8/13,9/8/24/0,23,0/full58 audit contract changed")


def require_uniform_target_pins():
    require(UNIFORM_MODULES == [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl"
]
            and UNIFORM_BLOBS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "c6803ad942f1e040e96d03c60a584b9e66b3fa50",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "24ec3badcde53b602d69d5ec73d7bfe30dabacfa",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd"
}
            and UNIFORM_IMPORTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
        "P196.Foundations.LychrelDigitSums"
    ]
}
            and UNIFORM_ENDPOINTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control"
    ]
}
            and UNIFORM_AUDITS == [
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control"
],
            "Exactly four ordered thirteen-five-nine roots and eight complete audits are required")
    require(UNIFORM_ACCEPTED_MODULES == [
                *FOURTH_ACCEPTED_MODULES, *FOURTH_MODULES, NG_THIRD_MODULE]
            and len(UNIFORM_ACCEPTED_MODULES) == len(set(UNIFORM_ACCEPTED_MODULES)) == 14
            and UNIFORM_ACCEPTED_KEYS == {
                **FOURTH_ACCEPTED_KEYS, **UNIFORM_BC77_PRODUCER["keys"],
                NG_THIRD_MODULE: NG_PRODUCER["keys"][NG_THIRD_MODULE]}
            and UNIFORM_ACCEPTED_SOURCE_BLOBS == {
                **FOURTH_ACCEPTED_SOURCE_BLOBS, **UNIFORM_BC77_PRODUCER["blobs"],
                NG_THIRD_MODULE: NG_HISTORY_BLOBS[NG_THIRD_MODULE]}
            and UNIFORM_ACCEPTED_IMPORTS == {
                **FOURTH_ACCEPTED_IMPORTS, **FOURTH_IMPORTS,
                NG_THIRD_MODULE: NG_HISTORY_IMPORTS[NG_THIRD_MODULE]}
            and NG_PRODUCER["blobs"][NG_THIRD_MODULE] == NG_HISTORY_BLOBS[NG_THIRD_MODULE]
            and NG_PRODUCER["imports"][NG_THIRD_MODULE] == NG_HISTORY_IMPORTS[NG_THIRD_MODULE]
            and UNIFORM_OWNER_PINS == {
                **FOURTH_OWNER_PINS,
                "lean/registry.d/" + FOURTH_PROJECT + ".json":
                    UNIFORM_BC77_PRODUCER["fixed_files"]["lean/registry.d/" + FOURTH_PROJECT + ".json"]}
            and len(UNIFORM_OWNER_PINS) == 9
            and UNIFORM_ABSENT_IMPORTS == [FOUNDATION]
            and UNIFORM_PROVENANCE_ONLY_MODULES == [
                module for module in FOURTH_PROVENANCE_ONLY_MODULES if module != NG_THIRD_MODULE],
            "Exact fourteen-restored/nine-owner original custody scope differs")
    require(UNIFORM_IMPORTED_MODULES == [FOUNDATION, NG_THIRD_MODULE]
            and len(UNIFORM_IMPORTED_MODULES) == len(set(UNIFORM_IMPORTED_MODULES)) == 2
            and UNIFORM_IMPORTED_KEYS == {
                module: UNIFORM_ACCEPTED_KEYS[module] for module in UNIFORM_IMPORTED_MODULES}
            and UNIFORM_IMPORTED_SOURCE_BLOBS == {
                module: UNIFORM_ACCEPTED_SOURCE_BLOBS[module] for module in UNIFORM_IMPORTED_MODULES}
            and UNIFORM_IMPORTED_IMPORTS == {
                module: UNIFORM_ACCEPTED_IMPORTS[module] for module in UNIFORM_IMPORTED_MODULES},
            "Exact two-module imported subset differs from restored custody")
    seen = set()
    todo = list(UNIFORM_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in UNIFORM_IMPORTS:
            imports = UNIFORM_IMPORTS[module]
        else:
            require(module in UNIFORM_IMPORTED_IMPORTS,
                    "Unexpected thirteen-five-nine dependency: " + module)
            imports = UNIFORM_IMPORTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(UNIFORM_MODULES) | set(UNIFORM_IMPORTED_MODULES),
            "Fresh four/imported two dependency closure differs")


def validate_bc77_producer(bundle, parser):
    tag = "bc77"
    spec = UNIFORM_BC77_PRODUCER
    metadata = bc77_producer_metadata()
    payload = bundle["payload"]
    nine15_bundle = bundle["nested"]
    nine15_payload = nine15_bundle["payload"]
    zero_bundle = nine15_bundle["nested"]
    zero_payload = zero_bundle["payload"]
    exit_bundle = zero_bundle["nested"]
    exit_payload = exit_bundle["payload"]
    sixth_bundle = exit_bundle["nested"]
    sixth_payload = sixth_bundle["payload"]
    continuation_bundle = sixth_bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    nine15_report, nine15_acceptance, nine15_intake, nine15_ledger = validate_nine15_producer(nine15_bundle, parser)
    original_names = [*CONTROLS, *FOURTH_OWNER_PINS]
    for module in FOURTH_ACCEPTED_MODULES:
        original_names += [source_path(module), *build_paths(module)]
    for name in original_names:
        require(payload[name] == nine15_payload[name],
                "Producer changed an original import/canonical input: " + tag + "/" + name)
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
            and acceptance["original_dependency_product_count"] == 84
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["imported_module_keys"] == FOURTH_IMPORTED_KEYS
            and acceptance["explicit_argument_counts"] == FOURTH_EXPLICIT_ARGUMENTS
            and acceptance["public_result_types"] == FOURTH_RESULT_TYPES
            and acceptance["complete_source_public_types"]
                == FOURTH_PUBLIC_TYPES,
            "Original producer acceptance is incomplete: " + tag)
    expected_nine15 = nine15_producer_receipt()
    expected_bindings = {
        "nine15_control": record(nine15_payload["artifact-bindings.json"]),
        "zero_control": record(zero_payload["artifact-bindings.json"]),
        "exit": record(exit_payload["artifact-bindings.json"]),
        "sixth": record(sixth_payload["artifact-bindings.json"]),
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in FOURTH_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(FOURTH_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == FOURTH_ACCEPTED_KEYS
            and intake["imported_module_keys"] == FOURTH_IMPORTED_KEYS
            and intake["dependency_donors"] == {
                module: "nine15_control" for module in FOURTH_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_nine15_control_producer"] == expected_nine15
            and intake["original_zero_control_producer"] == acceptance["original_zero_control_producer"]
                == nine15_intake["producer"]
            and intake["original_exit_producer"] == acceptance["original_exit_producer"]
                == nine15_intake["original_exit_producer"]
            and intake["original_sixth_producer"] == acceptance["original_sixth_producer"]
                == nine15_intake["original_sixth_producer"]
            and intake["original_continuation_producer"] == acceptance["original_continuation_producer"]
                == nine15_intake["original_continuation_producer"]
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == nine15_intake["original_profiles_producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == nine15_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == nine15_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == nine15_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == nine15_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == nine15_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == nine15_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == UNIFORM_BC77_ORIGINAL_AUTHORITY_PATHS
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(nine15_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(nine15_payload[name], identity, "Original consumed NineFifteenControl file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 85
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: fourth_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in FOURTH_ACCEPTED_MODULES},
            "Original producer twelve-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(nine15_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine NineFifteenControl ledger: " + tag)
    expected_live = {"donor": "nine15_control", "path": LEDGER,
                     **record(nine15_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in nine15_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == FOURTH_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in FOURTH_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = FOURTH_ACCEPTED_KEYS[module]
        require(git_blob(source) == FOURTH_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == FOURTH_ACCEPTED_IMPORTS[module]
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        if module in FOURTH_IMPORTED_MODULES:
            require(report["source_modules_sha256"][module] == sha(source),
                    "Original imported source report identity differs: " + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in nine15_ledger for module in spec["modules"])
            and ledger == {**nine15_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine NineFifteenControl ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 3
            and original_manifest["expected_restored_project_modules"] == 12
            and original_manifest["imported_dependencies"] == FOURTH_IMPORTED_KEYS
            and original_manifest["accepted_dependencies"] == FOURTH_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "nine15_control" for module in FOURTH_ACCEPTED_MODULES}
            and original_manifest["donors"] == [nine15_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == FOURTH_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(FOURTH_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "nine15_control"
            and original_manifest["absent_accepted_ledger_keys"] == FOURTH_ABSENT_IMPORTS,
            "Original producer manifest authority/scope differs: " + tag)
    require_fourth_audit_contract(
        original_manifest, payload[source_path(FOURTH_MODULES[0])])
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


GENERIC1359_PRODUCER = {
    "metadata": {
        "tag": "generic1359",
        "id": 17873981262,
        "run_id": 51850918314,
        "run_attempt": 1,
        "name": "serotine90-thirteen-five-nine-ancestry-evidence-51850918314-1",
        "source_commit": "549bee3b7541664e7275144afe3f35075bc6200a",
        "base_commit": "1b4ba95256cda8dc974b4252fd0390a58f396d1a",
        "zip_bytes": 140334329,
        "sha256": "74e9bd353a7b4c1d6c07eedcc30efe4872dac60897dbbc0246215864f2471159",
        "binding_count": 1763,
        "binding_pin": {
            "bytes": 558643,
            "sha256": "2f415d10a1383acaea8005498dbf264701c954e7d12440f47174672901a187ac",
        },
        "report_pin": {
            "bytes": 822059,
            "sha256": "3d729cea1c5eaf1dd53554595d0bb67ba39fa9df8a09471ef72d1f925503aecf",
        },
        "acceptance_pin": {
            "bytes": 64704,
            "sha256": "71c55f33018760b37ad1a05b5c0f1f1028f6c244ea51a3ef7ca6976b948c6de1",
        },
        "ledger_pin": {
            "bytes": 6223,
            "sha256": "b6f21195ff5f8f81e9d11f392f92cd23de1255cdd9b193936b66530d137f2fb4",
        },
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "e3fd6af7782f8d08e893c8baabae094f7125c145",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "e3767e4ac909f3349e57639ff1814b01d332cc60",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd",
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "989c2e4fa98c9bc0ccdb925476966cd78028afcab7f1499686cc10de2af788db",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "34dc2e7477103941ecbfbf227610f180fb4e4d8145556ebb454d1a410f2f27c3",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "47eaeb078920267e846ff80ff61357d41b7a800834c3c5f0b039ccc5f3678ad1",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "34fe421632d60859ae096395373ee6c20650f7a2f613b49cd7f7e7f684a15f26",
        },
        "expected_fresh_modules": 4,
        "expected_fresh_replays": 4,
        "expected_audited_endpoints": 8,
    },
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl",
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "e3fd6af7782f8d08e893c8baabae094f7125c145",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "e3767e4ac909f3349e57639ff1814b01d332cc60",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd",
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "989c2e4fa98c9bc0ccdb925476966cd78028afcab7f1499686cc10de2af788db",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "34dc2e7477103941ecbfbf227610f180fb4e4d8145556ebb454d1a410f2f27c3",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "47eaeb078920267e846ff80ff61357d41b7a800834c3c5f0b039ccc5f3678ad1",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "34fe421632d60859ae096395373ee6c20650f7a2f613b49cd7f7e7f684a15f26",
    },
    "expected_source_blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "e3fd6af7782f8d08e893c8baabae094f7125c145",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "e3767e4ac909f3349e57639ff1814b01d332cc60",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd",
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
            "P196.Foundations.LychrelDigitSums",
        ],
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine",
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": [
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control",
        ],
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.growing_six_twelve_fourteen_prefix_profile",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock.thirteen_five_nine_incoming_clock_split",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.nongrowth_six_twelve_fourteen_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.growing_three_six_seven_predecessor_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.thirteen_five_nine_nongrowth_ancestry_entry",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry.immediate_nongrowth_three_row_control",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry.thirteen_five_nine_four_row_entry_has_fourth_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl.physical_surviving_nine_div11_control",
    ],
    "project": "Actual196ZeroGapThirteenFiveNineAncestry",
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry",
    "runtime": "serotine90-thirteen-five-nine-ancestry",
    "workflow": ".github/workflows/research-serotine90-thirteen-five-nine-ancestry.yml",
    "report": "serotine90-thirteen-five-nine-ancestry-verification.json",
    "acceptance": "serotine90-thirteen-five-nine-ancestry-acceptance.json",
    "intake": "serotine90-thirteen-five-nine-ancestry-intake.json",
    "log": "serotine90-thirteen-five-nine-ancestry-verification.log",
    "success": "EXACT_ACCEPTED_THIRTEEN_FIVE_NINE_ANCESTRY_INPUTS_READY",
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/restore_inputs.py": "6f81f368cb8971d0415a2e0d2adc31da1de7f504",
        "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/candidate-inputs.json": "75a93732a4284636385ffe5b2702234658ec2d34",
        "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/preflight.py": "698742cd98ae3b4e3aff355c27fd15b65b026e49",
        "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/check_result.py": "eea575a024da1bb3137555df9bef3e2bcedcadb4",
        "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/collect_evidence.py": "16b44a908ce801afa08db7e325eff41319515f70",
        ".github/workflows/research-serotine90-thirteen-five-nine-ancestry.yml": "b9611560ee5a3843453ee6f7d67d648257a77e09",
        "lean/registry.d/Actual196ZeroGapThirteenFiveNineAncestry.json": "64d08169d07be435975b41aa37c5a354d09c5d9e",
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/ZeroGapThirteenFiveNineIncomingClock.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/ZeroGapThirteenFiveNineNongrowthAncestry.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/ZeroGapThirteenFiveNineFourRowEntry.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry/ZeroGapThirteenFiveNineNongrowthAncestryControl.lean.txt",
    },
}

ACTUAL1359_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor",
]

ACTUAL1359_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "a8b0b7ab495eb75024851c047ff50c5e04096d9b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": "17350a7b5677ad98117870f5e6d0c03c1a6f86b8",
}

ACTUAL1359_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    ],
}

ACTUAL1359_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth",
    ],
}

ACTUAL1359_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth",
]

ACTUAL1359_PUBLIC_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine": "theorem actual196_thirteen_five_nine_fourth_nine\n    (k : Nat) (d a : Nat → Nat) (A : Nat)\n    (hcan : Canonical (orbit 196 k) d A)\n    (hrep : ∀ i, i < A → columnSum d A i = a i)\n    (h0 : nextColumns a A 0 = 13)\n    (h1 : nextColumns a A 1 = 5)\n    (h2 : nextColumns a A 2 = 9)\n    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 14) :\n    ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible": "theorem actual196_thirteen_five_nine_fourteen_impossible\n    (k : Nat) (d a : Nat → Nat) (A : Nat)\n    (hcan : Canonical (orbit 196 k) d A)\n    (hrep : ∀ i, i < A → columnSum d A i = a i)\n    (h0 : nextColumns a A 0 = 13)\n    (h1 : nextColumns a A 1 = 5)\n    (h2 : nextColumns a A 2 = 9)\n    (h3 : nextColumns a A 3 = 14) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible": "theorem actual196_pair_thirteen_five_nine_fourteen_impossible\n    (k : Nat) (d a : Nat → Nat) (A : Nat)\n    (hcan : Canonical (orbit 196 k) d A)\n    (hrep : ∀ i, i < A → columnSum d A i = a i)\n    (h0 : a 0 = 13) (h1 : a 1 = 5) (h2 : a 2 = 9)\n    (h3 : a 3 = 14) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine": "theorem actual196_two_predecessor_growth_fourth_nine\n    (k : Nat) (d a b : Nat → Nat) (L W : Nat)\n    (hcan : Canonical (orbit 196 k) d L)\n    (hrep : ∀ i, i < L → columnSum d L i = a i)\n    (hL : 4 ≤ L) (hW : nextWidth a L = W)\n    (hab : ∀ i, i < W → nextColumns a L i = b i)\n    (hc : carry b W = 0)\n    (h0 : nextColumns b W 0 = 9)\n    (h1 : nextColumns b W 1 = 9)\n    (h2 : nextColumns b W 2 = 10)\n    (h3 : nextColumns b W 3 = 9) :\n    Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    SecondPredecessorSupport a L b W ∧\n    (carry a L = 1 →\n      W = L+1 ∧ b 1 = 9 ∧ b 2 = 15 ∧ b 3 = 9 ∧\n      PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1)",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth": "theorem actual196_two_predecessor_fourth_four_forces_nongrowth\n    (k : Nat) (d a b : Nat → Nat) (L W : Nat)\n    (hcan : Canonical (orbit 196 k) d L)\n    (hrep : ∀ i, i < L → columnSum d L i = a i)\n    (hL : 4 ≤ L) (hW : nextWidth a L = W)\n    (hab : ∀ i, i < W → nextColumns a L i = b i)\n    (hc : carry b W = 0)\n    (h0 : nextColumns b W 0 = 9)\n    (h1 : nextColumns b W 1 = 9)\n    (h2 : nextColumns b W 2 = 10)\n    (h3 : nextColumns b W 3 = 9)\n    (hFour : b 3 = 4) :\n    Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    carry a L = 0 ∧ W = L ∧ b 1 = 9 ∧ b 2 = 15 ∧\n    PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1",
}

ACTUAL1359_EXPLICIT_ARGUMENTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine": 16,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth": 17,
}

ACTUAL1359_RESULT_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine": "ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine": "Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    SecondPredecessorSupport a L b W ∧\n    (carry a L = 1 →\n      W = L+1 ∧ b 1 = 9 ∧ b 2 = 15 ∧ b 3 = 9 ∧\n      PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1)",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth": "Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    carry a L = 0 ∧ W = L ∧ b 1 = 9 ∧ b 2 = 15 ∧\n    PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1",
}

ACTUAL1359_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor"

ACTUAL1359_RUNTIME = "serotine90-actual-thirteen-five-nine-second-predecessor"

ACTUAL1359_PROJECT = "Actual196ZeroGapActualThirteenFiveNineSecondPredecessor"

ACTUAL1359_WORKFLOW = ".github/workflows/research-serotine90-actual-thirteen-five-nine-second-predecessor.yml"

ACTUAL1359_SUCCESS = "EXACT_ORIGINAL_GENERIC1359_OBJECTS_RESTORED_FOR_ACTUAL1359_FIRST_REPLAY"

ACTUAL1359_ACCEPTED_MODULES = [*UNIFORM_ACCEPTED_MODULES, *GENERIC1359_PRODUCER["modules"]]

ACTUAL1359_ACCEPTED_KEYS = {**UNIFORM_ACCEPTED_KEYS, **GENERIC1359_PRODUCER["keys"]}

ACTUAL1359_ACCEPTED_SOURCE_BLOBS = {**UNIFORM_ACCEPTED_SOURCE_BLOBS, **GENERIC1359_PRODUCER["blobs"]}

ACTUAL1359_ACCEPTED_IMPORTS = {**UNIFORM_ACCEPTED_IMPORTS, **GENERIC1359_PRODUCER["imports"]}

ACTUAL1359_IMPORTED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
]

ACTUAL1359_OWNER_PINS = {**UNIFORM_OWNER_PINS, "lean/registry.d/" + GENERIC1359_PRODUCER["project"] + ".json": GENERIC1359_PRODUCER["fixed_files"]["lean/registry.d/" + GENERIC1359_PRODUCER["project"] + ".json"]}

ACTUAL1359_PROVENANCE_ONLY_MODULES = list(UNIFORM_PROVENANCE_ONLY_MODULES)

ACTUAL1359_ABSENT_IMPORTS = list(UNIFORM_ABSENT_IMPORTS)

ACTUAL1359_ORIGINAL_BINDING_PATHS = {
    "generic1359": "artifact-bindings.json",
    "bc77": "original/bc77/artifact-bindings.json",
    "nine15_control": "original/bc77/original/nine15_control/artifact-bindings.json",
    "zero_control": "original/bc77/original/nine15_control/original/zero_control/artifact-bindings.json",
    "exit": "original/bc77/original/nine15_control/original/zero_control/original/exit/artifact-bindings.json",
    "sixth": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/artifact-bindings.json",
    "continuation": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/artifact-bindings.json",
    "profiles": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/artifact-bindings.json",
    "ng_history": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/artifact-bindings.json",
    "control": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json",
    "growth": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/artifact-bindings.json",
    "neighbour": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/artifact-bindings.json",
}

ACTUAL1359_AUTHORITY_PATHS = {
    "P196.Foundations.LychrelDigitSums": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/original/own/original/92af-active-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "original/bc77/original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "original/bc77/original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "original/bc77/original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "original/bc77/original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "original/bc77/original/nine15_control/serotine90-nine-fifteen-minimum-gap-history-control-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "original/bc77/serotine90-nine-fifteen-growing-four-eight-seven-five-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "serotine90-thirteen-five-nine-ancestry-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "serotine90-thirteen-five-nine-ancestry-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "serotine90-thirteen-five-nine-ancestry-verification.json",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "serotine90-thirteen-five-nine-ancestry-verification.json",
}

ACTUAL1359_IMPORTED_KEYS = {module: ACTUAL1359_ACCEPTED_KEYS[module] for module in ACTUAL1359_IMPORTED_MODULES}

ACTUAL1359_IMPORTED_SOURCE_BLOBS = {module: ACTUAL1359_ACCEPTED_SOURCE_BLOBS[module] for module in ACTUAL1359_IMPORTED_MODULES}

ACTUAL1359_IMPORTED_IMPORTS = {module: ACTUAL1359_ACCEPTED_IMPORTS[module] for module in ACTUAL1359_IMPORTED_MODULES}

def generic1359_producer_metadata():
    return dict(GENERIC1359_PRODUCER["metadata"])


def generic1359_producer_receipt():
    return {
        **generic1359_producer_metadata(),
        "validated_fresh_modules": list(GENERIC1359_PRODUCER["modules"]),
        "validated_fresh_keys": dict(GENERIC1359_PRODUCER["keys"]),
        "validated_audited_endpoints": list(GENERIC1359_PRODUCER["audits"]),
        "official_acceptance": True,
    }


def require_generic1359_producer_pins():
    require_bc77_producer_pins()
    spec = GENERIC1359_PRODUCER
    metadata = generic1359_producer_metadata()
    require(spec["modules"] == UNIFORM_MODULES
            and spec["expected_source_blobs"] == {
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock": "e3fd6af7782f8d08e893c8baabae094f7125c145",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry": "e3767e4ac909f3349e57639ff1814b01d332cc60",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry": "dc0e5ed4897658d69508170c8a2de5d780e1306e",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl": "0ce9fa5db338f3f418f4b4b8ecef4d89f79678bd",
}
            and spec["blobs"] == spec["expected_source_blobs"] == metadata["source_git_blobs"]
            and spec["keys"] == metadata["accepted_replay_keys"]
            and spec["imports"] == UNIFORM_IMPORTS
            and spec["endpoints"] == UNIFORM_ENDPOINTS
            and spec["audits"] == UNIFORM_AUDITS
            and spec["project"] == UNIFORM_PROJECT
            and spec["packet"] == UNIFORM_PACKET
            and spec["runtime"] == UNIFORM_RUNTIME
            and spec["workflow"] == UNIFORM_WORKFLOW
            and spec["success"] == UNIFORM_SUCCESS,
            "Original accepted generic1359 source or scope differs")
    require(metadata["tag"] == "generic1359"
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 4
            and metadata["expected_audited_endpoints"] == 8
            and set(spec["keys"]) == set(spec["modules"]),
            "Exactly the complete original generic1359 4/4/8 producer is required")
    for field in ("source_commit", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]) is not None,
                "Unresolved original generic1359 commit: " + field)
    for field in ("id", "run_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original generic1359 identity: " + field)
    require(metadata["name"] ==
            f"{spec['runtime']}-evidence-{metadata['run_id']}-{metadata['run_attempt']}"
            and isinstance(metadata["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"]) is not None,
            "Original generic1359 artifact identity differs")
    for field in ("binding_pin", "report_pin", "acceptance_pin", "ledger_pin"):
        pin = metadata[field]
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] > 0
                and isinstance(pin["sha256"], str)
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
                "Unresolved original generic1359 raw receipt: " + field)
    fixed = {spec["packet"] + "/" + name for name in
             ("restore_inputs.py", "candidate-inputs.json", "preflight.py",
              "check_result.py", "collect_evidence.py")}
    fixed.update([spec["workflow"], "lean/registry.d/" + spec["project"] + ".json"])
    require(set(spec["fixed_files"]) == fixed and len(fixed) == 7,
            "Original generic1359 wrapper coverage differs")
    for name, blob in spec["fixed_files"].items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original generic1359 wrapper: " + name)
    for module in spec["modules"]:
        require(isinstance(spec["keys"][module], str)
                and re.fullmatch(r"[0-9a-f]{64}", spec["keys"][module]) is not None
                and spec["source_checkpoints"][module]
                    == spec["packet"] + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "Original generic1359 key or checkpoint path differs: " + module)


def read_generic1359_producer_packet(directory):
    require_generic1359_producer_pins()
    spec = GENERIC1359_PRODUCER
    metadata = generic1359_producer_metadata()
    raw_binding = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw_binding, metadata["binding_pin"], "Original successful generic1359 binding")
    binding = parse_json(raw_binding, "Original successful generic1359 binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Wrong or incomplete original generic1359 producer")
    payload = {"artifact-bindings.json": raw_binding}
    for name, identity in binding["files"].items():
        require(name != "artifact-bindings.json", "Self-referential generic1359 binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Bound original generic1359 member: " + name)
        payload[name] = data
    for name, field in ((spec["report"], "report_pin"),
                        (spec["acceptance"], "acceptance_pin"), (LEDGER, "ledger_pin")):
        check_record(payload[name], metadata[field], "Original generic1359 raw receipt: " + name)
    for name, blob in spec["fixed_files"].items():
        require(git_blob(payload[name]) == blob, "Original generic1359 wrapper differs: " + name)
    prefix = "original/bc77/"
    nested = read_bc77_producer_packet(safe_path(directory, prefix))
    for name, data in nested["payload"].items():
        require(prefix + name in payload and payload[prefix + name] == data,
                "Outer generic1359 binding lost nested original authority: " + prefix + name)
    return {"payload": payload, "binding": binding, "nested": nested}


def actual1359_input_path(module, relative):
    require(module in ACTUAL1359_ACCEPTED_MODULES
            and relative in [source_path(module), *build_paths(module)],
            "Unexpected actual1359 original custody path")
    return relative


def validate_generic1359_producer(bundle, parser):
    tag = "generic1359"
    spec = GENERIC1359_PRODUCER
    metadata = generic1359_producer_metadata()
    payload = bundle["payload"]
    bc77_bundle = bundle["nested"]
    bc77_payload = bc77_bundle["payload"]
    nine15_bundle = bc77_bundle["nested"]
    nine15_payload = nine15_bundle["payload"]
    zero_bundle = nine15_bundle["nested"]
    zero_payload = zero_bundle["payload"]
    exit_bundle = zero_bundle["nested"]
    exit_payload = exit_bundle["payload"]
    sixth_bundle = exit_bundle["nested"]
    sixth_payload = sixth_bundle["payload"]
    continuation_bundle = sixth_bundle["nested"]
    continuation_payload = continuation_bundle["payload"]
    profile_bundle = continuation_bundle["nested"]
    profile_payload = profile_bundle["payload"]
    ng_bundle = profile_bundle["nested"]
    ng_payload = ng_bundle["payload"]
    control = ng_bundle["nested"]["payload"]
    growth = ng_bundle["nested"]["growth"]
    neighbour = ng_bundle["nested"]["neighbour"]
    bc77_report, bc77_acceptance, bc77_intake, bc77_ledger = validate_bc77_producer(bc77_bundle, parser)
    for name in [*CONTROLS, *UNIFORM_OWNER_PINS]:
        require(payload[name] == bc77_payload[name],
                "Producer changed an original canonical/ownership input: " + name)
    for module in UNIFORM_ACCEPTED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            require(payload[name] == bc77_payload[uniform_input_path(module, name)],
                    "Producer changed an original selected source/product: " + name)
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
            and acceptance["original_dependency_product_count"] == 98
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["imported_module_keys"] == UNIFORM_IMPORTED_KEYS
            and acceptance["explicit_argument_counts"] == UNIFORM_EXPLICIT_ARGUMENTS
            and acceptance["public_result_types"] == UNIFORM_RESULT_TYPES
            and acceptance["complete_source_public_types"]
                == UNIFORM_PUBLIC_TYPES,
            "Original producer acceptance is incomplete: " + tag)
    expected_bc77 = bc77_producer_receipt()
    expected_bindings = {
        "bc77": record(bc77_payload["artifact-bindings.json"]),
        "nine15_control": record(nine15_payload["artifact-bindings.json"]),
        "zero_control": record(zero_payload["artifact-bindings.json"]),
        "exit": record(exit_payload["artifact-bindings.json"]),
        "sixth": record(sixth_payload["artifact-bindings.json"]),
        "continuation": record(continuation_payload["artifact-bindings.json"]),
        "profiles": record(profile_payload["artifact-bindings.json"]),
        "ng_history": record(ng_payload["artifact-bindings.json"]),
        "control": record(control["artifact-bindings.json"]),
        "growth": record(growth["artifact-bindings.json"]),
        "neighbour": record(neighbour["artifact-bindings.json"]),
    }
    product_names = {name for module in UNIFORM_ACCEPTED_MODULES for name in build_paths(module)}
    fresh_names = {name for module in spec["modules"] for name in build_paths(module)}
    provenance = list(UNIFORM_PROVENANCE_ONLY_MODULES)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"]
                == record(payload[spec["packet"] + "/candidate-inputs.json"])
            and intake["target_modules"] == spec["modules"]
            and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == UNIFORM_ACCEPTED_KEYS
            and intake["imported_module_keys"] == UNIFORM_IMPORTED_KEYS
            and intake["dependency_donors"] == {
                module: "bc77" for module in UNIFORM_ACCEPTED_MODULES}
            and intake["producer"] == acceptance["original_bc77_producer"] == expected_bc77
            and intake["original_nine15_control_producer"]
                == acceptance["original_nine15_control_producer"] == bc77_intake["producer"]
            and intake["original_zero_control_producer"] == acceptance["original_zero_control_producer"]
                == bc77_intake["original_zero_control_producer"]
            and intake["original_exit_producer"] == acceptance["original_exit_producer"]
                == bc77_intake["original_exit_producer"]
            and intake["original_sixth_producer"] == acceptance["original_sixth_producer"]
                == bc77_intake["original_sixth_producer"]
            and intake["original_continuation_producer"] == acceptance["original_continuation_producer"]
                == bc77_intake["original_continuation_producer"]
            and intake["original_profiles_producer"] == acceptance["original_profiles_producer"]
                == bc77_intake["original_profiles_producer"]
            and intake["original_ng_history_producer"] == acceptance["original_ng_history_producer"]
                == bc77_intake["original_ng_history_producer"]
            and intake["original_control_producer"] == acceptance["original_control_producer"]
                == bc77_intake["original_control_producer"]
            and intake["original_growth_producer"] == acceptance["original_growth_producer"]
                == bc77_intake["original_growth_producer"]
            and intake["original_neighbour_producer"] == acceptance["original_neighbour_producer"]
                == bc77_intake["original_neighbour_producer"]
            and intake["original_early_acceptance_authorities"]
                == acceptance["original_early_acceptance_authorities"]
                == bc77_intake["original_early_acceptance_authorities"]
            and intake["original_foundation_authority"]
                == acceptance["original_foundation_authority"]
                == bc77_intake["original_foundation_authority"]
            and intake["original_bindings"] == expected_bindings
            and intake["acceptance_authorities"] == UNIFORM_AUTHORITY_PATHS
            and intake["provenance_only_modules"] == acceptance["provenance_only_modules"]
                == provenance
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 7 * count,
            "Original producer intake/authority history differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original producer intake performed an unauthorized action")
    require(set(intake["used_original_files"]) == set(bc77_payload),
            "Original producer consumed-file coverage differs: " + tag)
    for name, identity in intake["used_original_files"].items():
        check_record(bc77_payload[name], identity, "Original consumed bc77 file: " + tag + "/" + name)
    require(set(intake["installed_original_files"]) == product_names | {LEDGER}
            and len(intake["installed_original_files"]) == 99
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == product_names
            and intake["dependency_original_files"] == {
                module: {name: uniform_input_path(module, name)
                         for name in [source_path(module), *build_paths(module)]}
                for module in UNIFORM_ACCEPTED_MODULES},
            "Original producer fourteen-input custody scope differs: " + tag)
    for name in product_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original accepted import product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original accepted import fingerprint byte identity: " + tag + "/" + name)
    check_record(bc77_payload[LEDGER], intake["installed_original_files"][LEDGER],
                 "Original producer copied the genuine bc77 ledger: " + tag)
    expected_live = {"donor": "bc77", "path": LEDGER,
                     **record(bc77_payload[LEDGER]), "entries_synthesized": 0}
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and FOUNDATION not in bc77_ledger
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and intake["absent_accepted_ledger_keys"]
                == acceptance["absent_accepted_ledger_keys"] == UNIFORM_ABSENT_IMPORTS,
            "Original producer partial-ledger preservation differs: " + tag)
    imported_records = {}
    for module in UNIFORM_ACCEPTED_MODULES:
        source = payload[source_path(module)]
        key = UNIFORM_ACCEPTED_KEYS[module]
        require(git_blob(source) == UNIFORM_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == UNIFORM_ACCEPTED_IMPORTS[module]
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"]) == key,
                "Original producer lost an accepted import identity: " + tag + "/" + module)
        if module in UNIFORM_IMPORTED_MODULES:
            require(report["source_modules_sha256"][module] == sha(source),
                    "Original imported source report identity differs: " + module)
        imported_records[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
    require(acceptance["dependency_identities_unchanged"] == imported_records,
            "Original producer import identity records differ: " + tag)
    ledger = parse_json(payload[LEDGER], "Original successful producer ledger: " + tag)
    require(all(module not in bc77_ledger for module in spec["modules"])
            and ledger == {**bc77_ledger, **spec["keys"]}
            and FOUNDATION not in ledger,
            "Original producer ledger is not the genuine bc77 ledger plus its fresh keys: " + tag)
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
            and original_manifest["expected_imported_project_modules"] == 2
            and original_manifest["expected_restored_project_modules"] == 14
            and original_manifest["imported_dependencies"] == UNIFORM_IMPORTED_KEYS
            and original_manifest["accepted_dependencies"] == UNIFORM_ACCEPTED_KEYS
            and original_manifest["dependency_donors"] == {
                module: "bc77" for module in UNIFORM_ACCEPTED_MODULES}
            and original_manifest["donors"] == [bc77_producer_metadata()]
            and original_manifest["ownership_file_blobs"] == UNIFORM_OWNER_PINS
            and set(original_manifest["ownership_files"]) == set(UNIFORM_OWNER_PINS)
            and original_manifest["provenance_only_modules"] == provenance
            and original_manifest["live_ledger_donor"] == "bc77"
            and original_manifest["absent_accepted_ledger_keys"] == UNIFORM_ABSENT_IMPORTS,
            "Original producer manifest authority/scope differs: " + tag)
    for module in spec["modules"]:
        require_uniform_audit_contract(original_manifest, module, payload[source_path(module)])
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


def require_actual1359_audit_contract(manifest, module, source):
    require(module in ACTUAL1359_MODULES, "Unexpected actual1359 fresh module")
    text = source.decode("utf-8")
    require(list(ACTUAL1359_PUBLIC_TYPES) == ACTUAL1359_AUDITS
            and ACTUAL1359_EXPLICIT_ARGUMENTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible": 10,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine": 16,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth": 17,
}
            and ACTUAL1359_RESULT_TYPES == {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine": "ThirteenFiveNinePredecessorEntry a A ∧\n    nextColumns a A 3 = 9 ∧ a 3 = 9 ∧\n    carry a 4 = 1 ∧ carry a (A-4) = 0",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine": "Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    SecondPredecessorSupport a L b W ∧\n    (carry a L = 1 →\n      W = L+1 ∧ b 1 = 9 ∧ b 2 = 15 ∧ b 3 = 9 ∧\n      PrefixCarryProfile a L 13 5 9 9 1 0 0 0 0 1 1 1)",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth": "Admissible W b ∧ NineNineTenNineNongrowthEntry b W ∧\n    carry a L = 0 ∧ W = L ∧ b 1 = 9 ∧ b 2 = 15 ∧\n    PrefixCarryProfile a L 2 4 17 11 0 0 1 1 0 1 1 1",
},
            "All five complete 10/10/10/16/17 public types are required")
    for endpoint in ACTUAL1359_ENDPOINTS[module]:
        short = endpoint.rsplit(".", 1)[1]
        declarations = list(re.finditer(
            r"^theorem " + re.escape(short) + r"(?=\s|:)", text, re.MULTILINE))
        require(len(declarations) == 1,
                "Exactly one complete public declaration is required: " + endpoint)
        start = declarations[0].start()
        end = text.index(" := by", start)
        require(text[start:end].rstrip() == ACTUAL1359_PUBLIC_TYPES[endpoint],
                "The complete public statement changed: " + endpoint)
    require(manifest["audit_explicit_argument_counts"] == ACTUAL1359_EXPLICIT_ARGUMENTS
            and manifest["audit_result_types"] == ACTUAL1359_RESULT_TYPES
            and manifest["audit_public_types"] == ACTUAL1359_PUBLIC_TYPES,
            "The complete 10/10/10/16/17 audit contract changed")


def require_actual1359_target_pins():
    require(ACTUAL1359_MODULES == [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor",
]
            and ACTUAL1359_BLOBS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": "a8b0b7ab495eb75024851c047ff50c5e04096d9b",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": "17350a7b5677ad98117870f5e6d0c03c1a6f86b8",
}
            and ACTUAL1359_IMPORTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    ],
}
            and ACTUAL1359_ENDPOINTS == {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible",
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth",
    ],
}
            and ACTUAL1359_AUDITS == [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualThirteenFiveNineFourthNine.actual196_pair_thirteen_five_nine_fourteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_growth_fourth_nine",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor.actual196_two_predecessor_fourth_four_forces_nongrowth",
],
            "Exactly two ordered actual1359 roots and five complete audits are required")
    require(ACTUAL1359_ACCEPTED_MODULES == [
                *UNIFORM_ACCEPTED_MODULES, *GENERIC1359_PRODUCER["modules"]]
            and len(ACTUAL1359_ACCEPTED_MODULES)
                == len(set(ACTUAL1359_ACCEPTED_MODULES)) == 18
            and ACTUAL1359_ACCEPTED_KEYS == {
                **UNIFORM_ACCEPTED_KEYS, **GENERIC1359_PRODUCER["keys"]}
            and ACTUAL1359_ACCEPTED_SOURCE_BLOBS == {
                **UNIFORM_ACCEPTED_SOURCE_BLOBS, **GENERIC1359_PRODUCER["blobs"]}
            and ACTUAL1359_ACCEPTED_IMPORTS == {
                **UNIFORM_ACCEPTED_IMPORTS, **GENERIC1359_PRODUCER["imports"]}
            and ACTUAL1359_OWNER_PINS == {
                **UNIFORM_OWNER_PINS,
                "lean/registry.d/" + GENERIC1359_PRODUCER["project"] + ".json":
                    GENERIC1359_PRODUCER["fixed_files"][
                        "lean/registry.d/" + GENERIC1359_PRODUCER["project"] + ".json"]}
            and len(ACTUAL1359_OWNER_PINS) == 10
            and ACTUAL1359_ABSENT_IMPORTS == [FOUNDATION]
            and ACTUAL1359_PROVENANCE_ONLY_MODULES == UNIFORM_PROVENANCE_ONLY_MODULES,
            "Exact eighteen-restored/ten-owner original custody scope differs")
    require(ACTUAL1359_IMPORTED_MODULES == [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineIncomingClock",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestry",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineFourRowEntry",
]
            and len(ACTUAL1359_IMPORTED_MODULES) == 7
            and ACTUAL1359_IMPORTED_KEYS == {
                module: ACTUAL1359_ACCEPTED_KEYS[module]
                for module in ACTUAL1359_IMPORTED_MODULES}
            and ACTUAL1359_IMPORTED_SOURCE_BLOBS == {
                module: ACTUAL1359_ACCEPTED_SOURCE_BLOBS[module]
                for module in ACTUAL1359_IMPORTED_MODULES}
            and ACTUAL1359_IMPORTED_IMPORTS == {
                module: ACTUAL1359_ACCEPTED_IMPORTS[module]
                for module in ACTUAL1359_IMPORTED_MODULES},
            "Exact seven-module imported subset differs from restored custody")
    seen = set()
    todo = list(ACTUAL1359_MODULES)
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        if module in ACTUAL1359_IMPORTS:
            imports = ACTUAL1359_IMPORTS[module]
        else:
            require(module in ACTUAL1359_IMPORTED_IMPORTS,
                    "Unexpected actual1359 dependency: " + module)
            imports = ACTUAL1359_IMPORTED_IMPORTS[module]
        todo.extend(name for name in imports if name.startswith("P196."))
    require(seen == set(ACTUAL1359_MODULES) | set(ACTUAL1359_IMPORTED_MODULES),
            "Fresh two/imported seven dependency closure differs")


def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py GENERIC1359_DONOR RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    donor = donor_arg.resolve(strict=True)
    require(donor.is_dir(), "Extracted original successful generic1359 artifact required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == ACTUAL1359_PACKET, "Wrong actual1359 ancestry packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-actual-thirteen-five-nine-second-predecessor-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_generic1359_producer_pins()
        require_actual1359_target_pins()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "Actual1359 ancestry manifest")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        require(manifest["restorer_source_git_blob"] == git_blob(Path(__file__).read_bytes()),
                "Candidate restorer identity differs")
        require(manifest["registry_key"] == ACTUAL1359_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + ACTUAL1359_PROJECT + ".json"
                and manifest["workflow_path"] == ACTUAL1359_WORKFLOW
                and manifest["accepted_dependencies"] == ACTUAL1359_ACCEPTED_KEYS
                and manifest["imported_dependencies"] == ACTUAL1359_IMPORTED_KEYS
                and manifest["dependency_donors"] == {
                    module: "generic1359" for module in ACTUAL1359_ACCEPTED_MODULES}
                and manifest["donors"] == [generic1359_producer_metadata()]
                and manifest["provenance_only_modules"] == ACTUAL1359_PROVENANCE_ONLY_MODULES
                and manifest["endpoints"] == ACTUAL1359_AUDITS
                and manifest["live_ledger_donor"] == "generic1359"
                and manifest["absent_accepted_ledger_keys"] == ACTUAL1359_ABSENT_IMPORTS,
                "Candidate scope or original successful producer metadata differs")
        for name, expected in (
                ("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                ("expected_audited_endpoints", 5),
                ("expected_imported_project_modules", 7),
                ("expected_restored_project_modules", 18)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        targets = manifest["targets"]
        require(isinstance(targets, list) and len(targets) == 2
                and [row["module"] for row in targets] == ACTUAL1359_MODULES,
                "Exactly two ordered fresh actual1359 targets are required")
        for target in targets:
            module = target["module"]
            require(target == {
                "module": module,
                "source_path": source_path(module),
                "source_git_blob": ACTUAL1359_BLOBS[module],
                "source_checkpoint_path":
                    ACTUAL1359_PACKET + "/" + module.rsplit(".", 1)[1] + ".lean.txt",
                "imports": ACTUAL1359_IMPORTS[module],
                "endpoints": ACTUAL1359_ENDPOINTS[module],
            }, "Target source, import or endpoint metadata differs: " + module)
        state["target_modules"] = list(ACTUAL1359_MODULES)
        state["requested_new_audits"] = list(ACTUAL1359_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = manifest["base_commit"]

        bundle = read_generic1359_producer_packet(donor)
        payload, binding = bundle["payload"], bundle["binding"]
        bc77_bundle = bundle["nested"]
        nine15_bundle = bc77_bundle["nested"]
        nine15_payload = nine15_bundle["payload"]
        zero_bundle = nine15_bundle["nested"]
        zero_payload = zero_bundle["payload"]
        exit_bundle = zero_bundle["nested"]
        exit_payload = exit_bundle["payload"]
        sixth_bundle = exit_bundle["nested"]
        sixth_payload = sixth_bundle["payload"]
        continuation_bundle = sixth_bundle["nested"]
        continuation_payload = continuation_bundle["payload"]
        profile_bundle = continuation_bundle["nested"]
        profile_payload = profile_bundle["payload"]
        ng_bundle = profile_bundle["nested"]
        ng_payload = ng_bundle["payload"]
        control = ng_bundle["nested"]["payload"]
        growth = ng_bundle["nested"]["growth"]
        neighbour = ng_bundle["nested"]["neighbour"]
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from an original canonical control: " + name)
            if name in CONTROL_PINS:
                require(sha(payload[name]) == CONTROL_PINS[name],
                        "Canonical control pin differs: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain differs")
        spec = importlib.util.spec_from_file_location(
            "serotine90_thirteen_five_nine_pinned_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned parser unavailable")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        report, acceptance, producer_intake, original_ledger = validate_generic1359_producer(bundle, parser)
        # Preserve all21 historical fixed pins and the complete original
        # generic1359 4/4/8 producer, including its genuine bc77 lineage.
        # Seven modules are imported; all18 accepted source/object identities
        # remain restored custody, with no accepted compilation or replay.
        for name, pin in PROFILE_PRODUCT_PINS.items():
            check_record(payload[name], pin, "Fixed original selected product: " + name)
        require(FOUNDATION not in original_ledger,
                "Original bc77 ledger unexpectedly contains the Foundation key")
        for module, key in ACTUAL1359_ACCEPTED_KEYS.items():
            if module != FOUNDATION:
                require(original_ledger.get(module) == key,
                        "Selected original key is absent or changed: " + module)

        protected = {name: payload[name] for name in CONTROLS}
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        imports_of_imports = ACTUAL1359_ACCEPTED_IMPORTS
        for module in ACTUAL1359_ACCEPTED_MODULES:
            name = source_path(module)
            data = regular_bytes(root, name)
            require(data == payload[actual1359_input_path(module, name)]
                    and git_blob(data) == ACTUAL1359_ACCEPTED_SOURCE_BLOBS[module]
                    and parser.imports(data.decode()) == imports_of_imports[module],
                    "Checkout differs from the exact original custody source: " + module)
            protected[name] = data
        for target in targets:
            module = target["module"]
            source = regular_bytes(root, target["source_path"])
            require(git_blob(source) == ACTUAL1359_BLOBS[module]
                    and parser.imports(source.decode()) == ACTUAL1359_IMPORTS[module],
                    "Fresh source or exact direct imports differ: " + module)
            require_actual1359_audit_contract(manifest, module, source)
            audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                                source.decode(), re.MULTILINE)
            qualified = [name if name.startswith(module + ".")
                         else module + "." + name for name in audits]
            require(qualified == ACTUAL1359_ENDPOINTS[module],
                    "Fresh source audit declaration differs: " + module)
            require(regular_bytes(root, target["source_checkpoint_path"]) == source,
                    "Fresh source/checkpoint mismatch: " + module)
            protected[target["source_path"]] = source
            protected[target["source_checkpoint_path"]] = source
        registry_raw = regular_bytes(root, manifest["registry_path"])
        registry = parse_json(registry_raw, "Fresh actual1359 ancestry registry")
        require(list(registry) == [ACTUAL1359_PROJECT], "Unexpected registry owner")
        entry = registry[ACTUAL1359_PROJECT]
        require(entry["roots"] == entry["modules"] == ACTUAL1359_MODULES
                and entry["endpoints"] == ACTUAL1359_AUDITS
                and entry["endpoint_modules"] == {
                    name: module for module in ACTUAL1359_MODULES
                    for name in ACTUAL1359_ENDPOINTS[module]},
                "Registry must contain exactly two fresh roots and five complete10/10/10/16/17 endpoint audits")
        protected[manifest["registry_path"]] = registry_raw
        protected[ACTUAL1359_WORKFLOW] = regular_bytes(root, ACTUAL1359_WORKFLOW)
        require(manifest["ownership_file_blobs"] == ACTUAL1359_OWNER_PINS
                and set(manifest["ownership_files"]) == set(ACTUAL1359_OWNER_PINS),
                "Original ownership pin coverage differs")
        for name, blob in ACTUAL1359_OWNER_PINS.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original ownership file changed: " + name)
            protected[name] = data

        target_products = [name for module in ACTUAL1359_MODULES for name in build_paths(module)]
        require(len(target_products) == 14 and len(set(target_products)) == 14,
                "Fresh target product coverage differs")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target output exists: " + name)
        require(all(module not in original_ledger for module in ACTUAL1359_MODULES),
                "Fresh key exists in original ledger")
        if safe_path(root, LEDGER).exists():
            current_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting ledger")
            require(all(module not in current_ledger for module in ACTUAL1359_MODULES),
                    "Fresh target already has a live key")
        install = {name: payload[actual1359_input_path(module, name)] for module in ACTUAL1359_ACCEPTED_MODULES
                   for name in build_paths(module)}
        require(len(install) == 126, "Exactly126 selected original products may be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 127, "Exactly126 products plus one genuine original bc77 ledger required")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting installation destination: " + name)
        agents, absent_agents = agent_snapshots(
            root, list(protected) + list(install) + target_products)
        protected.update(agents)
        state["accepted_module_keys"] = dict(ACTUAL1359_ACCEPTED_KEYS)
        state["imported_module_keys"] = dict(ACTUAL1359_IMPORTED_KEYS)
        state["dependency_donors"] = {
            module: "generic1359" for module in ACTUAL1359_ACCEPTED_MODULES}
        state["acceptance_authorities"] = dict(ACTUAL1359_AUTHORITY_PATHS)
        state["producer"] = generic1359_producer_receipt()
        state["original_bc77_producer"] = producer_intake["producer"]
        state["original_nine15_control_producer"] = producer_intake["original_nine15_control_producer"]
        state["original_zero_control_producer"] = producer_intake["original_zero_control_producer"]
        state["original_exit_producer"] = producer_intake["original_exit_producer"]
        state["original_sixth_producer"] = producer_intake["original_sixth_producer"]
        state["original_continuation_producer"] = producer_intake["original_continuation_producer"]
        state["original_profiles_producer"] = producer_intake["original_profiles_producer"]
        state["original_ng_history_producer"] = producer_intake["original_ng_history_producer"]
        state["original_control_producer"] = producer_intake["original_control_producer"]
        state["original_growth_producer"] = producer_intake["original_growth_producer"]
        state["original_neighbour_producer"] = producer_intake["original_neighbour_producer"]
        state["original_early_acceptance_authorities"] = (
            producer_intake["original_early_acceptance_authorities"])
        state["original_foundation_authority"] = producer_intake["original_foundation_authority"]
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["original_bindings"] = {
            tag: record(payload[path])
            for tag, path in ACTUAL1359_ORIGINAL_BINDING_PATHS.items()
        }
        state["dependency_original_files"] = {
            module: {name: actual1359_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in ACTUAL1359_ACCEPTED_MODULES
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "generic1359", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["absent_accepted_ledger_keys"] = list(ACTUAL1359_ABSENT_IMPORTS)
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(ACTUAL1359_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "The original successful generic1359 artifact ID/run/name and recorded ZIP digest are pinned. "
            "This directory reader authenticates its original binding and every bound file, "
            "including complete original generic1359 4/4/8 acceptance, all eight full source types, "
            "its genuine bc77 1/1/2 authority and the complete nested acceptance chain. "
            "All18 accepted sources and126 original products are retained with one genuine ledger. "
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
        require(regular_bytes(root, LEDGER) == payload[LEDGER]
                and parse_json(regular_bytes(root, LEDGER), "Preserved original bc77 ledger")
                    == original_ledger,
                "Original bc77 partial ledger bytes changed")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in ACTUAL1359_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 126,
                "Original selected product fingerprint coverage differs")
        state["status"] = ACTUAL1359_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": ACTUAL1359_SUCCESS, "receipt": str(receipt),
            "target_modules": ACTUAL1359_MODULES, "accepted_dependency_modules": 18,
            "imported_dependency_modules": 7,
            "installed_build_products": 126, "installed_original_files": 127,
            "live_ledger_donor": "generic1359",
            "validated_producer_modules": 4, "validated_producer_audits": 8,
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
