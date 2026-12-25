#!/usr/bin/env python3
"""Restore exactly seven original Foundation products plus one genuine ledger.

The complete successful Growth-pair artifact supplies source, object, trace,
original 92af authority, original Neighbour acceptance, and current partial
ledger custody. The two accepted Growth targets and IncomingCarry remain
provenance only. No accepted proof is compiled or replayed by this intake.
Usage: python3 -B restore_inputs.py GROWTH_DONOR RECEIPT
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


def main():
    require(len(sys.argv) == 3, "Usage: restore_inputs.py GROWTH_DONOR RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    donor = donor_arg.resolve(strict=True)
    require(donor.is_dir(), "Extracted original Growth artifact required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == CONTROL_PACKET, "Wrong Control packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-seven-eight-even-boundary-control-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
    }
    write_receipt(receipt, state)
    try:
        require_growth_producer_pins()
        require_control_target_pins()
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "Control manifest")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        require(manifest["restorer_source_git_blob"] == git_blob(Path(__file__).read_bytes()),
                "Candidate restorer identity differs")
        require(manifest["registry_key"] == CONTROL_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + CONTROL_PROJECT + ".json"
                and manifest["workflow_path"] == CONTROL_WORKFLOW
                and manifest["accepted_dependencies"] == CONTROL_ACCEPTED_KEYS
                and manifest["dependency_donors"] == {FOUNDATION: "growth"}
                and manifest["donors"] == [growth_donor_metadata()]
                and manifest["provenance_only_modules"] == CONTROL_PROVENANCE_ONLY_MODULES
                and manifest["endpoints"] == CONTROL_AUDITS,
                "Candidate scope or original producer metadata differs")
        for name, expected in (
                ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
                ("expected_audited_endpoints", 1), ("expected_imported_project_modules", 1)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        targets = manifest["targets"]
        require(isinstance(targets, list) and len(targets) == 1,
                "Exactly one fresh Control target is required")
        target = targets[0]
        require(target == {
            "module": CONTROL_MODULE,
            "source_path": source_path(CONTROL_MODULE),
            "source_git_blob": CONTROL_BLOBS[CONTROL_MODULE],
            "source_checkpoint_path": CONTROL_PACKET + "/ZeroGapSevenEightEvenBoundaryControl.lean.txt",
            "imports": [FOUNDATION], "endpoints": CONTROL_AUDITS,
        }, "Target source, import or endpoint metadata differs")
        state["target_modules"] = list(CONTROL_MODULES)
        state["requested_new_audits"] = list(CONTROL_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = manifest["base_commit"]

        payload, binding, neighbour, neighbour_binding = read_growth_packet(donor)
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from an original canonical control: " + name)
            if name in CONTROL_PINS:
                require(sha(payload[name]) == CONTROL_PINS[name],
                        "Canonical control pin differs: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain differs")
        spec = importlib.util.spec_from_file_location(
            "serotine90_control_pinned_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None, "Pinned parser unavailable")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        report, acceptance, producer_intake, original_ledger = validate_growth_packet(
            payload, neighbour, parser)

        protected = {name: payload[name] for name in CONTROLS}
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        foundation_source = source_path(FOUNDATION)
        require(regular_bytes(root, foundation_source) == payload[foundation_source],
                "Checkout Foundation differs from original accepted source")
        protected[foundation_source] = payload[foundation_source]
        source = regular_bytes(root, target["source_path"])
        require(git_blob(source) == CONTROL_BLOBS[CONTROL_MODULE]
                and parser.imports(source.decode()) == [FOUNDATION]
                and parser.imports(payload[foundation_source].decode()) == ["Std"],
                "Fresh Control must have exactly the one-module Foundation closure")
        audits = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                            source.decode(), re.MULTILINE)
        qualified = [name if name.startswith(CONTROL_MODULE + ".")
                     else CONTROL_MODULE + "." + name for name in audits]
        require(qualified == CONTROL_AUDITS, "Fresh source audit declaration differs")
        require(regular_bytes(root, target["source_checkpoint_path"]) == source,
                "Fresh Control source/checkpoint mismatch")
        protected[target["source_path"]] = source
        protected[target["source_checkpoint_path"]] = source
        registry_raw = regular_bytes(root, manifest["registry_path"])
        registry = parse_json(registry_raw, "Fresh Control registry")
        require(list(registry) == [CONTROL_PROJECT], "Unexpected registry owner")
        entry = registry[CONTROL_PROJECT]
        require(entry["roots"] == entry["modules"] == CONTROL_MODULES
                and entry["endpoints"] == CONTROL_AUDITS
                and entry["endpoint_modules"] == {CONTROL_AUDITS[0]: CONTROL_MODULE},
                "Registry must contain exactly one fresh root and endpoint")
        protected[manifest["registry_path"]] = registry_raw
        protected[CONTROL_WORKFLOW] = regular_bytes(root, CONTROL_WORKFLOW)
        require(manifest["ownership_file_blobs"] == OWNER_PINS
                and set(manifest["ownership_files"]) == set(OWNER_PINS),
                "Original ownership pin coverage differs")
        for name, blob in OWNER_PINS.items():
            data = regular_bytes(root, name)
            require(git_blob(data) == blob, "Original ownership file changed: " + name)
            protected[name] = data

        target_products = build_paths(CONTROL_MODULE)
        require(len(target_products) == 7 and len(set(target_products)) == 7,
                "Fresh target product coverage differs")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target output exists: " + name)
        require(CONTROL_MODULE not in original_ledger, "Fresh key exists in original ledger")
        if safe_path(root, LEDGER).exists():
            current_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting ledger")
            require(CONTROL_MODULE not in current_ledger, "Fresh target already has a live key")
        install = {name: payload[name] for name in build_paths(FOUNDATION)}
        require(len(install) == 7, "Only Foundation's seven products may be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 8, "Exactly seven products plus one genuine ledger required")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting installation destination: " + name)
        agents, absent_agents = agent_snapshots(
            root, list(protected) + list(install) + target_products)
        protected.update(agents)
        state["accepted_module_keys"] = dict(CONTROL_ACCEPTED_KEYS)
        state["dependency_donors"] = {FOUNDATION: "growth"}
        state["acceptance_authorities"] = {FOUNDATION: NEIGHBOUR_PREFIX + FULL_REPORT}
        state["producer"] = {
            **growth_donor_metadata(),
            "validated_fresh_modules": list(GROWTH_MODULES),
            "validated_fresh_keys": dict(GROWTH_KEYS),
            "validated_audited_endpoints": list(GROWTH_ENDPOINTS),
            "official_acceptance": True,
        }
        state["original_neighbour_producer"] = producer_intake["producer"]
        state["original_early_acceptance_authorities"] = producer_intake["early_authority_sources"]
        state["foundation_authority"] = {
            "source_commit": FULL_COMMIT,
            "report_path": NEIGHBOUR_PREFIX + FULL_REPORT,
            "report": record(neighbour[FULL_REPORT]),
            "accepted_key": FOUNDATION_KEY,
            "source_git_blob": FOUNDATION_SOURCE_BLOB,
            "original_own_binding_path": NEIGHBOUR_PREFIX + OWN_BINDING,
            "original_own_binding": record(neighbour[OWN_BINDING]),
            "seven_original_products_pinned": True,
        }
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["original_bindings"] = {
            "growth": record(payload["artifact-bindings.json"]),
            "neighbour": record(neighbour["artifact-bindings.json"]),
        }
        state["dependency_original_files"] = {
            FOUNDATION: {name: control_input_path(FOUNDATION, name)
                         for name in [foundation_source, *build_paths(FOUNDATION)]}
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "growth", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(CONTROL_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "The exact original artifact ID/run/name and recorded ZIP digest are pinned. "
            "This directory reader authenticates the original binding bytes and all530 "
            "bound original files, including every consumed predecessor receipt. "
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
                "Original Growth partial ledger changed")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name) for name in build_paths(FOUNDATION)
        }
        require(len(state["installed_dependency_fingerprints"]) == 7,
                "Foundation fingerprint coverage differs")
        state["status"] = CONTROL_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": CONTROL_SUCCESS, "receipt": str(receipt),
            "target_modules": CONTROL_MODULES, "accepted_dependency_modules": 1,
            "installed_build_products": 7, "installed_original_files": 8,
            "live_ledger_donor": "growth",
            "validated_producer_modules": 2, "validated_producer_audits": 3,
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
