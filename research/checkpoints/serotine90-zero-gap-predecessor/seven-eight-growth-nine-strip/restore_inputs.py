#!/usr/bin/env python3
"""Restore two original accepted inputs for the guarded Growth pair 2/3 gate.

Usage: python3 -B restore_inputs.py ACCEPTED_NEIGHBOUR_DONOR RECEIPT

Preserve the complete original Neighbour three-module/five-audit authority and
its six earlier accepted source/object receipts. Install only Foundation and
IncomingCarry's fourteen original Lake products plus the genuine unchanged
2747-byte Neighbour ledger. The remaining seven authenticated modules are
provenance only. Both fresh sources remain guarded until explicitly frozen.
No compiler, Lake build, official replay, source rewrite or ledger synthesis.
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



# Narrow EmptySeven closure. Inherited producer and control-ancestor globals stay unchanged.
INCOMING = "P196.Foundations.IncomingCarry"
FORWARD = "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
INTERIOR = "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
MARKER_OUTPUT = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
SECOND_GROWTH = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth"
EMPTY_SEVEN = "P196.Actual196NongrowthAdjacency.ZeroGapEmptySevenMarkerNeighbours"
EMPTY_SEVEN_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/empty-seven-marker-neighbours"
EMPTY_SEVEN_PROJECT = "Actual196ZeroGapEmptySevenMarkerNeighbours"
EMPTY_SEVEN_SUCCESS = "EXACT_ACCEPTED_EMPTY_SEVEN_MARKER_NEIGHBOURS_IMPORTS_READY"
EMPTY_SEVEN_MODULES = [EMPTY_SEVEN]
EMPTY_SEVEN_BLOBS = {EMPTY_SEVEN: None}
EMPTY_SEVEN_IMPORTS = {EMPTY_SEVEN: [SECOND_GROWTH, ARITHMETIC]}
EMPTY_SEVEN_ENDPOINTS = {EMPTY_SEVEN: [
    EMPTY_SEVEN + ".physical_empty_seven_marker_ports",
    EMPTY_SEVEN + ".physical_empty_seven_marker_neighbours",
]}
EMPTY_SEVEN_AUDITS = [
    endpoint for module in EMPTY_SEVEN_MODULES for endpoint in EMPTY_SEVEN_ENDPOINTS[module]
]
EMPTY_SEVEN_ACCEPTED_MODULES = [FOUNDATION, INCOMING, FORWARD, INTERIOR,
                               MARKER_OUTPUT, SECOND_GROWTH, ARITHMETIC]
EMPTY_SEVEN_ACCEPTED_KEYS = {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Foundations.IncomingCarry": "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "e7b9340b961ee0a771906bb3c1466b506ca9a5016c8ef604e9e946ae594d7c1d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "6fed31805f7db2bd5f2408f696a80ab3525b97e52474077bd1c5d712697b403f"
}
EMPTY_SEVEN_ACCEPTED_SOURCE_BLOBS = {
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "P196.Foundations.IncomingCarry": "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": "1ca82fbf7a57cf1fe2ce35745ee26b72a8c06d97",
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": "bb5953da06f7b2a703d79a582f52a5d52e21e21d",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": "1bc7851ebd208b73d0c59f0039e6eaebaa3109b4",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": "da26c656778f0fb9840d203bbe777bd7e12ba71f",
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": "689bfeda04b761e5f755aa13f869c80d7e8db888"
}
EMPTY_SEVEN_ACCEPTED_IMPORTS = {
    "P196.Foundations.LychrelDigitSums": [
        "Std"
    ],
    "P196.Foundations.IncomingCarry": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker": [
        "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion",
        "P196.Foundations.IncomingCarry"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput": [
        "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic": [
        "P196.Foundations.LychrelDigitSums"
    ]
}
EMPTY_SEVEN_PROVENANCE_ONLY_MODULES = [PHYSICAL, ONE_INVERSE]
EARLY_MODULES = [FOUNDATION, INCOMING, FORWARD, INTERIOR, MARKER_OUTPUT, SECOND_GROWTH]
PRODUCER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours"
PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours/restore_inputs.py": "8a852946f2a4859af3852e275bd529e25dd6f1d8",
    "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours/preflight.py": "0d27e6c3077d7304255ed3b921ef0e3a7c59f954",
    "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours/check_result.py": "8940cdc4fc52100b84cac9b7df7b0ec338cb8f2b",
    "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours/collect_evidence.py": "15d5d7e80c4cd554d453a90bc318e61576d98665",
    "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours/candidate-inputs.json": "ac205f7c9b3cef13c322293853807f336e897e3f",
    ".github/workflows/research-serotine90-marker-neighbours.yml": "a7ddeaa34fa8135024060e22585b0cbcdc91a19a",
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7"
}
EMPTY_SEVEN_OWNER_PINS = {
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json":
        "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
}
OWN_PREFIX = "original/own/"
EARLY_AUTHORITY_ROWS = [
    {"path": FULL_REPORT, "binding_path": "original/92af-active-verification.json",
     "commit": FULL_COMMIT, "modules": [FOUNDATION, INCOMING]},
    {"path": OWN_PREFIX + "original/forward-verification.json",
     "binding_path": "original/forward-verification.json",
     "commit": "f46095e3aba623ec68298603cc6c6733c600a839", "modules": [FORWARD]},
    {"path": OWN_PREFIX + "original/marker-verification.json",
     "binding_path": "original/marker-verification.json",
     "commit": "98237c570a8453cef1f9d6ad6494d9a10a0cc157", "modules": [INTERIOR]},
    {"path": OWN_PREFIX + "original/strip-verification.json",
     "binding_path": "original/strip-verification.json",
     "commit": "9d1b596ed53f8549e58026b1bf60f49b6aadd692", "modules": [MARKER_OUTPUT]},
    {"path": OWN_PREFIX + "serotine90-second-growth-verification.json",
     "binding_path": "serotine90-second-growth-verification.json",
     "commit": OWN_COMMIT, "modules": [SECOND_GROWTH]},
]
EARLY_LEDGER_PATHS = [
    OWN_PREFIX + LEDGER,
    OWN_PREFIX + "original/forward-kernel-replay-ok.json",
    OWN_PREFIX + "original/marker-kernel-replay-ok.json",
    OWN_PREFIX + "original/strip-kernel-replay-ok.json",
]
EARLY_ADDITIONAL_RECEIPTS = [
    OWN_PREFIX + "serotine90-second-growth-acceptance.json",
    OWN_PREFIX + "serotine90-second-growth-intake.json",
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


def read_original_packet(directory):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, PRODUCER_BINDING_PIN, "Original accepted producer bindings")
    binding = parse_json(raw, "Original accepted producer bindings")
    require(binding["source_commit"] == PRODUCER_COMMIT
            and str(binding["run_id"]) == str(PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == str(PRODUCER_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == PRODUCER_BINDING_COUNT,
            "Original accepted artifact provenance or completeness mismatch")
    names = CONTROLS + [
        LEDGER, PRODUCER_REPORT, PRODUCER_ACCEPTANCE, PRODUCER_INTAKE,
        FULL_REPORT, OWN_BINDING,
    ]
    for module in [FOUNDATION, *PRODUCER_MODULES]:
        names += [source_path(module)] + build_paths(module)
    payload = {"artifact-bindings.json": raw}
    for name in sorted(set(names)):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original producer: " + name)
        payload[name] = data
    for name, pin in (
            (PRODUCER_REPORT, PRODUCER_REPORT_PIN),
            (PRODUCER_ACCEPTANCE, PRODUCER_ACCEPTANCE_PIN),
            (LEDGER, PRODUCER_LEDGER_PIN),
            (FULL_REPORT, FULL_REPORT_PIN)):
        check_pin(payload[name], pin, name)
    return payload, binding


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


def require_empty_seven_target_pins():
    require(len(EMPTY_SEVEN_MODULES) == 1 and len(EMPTY_SEVEN_AUDITS) == 2,
            "EmptySeven requires one module and two audits")
    require(set(EMPTY_SEVEN_BLOBS) == set(EMPTY_SEVEN_IMPORTS)
            == set(EMPTY_SEVEN_ENDPOINTS) == set(EMPTY_SEVEN_MODULES),
            "Incomplete reviewed EmptySeven target metadata")
    require(len(EMPTY_SEVEN_ACCEPTED_MODULES) == 7
            and len(set(EMPTY_SEVEN_ACCEPTED_MODULES)) == 7
            and set(EMPTY_SEVEN_ACCEPTED_KEYS) == set(EMPTY_SEVEN_ACCEPTED_SOURCE_BLOBS)
            == set(EMPTY_SEVEN_ACCEPTED_IMPORTS) == set(EMPTY_SEVEN_ACCEPTED_MODULES),
            "EmptySeven requires exactly seven accepted imports")
    require(set(EARLY_MODULES) | {ARITHMETIC} == set(EMPTY_SEVEN_ACCEPTED_MODULES)
            and len(EARLY_MODULES) == 6,
            "Wrong original early-source closure")
    require(EMPTY_SEVEN_IMPORTS[EMPTY_SEVEN] == [SECOND_GROWTH, ARITHMETIC],
            "Reviewed EmptySeven import order changed")
    require(EMPTY_SEVEN_PROVENANCE_ONLY_MODULES == [PHYSICAL, ONE_INVERSE]
            and set(EMPTY_SEVEN_PROVENANCE_ONLY_MODULES).isdisjoint(EMPTY_SEVEN_ACCEPTED_MODULES),
            "Wrong original producer provenance-only scope")
    for module, blob in EMPTY_SEVEN_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed EmptySeven source remains pending: " + module)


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


def empty_seven_input_path(module, relative):
    require(module in EMPTY_SEVEN_ACCEPTED_MODULES, "Unknown selected EmptySeven import")
    require(relative in [source_path(module), *build_paths(module)],
            "Unexpected EmptySeven original input path")
    return relative


def read_empty_seven_packet(directory):
    payload, binding = read_original_packet(directory)
    names = set(PRODUCER_FIXED_FILES)
    names.update(row["path"] for row in EARLY_AUTHORITY_ROWS)
    names.update(EARLY_LEDGER_PATHS)
    names.update(EARLY_ADDITIONAL_RECEIPTS)
    names.add("original/nonempty/" + LEDGER)
    for module in EARLY_MODULES:
        names.update([source_path(module), *build_paths(module)])
    for name in sorted(names):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name],
                     "Original EmptySeven provider transport: " + name)
        if name in payload:
            require(payload[name] == data, "Conflicting original packet copy: " + name)
        payload[name] = data
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original accepted Neighbour producer control changed: " + name)
    own = parse_json(payload[OWN_BINDING], "Original own-artifact binding")
    require(own["source_commit"] == OWN_COMMIT
            and str(own["run_id"]) == "51667518395"
            and str(own["run_attempt"]) == "1"
            and own["missing"] == [] and len(own["files"]) == 88,
            "Original own-artifact authority identity changed")
    for module in EARLY_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            check_record(payload[name], own["files"][name],
                         "Original six-input own transport: " + name)
    for name in ([row["path"] for row in EARLY_AUTHORITY_ROWS]
                 + EARLY_LEDGER_PATHS + EARLY_ADDITIONAL_RECEIPTS):
        require(name.startswith(OWN_PREFIX), "Unexpected early authority location")
        check_record(payload[name], own["files"][name[len(OWN_PREFIX):]],
                     "Original early receipt transport: " + name)
    return payload, binding


def validate_early_inputs(payload, producer_report, acceptance, original_ledger, parser):
    authorities = {}
    seen = set()
    for row in EARLY_AUTHORITY_ROWS:
        report = parse_json(payload[row["path"]], "Original early acceptance " + row["path"])
        validate_report(report, row["commit"])
        for module in row["modules"]:
            require(module in EARLY_MODULES and module not in seen,
                    "Duplicate or extra early authority")
            seen.add(module)
            source = payload[source_path(module)]
            key = replay_key(payload[object_stem(module) + ".olean"],
                             payload[object_stem(module) + ".trace"])
            require(git_blob(source) == EMPTY_SEVEN_ACCEPTED_SOURCE_BLOBS[module]
                    and parser.imports(source.decode()) == EMPTY_SEVEN_ACCEPTED_IMPORTS[module]
                    and key == EMPTY_SEVEN_ACCEPTED_KEYS[module]
                    and report["source_modules_sha256"][module] == sha(source)
                    and report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key,
                    "Original report does not accept the exact early source/object/trace: " + module)
            require(producer_report["source_modules_sha256"][module] == sha(source)
                    and acceptance["dependency_identities_unchanged"][module] == {
                        "source_sha256": sha(source), "accepted_key": key,
                        "unchanged_file_count": 8,
                    }, "Accepted Neighbour producer changed an early dependency: " + module)
            require(module not in original_ledger or original_ledger[module] == key,
                    "Original live ledger conflicts with early authority: " + module)
            authorities[module] = row["path"]
    require(seen == set(EARLY_MODULES) and len(seen) == 6,
            "Incomplete six-module original authority")
    intake = parse_json(payload[PRODUCER_INTAKE], "Original Neighbour intake")
    for module in EARLY_MODULES:
        require(intake["accepted_module_keys"][module] == EMPTY_SEVEN_ACCEPTED_KEYS[module],
                "Original Neighbour intake key differs: " + module)
        for name in build_paths(module):
            check_record(payload[name], intake["installed_original_files"][name],
                         "Original Neighbour accepted dependency product: " + name)
    for name in EARLY_LEDGER_PATHS:
        ledger = parse_json(payload[name], "Original early ledger " + name)
        for module in EARLY_MODULES:
            require(module not in ledger or ledger[module] == EMPTY_SEVEN_ACCEPTED_KEYS[module],
                    "Historical original ledger conflicts with source/object authority")
    authorities[ARITHMETIC] = PRODUCER_REPORT
    require(set(authorities) == set(EMPTY_SEVEN_ACCEPTED_MODULES),
            "Incomplete seven-import authority map")
    return authorities


def validate_neighbour_transport(payload, acceptance, original_ledger):
    intake = parse_json(payload[PRODUCER_INTAKE], "Original accepted Neighbour intake")
    pending = intake["unaccepted_arithmetic_target"]
    require(pending["module"] == ARITHMETIC
            and pending["official_acceptance"] is False
            and pending["kernel_replay_pending"] is True
            and pending["imported_endpoint_audit_pending"] is True
            and pending["source_commit"] == "be373a554e902a762526daf86c0d5011c676be87"
            and pending["artifact_id"] == 17808918326
            and pending["run_id"] == 51687687576
            and pending["source_git_blob"] == PRODUCER_SOURCE_BLOBS[ARITHMETIC]
            and pending["original_report_status"] == "incomplete"
            and pending["ledger_installed_from_failed_packet"] is False
            and pending["expected_first_replay_key"] == PRODUCER_ACCEPTED_KEYS[ARITHMETIC],
            "Original Arithmetic cache provenance does not reach its first accepted replay")
    plan = intake["unaccepted_arithmetic_install_plan"]
    require(plan == intake["installed_unaccepted_arithmetic_files"]
            and set(plan) == set(build_paths(ARITHMETIC))
            == set(intake["unaccepted_arithmetic_stat_fingerprints"]),
            "Original Arithmetic seven-product preservation scope mismatch")
    for name, identity in plan.items():
        check_record(payload[name], identity, "Originally replayed Arithmetic product: " + name)
    source_name = source_path(ARITHMETIC)
    check_record(payload[source_name], pending["used_files"][source_name],
                 "Originally replayed Arithmetic source")
    preserved = acceptance["original_arithmetic_pending_compile"]
    require(preserved == {
                "source_commit": pending["source_commit"],
                "artifact_id": pending["artifact_id"],
                "first_replay_key": PRODUCER_ACCEPTED_KEYS[ARITHMETIC],
                "seven_products_and_stat_fingerprints_unchanged": True,
            } and acceptance["unexpected_cached_target_build_log_lines"] == [],
            "Original accepted Arithmetic preservation receipt mismatch")
    require(intake["original_input_file_count"] == 197
            and len(set(intake["installed_original_files"])
                    | set(intake["installed_unaccepted_target_files"]) | set(plan)) == 197,
            "Original Neighbour consumed-file count mismatch")
    predecessor_raw = payload["original/nonempty/" + LEDGER]
    predecessor = parse_json(predecessor_raw, "Original Neighbour predecessor ledger")
    check_record(predecessor_raw, intake["installed_original_files"][LEDGER],
                 "Original Neighbour installed predecessor ledger")
    check_record(predecessor_raw, intake["live_ledger"],
                 "Original Neighbour declared live predecessor ledger")
    require(intake["live_ledger"]["donor"] == "nonempty"
            and intake["live_ledger"]["entries_synthesized"] == 0
            and all(module not in predecessor for module in PRODUCER_MODULES)
            and original_ledger == {**predecessor, **PRODUCER_ACCEPTED_KEYS},
            "Original producer ledger differs from predecessor plus its three accepted keys")
    return {
        "original_arithmetic_first_replay_key": PRODUCER_ACCEPTED_KEYS[ARITHMETIC],
        "original_arithmetic_seven_products_preserved": True,
        "original_one_inverse_first_replay_key": PRODUCER_ACCEPTED_KEYS[ONE_INVERSE],
        "original_live_ledger_is_genuine": True,
        "original_producer_fresh_modules": 3,
        "original_producer_first_replays": 3,
        "original_producer_audits": 5,
    }



# Fresh guarded Growth pair. Original authority helpers above remain unchanged.
GROWTH_NINE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip"
GROWTH_CENTRE_MOD_NINE = "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine"
GROWTH_NINE_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip"
GROWTH_NINE_PROJECT = "Actual196ZeroGapSevenEightGrowthNineStrip"
GROWTH_NINE_SUCCESS = "EXACT_ACCEPTED_SEVEN_EIGHT_GROWTH_NINE_IMPORTS_READY"
GROWTH_NINE_MODULES = [GROWTH_NINE, GROWTH_CENTRE_MOD_NINE]
GROWTH_NINE_BLOBS = {GROWTH_NINE: "5ab04561709f040773e628adc1b136dac55ef259", GROWTH_CENTRE_MOD_NINE: "ff8dfdfd7ac4e8658e77909b295de40429252b0e"}
GROWTH_NINE_IMPORTS = {
    GROWTH_NINE: [INCOMING],
    GROWTH_CENTRE_MOD_NINE: [FOUNDATION],
}
GROWTH_NINE_ENDPOINTS = {
    GROWTH_NINE: [
        GROWTH_NINE + ".physical_seven_eight_growth_nine_strip",
        GROWTH_NINE + ".physical_seven_eight_growth_nine_even_centre",
    ],
    GROWTH_CENTRE_MOD_NINE: [
        GROWTH_CENTRE_MOD_NINE + ".growth_three_six_profile_mod_nine",
    ],
}
GROWTH_NINE_AUDITS = [
    endpoint for module in GROWTH_NINE_MODULES
    for endpoint in GROWTH_NINE_ENDPOINTS[module]
]
GROWTH_NINE_ACCEPTED_MODULES = [FOUNDATION, INCOMING]
GROWTH_NINE_ACCEPTED_KEYS = {
    module: EMPTY_SEVEN_ACCEPTED_KEYS[module] for module in GROWTH_NINE_ACCEPTED_MODULES
}
GROWTH_NINE_ACCEPTED_SOURCE_BLOBS = {
    module: EMPTY_SEVEN_ACCEPTED_SOURCE_BLOBS[module]
    for module in GROWTH_NINE_ACCEPTED_MODULES
}
GROWTH_NINE_ACCEPTED_IMPORTS = {
    module: EMPTY_SEVEN_ACCEPTED_IMPORTS[module]
    for module in GROWTH_NINE_ACCEPTED_MODULES
}
GROWTH_NINE_PROVENANCE_ONLY_MODULES = [
    FORWARD, INTERIOR, MARKER_OUTPUT, SECOND_GROWTH, ARITHMETIC, PHYSICAL, ONE_INVERSE,
]
GROWTH_NINE_OWNER_PINS = dict(EMPTY_SEVEN_OWNER_PINS)


def require_growth_nine_target_pins():
    require(len(GROWTH_NINE_MODULES) == 2 and len(GROWTH_NINE_AUDITS) == 3,
            "Growth pair requires two modules and three audits")
    require(set(GROWTH_NINE_BLOBS) == set(GROWTH_NINE_IMPORTS)
            == set(GROWTH_NINE_ENDPOINTS) == set(GROWTH_NINE_MODULES),
            "Incomplete reviewed Growth target metadata")
    require(GROWTH_NINE_ACCEPTED_MODULES == [FOUNDATION, INCOMING]
            and set(GROWTH_NINE_ACCEPTED_KEYS) == set(GROWTH_NINE_ACCEPTED_SOURCE_BLOBS)
            == set(GROWTH_NINE_ACCEPTED_IMPORTS) == set(GROWTH_NINE_ACCEPTED_MODULES),
            "Growth pair requires exactly the two accepted Foundation imports")
    require(GROWTH_NINE_ACCEPTED_IMPORTS[FOUNDATION] == ["Std"]
            and GROWTH_NINE_ACCEPTED_IMPORTS[INCOMING] == [FOUNDATION]
            and GROWTH_NINE_IMPORTS[GROWTH_NINE] == [INCOMING]
            and GROWTH_NINE_IMPORTS[GROWTH_CENTRE_MOD_NINE] == [FOUNDATION],
            "Reviewed minimal Growth import closure changed")
    require(GROWTH_NINE_PROVENANCE_ONLY_MODULES
            == [FORWARD, INTERIOR, MARKER_OUTPUT, SECOND_GROWTH,
                ARITHMETIC, PHYSICAL, ONE_INVERSE]
            and set(GROWTH_NINE_PROVENANCE_ONLY_MODULES).isdisjoint(GROWTH_NINE_ACCEPTED_MODULES)
            and set(GROWTH_NINE_PROVENANCE_ONLY_MODULES) | set(GROWTH_NINE_ACCEPTED_MODULES)
            == set(EARLY_MODULES) | set(PRODUCER_MODULES),
            "Wrong complete original producer provenance-only scope")
    for module in GROWTH_NINE_ACCEPTED_MODULES:
        require(GROWTH_NINE_ACCEPTED_KEYS[module] == EMPTY_SEVEN_ACCEPTED_KEYS[module]
                and GROWTH_NINE_ACCEPTED_SOURCE_BLOBS[module]
                == EMPTY_SEVEN_ACCEPTED_SOURCE_BLOBS[module],
                "Accepted minimal import identity changed: " + module)
    for module, blob in GROWTH_NINE_BLOBS.items():
        require(isinstance(blob, str) and re.fullmatch(r"[0-9a-f]{40}", blob),
                "Reviewed Growth source remains pending: " + module)


def growth_nine_input_path(module, relative):
    require(module in GROWTH_NINE_ACCEPTED_MODULES, "Unknown selected Growth import")
    return empty_seven_input_path(module, relative)


def main():
    require(len(sys.argv) == 3,
            "Usage: restore_inputs.py ACCEPTED_NEIGHBOUR_DONOR RECEIPT")
    donor_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    directory = donor_arg.resolve(strict=True)
    require(directory.is_dir(), "Extracted original artifact directory required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == GROWTH_NINE_PACKET,
            "Wrong Growth pair checkpoint packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-seven-eight-growth-nine-strip-input-intake-v1",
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
        require_producer_acceptance_pins()
        require_growth_nine_target_pins()
        keys = dict(GROWTH_NINE_ACCEPTED_KEYS)
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["registry_key"] == GROWTH_NINE_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + GROWTH_NINE_PROJECT + ".json"
                and manifest["workflow_path"] == ".github/workflows/research-serotine90-seven-eight-growth-nine-strip.yml"
                and manifest["accepted_dependencies"] == keys
                and manifest["dependency_donors"] == {m: "neighbour" for m in GROWTH_NINE_ACCEPTED_MODULES}
                and manifest["provenance_only_modules"] == GROWTH_NINE_PROVENANCE_ONLY_MODULES,
                "Candidate must bind exactly the two accepted imports")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        expected_donor = neighbour_donor_metadata()
        require(manifest["donors"] == [expected_donor],
                "Candidate differs from the original accepted producer pins")
        targets = manifest["targets"]
        require(isinstance(targets, list)
                and [target["module"] for target in targets] == GROWTH_NINE_MODULES,
                "Exactly the two reviewed Growth modules are required")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == GROWTH_NINE_BLOBS[module]
                    and target["imports"] == GROWTH_NINE_IMPORTS[module]
                    and target["endpoints"] == GROWTH_NINE_ENDPOINTS[module],
                    "Target metadata differs from reviewed source: " + module)
        require(manifest["endpoints"] == GROWTH_NINE_AUDITS, "Ordered three-endpoint list mismatch")
        for name, expected in (
                ("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                ("expected_audited_endpoints", 3),
                ("expected_imported_project_modules", 2)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        state["target_modules"] = list(GROWTH_NINE_MODULES)
        state["requested_new_audits"] = list(GROWTH_NINE_AUDITS)
        state["candidate_manifest"] = record(manifest_raw)

        payload, binding = read_empty_seven_packet(directory)
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Checkout changed an original canonical control: " + name)
            if name in CONTROL_PINS:
                require(sha(payload[name]) == CONTROL_PINS[name],
                        "Protected canonical control hash mismatch: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Original toolchain mismatch")
        spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(spec is not None and spec.loader is not None,
                "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(parser)
        producer_report, acceptance, original_ledger = validate_producer(payload, parser)
        validate_foundation(payload, producer_report, acceptance, parser)
        all_authorities = validate_early_inputs(
            payload, producer_report, acceptance, original_ledger, parser)
        all_authorities.update({module: PRODUCER_REPORT for module in PRODUCER_MODULES})
        require(set(all_authorities)
                == set(GROWTH_NINE_ACCEPTED_MODULES) | set(GROWTH_NINE_PROVENANCE_ONLY_MODULES),
                "Complete original authority coverage differs")
        authorities = {module: all_authorities[module] for module in GROWTH_NINE_ACCEPTED_MODULES}
        provenance_authorities = {
            module: all_authorities[module] for module in GROWTH_NINE_PROVENANCE_ONLY_MODULES
        }
        producer_preservation = validate_neighbour_transport(payload, acceptance, original_ledger)
        require(all(module not in original_ledger for module in GROWTH_NINE_MODULES),
                "Growth pair already has an original accepted ledger entry")

        protected = {name: payload[name] for name in CONTROLS}
        protected[GROWTH_NINE_PACKET + "/candidate-inputs.json"] = manifest_raw
        protected[GROWTH_NINE_PACKET + "/" + Path(__file__).name] = Path(__file__).read_bytes()
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        source_imports = {}
        for module in GROWTH_NINE_ACCEPTED_MODULES:
            name = source_path(module)
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from an original accepted source: " + module)
            protected[name] = payload[name]
            source_imports[module] = parser.imports(payload[name].decode())
        for target in targets:
            module = target["module"]
            name = source_path(module)
            data = regular_bytes(root, name)
            require(git_blob(data) == GROWTH_NINE_BLOBS[module]
                    and parser.imports(data.decode()) == GROWTH_NINE_IMPORTS[module],
                    "Reviewed target source or import mismatch: " + module)
            audit_names = re.findall(
                r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                data.decode(), re.MULTILINE)
            qualified = [name if name.startswith(module + ".") else module + "." + name
                         for name in audit_names]
            require(qualified == GROWTH_NINE_ENDPOINTS[module],
                    "Reviewed target audit declarations mismatch: " + module)
            protected[name] = data
            source_imports[module] = GROWTH_NINE_IMPORTS[module]
            checkpoint_name = target["source_checkpoint_path"]
            require(regular_bytes(root, checkpoint_name) == data,
                    "Target source checkpoint differs: " + module)
            protected[checkpoint_name] = data
        closure, pending = set(), list(GROWTH_NINE_MODULES)
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            require(module in source_imports, "Missing accepted import: " + module)
            closure.add(module)
            pending += [m for m in source_imports[module] if m.startswith("P196.")]
        require(closure == set(GROWTH_NINE_ACCEPTED_MODULES) | set(GROWTH_NINE_MODULES),
                "Growth pair imports differ from the exact two-module accepted closure")

        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Growth pair registry")
        require(list(registry) == [GROWTH_NINE_PROJECT], "Wrong fresh registry owner")
        entry = registry[GROWTH_NINE_PROJECT]
        require(entry["roots"] == GROWTH_NINE_MODULES and entry["modules"] == GROWTH_NINE_MODULES
                and entry["endpoints"] == GROWTH_NINE_AUDITS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in GROWTH_NINE_MODULES
                    for endpoint in GROWTH_NINE_ENDPOINTS[module]},
                "Fresh registry must contain exactly two roots and three audits")
        protected[registry_name] = registry_raw
        protected[manifest["workflow_path"]] = regular_bytes(root, manifest["workflow_path"])
        require(manifest["ownership_file_blobs"] == GROWTH_NINE_OWNER_PINS
                and set(manifest["ownership_files"]) == set(GROWTH_NINE_OWNER_PINS),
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

        target_outputs = [name for module in GROWTH_NINE_MODULES for name in build_paths(module)]
        require(len(target_outputs) == 14 and len(set(target_outputs)) == 14,
                "Wrong fresh target product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(),
                    "Fresh target product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            before_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in before_ledger for module in GROWTH_NINE_MODULES),
                    "A fresh target already has a live ledger entry")
        install = {name: payload[name] for module in GROWTH_NINE_ACCEPTED_MODULES for name in build_paths(module)}
        require(len(install) == 14,
                "Exactly the two accepted dependency product sets must be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 15, "Unexpected accepted installation scope")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)

        state["accepted_module_keys"] = keys
        state["dependency_donors"] = {m: "neighbour" for m in GROWTH_NINE_ACCEPTED_MODULES}
        state["acceptance_authorities"] = authorities
        state["provenance_only_acceptance_authorities"] = provenance_authorities
        state["producer"] = {
            **expected_donor,
            "validated_fresh_modules": list(PRODUCER_MODULES),
            "validated_fresh_keys": dict(PRODUCER_ACCEPTED_KEYS),
            "validated_audited_endpoints": list(PRODUCER_ENDPOINTS),
            "official_acceptance": True,
        }
        state["download_integrity_scope"] = (
            "ZIP expectations are provenance; this script verifies original extracted bytes. "
            "The workflow downloads the specified immutable accepted artifact.")
        state["producer_preservation"] = producer_preservation
        state["early_authority_sources"] = {
            row["path"]: {"source_commit": row["commit"], "modules": row["modules"]}
            for row in EARLY_AUTHORITY_ROWS
        }
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["dependency_original_files"] = {
            module: {name: growth_nine_input_path(module, name)
                     for name in [source_path(module), *build_paths(module)]}
            for module in GROWTH_NINE_ACCEPTED_MODULES
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "neighbour", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(GROWTH_NINE_PROVENANCE_ONLY_MODULES)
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
                and all(module not in after_ledger for module in GROWTH_NINE_MODULES),
                "Original ledger changed or includes a fresh target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in GROWTH_NINE_ACCEPTED_MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 14,
                "Wrong original-product fingerprint coverage")
        state["status"] = GROWTH_NINE_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": GROWTH_NINE_SUCCESS, "receipt": str(receipt),
            "target_modules": GROWTH_NINE_MODULES,
            "accepted_dependency_modules": len(GROWTH_NINE_ACCEPTED_MODULES),
            "installed_build_products": 14,
            "installed_original_files": len(install),
            "live_ledger_donor": "neighbour",
            "validated_producer_modules": 3,
            "validated_producer_audits": 5,
            "provenance_only_modules": list(GROWTH_NINE_PROVENANCE_ONLY_MODULES),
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
