#!/usr/bin/env python3
"""Restore two accepted imports plus the original unaccepted ThreeInverses cache.

Usage from repository root:
  python3 -B restore_inputs.py ACCEPTED_NEIGHBOUR_DONOR COMPILED_THREE_DONOR RECEIPT

Producer acceptance pins are bound to successful original run51690396111.
The future candidate base is still unset in its manifest and fails closed.
Only Foundation and OneInverse's 14 original Lake products, plus the producer's
unchanged accepted ledger, remain a separate 15-file accepted map. Seven original
ThreeInverses products are installed in a separate pending map for first official
replay and audit. Only the repaired TwoInverses products are absent. Its exact
source pin and the activation base remain guarded until supplied.
Arithmetic and Physical are read only
to validate the complete producer receipt; their products are never installed.
No compiler, Lake command, checker, or ledger-entry synthesis runs.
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
    TWO_INVERSES: "1e61d605459decad89e9b922461df5e1fe1f64f1",  # Reviewed successor-width repair.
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


THREE_COMPILED_COMMIT = "e7ed0790f45139fff9a6f4822577df4a6ba49b91"
THREE_COMPILED_REPORT = "serotine90-nongrowth-control-ancestors-verification.json"
THREE_COMPILED_INTAKE = "serotine90-nongrowth-control-ancestors-intake.json"
THREE_COMPILED_MANIFEST = PACKET + "/candidate-inputs.json"
THREE_COMPILED_BINDING_PIN = (
    22044, "c7fb10a9df0243f7f379626ea1735f476ff509572611cc4777e2590276b95810",
)
THREE_COMPILED_REPORT_PIN = (
    805753, "1b123b856c35a0ca1fc605ee3bcaa346f26312481c3b0ae45d3596e5c0406560",
)
THREE_COMPILED_METADATA = {
    "artifact_id": 17811758239,
    "artifact_name": "serotine90-nongrowth-control-ancestors-evidence-51692500676-1",
    "run_id": 51692500676, "run_attempt": 1,
    "source_commit": THREE_COMPILED_COMMIT,
    "source_git_blob": "0ca166187be8e7c278605f100412862b18b8fec2",
    "expected_zip_bytes": 12848364,
    "expected_zip_sha256":
        "420db5dfbaf59e2c1663446397b8e46b0e4fcf1c02d46139c96d3099576ae8eb",
    "official_acceptance": False,
}
THREE_COMPILED_MANIFEST_METADATA = {
    **THREE_COMPILED_METADATA,
    "module": THREE_INVERSES,
    "binding_pin": list(THREE_COMPILED_BINDING_PIN),
    "report_pin": list(THREE_COMPILED_REPORT_PIN),
    "ledger_pin": list(PRODUCER_LEDGER_PIN),
    "binding_count": 102,
    "original_manifest_git_blob": "a5a80927ba9ede62a3cfd884c2d5726c008fd403",
    "original_base_commit": "8ded225762922cc5281b5e8dee9489e2b51dcfaf",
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



def require_retry_target_source_pins():
    for module in TARGET_MODULES:
        pin = TARGET_BLOBS[module]
        require(isinstance(pin, str) and re.fullmatch(r"[0-9a-f]{40}", pin),
                "Reviewed retry source pin remains pending: " + module)
    require(TARGET_BLOBS[THREE_INVERSES] == THREE_COMPILED_METADATA["source_git_blob"],
            "Original compiled ThreeInverses source must remain unchanged")


def installed_file_fingerprint(root, name):
    path = safe_path(root, name)
    require(path.is_file(), "Missing installed pending product: " + name)
    stat = path.stat()
    return {"inode": stat.st_ino, "mtime_ns": stat.st_mtime_ns,
            "ctime_ns": stat.st_ctime_ns}


def read_unaccepted_three_inverses(directory, root, accepted_payload, parser):
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_pin(raw, THREE_COMPILED_BINDING_PIN, "Original failed controls bindings")
    binding = parse_json(raw, "Original failed controls bindings")
    missing = set(build_paths(TWO_INVERSES)) | {
        "serotine90-nongrowth-control-ancestors-acceptance.json"}
    require(binding["source_commit"] == THREE_COMPILED_COMMIT
            and str(binding["run_id"]) == "51692500676"
            and str(binding["run_attempt"]) == "1"
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == 102
            and set(binding["missing"]) == missing and len(binding["missing"]) == 8,
            "Wrong original failed controls artifact")
    names = CONTROLS + [
        LEDGER, THREE_COMPILED_REPORT, THREE_COMPILED_INTAKE,
        THREE_COMPILED_MANIFEST, source_path(TWO_INVERSES),
    ]
    for module in [*MODULES, THREE_INVERSES]:
        names += [source_path(module)] + build_paths(module)
    payload = {"artifact-bindings.json": raw}
    for name in sorted(set(names)):
        require(name not in binding["missing"], "Missing original compiled input: " + name)
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], name)
        payload[name] = data
    check_pin(payload[THREE_COMPILED_REPORT], THREE_COMPILED_REPORT_PIN,
              "Original failed controls canonical report")
    check_pin(payload[LEDGER], PRODUCER_LEDGER_PIN, "Original unchanged accepted ledger")
    report = parse_json(payload[THREE_COMPILED_REPORT], "Original failed controls report")
    require(report["schema"] == 1
            and report["source_commit"] == THREE_COMPILED_COMMIT
            and report["toolchain"] == TOOLCHAIN and report["status"] != "passed"
            and not report.get("endpoint_audits"),
            "Failed controls packet cannot supply target acceptance")
    replayed = report.get("phases", {}).get("kernel_replay", {}).get("accepted_module_keys", {})
    require(all(module not in replayed for module in TARGET_MODULES),
            "Original failed controls report already accepts a target")
    if "requested_build_modules" in report:
        require(report["requested_build_modules"] == sorted(TARGET_MODULES),
                "Original failed controls selected module scope mismatch")
    if "requested_audit_projects" in report:
        require(report["requested_audit_projects"] == [TARGET_PROJECT],
                "Original failed controls audit scope mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"]
            and set(report["allowed_axioms"]) == AXIOMS,
            "Original failed controls canonical policy mismatch")
    for name in CONTROLS:
        require(payload[name] == accepted_payload[name],
                "Compiled ThreeInverses control mismatch: " + name)
    for module in MODULES:
        for name in [source_path(module)] + build_paths(module):
            require(payload[name] == accepted_payload[name],
                    "Original accepted import mismatch: " + name)
        require(report["source_modules_sha256"][module]
                == sha(accepted_payload[source_path(module)]),
                "Original accepted import source hash mismatch: " + module)
    source = payload[source_path(THREE_INVERSES)]
    require(git_blob(source) == THREE_COMPILED_METADATA["source_git_blob"]
            and regular_bytes(root, source_path(THREE_INVERSES)) == source
            and parser.imports(source.decode()) == [FOUNDATION]
            and report["source_modules_sha256"][THREE_INVERSES] == sha(source),
            "Original compiled ThreeInverses source/import mismatch")
    failed_source = payload[source_path(TWO_INVERSES)]
    require(git_blob(failed_source) == "04845735edddd48f77c8e2bd3eda99c70fd376c1"
            and parser.imports(failed_source.decode()) == [ONE_INVERSE]
            and report["source_modules_sha256"][TWO_INVERSES] == sha(failed_source),
            "Original failed TwoInverses source provenance mismatch")
    manifest_raw = payload[THREE_COMPILED_MANIFEST]
    require(git_blob(manifest_raw) == "a5a80927ba9ede62a3cfd884c2d5726c008fd403",
            "Original failed controls manifest identity mismatch")
    manifest = parse_json(manifest_raw, "Original failed controls manifest")
    keys = {FOUNDATION: FOUNDATION_KEY,
            ONE_INVERSE: PRODUCER_ACCEPTED_KEYS[ONE_INVERSE]}
    require(manifest["base_commit"] == "8ded225762922cc5281b5e8dee9489e2b51dcfaf"
            and manifest["accepted_dependencies"] == keys
            and manifest["dependency_donors"] == {m: "neighbour" for m in MODULES}
            and manifest["registry_key"] == TARGET_PROJECT
            and manifest["endpoints"] == ENDPOINTS
            and [target["module"] for target in manifest["targets"]] == TARGET_MODULES
            and all(manifest[name] == 2 for name in (
                "expected_fresh_modules", "expected_fresh_replays",
                "expected_audited_endpoints", "expected_imported_project_modules")),
            "Original failed controls exact 2/2 scope mismatch")
    require(payload[LEDGER] == accepted_payload[LEDGER],
            "Original failed controls changed the accepted producer ledger")
    ledger = parse_json(payload[LEDGER], "Original failed controls ledger")
    require(all(module not in ledger for module in TARGET_MODULES),
            "Original failed controls already contain a target ledger key")
    original_install = {name: record(accepted_payload[name])
                        for module in MODULES for name in build_paths(module)}
    original_install[LEDGER] = record(accepted_payload[LEDGER])
    intake = parse_json(payload[THREE_COMPILED_INTAKE], "Original failed controls intake")
    require(len(original_install) == 15
            and intake["status"] == SUCCESS
            and intake["carrier_commit"] == THREE_COMPILED_COMMIT
            and intake["accepted_module_keys"] == keys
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
            "Original failed controls accepted-import intake mismatch")
    products = {name: payload[name] for name in build_paths(THREE_INVERSES)}
    require(len(products) == 7, "Wrong original compiled ThreeInverses product count")
    evidence = {
        **THREE_COMPILED_METADATA,
        "module": THREE_INVERSES,
        "original_report_status": report["status"],
        "kernel_replay_pending": True,
        "imported_endpoint_audit_pending": True,
        "ledger_installed_from_failed_packet": False,
        "failed_two_inverses_products_installed": 0,
        "expected_first_replay_key": replay_key(
            products[object_stem(THREE_INVERSES) + ".olean"],
            products[object_stem(THREE_INVERSES) + ".trace"]),
        "bindings": record(raw),
        "used_files": {name: record(data) for name, data in payload.items()},
    }
    return products, evidence


def main():
    require(len(sys.argv) == 4,
            "Usage: restore_inputs.py ACCEPTED_NEIGHBOUR_DONOR COMPILED_THREE_DONOR RECEIPT")
    donor_arg, compiled_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_arg.is_symlink(), "Donor directory is a symlink")
    directory = donor_arg.resolve(strict=True)
    require(directory.is_dir(), "Extracted original artifact directory required")
    require(not compiled_arg.is_symlink(), "Compiled ThreeInverses directory is a symlink")
    compiled_directory = compiled_arg.resolve(strict=True)
    require(compiled_directory.is_dir() and compiled_directory != directory,
            "Separate original compiled ThreeInverses donor required")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == PACKET,
            "Wrong control-ancestor checkpoint packet")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-nongrowth-control-ancestors-input-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0,
        "ledger_entries_synthesized": 0,
        "compiler_invocations": 0,
        "lake_build_invocations": 0,
        "kernel_replay_invocations": 0,
        "new_mathematical_results": 0,
        "compiled_three_inverses_donor": dict(THREE_COMPILED_METADATA),
    }
    write_receipt(receipt, state)
    try:
        require_retry_target_source_pins()
        require_producer_acceptance_pins()
        keys = {
            FOUNDATION: FOUNDATION_KEY,
            ONE_INVERSE: PRODUCER_ACCEPTED_KEYS[ONE_INVERSE],
        }
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["registry_key"] == TARGET_PROJECT
                and manifest["accepted_dependencies"] == keys,
                "Candidate must bind exactly the two accepted imports")
        if "dependency_donors" in manifest:
            require(manifest["dependency_donors"] == {m: "neighbour" for m in MODULES},
                    "Candidate dependency donor assignment mismatch")
        require(re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Invalid candidate base commit")
        targets = manifest["targets"]
        require(isinstance(targets, list)
                and [target["module"] for target in targets] == TARGET_MODULES,
                "Exactly the two reviewed target modules are required")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == TARGET_BLOBS[module]
                    and target["imports"] == TARGET_IMPORTS[module]
                    and target["endpoints"] == TARGET_ENDPOINTS[module],
                    "Target metadata differs from the reviewed source: " + module)
        require(manifest["endpoints"] == ENDPOINTS, "Ordered endpoint list mismatch")
        for name, expected in (
                ("expected_fresh_modules", 2), ("expected_fresh_replays", 2),
                ("expected_audited_endpoints", 2), ("expected_imported_project_modules", 2)):
            if name in manifest:
                require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        require(manifest.get("compiled_unaccepted_three_inverses")
                == THREE_COMPILED_MANIFEST_METADATA,
                "Candidate pending ThreeInverses provenance mismatch")
        state["target_modules"] = list(TARGET_MODULES)
        state["requested_new_audits"] = list(ENDPOINTS)
        state["candidate_manifest"] = record(manifest_raw)

        payload, binding = read_original_packet(directory)
        for name in CONTROLS:
            require(regular_bytes(root, name) == payload[name],
                    "Checkout changed an original producer control: " + name)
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
        require(FOUNDATION not in original_ledger
                or original_ledger[FOUNDATION] == FOUNDATION_KEY,
                "Original live ledger conflicts with Foundation authority")

        protected = {name: payload[name] for name in CONTROLS}
        protected[PACKET + "/candidate-inputs.json"] = manifest_raw
        protected[PACKET + "/" + Path(__file__).name] = Path(__file__).read_bytes()
        for module in MODULES:
            name = source_path(module)
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from the original accepted source: " + module)
            protected[name] = payload[name]
        for target in targets:
            module = target["module"]
            name = source_path(module)
            data = regular_bytes(root, name)
            require(git_blob(data) == TARGET_BLOBS[module]
                    and parser.imports(data.decode()) == TARGET_IMPORTS[module],
                    "Reviewed target source or import mismatch: " + module)
            audit_names = re.findall(
                r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                data.decode(), re.MULTILINE)
            qualified = [name if name.startswith(module + ".") else module + "." + name
                         for name in audit_names]
            require(qualified == TARGET_ENDPOINTS[module],
                    "Reviewed target public audit declarations mismatch: " + module)
            protected[name] = data
            checkpoint_name = target["source_checkpoint_path"]
            require(regular_bytes(root, checkpoint_name) == data,
                    "Target source checkpoint differs: " + module)
            protected[checkpoint_name] = data

        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Control-ancestor registry")
        require(list(registry) == [TARGET_PROJECT], "Wrong fresh registry owner")
        entry = registry[TARGET_PROJECT]
        require(entry["roots"] == TARGET_MODULES and entry["modules"] == TARGET_MODULES
                and entry["endpoints"] == ENDPOINTS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in TARGET_MODULES
                    for endpoint in TARGET_ENDPOINTS[module]},
                "Fresh registry must contain exactly two roots and two audits")
        protected[registry_name] = registry_raw
        protected[manifest["workflow_path"]] = regular_bytes(root, manifest["workflow_path"])
        for name in manifest.get("ownership_files", []):
            data = regular_bytes(root, name)
            if "ownership_file_blobs" in manifest:
                require(git_blob(data) == manifest["ownership_file_blobs"][name],
                        "Original ownership file changed: " + name)
            protected[name] = data
        instruction_names = {"AGENTS.md"}
        for name in protected:
            parent = Path(name).parent
            for ancestor in (parent, *parent.parents):
                instruction_names.add((ancestor / "AGENTS.md").as_posix())
        for name in sorted(instruction_names):
            if safe_path(root, name).exists():
                protected[name] = regular_bytes(root, name)

        compiled_products, compiled_evidence = read_unaccepted_three_inverses(
            compiled_directory, root, payload, parser)
        target_outputs = build_paths(TWO_INVERSES)
        require(len(target_outputs) == 7 and len(set(target_outputs)) == 7,
                "Wrong uncached TwoInverses product count")
        for name in target_outputs:
            require(not safe_path(root, name).exists(),
                    "Fresh target product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            before_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in before_ledger for module in TARGET_MODULES),
                    "A fresh target already has a live ledger entry")
        install = {name: payload[name] for module in MODULES for name in build_paths(module)}
        require(len(install) == 14
                and not set(install).intersection(
                    name for module in (ARITHMETIC, PHYSICAL) for name in build_paths(module)),
                "Only the two accepted dependency product sets may be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 15, "Unexpected accepted installation scope")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)

        for name, data in compiled_products.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting pending ThreeInverses product: " + name)

        state["accepted_module_keys"] = keys
        state["dependency_donors"] = {m: "neighbour" for m in MODULES}
        state["acceptance_authorities"] = {
            FOUNDATION: FULL_REPORT,
            ONE_INVERSE: PRODUCER_REPORT,
        }
        state["producer"] = {
            "source_commit": PRODUCER_COMMIT,
            "base_commit": PRODUCER_BASE,
            "run_id": PRODUCER_RUN_ID,
            "run_attempt": PRODUCER_RUN_ATTEMPT,
            "artifact_id": PRODUCER_ARTIFACT_ID,
            "artifact_name": PRODUCER_ARTIFACT_NAME,
            "expected_zip_bytes": PRODUCER_ZIP_BYTES,
            "expected_zip_sha256": PRODUCER_ZIP_SHA256,
            "validated_fresh_modules": list(PRODUCER_MODULES),
            "validated_fresh_keys": dict(PRODUCER_ACCEPTED_KEYS),
            "validated_audited_endpoints": list(PRODUCER_ENDPOINTS),
            "official_acceptance": True,
        }
        state["download_integrity_scope"] = (
            "ZIP expectations are provenance; this script verifies original extracted bytes. "
            "The workflow must download the specified immutable accepted artifact.")
        state["used_original_files"] = {name: record(data) for name, data in payload.items()}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["unaccepted_three_inverses_target"] = compiled_evidence
        state["unaccepted_three_inverses_install_plan"] = {
            name: record(data) for name, data in compiled_products.items()
        }
        state["live_ledger"] = {
            "donor": "neighbour", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in compiled_products.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Restored bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Restored original live ledger")
        require(after_ledger == original_ledger
                and all(module not in after_ledger for module in TARGET_MODULES),
                "Original ledger changed or includes a fresh target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        for name, data in compiled_products.items():
            require(regular_bytes(root, name) == data,
                    "Restored pending ThreeInverses bytes changed: " + name)
        state["installed_unaccepted_three_inverses_files"] = dict(
            state["unaccepted_three_inverses_install_plan"])
        state["unaccepted_three_inverses_stat_fingerprints"] = {
            name: installed_file_fingerprint(root, name) for name in compiled_products
        }
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["original_input_file_count"] = len(install) + len(compiled_products)
        require(state["original_input_file_count"] == 22,
                "Wrong accepted plus pending original-input file count")
        state["status"] = SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": SUCCESS, "receipt": str(receipt),
            "target_modules": TARGET_MODULES,
            "accepted_dependency_modules": len(MODULES),
            "installed_build_products": 14,
            "installed_original_files": len(install),
            "installed_unaccepted_three_inverses_products": len(compiled_products),
            "compiled_target_official_acceptance": False,
            "original_input_file_count": state["original_input_file_count"],
            "live_ledger_donor": "neighbour",
            "validated_producer_modules": 3,
            "validated_producer_audits": 5,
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
