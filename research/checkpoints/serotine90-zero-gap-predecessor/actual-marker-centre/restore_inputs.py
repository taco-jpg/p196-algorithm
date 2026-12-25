#!/usr/bin/env python3
"""Restore Foundation and accepted MarkerCentre from their exact original ZIP.

Usage: python3 -B restore_inputs.py ORIGINAL_CENTRE_ZIP RECEIPT
The whole 6,495,931-byte original ZIP must match its fixed SHA256 before
safe extraction. Original report, accepted key, source, controls, ledger
and complete Foundation authority are then checked. Only 14 original
products plus the unchanged producer ledger are installed. No old proof
is compiled or replayed. The candidate base remains guarded in its manifest.
"""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import stat
import sys
import zipfile
sys.dont_write_bytecode = True

FOUNDATION = "P196.Foundations.LychrelDigitSums"
MARKER_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre"
ACTUAL_MARKER_CENTRE = "P196.Actual196NongrowthAdjacency.ZeroGapActualMarkerCentre"
MODULES = [FOUNDATION, MARKER_CENTRE]
TARGET_MODULES = [ACTUAL_MARKER_CENTRE]
TARGET_BLOBS = {ACTUAL_MARKER_CENTRE: "746b718dba9a73715e5326a3553eb672b43f3b26"}
TARGET_IMPORTS = {ACTUAL_MARKER_CENTRE: [MARKER_CENTRE]}
TARGET_ENDPOINTS = {ACTUAL_MARKER_CENTRE: [
    ACTUAL_MARKER_CENTRE + ".actual_first_marker_strict_centre",
]}
ENDPOINTS = [endpoint for module in TARGET_MODULES for endpoint in TARGET_ENDPOINTS[module]]
TARGET_PROJECT = "Actual196ZeroGapActualMarkerCentre"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/actual-marker-centre"
RUNTIME = "serotine90-actual-marker-centre"
SUCCESS = "EXACT_ACCEPTED_ACTUAL_MARKER_CENTRE_IMPORTS_READY"

PRODUCER_MODULES = [MARKER_CENTRE]
PRODUCER_SOURCE_BLOBS = {MARKER_CENTRE: "098c0489bfa9c7c5b1a9d36127313806b0f762fb"}
PRODUCER_IMPORTS = {MARKER_CENTRE: [FOUNDATION]}
PRODUCER_ENDPOINTS = [MARKER_CENTRE + ".first_low_marker_before_centre"]
PRODUCER_PROJECT = "Actual196ZeroGapMarkerCentre"
PRODUCER_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/centre"
PRODUCER_REPORT = "serotine90-centre-verification.json"
PRODUCER_ACCEPTANCE = "serotine90-centre-acceptance.json"
PRODUCER_INTAKE = "serotine90-centre-intake.json"
PRODUCER_COMMIT = "9f44c3a5e2b587656f4a1b31dff9fb97575efda9"
PRODUCER_BASE = "71754e866f0fc519f12718306a91af5bf4e3ebf9"
PRODUCER_RUN_ID = 51672507087
PRODUCER_RUN_ATTEMPT = 1
PRODUCER_ARTIFACT_ID = 17803291554
PRODUCER_ARTIFACT_NAME = "serotine90-centre-evidence-51672507087-1"
PRODUCER_ZIP_BYTES = 6495931
PRODUCER_ZIP_SHA256 = "0e6e9960842d32f93349ec297cd5036e3a9e91fcf8566bdb7f0218ea3afab249"
PRODUCER_ZIP_MEMBER_COUNT = 47
PRODUCER_BINDING_COUNT = 46
PRODUCER_ACCEPTED_KEYS = {
    MARKER_CENTRE: "6c94422d0b4621a5e2f13e3e67d501d22498fc35f63ec8ac690c9b619f17fd71",
}
PRODUCER_FIXED_FILES = {
    "research/checkpoints/serotine90-zero-gap-predecessor/centre/restore_inputs.py": "6e9783a9f66db692c3d4bb35c8085b0d10a3bb84",
    "research/checkpoints/serotine90-zero-gap-predecessor/centre/preflight.py": "171ed5b51ee7d63964c5350db7babce2f0376c2d",
    "research/checkpoints/serotine90-zero-gap-predecessor/centre/check_result.py": "a738b54ea354f4f0cd9c509844595f7d648a3424",
    "research/checkpoints/serotine90-zero-gap-predecessor/centre/collect_evidence.py": "542f408cfc98877da9f7f54b5da00f3395f25db1",
    "research/checkpoints/serotine90-zero-gap-predecessor/centre/candidate-inputs.json": "53634120c28f88fbbb0991a4abe97496909bdbd0",
    ".github/workflows/research-serotine90-marker-centre.yml": "4b0b1e49162dacdbdbdb780999a167b06766c315",
    "lean/registry.d/Actual196ZeroGapMarkerCentre.json": "645fbae7e126c893eb415ae0d2df95e4606b3067"
}
# Raw receipt bytes are authenticated by the pinned entire original ZIP.
# This is the independent original stdout acceptance, Git b254e3a432a143b6874ba9cc9d8b8c874b469bc7.
EXPECTED_PRODUCER_ACCEPTANCE = json.loads(r'''{
  "audited_endpoints": [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre.first_low_marker_before_centre"
  ],
  "dependency_identities_unchanged": {
    "P196.Foundations.LychrelDigitSums": {
      "accepted_key": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
      "source_sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
      "unchanged_file_count": 8
    }
  },
  "evidence_limit": "Original inputs restored byte-exactly; canonical logs retained to check actual build scope.",
  "fresh_modules": [
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre"
  ],
  "fresh_replay_keys": {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre": "6c94422d0b4621a5e2f13e3e67d501d22498fc35f63ec8ac690c9b619f17fd71"
  },
  "observed_axioms": {
    "P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre.first_low_marker_before_centre": [
      "propext",
      "Classical.choice",
      "Quot.sound"
    ]
  },
  "scope_limit": "Complete paired-column value divisibility is an explicit premise; this is a generic first-marker geometry theorem, not an actual196 wrapper or verdict.",
  "source_commit": "9f44c3a5e2b587656f4a1b31dff9fb97575efda9",
  "status": "EXACT_NEW_MODULES_ACCEPTED",
  "unexpected_dependency_build_log_lines": []
}
''')

FOUNDATION_SOURCE_BLOB = "8a865176625283648a8a20dd2411ed77670eb0a2"
FOUNDATION_SOURCE_SHA256 = "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
FOUNDATION_KEY = "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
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
KEYS = {FOUNDATION: FOUNDATION_KEY, **PRODUCER_ACCEPTED_KEYS}
SOURCE_BLOBS = {FOUNDATION: FOUNDATION_SOURCE_BLOB, **PRODUCER_SOURCE_BLOBS}
FULL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
FULL_REPORT = "original/92af-active-verification.json"
FULL_REPORT_PIN = (
    4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
)
OWN_BINDING = "original/second-growth-artifact-bindings.json"
OWN_COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
OWN_LEDGER = "original/second-growth-kernel-replay-ok.json"
OWN_REPORT = "original/second-growth-verification.json"
OWN_ACCEPTANCE = "original/second-growth-acceptance.json"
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
OWNER_FILES = {
    "lean/registry.d/Actual196ZeroGapMarkerCentre.json": "645fbae7e126c893eb415ae0d2df95e4606b3067",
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
    require(PRODUCER_COMMIT == "9f44c3a5e2b587656f4a1b31dff9fb97575efda9"
            and PRODUCER_BASE == "71754e866f0fc519f12718306a91af5bf4e3ebf9",
            "Wrong original Centre acceptance provenance")
    require(PRODUCER_ARTIFACT_ID == 17803291554
            and PRODUCER_RUN_ID == 51672507087 and PRODUCER_RUN_ATTEMPT == 1
            and PRODUCER_ZIP_BYTES == 6495931
            and PRODUCER_ZIP_MEMBER_COUNT == 47 and PRODUCER_BINDING_COUNT == 46,
            "Wrong original Centre artifact identity or coverage")
    require(PRODUCER_ARTIFACT_NAME ==
            f"serotine90-centre-evidence-{PRODUCER_RUN_ID}-{PRODUCER_RUN_ATTEMPT}",
            "Original Centre artifact name mismatch")
    require(re.fullmatch(r"[0-9a-f]{64}", PRODUCER_ZIP_SHA256) is not None
            and set(PRODUCER_ACCEPTED_KEYS) == set(PRODUCER_SOURCE_BLOBS)
            == set(PRODUCER_MODULES), "Unresolved original Centre pins")
    for module, key in PRODUCER_ACCEPTED_KEYS.items():
        require(re.fullmatch(r"[0-9a-f]{64}", key) is not None
                and re.fullmatch(r"[0-9a-f]{40}", PRODUCER_SOURCE_BLOBS[module]) is not None,
                "Invalid accepted Centre source or key")
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved original Centre control identity: " + name)


def require_target_pins():
    require(len(TARGET_MODULES) == 1 and len(ENDPOINTS) == 1
            and set(TARGET_BLOBS) == set(TARGET_IMPORTS) == set(TARGET_ENDPOINTS)
            == set(TARGET_MODULES), "ActualMarkerCentre must contain exactly one module and audit")
    require(MODULES == [FOUNDATION, MARKER_CENTRE]
            and set(KEYS) == set(SOURCE_BLOBS) == set(MODULES),
            "Wrong minimal two-module accepted import closure")
    for module, blob in TARGET_BLOBS.items():
        require(re.fullmatch(r"[0-9a-f]{40}", blob) is not None,
                "Unresolved ActualMarkerCentre source identity")


def producer_metadata():
    return {
        "tag": "centre", "id": PRODUCER_ARTIFACT_ID,
        "run_id": PRODUCER_RUN_ID, "run_attempt": PRODUCER_RUN_ATTEMPT,
        "name": PRODUCER_ARTIFACT_NAME, "source_commit": PRODUCER_COMMIT,
        "base_commit": PRODUCER_BASE, "zip_bytes": PRODUCER_ZIP_BYTES,
        "sha256": PRODUCER_ZIP_SHA256, "member_count": PRODUCER_ZIP_MEMBER_COUNT,
        "binding_count": PRODUCER_BINDING_COUNT,
        "source_git_blobs": PRODUCER_SOURCE_BLOBS,
        "accepted_replay_keys": PRODUCER_ACCEPTED_KEYS,
        "expected_fresh_modules": 1, "expected_fresh_replays": 1,
        "expected_audited_endpoints": 1,
        "raw_receipt_authority": "ENTIRE_ORIGINAL_ZIP_SIZE_AND_SHA256",
    }


def verify_extract_original_zip(archive_path, directory):
    require(not archive_path.is_symlink() and archive_path.is_file(),
            "Original ZIP must be a regular file")
    require(archive_path.stat().st_size == PRODUCER_ZIP_BYTES,
            "Original ZIP size mismatch")
    with archive_path.open("rb") as stream:
        raw = stream.read(PRODUCER_ZIP_BYTES + 1)
    check_pin(raw, (PRODUCER_ZIP_BYTES, PRODUCER_ZIP_SHA256), "Entire original Centre ZIP")
    require(not directory.exists() and not directory.is_symlink(),
            "Original donor extraction directory already exists")
    files = {}
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        members = archive.infolist()
        require(len(members) == PRODUCER_ZIP_MEMBER_COUNT,
                "Original ZIP member count mismatch")
        names = set()
        total = 0
        for member in members:
            name = member.filename
            parts = name.split("/")
            require(name and not name.startswith("/") and "\\" not in name
                    and all(part not in ("", ".", "..") for part in parts)
                    and all(ord(char) >= 32 and ord(char) != 127 for char in name),
                    "Unsafe original ZIP member path")
            require(not member.is_dir() and name not in names,
                    "Directory or duplicate ZIP member rejected")
            kind = stat.S_IFMT(member.external_attr >> 16)
            require(kind in (0, stat.S_IFREG), "Non-regular ZIP member rejected")
            require(not (member.flag_bits & 1)
                    and member.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    "Encrypted or unsupported ZIP member rejected")
            require(0 <= member.file_size <= 64 * 1024 * 1024,
                    "Original ZIP member exceeds the size bound")
            total += member.file_size
            names.add(name)
        require(total <= 256 * 1024 * 1024, "Original ZIP expansion exceeds its bound")
        require("artifact-bindings.json" in names, "Original ZIP lacks its binding table")
        directory.mkdir()
        for member in members:
            data = archive.read(member)
            require(len(data) == member.file_size, "Original ZIP member size mismatch")
            dest = safe_path(directory, member.filename)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as stream:
                stream.write(data)
            files[member.filename] = record(data)
    return {
        "status": "EXACT_ORIGINAL_ZIP_VERIFIED_AND_SAFELY_EXTRACTED",
        "artifact_id": PRODUCER_ARTIFACT_ID,
        "zip": record(raw), "member_count": len(files),
        "extracted_files": files, "extracted_directory": str(directory),
    }


def read_original_packet(directory, archive_validation):
    require(archive_validation["status"] == "EXACT_ORIGINAL_ZIP_VERIFIED_AND_SAFELY_EXTRACTED"
            and archive_validation["artifact_id"] == PRODUCER_ARTIFACT_ID
            and archive_validation["zip"] == {
                "bytes": PRODUCER_ZIP_BYTES, "sha256": PRODUCER_ZIP_SHA256,
            } and archive_validation["member_count"] == PRODUCER_ZIP_MEMBER_COUNT,
            "Original archive authority was not established before parsing")
    raw = regular_bytes(directory, "artifact-bindings.json")
    binding = parse_json(raw, "Original accepted Centre bindings")
    require(binding["source_commit"] == PRODUCER_COMMIT
            and str(binding["run_id"]) == str(PRODUCER_RUN_ID)
            and str(binding["run_attempt"]) == str(PRODUCER_RUN_ATTEMPT)
            and binding["missing"] == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == PRODUCER_BINDING_COUNT,
            "Wrong original accepted Centre artifact coverage")
    require(set(archive_validation["extracted_files"])
            == set(binding["files"]) | {"artifact-bindings.json"},
            "Original ZIP and binding-table member coverage differs")
    payload = {"artifact-bindings.json": raw}
    for name in sorted(binding["files"]):
        data = regular_bytes(directory, name)
        check_record(data, binding["files"][name], "Original Centre packet: " + name)
        check_record(data, archive_validation["extracted_files"][name],
                     "Pinned ZIP member: " + name)
        payload[name] = data
    check_record(raw, archive_validation["extracted_files"]["artifact-bindings.json"],
                 "Original ZIP binding-table bytes")
    check_pin(payload[FULL_REPORT], FULL_REPORT_PIN, "Original full 92af receipt")
    for name, blob in PRODUCER_FIXED_FILES.items():
        require(git_blob(payload[name]) == blob,
                "Original accepted Centre control differs: " + name)
    return payload, binding


def validate_producer(payload, parser):
    report = parse_json(payload[PRODUCER_REPORT], "Original accepted Centre report")
    validate_report(report, PRODUCER_COMMIT)
    require(report["mode"] == "changed" and report["base"] == PRODUCER_BASE
            and report["requested_build_modules"] == PRODUCER_MODULES
            and report["requested_audit_projects"] == [PRODUCER_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 1
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 1,
            "Original Centre producer selection or audit scope mismatch")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
            and replay["accepted_unchanged_count"] == 0 and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == PRODUCER_ACCEPTED_KEYS,
            "Original Centre lacks its first SAME-object replay")
    audit = report["endpoint_audits"][PRODUCER_PROJECT]
    require(audit["requested"] == PRODUCER_ENDPOINTS
            and set(audit["observed_axioms"]) == set(PRODUCER_ENDPOINTS),
            "Original Centre endpoint audit mismatch")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original Centre has an unexpected axiom")
    acceptance = parse_json(payload[PRODUCER_ACCEPTANCE], "Original Centre acceptance")
    require(acceptance == EXPECTED_PRODUCER_ACCEPTANCE,
            "Original Centre acceptance differs from its independently retained actual stdout")
    require(acceptance["observed_axioms"] == audit["observed_axioms"],
            "Original Centre report and actual acceptance disagree")
    ledger = parse_json(payload[LEDGER], "Original accepted Centre ledger")
    predecessor_ledger = parse_json(payload[OWN_LEDGER], "Original Centre intake predecessor ledger")
    require(all(module not in predecessor_ledger for module in PRODUCER_MODULES)
            and ledger == {**predecessor_ledger, **PRODUCER_ACCEPTED_KEYS},
            "Original Centre ledger modified old entries or added unexpected keys")
    require(all(module not in ledger for module in TARGET_MODULES),
            "ActualMarkerCentre is already accepted in the original donor")
    for module in PRODUCER_MODULES:
        source = payload[source_path(module)]
        require(git_blob(source) == PRODUCER_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == PRODUCER_IMPORTS[module]
                and report["source_modules_sha256"][module] == sha(source),
                "Original Centre source identity mismatch")
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(key == PRODUCER_ACCEPTED_KEYS[module] and ledger.get(module) == key,
                "Original Centre accepted object/trace key mismatch")
    for module, key in KEYS.items():
        require(module not in ledger or ledger[module] == key,
                "Original live ledger conflicts with accepted import authority")

    original_manifest = parse_json(
        payload[PRODUCER_PACKET + "/candidate-inputs.json"], "Original Centre candidate manifest")
    original_target = original_manifest["targets"]
    require(original_manifest["base_commit"] == PRODUCER_BASE
            and original_manifest["registry_key"] == PRODUCER_PROJECT
            and original_manifest["registry_path"] == "lean/registry.d/" + PRODUCER_PROJECT + ".json"
            and original_manifest["workflow_path"] ==
                ".github/workflows/research-serotine90-marker-centre.yml"
            and original_manifest["accepted_dependencies"] == {FOUNDATION: FOUNDATION_KEY}
            and original_manifest["endpoints"] == PRODUCER_ENDPOINTS
            and len(original_target) == 1
            and original_target[0]["module"] == MARKER_CENTRE
            and original_target[0]["source_path"] == source_path(MARKER_CENTRE)
            and original_target[0]["source_git_blob"] == PRODUCER_SOURCE_BLOBS[MARKER_CENTRE]
            and original_target[0]["imports"] == [FOUNDATION]
            and original_target[0]["endpoints"] == PRODUCER_ENDPOINTS,
            "Original Centre source and owner metadata mismatch")
    require(payload[original_target[0]["source_checkpoint_path"]]
            == payload[source_path(MARKER_CENTRE)],
            "Original Centre checkpoint differs from its compiled source")
    intake = parse_json(payload[PRODUCER_INTAKE], "Original Centre accepted-input intake")
    require(intake["status"] == "EXACT_ACCEPTED_CENTRE_IMPORT_READY"
            and intake["carrier_commit"] == PRODUCER_COMMIT
            and intake["target_modules"] == PRODUCER_MODULES
            and intake["endpoints"] == PRODUCER_ENDPOINTS
            and intake["candidate_base_commit"] == PRODUCER_BASE
            and intake["registry_key"] == PRODUCER_PROJECT
            and intake["registry_path"] == original_manifest["registry_path"]
            and intake["workflow_path"] == original_manifest["workflow_path"]
            and intake["accepted_module_keys"] == {FOUNDATION: FOUNDATION_KEY}
            and intake["target_ledger_entry_absent"] is True
            and intake["target_outputs_absent"] == build_paths(MARKER_CENTRE)
            and all(intake[name] == 0 for name in (
                "source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results")),
            "Original Centre input intake scope mismatch")
    require(intake["candidate_manifest"] == {
                "path": PRODUCER_PACKET + "/candidate-inputs.json",
                **record(payload[PRODUCER_PACKET + "/candidate-inputs.json"]),
            }, "Original Centre manifest bytes were not preserved")
    old_products = build_paths(FOUNDATION)
    require(set(intake["installed_original_files"]) == set(old_products) | {LEDGER},
            "Original Centre must install only seven Foundation products and the prior ledger")
    for name in old_products:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original Centre Foundation input: " + name)
    check_record(payload[OWN_LEDGER], intake["installed_original_files"][LEDGER],
                 "Original Centre inherited ledger")
    check_record(payload[OWN_LEDGER], intake["unchanged_original_ledger"],
                 "Original Centre unchanged inherited ledger")
    require(intake["donor_ledger_foundation_entry_present"] == (FOUNDATION in predecessor_ledger),
            "Original Centre Foundation ledger-presence receipt mismatch")
    donor = intake["donor"]
    require(donor["artifact_id"] == 17801338631 and donor["run_id"] == 51667518395
            and donor["run_attempt"] == 1
            and donor["artifact_name"] == "serotine90-second-growth-evidence-51667518395-1"
            and donor["source_commit"] == OWN_COMMIT
            and donor["expected_zip_sha256"] ==
                "9fe23c146e0c799b8ab9fd3ed8f1a72ef87ca8e91bf5f7b2c764114a4cd70c5b"
            and donor["expected_zip_member_count"] == 89
            and donor["expected_file_binding_count"] == 88,
            "Original Centre Foundation transport provenance mismatch")
    check_record(payload[OWN_BINDING], donor["bindings"], "Original Foundation transport binding")
    used_names = set(CONTROLS + [LEDGER, FULL_REPORT, source_path(FOUNDATION)] + old_products)
    require(set(donor["used_files"]) == used_names,
            "Original Centre consumed Foundation input coverage mismatch")
    for name in used_names:
        data = payload[OWN_LEDGER] if name == LEDGER else payload[name]
        check_record(data, donor["used_files"][name], "Original Centre consumed file: " + name)
    protected_names = set(CONTROLS + [source_path(FOUNDATION), source_path(MARKER_CENTRE),
                                     original_target[0]["source_checkpoint_path"],
                                     PRODUCER_PACKET + "/candidate-inputs.json",
                                     PRODUCER_PACKET + "/restore_inputs.py",
                                     original_manifest["registry_path"],
                                     original_manifest["workflow_path"]])
    for name in protected_names:
        check_record(payload[name], intake["protected_checkout_files"][name],
                     "Original Centre protected source or control: " + name)
    return report, acceptance, ledger


def validate_foundation_scope(payload):
    full = parse_json(payload[FULL_REPORT], "Original full Foundation authority")
    require(full["mode"] == "full" and full["base"] is None,
            "Original Foundation report is not the full 92af gate")
    replay = full["phases"]["kernel_replay"]
    require(full["phases"]["build"]["selected_module_count"] == 6784
            and replay["module_count"] == 6784
            and replay["accepted_unchanged_count"] == 6321
            and replay["requested_replay_count"] == 463
            and full["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
            "Original full Foundation authority scope mismatch")
    check_pin(payload[source_path(FOUNDATION)], FOUNDATION_SOURCE_PIN, "Original Foundation source")
    names = build_paths(FOUNDATION)
    require(len(names) == len(FOUNDATION_OUTPUT_PINS) == 7,
            "Original Foundation seven-product pin coverage mismatch")
    for name, pin in zip(names, FOUNDATION_OUTPUT_PINS):
        check_pin(payload[name], pin, "Original accepted Foundation product: " + name)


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


def main():
    require(len(sys.argv) == 3,
            "Usage: restore_inputs.py ORIGINAL_CENTRE_ZIP RECEIPT")
    archive_arg, receipt = map(Path, sys.argv[1:])
    require(not archive_arg.is_symlink(), "Original ZIP is a symlink")
    archive_path = archive_arg.resolve(strict=True)
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == PACKET,
            "Wrong ActualMarkerCentre checkpoint packet")
    temporary_root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    receipt = receipt.absolute()
    require(receipt.parent.resolve(strict=True) == temporary_root
            and archive_path.parent == temporary_root,
            "ZIP and receipt must use the declared runner temporary directory")
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    directory = temporary_root / (RUNTIME + "-donor")
    state = {
        "schema": "serotine90-actual-marker-centre-input-intake-v1",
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
        require_target_pins()
        keys = dict(KEYS)
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "candidate-inputs.json")
        require(manifest["registry_key"] == TARGET_PROJECT
                and manifest["registry_path"] == "lean/registry.d/" + TARGET_PROJECT + ".json"
                and manifest["workflow_path"] == ".github/workflows/research-serotine90-actual-marker-centre.yml"
                and manifest["accepted_dependencies"] == keys
                and manifest["dependency_donors"] == {m: "centre" for m in MODULES},
                "Candidate must bind exactly the 2 accepted imports")
        require(isinstance(manifest["base_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]) is not None,
                "Unresolved candidate base commit")
        expected_donor = producer_metadata()
        require(manifest["donors"] == [expected_donor],
                "Candidate differs from the original accepted producer pins")
        targets = manifest["targets"]
        require(isinstance(targets, list)
                and [target["module"] for target in targets] == TARGET_MODULES,
                "Exactly the one reviewed ActualMarkerCentre module is required")
        for target in targets:
            module = target["module"]
            require(target["source_path"] == source_path(module)
                    and target["source_git_blob"] == TARGET_BLOBS[module]
                    and target["imports"] == TARGET_IMPORTS[module]
                    and target["endpoints"] == TARGET_ENDPOINTS[module],
                    "Target metadata differs from reviewed source: " + module)
        require(manifest["endpoints"] == ENDPOINTS, "Ordered one-endpoint list mismatch")
        for name, expected in (
                ("expected_fresh_modules", 1), ("expected_fresh_replays", 1),
                ("expected_audited_endpoints", 1),
                ("expected_imported_project_modules", 2)):
            require(manifest[name] == expected, "Candidate scope mismatch: " + name)
        state["target_modules"] = list(TARGET_MODULES)
        state["requested_new_audits"] = list(ENDPOINTS)
        state["candidate_manifest"] = record(manifest_raw)

        archive_validation = verify_extract_original_zip(archive_path, directory)
        state["archive_validation"] = archive_validation
        write_receipt(receipt, state)
        payload, binding = read_original_packet(directory, archive_validation)
        raw_payload = payload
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
        validate_foundation_scope(payload)
        authorities = {FOUNDATION: FULL_REPORT, MARKER_CENTRE: PRODUCER_REPORT}
        require(all(module not in original_ledger for module in TARGET_MODULES),
                "ActualMarkerCentre already has an original accepted ledger entry")

        protected = {name: payload[name] for name in CONTROLS}
        protected[PACKET + "/candidate-inputs.json"] = manifest_raw
        protected[PACKET + "/" + Path(__file__).name] = Path(__file__).read_bytes()
        protected[PACKET + "/download_original.py"] = regular_bytes(root, PACKET + "/download_original.py")
        source_imports = {}
        for module in MODULES:
            name = source_path(module)
            require(regular_bytes(root, name) == payload[name],
                    "Checkout differs from an original accepted source: " + module)
            protected[name] = payload[name]
            source_imports[module] = parser.imports(payload[name].decode())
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
                    "Reviewed target audit declarations mismatch: " + module)
            protected[name] = data
            source_imports[module] = TARGET_IMPORTS[module]
            checkpoint_name = target["source_checkpoint_path"]
            require(regular_bytes(root, checkpoint_name) == data,
                    "Target source checkpoint differs: " + module)
            protected[checkpoint_name] = data
        closure, pending = set(), list(TARGET_MODULES)
        while pending:
            module = pending.pop()
            if module in closure:
                continue
            require(module in source_imports, "Missing accepted import: " + module)
            closure.add(module)
            pending += [m for m in source_imports[module] if m.startswith("P196.")]
        require(closure == set(MODULES) | set(TARGET_MODULES),
                "ActualMarkerCentre imports differ from the minimal 2-module closure")

        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "ActualMarkerCentre registry")
        require(list(registry) == [TARGET_PROJECT], "Wrong fresh registry owner")
        entry = registry[TARGET_PROJECT]
        require(entry["roots"] == TARGET_MODULES and entry["modules"] == TARGET_MODULES
                and entry["endpoints"] == ENDPOINTS
                and entry["endpoint_modules"] == {
                    endpoint: module for module in TARGET_MODULES
                    for endpoint in TARGET_ENDPOINTS[module]},
                "Fresh registry must contain exactly one root and one audit")
        protected[registry_name] = registry_raw
        protected[manifest["workflow_path"]] = regular_bytes(root, manifest["workflow_path"])
        require(set(manifest["ownership_files"]) == set(manifest["ownership_file_blobs"])
                and manifest["ownership_file_blobs"] == OWNER_FILES,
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

        target_outputs = [name for module in TARGET_MODULES for name in build_paths(module)]
        require(len(target_outputs) == 7 and len(set(target_outputs)) == 7,
                "Wrong fresh target product count")
        for name in target_outputs:
            require(name not in payload, "New target product appears in the original donor")
            require(not safe_path(root, name).exists(),
                    "Fresh target product already exists: " + name)
        if safe_path(root, LEDGER).exists():
            before_ledger = parse_json(regular_bytes(root, LEDGER), "Preexisting live ledger")
            require(all(module not in before_ledger for module in TARGET_MODULES),
                    "A fresh target already has a live ledger entry")
        install = {name: payload[name] for module in MODULES for name in build_paths(module)}
        require(len(install) == 14,
                "Exactly the 2 accepted dependency product sets must be installed")
        install[LEDGER] = payload[LEDGER]
        require(len(install) == 15, "Unexpected accepted installation scope")
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Different preexisting destination: " + name)

        state["accepted_module_keys"] = keys
        state["dependency_donors"] = {m: "centre" for m in MODULES}
        state["acceptance_authorities"] = authorities
        state["original_receipt_identities"] = {
            name: {**record(payload[name]), "computed_git_blob": git_blob(payload[name])}
            for name in ("artifact-bindings.json", PRODUCER_REPORT, PRODUCER_ACCEPTANCE, LEDGER)
        }
        state["producer"] = {
            **expected_donor,
            "validated_fresh_modules": list(PRODUCER_MODULES),
            "validated_fresh_keys": dict(PRODUCER_ACCEPTED_KEYS),
            "validated_audited_endpoints": list(PRODUCER_ENDPOINTS),
            "official_acceptance": True,
        }
        state["download_integrity_scope"] = (
            "The exact original ZIP size and SHA256 were verified before any extraction. "
            "Every member was safely extracted and matched to the original binding table.")
        state["used_original_files"] = {name: record(data) for name, data in raw_payload.items()}
        state["dependency_original_files"] = {
            module: {name: name
                     for name in [source_path(module), *build_paths(module)]}
            for module in MODULES
        }
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "centre", "path": LEDGER,
            **record(payload[LEDGER]), "entries_synthesized": 0,
        }
        state["target_products_absent"] = target_outputs
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = []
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
                and all(module not in after_ledger for module in TARGET_MODULES),
                "Original ledger changed or includes a fresh target")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for module in MODULES for name in build_paths(module)
        }
        require(len(state["installed_dependency_fingerprints"]) == 14,
                "Wrong original-product fingerprint coverage")
        state["status"] = SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": SUCCESS, "receipt": str(receipt),
            "target_modules": TARGET_MODULES,
            "accepted_dependency_modules": len(MODULES),
            "installed_build_products": 14,
            "installed_original_files": len(install),
            "live_ledger_donor": "centre",
            "validated_producer_modules": 1,
            "validated_producer_audits": 1,
            "provenance_only_modules": [],
            "original_receipt_identities": state["original_receipt_identities"],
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
