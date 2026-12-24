#!/usr/bin/env python3
"""Restore exact accepted marker imports and reconstruct only missing Lake outputs.

Run from the repository root:
  python3 restore_marker_inputs.py DONOR_A DONOR_B RECEIPT

DONOR_A is the extracted serotine90-forward-evidence-51662109622-1 artifact.
DONOR_B is the extracted direct196-b-dependency-closure-51645671927-1 artifact.
This script never invokes verify.py or lean4checker and never adds ledger keys.
It runs one bounded Lake command for IncomingCarry's absent cache outputs.
Any changed accepted source/object/trace or changed protected bytes is fatal.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True

FOUNDATION = "P196.Foundations.LychrelDigitSums"
FORWARD = "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"
INCOMING = "P196.Foundations.IncomingCarry"
TARGET = "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
A_COMMIT = "f46095e3aba623ec68298603cc6c6733c600a839"
B_COMMIT = "5f7ca5743b0879454e566107c80a7f2755373e4e"
ORIGINAL_COMMIT = "92af573a93dc23479019fd189ca711318fb086a1"
KEYS = {
    FOUNDATION: "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    FORWARD: "87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702",
    INCOMING: "f74c90113ace3af8e2008f1f60792860437c9b04360e9df563f691748603b290",
}
SOURCE_BLOBS = {
    FOUNDATION: "8a865176625283648a8a20dd2411ed77670eb0a2",
    FORWARD: "1ca82fbf7a57cf1fe2ce35745ee26b72a8c06d97",
    INCOMING: "a0f718d9bb254a6c075c0a60ee1b4a617b0a64a8",
}
SOURCE_PINS = {
    FOUNDATION: (218799, "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"),
    INCOMING: (10771, "eb64f794e7aaa4aee35069be48cb483331fffff91523945942a082834e49fa1a"),
}
INCOMING_PAIR_PINS = {
    ".olean": (642584, "ad5ab8b90a47e3979698ea02c55645ec9dc164616c9a18b28df4247157a3ff65"),
    ".trace": (1777, "6fd7b46cd3e021085765e3e470b1446ee193fbf39ce2bf27625c86af02c2fe2c"),
}
FOUNDATION_OUTPUT_PINS = [
    (13922984, "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"),
    (19, "685055c8ebd2028fff2c61684866d8d9cf49292e1ccb36a14e591ffa5c003323"),
    (197148, "115a7e1d0aebc045f0851b2442b12c1aa57c85486340a6f461e516e7a02bb758"),
    (19, "206174dbe6c764b73aa5e876a53115820637531e2c410a93af886b23313c1daf"),
    (24198, "9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea"),
    (531975, "a5ad3516b4bb7c824849a4afce160364bfd29167a1bdf29f2ac1d6de9502412e"),
    (20, "e129d282f01f0d4470895071d9dafb329ad1d8576a47c5acc01400e4eba21aa1"),
]
CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
CONTROLS = [
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
    "tools/verify.py", "tools/lean_source.py",
]
LEDGER = "lean/.lake/kernel-replay-ok.json"
A_REPORT = "serotine90-forward-verification.json"
A_ACCEPTANCE = "serotine90-forward-acceptance.json"
ORIGINAL_REPORT = "original/92af-active-verification.json"
ORIGINAL_REPORT_PIN = (
    4009636, "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
)
PROJECT = "Actual196ZeroGapCarryCompletion"
ENDPOINTS = [
    FORWARD + ".source_prefix_output",
    FORWARD + ".source_prefix_zero_gap_iff",
    FORWARD + ".source_prefix_fourth_of_inward_zero",
]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
WALL_SECONDS = 1200
CPU_SECONDS = 1200
ADDRESS_SPACE_BYTES = 8 * 1024 * 1024 * 1024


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


def limit_child():
    resource.setrlimit(resource.RLIMIT_AS, (ADDRESS_SPACE_BYTES, ADDRESS_SPACE_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (CPU_SECONDS, CPU_SECONDS))


def run_support_build(root, log_path, receipt, state):
    command = ["lake", "build", INCOMING]
    entry = {
        "command": command, "cwd": str(root / "lean"),
        "limits": {
            "LEAN_NUM_THREADS": "1", "ELAN_TOOLCHAIN": TOOLCHAIN,
            "address_space_bytes_per_process": ADDRESS_SPACE_BYTES,
            "cpu_seconds_per_process": CPU_SECONDS, "wall_seconds": WALL_SECONDS,
        },
        "log_path": str(log_path), "status": "STARTING",
        "purpose": "Reconstruct five absent Lake cache outputs from unchanged accepted source",
        "new_mathematical_results": 0, "kernel_replay_invocations": 0,
    }
    state["support_reconstruction"] = entry
    state["status"] = "SUPPORT_BUILD_STARTING"
    write_receipt(receipt, state)
    environment = dict(os.environ, LEAN_NUM_THREADS="1", ELAN_TOOLCHAIN=TOOLCHAIN)
    started = time.monotonic()
    process = None
    try:
        with log_path.open("xb") as output:
            process = subprocess.Popen(
                command, cwd=root / "lean", env=environment,
                stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT,
                start_new_session=True, preexec_fn=limit_child,
            )
            entry.update({"pid": process.pid, "status": "RUNNING"})
            state["lake_build_invocations"] = 1
            write_receipt(receipt, state)
            try:
                entry["returncode"] = process.wait(timeout=WALL_SECONDS)
                entry["timed_out"] = False
            except subprocess.TimeoutExpired:
                entry["timed_out"] = True
                os.killpg(process.pid, signal.SIGKILL)
                entry["returncode"] = process.wait()
            except BaseException:
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                raise
    finally:
        entry["elapsed_seconds"] = round(time.monotonic() - started, 3)
        if process is not None and process.poll() is not None:
            entry["returncode"] = process.returncode
        if log_path.is_file():
            raw_log = log_path.read_bytes()
            entry["log_binding"] = record(raw_log)
            log_text = raw_log.decode("utf-8", errors="replace")
            built = re.findall(r"(?:Built|Rebuilt|Compiling)\s+(P196(?:\.\w+)+)", log_text)
            entry["project_modules_reported_built"] = sorted(set(built))
            entry["unexpected_project_modules_reported_built"] = sorted(
                set(built) - {INCOMING})
        write_receipt(receipt, state)
    require(not entry.get("timed_out"), "IncomingCarry support build timed out")
    require(entry.get("returncode") == 0, "IncomingCarry support build failed")
    require(entry.get("unexpected_project_modules_reported_built", []) == [],
            "Support build reported compilation of another project module")
    entry["status"] = "PROCESS_PASSED_AWAITING_EXACT_BYTE_CHECKS"
    write_receipt(receipt, state)


def main():
    require(len(sys.argv) == 4,
            "Usage: restore_marker_inputs.py DONOR_A DONOR_B RECEIPT")
    donor_a_arg, donor_b_arg, receipt = map(Path, sys.argv[1:])
    require(not donor_a_arg.is_symlink() and not donor_b_arg.is_symlink(),
            "Donor directory is a symlink")
    donor_a = donor_a_arg.resolve(strict=True)
    donor_b = donor_b_arg.resolve(strict=True)
    root = Path.cwd().resolve(strict=True)
    require(donor_a.is_dir() and donor_b.is_dir(), "Extracted artifact directories required")
    require(donor_a != donor_b, "Distinct donor directories required")
    receipt = receipt.absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    log_path = receipt.with_name(receipt.stem + ".support-build.log")
    require(not log_path.exists() and not log_path.is_symlink(), "Support log already exists")
    state = {
        "schema": "serotine90-marker-accepted-input-intake-v1",
        "status": "VALIDATING_EXTRACTED_ARTIFACTS",
        "carrier_commit": os.environ.get("GITHUB_SHA"),
        "target_module": TARGET,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "kernel_replay_invocations": 0, "lake_build_invocations": 0,
        "new_mathematical_results": 0,
        "receipt": str(receipt),
        "donor_a": {
            "artifact_id": 17798249281, "run_id": 51662109622,
            "artifact_name": "serotine90-forward-evidence-51662109622-1",
            "source_commit": A_COMMIT, "expected_zip_bytes": 6520866,
            "expected_zip_sha256":
                "cef25b84dda01b02a0ac940892a21ad32e2c853385c1c91a369d9e1048c73150",
        },
        "donor_b": {
            "artifact_id": 17791409213, "run_id": 51645671927,
            "artifact_name": "direct196-b-dependency-closure-51645671927-1",
            "source_commit": B_COMMIT, "expected_zip_bytes": 24217736,
            "expected_zip_sha256":
                "700001ca093e50b65f101d81082a78d9bedc279dae6e02f6613b0f926085f10a",
        },
        "download_integrity_scope":
            "ZIP expectations are provenance; this script validates extracted file bytes. "
            "The workflow must download these exact immutable artifacts.",
    }
    write_receipt(receipt, state)
    try:
        raw_bindings = regular_bytes(donor_a, "artifact-bindings.json")
        bindings = parse_json(raw_bindings, "artifact-bindings.json")
        require(bindings["source_commit"] == A_COMMIT, "Wrong donor A commit")
        require(str(bindings["run_id"]) == "51662109622", "Wrong donor A run")
        require(str(bindings["run_attempt"]) == "1", "Wrong donor A attempt")
        require(bindings["missing"] == [], "Donor A evidence has missing files")
        require(isinstance(bindings["files"], dict), "Invalid donor A file bindings")
        state["donor_a"]["bindings"] = record(raw_bindings)

        a_names = CONTROLS + [LEDGER, A_REPORT, A_ACCEPTANCE, ORIGINAL_REPORT]
        for module in (FOUNDATION, FORWARD):
            a_names += [source_path(module)] + build_paths(module)
        payload = {}
        for name in a_names:
            data = regular_bytes(donor_a, name)
            check_record(data, bindings["files"][name], "Donor A: " + name)
            payload[name] = data
        state["donor_a"]["used_files"] = {
            name: record(data) for name, data in payload.items()}

        for name, wanted in CONTROL_PINS.items():
            require(sha(payload[name]) == wanted, "Protected control pin mismatch: " + name)
        require(payload["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
                "Pinned toolchain file mismatch")
        check_pin(payload[source_path(FOUNDATION)], SOURCE_PINS[FOUNDATION],
                  "Foundation source")
        for name, pin in zip(build_paths(FOUNDATION), FOUNDATION_OUTPUT_PINS):
            check_pin(payload[name], pin, name)
        for module in (FOUNDATION, FORWARD):
            require(git_blob(payload[source_path(module)]) == SOURCE_BLOBS[module],
                    "Accepted source Git blob mismatch: " + module)
            key = replay_key(
                payload[object_stem(module) + ".olean"],
                payload[object_stem(module) + ".trace"])
            require(key == KEYS[module], "Accepted actual pair mismatch: " + module)

        current = parse_json(payload[A_REPORT], A_REPORT)
        validate_report(current, A_COMMIT)
        require(current["mode"] == "changed", "Donor A gate mode mismatch")
        require(current["base"] == "84ba139d9a826cced3ce3b255a2abb0a1a701e70",
                "Donor A gate base mismatch")
        require(current["requested_build_modules"] == [FORWARD],
                "Donor A selected module mismatch")
        require(current["requested_audit_projects"] == [PROJECT],
                "Donor A audit project mismatch")
        require(current["phases"]["build"]["selected_module_count"] == 1,
                "Donor A build scope mismatch")
        replay = current["phases"]["kernel_replay"]
        require(replay["module_count"] == 1 and replay["requested_replay_count"] == 1
                and replay["accepted_unchanged_count"] == 0,
                "Donor A was not one fresh same-object replay")
        require(replay["accepted_module_keys"] == {FORWARD: KEYS[FORWARD]},
                "Donor A actual accepted key mismatch")
        require(current["phases"]["axioms"]["endpoint_entries_checked"] == 3,
                "Donor A endpoint count mismatch")
        audit = current["endpoint_audits"][PROJECT]
        require(audit["requested"] == ENDPOINTS, "Donor A endpoint list mismatch")
        require(set(audit["observed_axioms"]) == set(ENDPOINTS),
                "Donor A endpoint audit coverage mismatch")
        for endpoint in ENDPOINTS:
            require(set(audit["observed_axioms"][endpoint]) <= AXIOMS,
                    "Unapproved endpoint axiom: " + endpoint)
        for module in (FOUNDATION, FORWARD):
            require(current["source_modules_sha256"][module]
                    == sha(payload[source_path(module)]),
                    "Donor A report source mismatch: " + module)

        acceptance = parse_json(payload[A_ACCEPTANCE], A_ACCEPTANCE)
        require(acceptance["source_commit"] == A_COMMIT
                and acceptance["status"] == "EXACT_NEW_MODULE_ACCEPTED",
                "Donor A acceptance receipt mismatch")
        require(acceptance["fresh_module"] == FORWARD
                and acceptance["fresh_replay_key"] == KEYS[FORWARD],
                "Donor A acceptance receipt key mismatch")
        require(acceptance["audited_endpoints"] == ENDPOINTS,
                "Donor A acceptance endpoint mismatch")
        require(acceptance["unexpected_dependency_build_log_lines"] == [],
                "Donor A receipt reports dependency compilation")
        for name in [source_path(FOUNDATION)] + build_paths(FOUNDATION):
            check_record(payload[name], acceptance["dependency_files_unchanged"][name],
                         "Donor A unchanged Foundation evidence: " + name)

        raw_original = payload[ORIGINAL_REPORT]
        check_pin(raw_original, ORIGINAL_REPORT_PIN, "Original full 92af report")
        original = parse_json(raw_original, ORIGINAL_REPORT)
        validate_report(original, ORIGINAL_COMMIT)
        require(original["mode"] == "full" and original["base"] is None,
                "Original report is not the full 92af gate")
        original_replay = original["phases"]["kernel_replay"]
        require(original["phases"]["build"]["selected_module_count"] == 6784
                and original_replay["module_count"] == 6784
                and original_replay["accepted_unchanged_count"] == 6321
                and original_replay["requested_replay_count"] == 463,
                "Original report verification scope mismatch")
        require(original["phases"]["axioms"]["endpoint_entries_checked"] == 12031,
                "Original report endpoint scope mismatch")
        for module in (FOUNDATION, INCOMING):
            require(original_replay["accepted_module_keys"][module] == KEYS[module],
                    "Original acceptance key mismatch: " + module)
            require(original["source_modules_sha256"][module] == SOURCE_PINS[module][1],
                    "Original accepted source mismatch: " + module)
        state["original_acceptance"] = {
            "source_commit": ORIGINAL_COMMIT, "report": record(raw_original),
            "accepted_module_keys": {m: KEYS[m] for m in (FOUNDATION, INCOMING)},
            "status": "EXACT_ORIGINAL_FULL_REPORT_READ_AND_ACCEPTANCE_MATCHED",
        }

        raw_manifest = regular_bytes(donor_b, "manifest.json")
        manifest = parse_json(raw_manifest, "Gate5 manifest")
        require(manifest["schema"] == 1 and manifest["project"] == "Direct196FullBContinuation",
                "Donor B package schema/project mismatch")
        require(manifest["source_commit"] == B_COMMIT
                and manifest["github_sha"] == B_COMMIT, "Wrong donor B commit")
        require(str(manifest["run_id"]) == "51645671927"
                and str(manifest["run_attempt"]) == "1", "Wrong donor B run/attempt")
        require(manifest["toolchain"] == TOOLCHAIN
                and manifest["toolchain_file_sha256"] == CONTROL_PINS["lean/lean-toolchain"],
                "Donor B toolchain binding mismatch")
        require(manifest["gate_status"] == "passed"
                and manifest["reported_gate_status"] == "passed"
                and manifest["report_source_commit"] == B_COMMIT
                and manifest["report_matches_checkout"] is True
                and manifest["report_matches_toolchain"] is True,
                "Donor B current report provenance mismatch")
        require(manifest["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"]
                and manifest["source_parser_sha256"] == CONTROL_PINS["tools/lean_source.py"],
                "Donor B canonical controls mismatch")
        b_report_raw = regular_bytes(donor_b, "verification.json")
        require(sha(b_report_raw) == manifest["report_sha256"], "Donor B report hash mismatch")
        b_report = parse_json(b_report_raw, "Gate5 verification report")
        validate_report(b_report, B_COMMIT)
        b_toolchain = regular_bytes(donor_b, "lean/lean-toolchain")
        require(b_toolchain == payload["lean/lean-toolchain"], "Donor toolchains differ")
        rows = [row for row in manifest["modules"] if row["module"] == INCOMING]
        require(len(rows) == 1, "IncomingCarry manifest row is missing or duplicate")
        row = rows[0]
        require(row["imports"] == [FOUNDATION], "IncomingCarry closure mismatch")
        require(row["source_sha256"] == SOURCE_PINS[INCOMING][1]
                and row["olean_sha256"] == INCOMING_PAIR_PINS[".olean"][1],
                "IncomingCarry manifest source/object mismatch")
        require(row["object_status"] == "present"
                and row["computed_kernel_key"] == KEYS[INCOMING],
                "IncomingCarry manifest actual pair mismatch")
        require(row["source_matches_report"] is True, "IncomingCarry source/report mismatch")
        require(row.get("reported_kernel_key") in (None, KEYS[INCOMING]),
                "Conflicting donor B reported IncomingCarry key")
        b_source_name = source_path(INCOMING)
        b_names = [b_source_name, b_source_name[:-5] + ".olean",
                   b_source_name[:-5] + ".trace"]
        file_rows = row["files"]
        require(len(file_rows) == 3 and {f["path"] for f in file_rows} == set(b_names),
                "IncomingCarry original export must contain exactly source/object/trace")
        b_bindings = {f["path"]: f for f in file_rows}
        b_payload = {}
        for name in b_names:
            data = regular_bytes(donor_b, name)
            check_record(data, b_bindings[name], "Donor B: " + name)
            b_payload[name] = data
        b_source = b_payload[b_source_name]
        check_pin(b_source, SOURCE_PINS[INCOMING], "IncomingCarry source")
        require(git_blob(b_source) == SOURCE_BLOBS[INCOMING],
                "IncomingCarry source Git blob mismatch")
        require(b_report["source_modules_sha256"][INCOMING] == sha(b_source),
                "Gate5 report binds different IncomingCarry source")
        incoming_pair = {}
        for suffix, pin in INCOMING_PAIR_PINS.items():
            data = b_payload[b_source_name[:-5] + suffix]
            check_pin(data, pin, "IncomingCarry" + suffix)
            incoming_pair[object_stem(INCOMING) + suffix] = data
        require(replay_key(
            incoming_pair[object_stem(INCOMING) + ".olean"],
            incoming_pair[object_stem(INCOMING) + ".trace"]) == KEYS[INCOMING],
            "IncomingCarry exported pair differs from original accepted replay key")
        state["donor_b"]["manifest"] = record(raw_manifest)
        state["donor_b"]["used_files"] = {
            "verification.json": record(b_report_raw),
            "lean/lean-toolchain": record(b_toolchain),
            **{name: record(data) for name, data in b_payload.items()},
        }
        state["donor_b"]["incoming_manifest_acceptance_status"] = {
            "selected_by_report": row["selected_by_report"],
            "verification_status": row["verification_status"],
            "fresh_replay_status": row["fresh_replay_status"],
            "acceptance_authority": "Original full 92af report, not inferred from Gate5 packaging",
        }

        # The checkout sources and protected controls are read, never overwritten.
        protected = {name: payload[name] for name in CONTROLS}
        protected.update({source_path(m): payload[source_path(m)]
                          for m in (FOUNDATION, FORWARD)})
        protected[b_source_name] = b_source
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Checkout differs from accepted input: " + name)
        parser_spec = importlib.util.spec_from_file_location(
            "serotine90_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
        require(parser_spec is not None and parser_spec.loader is not None,
                "Pinned source parser cannot be loaded")
        parser = importlib.util.module_from_spec(parser_spec)
        parser_spec.loader.exec_module(parser)
        require(parser.imports(b_source.decode()) == [FOUNDATION],
                "Actual IncomingCarry source import mismatch")
        require(parser.imports(payload[source_path(FORWARD)].decode()) == [FOUNDATION],
                "Actual Forward source import mismatch")
        target_source_name = source_path(TARGET)
        target_source = regular_bytes(root, target_source_name)
        target_imports = parser.imports(target_source.decode())
        require(len(target_imports) == 2 and set(target_imports) == {FORWARD, INCOMING},
                "Marker must import exactly accepted Forward and IncomingCarry")
        protected[target_source_name] = target_source

        ledger = parse_json(payload[LEDGER], "Original donor A ledger")
        require(ledger.get(FORWARD) == KEYS[FORWARD], "Donor A ledger lacks actual Forward key")
        for module in (FOUNDATION, INCOMING):
            if module in ledger:
                require(ledger[module] == KEYS[module], "Conflicting donor ledger key: " + module)
        require(TARGET not in ledger, "Target already appears in donor ledger")
        target_outputs = build_paths(TARGET)
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Target output already exists: " + name)
        a_build_names = build_paths(FOUNDATION) + build_paths(FORWARD)
        install = {name: payload[name] for name in a_build_names + [LEDGER]}
        install.update(incoming_pair)
        missing_support_outputs = [name for name in build_paths(INCOMING)
                                   if name not in incoming_pair]
        require(len(missing_support_outputs) == 5, "Unexpected support output plan")
        for name in missing_support_outputs:
            require(not safe_path(root, name).exists(),
                    "Unbound IncomingCarry sidecar already exists: " + name)
        for name, data in install.items():
            dest = safe_path(root, name)
            if dest.exists():
                require(dest.is_file() and dest.read_bytes() == data,
                        "Conflicting preexisting destination: " + name)
        state["protected_checkout_files"] = {
            name: record(data) for name, data in protected.items()}
        state["installed_original_files"] = {
            name: record(data) for name, data in install.items()}
        state["missing_support_outputs_before_build"] = missing_support_outputs
        state["accepted_module_keys"] = dict(KEYS)
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)

        for name, data in install.items():
            install_exact(root, name, data)
        state["status"] = "EXACT_ORIGINAL_INPUTS_INSTALLED"
        write_receipt(receipt, state)

        # Only this accepted dependency has missing Lake outputs. No marker build
        # or old kernel replay is performed by this intake script.
        run_support_build(root, log_path, receipt, state)

        for name, data in protected.items():
            require(regular_bytes(root, name) == data,
                    "Support reconstruction changed protected checkout bytes: " + name)
        for name, data in install.items():
            require(regular_bytes(root, name) == data,
                    "Support reconstruction changed original accepted bytes: " + name)
        rebuilt_outputs = {
            name: regular_bytes(root, name) for name in build_paths(INCOMING)}
        require(replay_key(
            rebuilt_outputs[object_stem(INCOMING) + ".olean"],
            rebuilt_outputs[object_stem(INCOMING) + ".trace"]) == KEYS[INCOMING],
            "Reconstructed IncomingCarry pair lost original acceptance key")
        require(regular_bytes(root, LEDGER) == payload[LEDGER],
                "Original donor ledger changed")
        after_ledger = parse_json(regular_bytes(root, LEDGER), "Preserved donor ledger")
        require(TARGET not in after_ledger, "Unexpected target acceptance after support build")
        for name in target_outputs:
            require(not safe_path(root, name).exists(), "Support build created a marker output: " + name)
        state["support_reconstruction"]["status"] = "PASSED_WITH_EXACT_ORIGINAL_SOURCE_OBJECT_TRACE"
        state["support_reconstruction"]["actual_generated_output_bindings"] = {
            name: record(rebuilt_outputs[name]) for name in missing_support_outputs}
        state["incoming_all_seven_build_files"] = {
            name: record(data) for name, data in rebuilt_outputs.items()}
        state["unchanged_foundation_and_forward_build_files"] = {
            name: record(payload[name]) for name in a_build_names}
        state["unchanged_original_ledger"] = record(payload[LEDGER])
        state["target_outputs_absent"] = target_outputs
        state["status"] = "EXACT_ACCEPTED_MARKER_IMPORTS_READY"
        write_receipt(receipt, state)
        print(json.dumps({
            "status": state["status"], "receipt": str(receipt),
            "support_log": str(log_path), "accepted_module_keys": KEYS,
            "lake_build_invocations": state["lake_build_invocations"],
            "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


if __name__ == "__main__":
    main()
