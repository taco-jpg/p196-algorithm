#!/usr/bin/env python3
"""Prepare one reviewed universal center target with six copied accepted imports; no native proof process."""
from __future__ import annotations
import argparse
import base64
import hashlib
import io
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile

sys.dont_write_bytecode = True

ROOT = "research/checkpoints/serotine91-after-four-universal-second-center-core-verification-20261224"
BRANCH = "research/serotine91-after-four-universal-second-center-core-verify-20261224"
MODULES = ["P196.Direct196Nongrowth.ElevenSixFourteenAfterFourUniversalSecondCenterCore"]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FETCHED = set()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def file_bytes(path):
    require(path.is_file() and not path.is_symlink(), "Required regular file absent: " + str(path))
    return path.read_bytes()

def safe_path(value):
    p = PurePosixPath(value)
    require(p.parts and not p.is_absolute() and all(x not in {".", ".."} for x in p.parts)
            and p.as_posix() == value and "\\" not in value, "Unsafe repository path")
    return p

def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(obj, indent=2) + "\n")
    temp.replace(path)

def git_file(repo, commit, path):
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Exact commit required")
    safe_path(path)
    if commit not in FETCHED:
        check = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"], cwd=repo,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if check.returncode != 0:
            subprocess.run(["git", "fetch", "--filter=blob:none", "--no-tags", "--depth=1", "origin", commit],
                           cwd=repo, check=True, stdout=subprocess.DEVNULL)
        FETCHED.add(commit)
    return subprocess.run(["git", "show", commit + ":" + path], cwd=repo,
                          check=True, stdout=subprocess.PIPE).stdout

def restore_original73(repo, spec, output):
    raw = git_file(repo, spec["commit"], spec["directory"] + "/manifest.json")
    require(digest(raw) == spec["manifest_sha256"], "Original73 manifest differs")
    manifest = json.loads(raw)
    parts = []
    for row in manifest["parts"]:
        safe_path(row["path"])
        body = git_file(repo, spec["commit"], spec["directory"] + "/" + row["path"])
        require(len(body) == row["bytes"] and digest(body) == row["sha256"], "Original73 part differs")
        parts.append(base64.b64decode(body, validate=True))
    packed = b"".join(parts)
    require(len(packed) == spec["archive_bytes"] == manifest["archive_bytes"]
            and digest(packed) == spec["archive_sha256"] == manifest["archive_sha256"],
            "Original73 archive differs")
    output.mkdir()
    seen = set()
    total = 0
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as archive:
        for member in archive:
            path = safe_path(member.name)
            require(member.isfile() and member.name not in seen, "Original73 member type/duplicate")
            seen.add(member.name)
            total += member.size
            require(total < 64 * 1024**2, "Original73 uncompressed bound")
            body = archive.extractfile(member).read()
            require(len(body) == member.size, "Original73 member size differs")
            target = output / path
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as handle:
                handle.write(body)
    original = json.loads(file_bytes(output / "control.json"))
    require(digest(file_bytes(output / "control.json")) == manifest["control_sha256"],
            "Original73 control differs")
    actual = {f.relative_to(output).as_posix() for f in output.rglob("*") if f.is_file()}
    require(actual == set(original["files"]) | {"control.json"}, "Original73 member set differs")
    for name, pin in original["files"].items():
        body = file_bytes(output / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"], "Original73 file differs")
    return original









def descriptor(repo, pin):
    require(set(pin) == {"commit", "path", "encoding", "bytes", "sha256"},
            "Exact repository-file descriptor required")
    body = git_file(repo, pin["commit"], pin["path"])
    require(pin["encoding"] in {"raw", "base64"}, "Unsupported import encoding")
    if pin["encoding"] == "base64":
        body = base64.b64decode(body, validate=True)
    require(len(body) == pin["bytes"] and digest(body) == pin["sha256"], "Import transport differs")
    return body


def restore_nine_tail_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted Q1127161716NineTailStep with its complete original one-import context."""
    pins = spec["nine_tail_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.Q1127161716NineTailStep"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original nine_tail parent acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_seventh_nine_tail_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 1,
                "Exactly one previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 1
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original nine_tail parent dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/q16-batch-nine_tail-acceptance" / name.split(".")[-1]
        provenance.mkdir(parents=True)
        publication = None

        def copy_selected(relative, file_pin):
            require(file_pin["commit"] == pin["carrier_commit"]
                    and file_pin["encoding"] == "raw"
                    and file_pin["path"].startswith(pin["publication_root"] + "/"),
                    "Selected acceptance carrier/path differs")
            raw = descriptor(repo, file_pin)
            if publication is not None:
                original_path = file_pin["path"][len(pin["publication_root"]) + 1:]
                require(publication["files"][original_path] ==
                        {"bytes": len(raw), "sha256": digest(raw)},
                        "Selected file is not bound by its actual publication")
            dest = provenance / safe_path(relative)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            return raw

        pub_raw = copy_selected("publication-manifest.json", pin["files"]["publication-manifest.json"])
        publication = json.loads(pub_raw)
        require(publication["status"] ==
                "ONE_MODULE_ONE_ENDPOINT_PASS"
                and publication["source_commit"] == pin["source_commit"]
                and str(publication["workflow_run"]) == pin["workflow_run"]
                and publication["validation_errors"] == [],
                "Selected actual publication identity or validation differs")
        entries = [entry for entry in publication["accepted_modules"] if entry["module"] == name]
        require(len(entries) == 1, "A genuine selected accepted-module entry is required")
        entry = entries[0]
        control_raw = copy_selected("control.json", pin["files"]["control.json"])
        old_control = json.loads(control_raw)
        runtime_raw = copy_selected("runtime-receipt.json", pin["files"]["runtime-receipt.json"])
        runtime = json.loads(runtime_raw)
        require(old_control["schema"] == pin["expected_control_schema"]
                and old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and old_control["dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies}
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] == [name]
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected complete original import/runtime/target-order identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        old_row = old_control["modules"][original_index]
        expected_imports = ["P196.Foundations.LychrelDigitSums"]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
        require(old_row["endpoints"] == pin["expected_endpoints"]
                and old_row["type_examples"] == pin["expected_type_examples"]
                and old_row["audit_header"] == pin["expected_audit_header"]
                and old_row["original_source_commit"] == pin["original_source_commit"]
                and old_row["source_sha256"] == pin["expected_source_sha256"]
                and old_row["audit_sha256"] == pin["expected_audit_sha256"],
                "Exact original incoming mathematical source and intended types differ")
        raws = {rel: copy_selected(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["module_files"].items()}
        result = json.loads(raws["result.json"])
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["source_commit"] == pin["source_commit"]
                and str(result["workflow_run"]) == pin["workflow_run"]
                and result["control_sha256"] == digest(control_raw)
                and result["driver_sha256"] ==
                    publication["files"]["frozen-input/" + pin["driver_filename"]]["sha256"]
                and result["driver_sha256"] == old_control["files"][pin["driver_filename"]]["sha256"]
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == 1
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Selected actual endpoints, intended types or three-stage acceptance differs")
        require(json.loads(raws["evidence/control.json"]) == old_row,
                "Selected original per-module control differs")
        audit = old_row["audit_header"] + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"] == old_row["audit_sha256"]
                and len(raws["ImportedAudit.lean"]) == old_row["audit_bytes"],
                "Selected original imported full-type audit differs")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == pin["publication_root"] +
                    "/actual-files/" + name.replace(".", "/") + suffix,
                    "Selected actual source/object path differs")
            raw = copy_selected("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Selected actual material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"]
                and len(material[".olean"]) == result["object_bytes"],
                "Selected actual source/object size differs")
        reuse = json.loads(raws["evidence/dependency-reuse.json"])
        expected_prior = []
        require(reuse["original_dependencies"] == old_control["dependencies"]
                and reuse["accepted_prior_targets"] == expected_prior
                and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Selected original imports or prior targets differ")
        require(len(result["records"]) == 3, "Three original native records required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            work = Path(record["cwd"])
            source = work / (name.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit_path = work.parent / pin["folder"] / "ImportedAudit.lean"
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                        [checker, "-v", name],
                        [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == result["audit_sha256"]
                    and record["dependency_reuse_sha256"] == digest(raws["evidence/dependency-reuse.json"])
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Selected original strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Selected original replay/audit used a different object")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Selected original imported axiom audit differs")
        restored[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")
    return restored

def restore_mirrored_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted Q1127161716MirroredNineTailStep with its complete original one-import context."""
    pins = spec["mirrored_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original mirrored parent acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_seventh_mirrored_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 1,
                "Exactly one previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 1
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original mirrored parent dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/q16-batch-mirrored-acceptance" / name.split(".")[-1]
        provenance.mkdir(parents=True)
        publication = None

        def copy_selected(relative, file_pin):
            require(file_pin["commit"] == pin["carrier_commit"]
                    and file_pin["encoding"] == "raw"
                    and file_pin["path"].startswith(pin["publication_root"] + "/"),
                    "Selected acceptance carrier/path differs")
            raw = descriptor(repo, file_pin)
            if publication is not None:
                original_path = file_pin["path"][len(pin["publication_root"]) + 1:]
                require(publication["files"][original_path] ==
                        {"bytes": len(raw), "sha256": digest(raw)},
                        "Selected file is not bound by its actual publication")
            dest = provenance / safe_path(relative)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            return raw

        pub_raw = copy_selected("publication-manifest.json", pin["files"]["publication-manifest.json"])
        publication = json.loads(pub_raw)
        require(publication["status"] ==
                "ONE_MODULE_TWO_ENDPOINTS_PASS"
                and publication["source_commit"] == pin["source_commit"]
                and str(publication["workflow_run"]) == pin["workflow_run"]
                and publication["validation_errors"] == [],
                "Selected actual publication identity or validation differs")
        entries = [entry for entry in publication["accepted_modules"] if entry["module"] == name]
        require(len(entries) == 1, "A genuine selected accepted-module entry is required")
        entry = entries[0]
        control_raw = copy_selected("control.json", pin["files"]["control.json"])
        old_control = json.loads(control_raw)
        runtime_raw = copy_selected("runtime-receipt.json", pin["files"]["runtime-receipt.json"])
        runtime = json.loads(runtime_raw)
        require(old_control["schema"] == pin["expected_control_schema"]
                and old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and old_control["dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies}
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] == [name]
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected complete original import/runtime/target-order identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        old_row = old_control["modules"][original_index]
        expected_imports = ["P196.Foundations.LychrelDigitSums"]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
        require(old_row["endpoints"] == pin["expected_endpoints"]
                and old_row["type_examples"] == pin["expected_type_examples"]
                and old_row["audit_header"] == pin["expected_audit_header"]
                and old_row["original_source_commit"] == pin["original_source_commit"]
                and old_row["source_sha256"] == pin["expected_source_sha256"]
                and old_row["audit_sha256"] == pin["expected_audit_sha256"],
                "Exact original incoming mathematical source and intended types differ")
        raws = {rel: copy_selected(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["module_files"].items()}
        result = json.loads(raws["result.json"])
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["source_commit"] == pin["source_commit"]
                and str(result["workflow_run"]) == pin["workflow_run"]
                and result["control_sha256"] == digest(control_raw)
                and result["driver_sha256"] ==
                    publication["files"]["frozen-input/" + pin["driver_filename"]]["sha256"]
                and result["driver_sha256"] == old_control["files"][pin["driver_filename"]]["sha256"]
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == 2
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Selected actual endpoints, intended types or three-stage acceptance differs")
        require(json.loads(raws["evidence/control.json"]) == old_row,
                "Selected original per-module control differs")
        audit = old_row["audit_header"] + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"] == old_row["audit_sha256"]
                and len(raws["ImportedAudit.lean"]) == old_row["audit_bytes"],
                "Selected original imported full-type audit differs")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == pin["publication_root"] +
                    "/actual-files/" + name.replace(".", "/") + suffix,
                    "Selected actual source/object path differs")
            raw = copy_selected("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Selected actual material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"]
                and len(material[".olean"]) == result["object_bytes"],
                "Selected actual source/object size differs")
        reuse = json.loads(raws["evidence/dependency-reuse.json"])
        expected_prior = []
        require(reuse["original_dependencies"] == old_control["dependencies"]
                and reuse["accepted_prior_targets"] == expected_prior
                and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Selected original imports or prior targets differ")
        require(len(result["records"]) == 3, "Three original native records required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            work = Path(record["cwd"])
            source = work / (name.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit_path = work.parent / pin["folder"] / "ImportedAudit.lean"
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                        [checker, "-v", name],
                        [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == result["audit_sha256"]
                    and record["dependency_reuse_sha256"] == digest(raws["evidence/dependency-reuse.json"])
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Selected original strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Selected original replay/audit used a different object")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Selected original imported axiom audit differs")
        restored[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")
    return restored


def restore_center_batch_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy the original two-center batch with all three old imports and its exact accepted prefix."""
    pins = spec["center_batch_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.Q1127161716MirroredExitCenter", "P196.Direct196Nongrowth.Q1127161716NineExitCenter"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_BATCH_ACCEPTANCE"
                    and pin["required_restoration_mode"] == "ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original ordered center-batch acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_universal_center_batch_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    accepted_prefix = []
    shared_origin = None
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = selected_index
        require(pin["original_batch_index"] == original_index,
                "Exact original center batch index required")
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 3,
                "Exactly three previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 3
                and pin["expected_original_dependency_count"] == 3
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original three-import center context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/universal-original-center-batch-acceptance" / name.split(".")[-1]
        provenance.mkdir(parents=True)
        publication = None

        def copy_selected(relative, file_pin):
            require(file_pin["commit"] == pin["carrier_commit"]
                    and file_pin["encoding"] == "raw"
                    and file_pin["path"].startswith(pin["publication_root"] + "/"),
                    "Selected acceptance carrier/path differs")
            raw = descriptor(repo, file_pin)
            if publication is not None:
                original_path = file_pin["path"][len(pin["publication_root"]) + 1:]
                require(publication["files"][original_path] ==
                        {"bytes": len(raw), "sha256": digest(raw)},
                        "Selected file is not bound by its actual publication")
            dest = provenance / safe_path(relative)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            return raw

        pub_raw = copy_selected("publication-manifest.json", pin["files"]["publication-manifest.json"])
        publication = json.loads(pub_raw)
        require(publication["status"] ==
                "TWO_MODULES_TWO_ENDPOINTS_PASS"
                and publication["source_commit"] == pin["source_commit"]
                and str(publication["workflow_run"]) == pin["workflow_run"]
                and publication["validation_errors"] == []
                and [x["module"] for x in publication["accepted_modules"]] == expected_modules,
                "Selected actual publication identity or validation differs")
        entries = [entry for entry in publication["accepted_modules"] if entry["module"] == name]
        require(len(entries) == 1, "A genuine selected accepted-module entry is required")
        entry = entries[0]
        control_raw = copy_selected("control.json", pin["files"]["control.json"])
        old_control = json.loads(control_raw)
        runtime_raw = copy_selected("runtime-receipt.json", pin["files"]["runtime-receipt.json"])
        runtime = json.loads(runtime_raw)
        require(old_control["schema"] == pin["expected_control_schema"]
                and old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and old_control["dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies}
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] == expected_modules
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected complete original import/runtime/target-order identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        root_raw = copy_selected("root-result.json", pin["original_root_result"])
        root_result = json.loads(root_raw)
        require(root_result["status"] == "TWO_MODULES_TWO_ENDPOINTS_PASS"
                and root_result["source_commit"] == pin["source_commit"]
                and str(root_result["workflow_run"]) == pin["workflow_run"]
                and [x["module"] for x in root_result["accepted_modules"]] == expected_modules
                and root_result["native_processes"] == 6
                and root_result["dependency_compilations"] == root_result["dependency_replays"] == 0,
                "Complete original two-center outcome differs")
        origin = (pin["carrier_commit"], pin["publication_root"], pin["source_commit"],
                  pin["workflow_run"], digest(pub_raw), digest(control_raw),
                  digest(runtime_raw), digest(root_raw))
        if shared_origin is None:
            shared_origin = origin
        require(origin == shared_origin, "The two selected originals must share one actual batch")
        old_row = old_control["modules"][original_index]
        expected_imports = [["P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep"], ["P196.Direct196Nongrowth.Q1127161716NineTailStep"]][original_index]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
        require(old_row["endpoints"] == pin["expected_endpoints"]
                and old_row["type_examples"] == pin["expected_type_examples"]
                and old_row["audit_header"] == pin["expected_audit_header"]
                and old_row["original_source_commit"] == pin["original_source_commit"]
                and old_row["source_sha256"] == pin["expected_source_sha256"]
                and old_row["audit_sha256"] == pin["expected_audit_sha256"],
                "Exact original incoming mathematical source and intended types differ")
        raws = {rel: copy_selected(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["module_files"].items()}
        result = json.loads(raws["result.json"])
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["source_commit"] == pin["source_commit"]
                and str(result["workflow_run"]) == pin["workflow_run"]
                and result["control_sha256"] == digest(control_raw)
                and result["driver_sha256"] ==
                    publication["files"]["frozen-input/" + pin["driver_filename"]]["sha256"]
                and result["driver_sha256"] == old_control["files"][pin["driver_filename"]]["sha256"]
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == 1
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Selected actual endpoints, intended types or three-stage acceptance differs")
        require(json.loads(raws["evidence/control.json"]) == old_row,
                "Selected original per-module control differs")
        audit = old_row["audit_header"] + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"] == old_row["audit_sha256"]
                and len(raws["ImportedAudit.lean"]) == old_row["audit_bytes"],
                "Selected original imported full-type audit differs")
        root_entry = dict(result)
        root_entry["result_path"] = pin["folder"] + "/result.json"
        root_entry["result_sha256"] = digest(raws["result.json"])
        require(root_result["accepted_modules"][original_index] == root_entry,
                "Complete original root result must bind this exact accepted target")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == pin["publication_root"] +
                    "/actual-files/" + name.replace(".", "/") + suffix,
                    "Selected actual source/object path differs")
            raw = copy_selected("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Selected actual material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"]
                and len(material[".olean"]) == result["object_bytes"],
                "Selected actual source/object size differs")
        reuse = json.loads(raws["evidence/dependency-reuse.json"])
        expected_prior = list(accepted_prefix)
        require(len(expected_prior) == original_index
                and pin["expected_prior_targets"] == expected_prior
                and pin["prior_target_module_indices"] == list(range(original_index)),
                "Exact ordered accepted original prefix differs")
        require(reuse["original_dependencies"] == old_control["dependencies"]
                and reuse["accepted_prior_targets"] == expected_prior
                and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Selected original imports or prior targets differ")
        require(len(result["records"]) == 3, "Three original native records required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            work = Path(record["cwd"])
            source = work / (name.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit_path = work.parent / pin["folder"] / "ImportedAudit.lean"
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                        [checker, "-v", name],
                        [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == result["audit_sha256"]
                    and record["dependency_reuse_sha256"] == digest(raws["evidence/dependency-reuse.json"])
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Selected original strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Selected original replay/audit used a different object")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Selected original imported axiom audit differs")
        restored[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
        accepted_prefix.append({
            "module": name, "source_sha256": result["source_sha256"],
            "object_sha256": result["object_sha256"],
            "result_sha256": digest(raws["result.json"]),
        })
    require(len(restored) == len(accepted_prefix) == 2,
            "Both original center indices must be preserved")
    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")
    return restored


def restore_phase5_core_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenSixFourteenAfterFourPhaseFiveCCenterCore with its complete original one-import context."""
    pins = spec["phase5_core_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenSixFourteenAfterFourPhaseFiveCCenterCore"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original phase5_core parent acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_seventh_phase5_core_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 1,
                "Exactly one previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 1
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original phase5_core parent dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/q16-batch-phase5_core-acceptance" / name.split(".")[-1]
        provenance.mkdir(parents=True)
        publication = None

        def copy_selected(relative, file_pin):
            require(file_pin["commit"] == pin["carrier_commit"]
                    and file_pin["encoding"] == "raw"
                    and file_pin["path"].startswith(pin["publication_root"] + "/"),
                    "Selected acceptance carrier/path differs")
            raw = descriptor(repo, file_pin)
            if publication is not None:
                original_path = file_pin["path"][len(pin["publication_root"]) + 1:]
                require(publication["files"][original_path] ==
                        {"bytes": len(raw), "sha256": digest(raw)},
                        "Selected file is not bound by its actual publication")
            dest = provenance / safe_path(relative)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            return raw

        pub_raw = copy_selected("publication-manifest.json", pin["files"]["publication-manifest.json"])
        publication = json.loads(pub_raw)
        require(publication["status"] ==
                "ONE_MODULE_ONE_ENDPOINT_PASS"
                and publication["source_commit"] == pin["source_commit"]
                and str(publication["workflow_run"]) == pin["workflow_run"]
                and publication["validation_errors"] == [],
                "Selected actual publication identity or validation differs")
        entries = [entry for entry in publication["accepted_modules"] if entry["module"] == name]
        require(len(entries) == 1, "A genuine selected accepted-module entry is required")
        entry = entries[0]
        control_raw = copy_selected("control.json", pin["files"]["control.json"])
        old_control = json.loads(control_raw)
        runtime_raw = copy_selected("runtime-receipt.json", pin["files"]["runtime-receipt.json"])
        runtime = json.loads(runtime_raw)
        require(old_control["schema"] == pin["expected_control_schema"]
                and old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and old_control["dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies}
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] == [name]
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected complete original import/runtime/target-order identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        old_row = old_control["modules"][original_index]
        expected_imports = ["P196.Foundations.LychrelDigitSums"]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
        require(old_row["endpoints"] == pin["expected_endpoints"]
                and old_row["type_examples"] == pin["expected_type_examples"]
                and old_row["audit_header"] == pin["expected_audit_header"]
                and old_row["original_source_commit"] == pin["original_source_commit"]
                and old_row["source_sha256"] == pin["expected_source_sha256"]
                and old_row["audit_sha256"] == pin["expected_audit_sha256"],
                "Exact original incoming mathematical source and intended types differ")
        raws = {rel: copy_selected(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["module_files"].items()}
        result = json.loads(raws["result.json"])
        require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["source_commit"] == pin["source_commit"]
                and str(result["workflow_run"]) == pin["workflow_run"]
                and result["control_sha256"] == digest(control_raw)
                and result["driver_sha256"] ==
                    publication["files"]["frozen-input/" + pin["driver_filename"]]["sha256"]
                and result["driver_sha256"] == old_control["files"][pin["driver_filename"]]["sha256"]
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == 1
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == 3
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Selected actual endpoints, intended types or three-stage acceptance differs")
        require(json.loads(raws["evidence/control.json"]) == old_row,
                "Selected original per-module control differs")
        audit = old_row["audit_header"] + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"] == old_row["audit_sha256"]
                and len(raws["ImportedAudit.lean"]) == old_row["audit_bytes"],
                "Selected original imported full-type audit differs")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == pin["publication_root"] +
                    "/actual-files/" + name.replace(".", "/") + suffix,
                    "Selected actual source/object path differs")
            raw = copy_selected("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Selected actual material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"]
                and len(material[".olean"]) == result["object_bytes"],
                "Selected actual source/object size differs")
        reuse = json.loads(raws["evidence/dependency-reuse.json"])
        expected_prior = []
        require(reuse["original_dependencies"] == old_control["dependencies"]
                and reuse["accepted_prior_targets"] == expected_prior
                and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Selected original imports or prior targets differ")
        require(len(result["records"]) == 3, "Three original native records required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            work = Path(record["cwd"])
            source = work / (name.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit_path = work.parent / pin["folder"] / "ImportedAudit.lean"
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                        [checker, "-v", name],
                        [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == result["audit_sha256"]
                    and record["dependency_reuse_sha256"] == digest(raws["evidence/dependency-reuse.json"])
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Selected original strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Selected original replay/audit used a different object")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Selected original imported axiom audit differs")
        restored[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")
    return restored


def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-after-four-universal-second-center-core-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["branch"] == BRANCH and [r["module"] for r in spec["modules"]] == MODULES,
            "Wrong one-module universal center scope")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 1, "One endpoint required")
    require([len(r["endpoints"]) for r in spec["modules"]] == [1],
            "Original per-module endpoint counts differ")
    require("PENDING" not in repr(spec), "Frozen source, full-type audit and independent review are required")
    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("40ed822353ec21ba7cc742290e7902e9a16ea2df",
              "5e2844a5d64c7db21f66a891eccfd904ea463e2cefcc9b14a205ce0e49c6f70b")],
            "The independently reviewed universal source must remain unchanged")
    require(set(spec["dependencies"]) == {FOUNDATION}, "Exactly one old Foundation import required")
    require(spec["dependency_compilations"] == spec["dependency_replays"] == 0, "No old import execution")
    require(all(row["status"] == "READY_ORIGINAL" for row in spec["dependencies"].values()),
            "An original dependency remains pending")
    require(spec["state"] == "READY_FOR_ISOLATED_GATE", "Packet readiness is pending")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong execution branch")
    sources = {}
    for row in spec["modules"]:
        source = file_bytes(directory / safe_path(row["source"]["path"]))
        require(len(source) == row["source"]["bytes"] and digest(source) == row["source"]["sha256"],
                "Original source identity differs: " + row["module"])
        owner_source = git_file(args.repo, row["source"]["original_commit"], row["source"]["original_path"])
        require(owner_source == source, "Original source byte correspondence failed")
        require(len(row["type_examples"]) == len(row["endpoints"]), "Explicit intended types required")
        audit = file_bytes(directory / safe_path(row["audit_path"]))
        require(len(audit) == row["audit"]["bytes"] and digest(audit) == row["audit"]["sha256"],
                "Frozen full-type audit identity differs")
        owner_audit = git_file(args.repo, row["audit"]["original_commit"], row["audit"]["original_path"])
        require(audit == owner_audit, "Original full-type audit byte correspondence failed")
        sources[row["module"]] = source
    report_pin = spec["original_report"]
    report_raw = git_file(args.repo, report_pin["commit"], report_pin["path"])
    require(len(report_raw) == report_pin["bytes"] and digest(report_raw) == report_pin["sha256"],
            "Original full92af report differs")
    report = json.loads(report_raw)
    require(report["status"] == "passed" and report["source_commit"] == report_pin["source_commit"]
            and report["toolchain"] == spec["toolchain"]
            and report["phases"]["kernel_replay"]["status"] == "passed"
            and report["phases"]["axioms"]["status"] == "passed", "Original full92af acceptance missing")
    original73 = args.output / "original73"
    restore_original73(args.repo, spec["original73"], original73)
    packet = args.output / "packet"
    packet.mkdir()
    for name in ["after_four_universal_second_center_core_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
        shutil.copyfile(directory / name, packet / name)
    modules = []
    for row in spec["modules"]:
        name = row["module"]
        target = packet / "work" / (name.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(sources[name])
        audit_path = packet / safe_path(row["audit_path"])
        audit_path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(directory / row["audit_path"], audit_path)
        modules.append({
            "module": name, "source_sha256": row["source"]["sha256"],
            "source_bytes": row["source"]["bytes"],
            "original_source_commit": row["source"]["original_commit"],
            "imports": row["imports"], "endpoints": row["endpoints"],
            "type_examples": row["type_examples"], "audit_path": row["audit_path"],
            "audit_header": row["audit_header"], "audit_layout": row.get("audit_layout", "batched"),
            "audit_bytes": row["audit"]["bytes"],
            "audit_sha256": row["audit"]["sha256"],
        })
    dependencies = {}
    for name, pin in spec["dependencies"].items():
        require(report["source_modules_sha256"][name] == pin["source_sha256"]
                and report["phases"]["kernel_replay"]["accepted_module_keys"][name] == pin["accepted_key"],
                "Original accepted source/key differs")
        transport = pin["transport"]
        require(name == FOUNDATION, "Only the accepted Foundation may be staged")
        require(transport == {"kind": "original73-packet", "prefix": "work/P196/Foundations/LychrelDigitSums"},
                "Foundation transport differs")
        material = {ext: file_bytes(original73 / (transport["prefix"] + ext))
                    for ext in [".lean", ".olean", ".trace"]}
        for ext, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            require(digest(material[ext]) == pin[key], "Dependency identity differs: " + name + ext)
            dest = packet / "work" / (name.replace(".", "/") + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(material[ext])
        recomputed = digest(spec["toolchain"].encode() + material[".olean"] + material[".trace"])
        require(recomputed == pin["accepted_key"], "Original canonical replay key differs: " + name)
        dependencies[name] = {key: pin[key] for key in
                             ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
    require(set(dependencies) == {FOUNDATION}
            and dependencies == spec["expected_foundation_dependencies"],
            "Exact sole accepted Foundation identity differs")
    provenance = packet / "provenance"
    provenance.mkdir(parents=True, exist_ok=True)
    (provenance / "original92af-report.json").write_bytes(report_raw)
    (provenance / "original73-control.json").write_bytes(file_bytes(original73 / "control.json"))
    save(provenance / "foundation-only-reuse.json", {
        "status": "EXACT_ORIGINAL_ACCEPTED_FOUNDATION_COPIED",
        "original_report": report_pin, "original_report_sha256": digest(report_raw),
        "original73": spec["original73"],
        "original73_control_sha256": digest(file_bytes(original73 / "control.json")),
        "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0,
        "new_mathematical_credit": 0,
    })
    original_foundation_dependencies = dict(dependencies)
    for restore in [restore_nine_tail_acceptance, restore_mirrored_acceptance]:
        restored = restore(args.repo, spec, packet, directory, original_foundation_dependencies)
        require(not (set(dependencies) & set(restored)), "Accepted import identities overlap")
        dependencies.update(restored)
    original_center_dependencies = dict(dependencies)
    require(original_center_dependencies == spec["expected_center_original_dependencies"]
            and len(original_center_dependencies) == 3,
            "The complete original two-center dependency context differs")
    for restore, original_context in [
            (restore_center_batch_acceptances, original_center_dependencies),
            (restore_phase5_core_acceptance, original_foundation_dependencies)]:
        restored = restore(args.repo, spec, packet, directory, original_context)
        require(not (set(dependencies) & set(restored)), "Accepted import identities overlap")
        dependencies.update(restored)
    require(dependencies == spec["expected_all_dependencies"] and len(dependencies) == 6,
            "Exact six-module accepted dependency union differs")
    save(provenance / "universal-original-dependency-union.json", {
        "status": "EXACT_ACCEPTED_CENTER_BATCH_PREFIX_AND_PHASE5_CONTEXTS_COPIED",
        "original_foundation_dependencies": original_foundation_dependencies,
        "original_center_dependencies": original_center_dependencies,
        "semantic_dependency_modules": spec["semantic_dependency_modules"],
        "restoration_only_modules": spec["restoration_only_modules"],
        "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0,
    })
    control = {"schema": "p196-r91-after-four-universal-second-center-core-control-v1", "modules": modules,
               "dependencies": dependencies, "toolchain": spec["toolchain"],
               "semantic_dependency_modules": spec["semantic_dependency_modules"],
               "restoration_only_modules": spec["restoration_only_modules"],
               "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
               "dependency_compilations": 0, "dependency_replays": 0, "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            raw = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": digest(raw)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_AFTER_FOUR_UNIVERSAL_SECOND_CENTER_CORE_PACKET_PREPARED_NO_NATIVE_EXECUTION", "modules": MODULES,
              "control_sha256": control_hash, "payload_manifest_sha256": args.expected_manifest,
              "dependencies": dependencies, "native_processes": 0,
              "source_commit": os.environ.get("GITHUB_SHA")}
    save(args.output / "preparation.json", result)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            out.write("control_sha256=" + control_hash + "\n")
    print(json.dumps(result))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--expected-manifest", required=True)
    args = parser.parse_args()
    args.repo = args.repo.resolve()
    args.output = args.output.absolute()
    try:
        prepare(args)
    except Exception as error:
        if args.output.is_dir():
            save(args.output / "preparation.json", {"status": "PREPARATION_FAILED", "error": repr(error),
                 "native_processes": 0, "source_commit": os.environ.get("GITHUB_SHA")})
        raise

if __name__ == "__main__":
    main()
