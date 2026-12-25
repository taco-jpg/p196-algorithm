#!/usr/bin/env python3
"""Prepare one six-fourteen seventh-palindrome target with seventeen copied accepted imports; no native proof process."""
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

ROOT = "research/checkpoints/serotine91-eleven-six-fourteen-seventh-palindrome-verification-20261224"
BRANCH = "research/serotine91-eleven-six-fourteen-seventh-palindrome-verify-20261224"
MODULES = ["P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome"]
SIXTH = "P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling"
Q_OBSTRUCTION = "P196.Direct196Nongrowth.Q1127161714FourStepObstruction"
COUPLED = "P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix"
UPPER = "P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut"
ELEVEN = "P196.Direct196Nongrowth.ElevenFifthSamePredecessors"
CORRIDOR = "P196.Direct196Nongrowth.ElevenIncomingSixthCorridor"
SELECTED = [
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor"
]
SUPPORT = ["P196.Direct196Nongrowth.OuterOneSupportScalar",
           "P196.Direct196Nongrowth.OuterOneSupportWitness",
           "P196.Direct196Nongrowth.OuterOneSupport"]
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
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

def restore_repository_tar(repo, transport, pin):
    require(set(transport) == {"kind", "archive", "manifest", "recovery_receipt", "members",
                               "recovery_provenance"} and transport["kind"] == "repository-tar",
            "Exact Prefix repository-tar transport required")
    archive_raw = descriptor(repo, transport["archive"])
    manifest_raw = descriptor(repo, transport["manifest"])
    receipt_raw = descriptor(repo, transport["recovery_receipt"])
    manifest, receipt = json.loads(manifest_raw), json.loads(receipt_raw)
    require(receipt["status"] == "freshly-checked-regeneration"
            and receipt["ledger_manually_changed"] is False
            and receipt["new_mathematical_credit"] == 0
            and receipt["prefix_key"] == pin["accepted_key"]
            and all(receipt[key] == pin[key] for key in
                    ["source_sha256", "object_sha256", "trace_sha256"]),
            "Original92 recovered dependency acceptance differs")
    require(len(receipt["observed_axioms"]) == 16
            and all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                    for axioms in receipt["observed_axioms"].values()),
            "Original92 dependency audit differs")
    members = transport["members"]
    require(set(members) == {"source", "object", "trace"}, "Exactly three Prefix members required")
    by_name = {}
    for kind, row in members.items():
        require(set(row) == {"member", "bytes", "sha256"}, "Exact member descriptor required")
        safe_path(row["member"])
        require(row["member"] not in by_name and manifest[row["member"]] ==
                {"bytes": row["bytes"], "sha256": row["sha256"]},
                "Original92 manifest member binding differs")
        by_name[row["member"]] = kind
    recovered = {}
    total, count = 0, 0
    with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r|gz") as archive:
        for member in archive:
            count += 1
            total += member.size
            require(0 <= member.size and count <= 2000 and total <= 64 * 1024**2,
                    "Original92 archive bounds differ")
            if member.name not in by_name:
                continue
            kind = by_name[member.name]
            row = members[kind]
            require(kind not in recovered and member.isfile() and member.size == row["bytes"],
                    "Selected Prefix member duplicated or not a regular file")
            handle = archive.extractfile(member)
            require(handle is not None, "Selected Prefix member has no data")
            with handle:
                body = handle.read()
            require(len(body) == row["bytes"] and digest(body) == row["sha256"],
                    "Selected Prefix member bytes differ")
            recovered[kind] = body
    require(set(recovered) == {"source", "object", "trace"}, "Original92 archive omits a Prefix member")
    return ({".lean": recovered["source"], ".olean": recovered["object"], ".trace": recovered["trace"]},
            {"r92-SHA256SUMS.json": manifest_raw, "r92-dependency-acceptance.json": receipt_raw})

def restore_support_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy the three already accepted Support objects and every original module receipt."""
    acceptance = spec["support_acceptance"]
    require(acceptance["carrier_commit"] == "d73dd02ccedee7929d450b3683e6ece5d17a0a2b"
            and acceptance["publication_root"] ==
            "reports/research/Serotine91OuterOneSupport/51667802971_1",
            "Exact accepted Support carrier required")
    require(set(acceptance["files"]) == {"publication-manifest.json", "control.json",
            "runtime-receipt.json", "run-result.json", "scalar-historical-control.json"},
            "Exact original Support acceptance metadata required")
    provenance = packet / "provenance/support-acceptance"
    provenance.mkdir(parents=True)
    publication = None

    def copy_accepted(name, file_pin):
        require(file_pin["commit"] == acceptance["carrier_commit"]
                and file_pin["encoding"] == "raw"
                and file_pin["path"].startswith(acceptance["publication_root"] + "/"),
                "Support evidence carrier/path differs")
        raw = descriptor(repo, file_pin)
        if publication is not None:
            rel = file_pin["path"][len(acceptance["publication_root"]) + 1:]
            require(publication["files"][rel] ==
                    {"bytes": file_pin["bytes"], "sha256": file_pin["sha256"]},
                    "Support publication member binding differs")
        dest = provenance / safe_path(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as handle:
            handle.write(raw)
        return raw

    pub_raw = copy_accepted("publication-manifest.json", acceptance["files"]["publication-manifest.json"])
    publication = json.loads(pub_raw)
    require(publication["status"] == "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS"
            and publication["source_commit"] == "82a083ab7cb779fa4b696443a3ce7a400f2f8880"
            and publication["workflow_run"] == 51667802971
            and publication["branch"] == "research/serotine91-outer-one-support-verify-20261224",
            "Original full Support acceptance differs")
    global_raws = {"publication-manifest.json": pub_raw}
    for name, file_pin in acceptance["files"].items():
        if name != "publication-manifest.json":
            global_raws[name] = copy_accepted(name, file_pin)
    old_control = json.loads(global_raws["control.json"])
    old_run = json.loads(global_raws["run-result.json"])
    require(old_run["status"] == "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS"
            and old_control["dependencies"] == original_dependencies
            and all(old_control[key] == spec[key] for key in ["toolchain", "checker_commit", "runtime"]),
            "Original Support dependency/runtime scope differs")
    runtime = json.loads(global_raws["runtime-receipt.json"])
    require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
            and runtime["native_processes_launched"] == 0
            and all(runtime[key] == spec["runtime"][key] for key in
                    ["manifest_sha256", "export_receipt_sha256"]),
            "Original Support runtime hydration differs")
    require([row["module"] for row in acceptance["modules"]] == SUPPORT
            and [row["module"] for row in publication["accepted_modules"]] == SUPPORT,
            "Exactly the original three accepted Support modules required")
    helper_spec = importlib.util.spec_from_file_location("r91_10690_import_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Receipt inspection must not execute old proofs")
    dependencies = {}
    for index, pin in enumerate(acceptance["modules"]):
        name = pin["module"]
        entry = publication["accepted_modules"][index]
        old_row = old_control["modules"][index]
        expected_files = {"result.json", "ImportedAudit.lean", "evidence/control.json",
                          "evidence/dependency-reuse.json",
                          "evidence/compile.json", "evidence/compile.log",
                          "evidence/replay.json", "evidence/replay.log",
                          "evidence/audit.json", "evidence/audit.log"}
        if index == 0:
            expected_files.add("reuse.json")
        require(set(pin["files"]) == expected_files, "Complete original module evidence required")
        raws = {rel: copy_accepted(pin["folder"] + "/" + rel, file_pin)
                for rel, file_pin in pin["files"].items()}
        result = json.loads(raws["result.json"])
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"] == old_row["module"] == name
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and result["explicit_type_examples"] == entry["explicit_type_examples"] == old_row["type_examples"]
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["stage_origins"] == entry["stage_origins"]
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Accepted Support module/source/object/full-type binding differs")
        if index == 0:
            require(result["source_commit"] == "f9bc4cbacf00d914de463f587a694b9957377b4a"
                    and str(result["workflow_run"]) == "51664926479"
                    and result["native_processes"] == 1 and result["reused_stage_count"] == 2
                    and result["control_sha256"] == digest(global_raws["scalar-historical-control.json"])
                    and entry["complete_module_reused"] is True
                    and entry["new_native_processes"] == 0 and entry["reused_stage_count"] == 3
                    and entry["result_origin"]["sha256"] == digest(raws["result.json"]),
                    "Scalar historical full acceptance must remain verbatim")
        else:
            require(result["source_commit"] == publication["source_commit"]
                    and str(result["workflow_run"]) == str(publication["workflow_run"])
                    and result["native_processes"] == 3 and result["reused_stage_count"] == 0
                    and result["control_sha256"] == digest(global_raws["control.json"]),
                    "Original Witness/Physical actual acceptance differs")
        audit = "import " + name + "\nopen P196.Direct196Nongrowth.OuterOneSupport\n"
        if index != 0:
            audit += "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n"
        audit += "set_option autoImplicit false\n\n" + "\n".join(old_row["type_examples"]) + "\n"
        audit += "".join("#print axioms " + endpoint + "\n" for endpoint in result["endpoints"])
        require(raws["ImportedAudit.lean"] == audit.encode()
                and digest(raws["ImportedAudit.lean"]) == result["audit_sha256"],
                "Original imported full-type audit differs")
        material = {}
        for suffix, kind in [(".lean", "source"), (".olean", "object")]:
            file_pin = pin[kind]
            require(file_pin["path"] == acceptance["publication_root"] +
                    "/new-targets/" + name.replace(".", "/") + suffix,
                    "Original Support object/source path differs")
            raw = copy_accepted("material/" + name.replace(".", "/") + suffix, file_pin)
            require(digest(raw) == result[kind + "_sha256"], "Accepted Support material differs")
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(raw)
            material[suffix] = raw
        require(len(material[".lean"]) == old_row["source_bytes"],
                "Accepted Support source length differs")
        require(len(result["records"]) == 3, "Three original logical stages required")
        for stage_index, stage in enumerate(["compile", "replay", "audit"]):
            record = json.loads(raws["evidence/" + stage + ".json"])
            origin = result["stage_origins"][stage]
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
                    and record["audit_source_sha256"] == origin["audit_source_sha256"]
                    and record["log_sha256"] == digest(raws["evidence/" + stage + ".log"]),
                    "Original Support strict/replay/audit receipt differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "Original Support replay/audit did not consume its emitted object")
            if index == 0 and stage in {"compile", "replay"}:
                require(origin["kind"] == "reused-completed-stage"
                        and origin["receipt"]["sha256"] == digest(raws["evidence/" + stage + ".json"])
                        and origin["log"]["sha256"] == digest(raws["evidence/" + stage + ".log"]),
                        "Historical Scalar compile/replay bytes were changed")
            else:
                require(origin["kind"] == "current-run"
                        and origin["source_commit"] == result["source_commit"]
                        and str(origin["workflow_run"]) == str(result["workflow_run"])
                        and record["audit_source_sha256"] == result["audit_sha256"],
                        "Original actual stage origin differs")
        require(helper.parse_axioms(raws["evidence/audit.log"].decode(), result["endpoints"])
                == result["axioms"], "Original Support imported axiom audit differs")
        dependencies[name] = {
            "status": "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "acceptance_result_sha256": digest(raws["result.json"]),
            "acceptance_publication_sha256": digest(pub_raw),
            "acceptance_source_commit": result["source_commit"],
            "acceptance_workflow_run": result["workflow_run"],
            "acceptance_audit_sha256": result["audit_sha256"],
            "original_stage_origins": result["stage_origins"],
            "dependency_compilations": 0, "dependency_replays": 0,
        }
    require(helper.NATIVE_PROCESSES == 0, "Old receipt copying cannot execute native proofs")
    return dependencies

def restore_selected_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy selected accepted imports, preserving original dependency and earlier-target receipts."""
    pins = spec["selected_acceptances"]
    require([pin["module"] for pin in pins] == SELECTED,
            "Exactly Bound5, 10690, Remaining13, AfterFive4, 10618 and SAME-predecessor accepted imports required")
    helper_spec = importlib.util.spec_from_file_location("r91_17159_selected_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = [0, 0, 0, 1, 0, 0][selected_index]
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        expected_dependencies = {PREFIX, FOUNDATION}
        if selected_index >= 1:
            expected_dependencies |= set(SUPPORT)
        if selected_index in {2, 3}:
            expected_dependencies |= set(SELECTED[:2])
        if selected_index == 5:
            expected_dependencies |= set(SELECTED[:5])
        available_dependencies = dict(original_dependencies)
        available_dependencies.update(restored)
        require(set(pin["expected_dependencies"]) == expected_dependencies,
                "Selected original dependency scope differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/selected-acceptance" / name.split(".")[-1]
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
        require(publication["source_commit"] == pin["source_commit"]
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
        require(old_control["dependencies"] ==
                {dependency: available_dependencies[dependency] for dependency in expected_dependencies}
                and all(old_control[key] == spec[key] for key in
                        ["toolchain", "checker_commit", "runtime"])
                and old_control["dependency_compilations"] == old_control["dependency_replays"] == 0,
                "Selected original import/runtime identities differ")
        require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
                and runtime["native_processes_launched"] == 0
                and all(runtime[key] == spec["runtime"][key] for key in
                        ["manifest_sha256", "export_receipt_sha256"]),
                "Selected original runtime hydration differs")
        old_row = old_control["modules"][original_index]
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
                and result["original_source_commit"] == old_row["original_source_commit"],
                "Selected actual module/control/driver origin differs")
        require(entry["result_path"] == pin["folder"] + "/result.json"
                and entry["result_sha256"] == digest(raws["result.json"])
                and result["endpoints"] == entry["endpoints"] == pin["expected_endpoints"]
                and len(result["endpoints"]) == [5, 6, 13, 4, 6, 3][selected_index]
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
        if selected_index == 3:
            previous_name = SELECTED[2]
            previous = restored[previous_name]
            expected_prior.append({
                "module": previous_name, "source_sha256": previous["source_sha256"],
                "object_sha256": previous["object_sha256"],
                "result_sha256": previous["acceptance_result_sha256"],
            })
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

def restore_eleven_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenFifthSamePredecessors with its complete original eleven-import context."""
    pins = spec["eleven_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenFifthSamePredecessors"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original Eleven-fifth-module acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_prefix10695_eleven_receipt_helper",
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
        require(len(original_dependencies) == 11,
                "Exactly eleven previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 11
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original Eleven-fifth-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/eleven-fifth-acceptance" / name.split(".")[-1]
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
                "ONE_MODULE_SIX_ENDPOINTS_PASS"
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
        expected_imports = [
            "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
            "P196.Direct196Nongrowth.Prefix10690Ancestry",
        ]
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
                and len(result["endpoints"]) == 6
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


def restore_corridor_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenIncomingSixthCorridor with its complete original twelve-import context."""
    pins = spec["corridor_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenIncomingSixthCorridor"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original incoming sixth-corridor acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_upper_sixth_corridor_receipt_helper",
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
        require(len(original_dependencies) == 12,
                "Exactly twelve previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 12
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original incoming sixth-corridor dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/eleven-incoming-sixth-corridor-acceptance" / name.split(".")[-1]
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
                "ONE_MODULE_THREE_ENDPOINTS_PASS"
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
        expected_imports = ["P196.Direct196Nongrowth.ElevenFifthSamePredecessors"]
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
                and len(result["endpoints"]) == 3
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


def restore_upper_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenUpperSixthReflectedCut with its complete original thirteen-import context."""
    pins = spec["upper_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original upper sixth reflected-cut acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_six_fourteen_upper_receipt_helper",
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
        require(len(original_dependencies) == 13,
                "Exactly thirteen previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 13
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original upper sixth reflected-cut dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/eleven-upper-sixth-reflected-cut-acceptance" / name.split(".")[-1]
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
        expected_imports = ["P196.Direct196Nongrowth.ElevenIncomingSixthCorridor"]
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


def restore_coupled_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenSixFourteenCoupledPrefix with its complete original fourteen-import context."""
    pins = spec["coupled_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original six-fourteen coupled-prefix acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_sixth_coupled_receipt_helper",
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
        require(len(original_dependencies) == 14,
                "Exactly fourteen previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 14
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original six-fourteen coupled-prefix dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/eleven-six-fourteen-coupled-prefix-acceptance" / name.split(".")[-1]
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
        expected_imports = ["P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut"]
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


def restore_sixth_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted ElevenSixFourteenSixthCoupling with its complete original fifteen-import context."""
    pins = spec["sixth_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original sixth parent acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_seventh_sixth_receipt_helper",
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
        require(len(original_dependencies) == 15,
                "Exactly fifteen previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 15
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original sixth parent dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/seventh-sixth-acceptance" / name.split(".")[-1]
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
        expected_imports = ["P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix"]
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

def restore_q_obstruction_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted Q1127161714FourStepObstruction with its complete original one-import context."""
    pins = spec["q_obstruction_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.Q1127161714FourStepObstruction"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original q obstruction parent acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_seventh_q_obstruction_receipt_helper",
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
                "Complete original q obstruction parent dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/seventh-q_obstruction-acceptance" / name.split(".")[-1]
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


def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-eleven-six-fourteen-seventh-palindrome-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["branch"] == BRANCH and [r["module"] for r in spec["modules"]] == MODULES,
            "Wrong six-fourteen seventh-palindrome target scope")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 1, "One distinct endpoint required")
    require([len(r["endpoints"]) for r in spec["modules"]] == [1],
            "Original per-module endpoint counts differ")
    require("PENDING" not in repr(spec), "Frozen source, full-type audit and independent review are required")
    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("81b36114ec67df8a011b101e999b6a3efaa731c5",
              "6a92545af90278b4bd19f58e1948a489f252bbefd416d5512a482861f8c1d4d0")],
            "The independently reviewed six-fourteen seventh-palindrome source must remain unchanged")
    require(set(spec["dependencies"]) == {PREFIX, FOUNDATION}, "Exactly two old imports required")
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
    for name in ["eleven_six_fourteen_seventh_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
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
        if name == FOUNDATION:
            require(transport == {"kind": "original73-packet", "prefix": "work/P196/Foundations/LychrelDigitSums"},
                    "Foundation transport differs")
            material = {ext: file_bytes(original73 / (transport["prefix"] + ext))
                        for ext in [".lean", ".olean", ".trace"]}
        else:
            material, provenance = restore_repository_tar(args.repo, transport, pin)
            for pname, raw in provenance.items():
                dest = packet / "provenance" / pname
                dest.parent.mkdir(parents=True, exist_ok=True)
                with dest.open("xb") as handle:
                    handle.write(raw)
        for ext, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            require(digest(material[ext]) == pin[key], "Dependency identity differs: " + name + ext)
            dest = packet / "work" / (name.replace(".", "/") + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(material[ext])
        recomputed = digest(spec["toolchain"].encode() + material[".olean"] + material[".trace"])
        require(recomputed == pin["accepted_key"], "Original canonical replay key differs: " + name)
        dependencies[name] = {key: pin[key] for key in
                             ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
    receipt_pins = spec["accepted_dependency_receipts"]
    require(set(receipt_pins) == {"original92af-reuse.json", "r92-SHA256SUMS.json",
                                 "r92-dependency-acceptance.json"},
            "Exactly the three unchanged accepted import provenance files are required")
    for receipt_name, receipt_pin in receipt_pins.items():
        require(receipt_pin["commit"] == "a48cc5060ff1f4300f836390224c17ec20e0da9f",
                "Accepted Extremal dependency provenance carrier differs")
        raw = descriptor(args.repo, receipt_pin)
        dest = packet / "provenance" / receipt_name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if receipt_name == "original92af-reuse.json":
            reused = json.loads(raw)
            require(reused["status"] == "EXACT_ORIGINAL_ACCEPTED_IMPORTS_REUSED"
                    and reused["original_report"] == report_pin
                    and reused["dependencies"] == dependencies
                    and reused["dependency_compilations"] == reused["dependency_replays"] == 0,
                    "Original accepted import receipt scope differs")
        if dest.exists():
            require(file_bytes(dest) == raw, "Original transport and accepted receipt bytes differ")
        else:
            with dest.open("xb") as handle:
                handle.write(raw)
    dependencies.update(restore_support_acceptance(args.repo, spec, packet, directory, dependencies))
    dependencies.update(restore_selected_acceptances(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION} | set(SUPPORT + SELECTED)
            and len(dependencies) == 11, "Exact original eleven-import context differs")
    dependencies.update(restore_eleven_acceptance(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION, ELEVEN} | set(SUPPORT + SELECTED)
            and len(dependencies) == 12, "Exact twelve copied original imports differ")
    dependencies.update(restore_corridor_acceptance(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION, ELEVEN, CORRIDOR} | set(SUPPORT + SELECTED)
            and len(dependencies) == 13, "Exact thirteen copied original imports differ")
    dependencies.update(restore_upper_acceptance(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION, ELEVEN, CORRIDOR, UPPER} | set(SUPPORT + SELECTED)
            and len(dependencies) == 14, "Exact fourteen copied original imports differ")
    dependencies.update(restore_coupled_acceptance(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION, ELEVEN, CORRIDOR, UPPER, COUPLED} | set(SUPPORT + SELECTED)
            and len(dependencies) == 15, "Exact fifteen copied original imports differ")
    dependencies.update(restore_sixth_acceptance(args.repo, spec, packet, directory, dependencies))
    dependencies.update(restore_q_obstruction_acceptance(
        args.repo, spec, packet, directory, {FOUNDATION: dependencies[FOUNDATION]}))
    require(set(dependencies) == {PREFIX, FOUNDATION, ELEVEN, CORRIDOR, UPPER, COUPLED, SIXTH, Q_OBSTRUCTION} | set(SUPPORT + SELECTED)
            and len(dependencies) == 17, "Exact seventeen copied original imports differ")
    control = {"schema": "p196-r91-eleven-six-fourteen-seventh-palindrome-control-v1", "modules": modules,
               "dependencies": dependencies, "toolchain": spec["toolchain"],
               "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
               "dependency_compilations": 0, "dependency_replays": 0, "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            raw = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": digest(raw)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_ELEVEN_SIX_FOURTEEN_SEVENTH_PALINDROME_PACKET_PREPARED_NO_NATIVE_EXECUTION", "modules": MODULES,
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
