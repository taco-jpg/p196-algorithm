#!/usr/bin/env python3
"""Prepare one actual width-eighteen endpoint with forty-two copied accepted imports."""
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
import stat
import zipfile

sys.dont_write_bytecode = True

ROOT = "research/checkpoints/serotine91-actual-ten-eight-width-eighteen-verification-20261224"
BRANCH = "research/serotine91-actual-ten-eight-width-eighteen-verify-20261224"
MODULES = ["P196.Direct196Nongrowth.ActualTenEightWidthEighteen"]
EXTENDED_CLOCK = [
    "P196.Direct196Nongrowth.FocusedSixIncomingClock0111",
    "P196.Direct196Nongrowth.EarlierFiveAncestryCuts",
    "P196.Direct196Nongrowth.EarlierSixAncestryCuts",
    "P196.Direct196Nongrowth.FocusedTenIncomingDeepCases",
    "P196.Direct196Nongrowth.OlderFiveForcedHistory",
    "P196.Direct196Nongrowth.OldestSixLiftedFork",
    "P196.Direct196Nongrowth.FocusedTenOlderRows",
    "P196.Direct196Nongrowth.FocusedTenSixForkCuts",
    "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories",
    "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts",
]
CLOCK = [
    "P196.Direct196Nongrowth.FocusedSixGrandparents",
    "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts",
]
INCOMING = [
    "P196.Direct196Nongrowth.FocusedSixIncomingPrefixes",
    "P196.Direct196Nongrowth.NeighborSixGrandparentCuts",
]
SELECTED = [
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.Prefix10618Ancestry"
]
SUPPORT = ["P196.Direct196Nongrowth.OuterOneSupportScalar",
           "P196.Direct196Nongrowth.OuterOneSupportWitness",
           "P196.Direct196Nongrowth.OuterOneSupport"]
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
GENERIC = [
    "P196.Agent104P620Witness.PrefixInverse",
    "P196.Agent104P620Witness.PrefixCertificate",
    "P196.Agent104P620Witness.ActualPrefix",
]
EXTRA = [
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
    "P196.Direct196Nongrowth.NeighborFiveRankCertificate",
    "P196.Direct196Nongrowth.NeighborSixImmediateCuts",
    "P196.Direct196Nongrowth.NeighborSixElevenCuts",
]
TERMINAL_HISTORIES = [
    "P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111",
    "P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111",
    "P196.Direct196Nongrowth.FocusedTenSevenLiftHistory",
    "P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory",
]
TERMINAL = "P196.Direct196Nongrowth.FixedIncomingSevenTerminal"
FINITE_TERMINAL = "P196.Direct196Nongrowth.FixedIncomingSeventhTerminalCuts"
ACTUAL_TERMINAL = "P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories"
EIGHT_HISTORY = "P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory"
OLDEST_SEVENTH = "P196.Direct196Nongrowth.TenEightOldestSeventh"
FUTURE_CORE = "P196.Direct196Nongrowth.FutureSixLowSeventh"
OLDEST_WIDTH_THIRTEEN = "P196.Direct196Nongrowth.TenEightOldestWidthThirteen"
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
            "Exactly Bound5, 10690, Remaining13, AfterFive4 and 10618 accepted imports required")
    helper_spec = importlib.util.spec_from_file_location("r91_17159_selected_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        original_index = [0, 0, 0, 1, 0][selected_index]
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        expected_dependencies = {PREFIX, FOUNDATION}
        if selected_index >= 1:
            expected_dependencies |= set(SUPPORT)
        if selected_index in {2, 3}:
            expected_dependencies |= set(SELECTED[:2])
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
                and len(result["endpoints"]) == [5, 6, 13, 4, 6][selected_index]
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

def restore_a6_selected(repo, spec, packet, report, archive_path):
    """Copy the frozen selected old A6 triples; no compiler or checker process."""
    pin = spec["a6_acceptance"]
    require(pin["status"] == "READY_ORIGINAL"
            and [row["module"] for row in pin["modules"]] == GENERIC,
            "Exactly the frozen original generic imports are required")
    require(len(GENERIC) == len(set(GENERIC)) and 0 < len(GENERIC) <= 3
            and set(GENERIC) <= {
                "P196.Agent104P620Witness.PrefixInverse",
                "P196.Agent104P620Witness.PrefixCertificate",
                "P196.Agent104P620Witness.ActualPrefix"}, "Selected A6 module scope differs")
    artifact = pin["artifact"]
    require(artifact["id"] == 17788453198 and artifact["run_id"] == 51635700482
            and artifact["source_commit"] == "b22aec9e3fb24a372f956535e3ce1804ea1648ae"
            and artifact["bytes"] == 22153212
            and artifact["sha256"] == "a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1",
            "Original A6 artifact identity differs")
    require(archive_path.is_file() and not archive_path.is_symlink()
            and archive_path.stat().st_size == artifact["bytes"], "Original A6 archive size differs")
    archive_raw = file_bytes(archive_path)
    require(digest(archive_raw) == artifact["sha256"], "Original A6 archive digest differs")
    identity_raw = descriptor(repo, pin["identity_receipt"])
    closure_raw = descriptor(repo, pin["closure_receipt"])
    identity, closure = json.loads(identity_raw), json.loads(closure_raw)
    require(identity["A6_artifact"] == artifact["id"]
            and identity["A6_source_commit"] == artifact["source_commit"]
            and identity["A6_zip_sha256"] == artifact["sha256"]
            and closure["A6_identity_receipt_sha256"] == digest(identity_raw),
            "Original A6 acceptance provenance differs")
    metadata_names = {
        "manifest": "manifest.json", "verification": "verification.json",
        "registry": "project.registry.json", "toolchain": "lean/lean-toolchain",
        "ledger": "kernel-replay-ok.json", "binding": "native_replay_ledger_binding.json",
    }
    require(set(pin["archive_metadata"]) == set(metadata_names), "Exact A6 metadata scope required")
    provenance = {"identity-receipt.json": identity_raw, "closure-acceptance.json": closure_raw}
    restored, selected_receipts = {}, []
    with zipfile.ZipFile(io.BytesIO(archive_raw)) as archive:
        entries = archive.infolist()
        require(len(entries) <= 100000, "A6 archive member count exceeds bounded transport")
        def selected_member(name, limit, exact_size=None, expected_digest=None):
            safe_path(name)
            matches = [item for item in entries if item.filename == name]
            require(len(matches) == 1, "A6 selected member must be unique: " + name)
            item = matches[0]
            mode = stat.S_IFMT(item.external_attr >> 16)
            require(not item.is_dir() and mode in {0, stat.S_IFREG}
                    and not (item.flag_bits & 1) and 0 <= item.file_size <= limit,
                    "A6 selected member is not a bounded regular file: " + name)
            if exact_size is not None:
                require(item.file_size == exact_size, "A6 selected member size differs: " + name)
            with archive.open(item, "r") as stream:
                body = stream.read(limit + 1)
            require(len(body) == item.file_size and len(body) <= limit,
                    "A6 selected member length differs: " + name)
            if expected_digest is not None:
                require(digest(body) == expected_digest, "A6 selected member digest differs: " + name)
            return body
        for label, member_name in metadata_names.items():
            meta = pin["archive_metadata"][label]
            require(meta["member"] == member_name and 0 < meta["max_bytes"] <= 33554432,
                    "A6 metadata member or bound differs")
            raw = selected_member(member_name, meta["max_bytes"], expected_digest=meta.get("sha256"))
            if label == "toolchain":
                require(raw.decode().strip() == spec["toolchain"], "Original A6 toolchain differs")
            else:
                json.loads(raw)
            provenance["archive/" + member_name] = raw
        require(digest(provenance["archive/kernel-replay-ok.json"]) ==
                "5bfeef6ca0a1637578a6caf939224301fd450e5e626313f63ac3121ccde78d09"
                and digest(provenance["archive/verification.json"]) ==
                "b0d7eb17c7a4ec0ab2b81cf290c934ccad78d5034703c3799f5c6962500c7b81",
                "Original A6 ledger/report identity differs")
        for row in pin["modules"]:
            name = row["module"]
            require(row["status"] == "READY_ORIGINAL", "Original generic import is unresolved")
            identity_rows = [r for r in identity["coverage"] if r["module"] == name]
            closure_rows = [r for r in closure["records"] if r["module"] == name]
            require(len(identity_rows) == len(closure_rows) == 1,
                    "Original selected acceptance must be unique")
            for old in [identity_rows[0], closure_rows[0]]:
                require(old["evidence"] == "A6 original ledger"
                        and old["kernel_key"] == row["accepted_key"]
                        and old["source_sha256"] == row["source_sha256"]
                        and old["object_sha256"] == row["object_sha256"],
                        "Original selected acceptance binding differs: " + name)
            require(report["source_modules_sha256"][name] == row["source_sha256"]
                    and report["phases"]["kernel_replay"]["accepted_module_keys"][name] ==
                        row["accepted_key"], "Full92af source/key differs: " + name)
            require(set(row["members"]) == {"source", "object", "trace"},
                    "Exactly one source/object/trace triple required")
            material = {}
            for label, suffix, hash_key in [
                    ("source", ".lean", "source_sha256"),
                    ("object", ".olean", "object_sha256"),
                    ("trace", ".trace", "trace_sha256")]:
                member = row["members"][label]
                expected_path = "lean/" + name.replace(".", "/") + suffix
                require(member["member"] == expected_path
                        and member["sha256"] == row[hash_key]
                        and 0 < member["bytes"] <= 2097152,
                        "Original generic member binding differs")
                old_files = [r for r in closure_rows[0]["files"] if r["path"] == expected_path]
                require(len(old_files) == 1 and old_files[0] == {
                    "path": expected_path, "bytes": member["bytes"], "sha256": member["sha256"]},
                    "Original closure source/object/trace descriptor differs")
                material[suffix] = selected_member(expected_path, member["bytes"],
                                                   member["bytes"], member["sha256"])
            key = digest(spec["toolchain"].encode() + material[".olean"] + material[".trace"])
            require(key == row["accepted_key"], "Original generic canonical key differs")
            for suffix, raw in material.items():
                dest = packet / "work" / (name.replace(".", "/") + suffix)
                dest.parent.mkdir(parents=True, exist_ok=True)
                require(not dest.exists(), "Generic old import destination already exists")
                with dest.open("xb") as handle:
                    handle.write(raw)
            restored[name] = {field: row[field] for field in
                              ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
            selected_receipts.append({"module": name, **restored[name], "members": row["members"]})
    provenance_root = packet / "provenance" / "a6-selected"
    for name, raw in provenance.items():
        dest = provenance_root / safe_path(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as handle:
            handle.write(raw)
    save(provenance_root / "selected-reuse.json", {
        "status": "EXACT_ORIGINAL_ACCEPTED_A6_IMPORTS_COPIED",
        "selected_module_count": len(GENERIC),
        "artifact": artifact, "original_report": spec["original_report"],
        "identity_receipt": pin["identity_receipt"], "closure_receipt": pin["closure_receipt"],
        "selected_modules": selected_receipts,
        "retained_provenance": {name: {"bytes": len(raw), "sha256": digest(raw)}
                                for name, raw in provenance.items()},
        "dependency_compilations": 0, "dependency_replays": 0,
    })
    return restored

def restore_extra_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy SamePredecessor, Rank4, Cut3 and ElevenCuts with complete original contexts."""
    pins = spec["extra_acceptances"]
    require([pin["module"] for pin in pins] == EXTRA,
            "Exactly four frozen extra accepted modules required")
    helper_spec = importlib.util.spec_from_file_location("r91_focused_extra_receipt_helper",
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
        common_dependencies = {PREFIX, FOUNDATION} | set(GENERIC)
        base_ten = {PREFIX, FOUNDATION} | set(SUPPORT) | set(SELECTED)
        expected_dependencies = [
            base_ten,
            common_dependencies | set(SUPPORT) | set(SELECTED[:4]),
            common_dependencies,
            common_dependencies | set(EXTRA[1:3]),
        ][selected_index]
        require(set(original_dependencies) == base_ten | set(GENERIC),
                "Exactly thirteen base accepted imports must already be copied")
        available_dependencies = dict(original_dependencies)
        available_dependencies.update(restored)
        require(set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and len(expected_dependencies) == [10, 12, 5, 7][selected_index],
                "Complete original dependency context differs")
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
        require(old_control["dependencies"] == pin["original_dependencies"]
                and set(old_control["dependencies"]) == expected_dependencies
                and all(old_control["dependencies"][dependency] == available_dependencies[dependency]
                        for dependency in expected_dependencies)
                and [row["module"] for row in old_control["modules"]] == pin["original_module_order"]
                and pin["original_module_order"] ==
                    ([EXTRA[1], "P196.Direct196Nongrowth.NeighborFiveActualAncestry"]
                     if selected_index == 1 else [EXTRA[selected_index]])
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
            ["P196.Direct196Nongrowth.Prefix10618Ancestry",
             "P196.Direct196Nongrowth.Prefix17159AfterFive"],
            [GENERIC[0], GENERIC[1]],
            [GENERIC[1], GENERIC[2], PREFIX],
            [EXTRA[1], EXTRA[2]],
        ][selected_index]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == "batched",
                "Original selected direct imports or audit layout differ")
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
                and len(result["endpoints"]) == [3, 4, 3, 5][selected_index]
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


def restore_two_incoming_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy the two accepted incoming modules with their complete original contexts."""
    pins = spec["incoming_acceptances"]
    expected_modules = [
        "P196.Direct196Nongrowth.FocusedSixIncomingPrefixes",
        "P196.Direct196Nongrowth.NeighborSixGrandparentCuts",
    ]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "Both genuine original incoming-module acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_focused_grandparents_receipt_helper",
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
        require(len(original_dependencies) == 17,
                "Exactly seventeen previously copied accepted imports are required")
        expected_dependencies = (set(original_dependencies) if selected_index == 0 else {
            "P196.Foundations.LychrelDigitSums",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
            "P196.Agent104P620Witness.PrefixInverse",
            "P196.Agent104P620Witness.PrefixCertificate",
            "P196.Agent104P620Witness.ActualPrefix",
            "P196.Direct196Nongrowth.NeighborFiveRankCertificate",
            "P196.Direct196Nongrowth.NeighborSixImmediateCuts",
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        })
        require(len(expected_dependencies) == [17, 8][selected_index]
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies},
                "Complete original incoming-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/incoming-acceptance" / name.split(".")[-1]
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
                ["ONE_MODULE_THREE_ENDPOINTS_PASS", "ONE_MODULE_FIVE_ENDPOINTS_PASS"][selected_index]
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
        expected_imports = ([
            "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        ] if selected_index == 0 else [
            "P196.Direct196Nongrowth.NeighborSixElevenCuts",
        ])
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
                and len(result["endpoints"]) == [3, 5][selected_index]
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


def restore_clock_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy the two accepted clock dependencies with their complete original contexts."""
    pins = spec["clock_acceptances"]
    expected_modules = [
        "P196.Direct196Nongrowth.FocusedSixGrandparents",
        "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts",
    ]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "Both genuine original incoming-module acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_clock0111_receipt_helper",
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
        require(len(original_dependencies) == 19,
                "Exactly nineteen previously copied accepted imports are required")
        expected_dependencies = (set(original_dependencies) if selected_index == 0 else {
            "P196.Foundations.LychrelDigitSums",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
            "P196.Agent104P620Witness.PrefixInverse",
            "P196.Agent104P620Witness.PrefixCertificate",
            "P196.Agent104P620Witness.ActualPrefix",
        })
        require(len(expected_dependencies) == [19, 5][selected_index]
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] ==
                    {dependency: original_dependencies[dependency] for dependency in expected_dependencies},
                "Complete original incoming-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/clock-acceptance" / name.split(".")[-1]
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
                ["ONE_MODULE_THREE_ENDPOINTS_PASS", "ONE_MODULE_SIX_ENDPOINTS_PASS"][selected_index]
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
        expected_imports = ([
            "P196.Direct196Nongrowth.FocusedSixIncomingPrefixes",
            "P196.Direct196Nongrowth.NeighborSixGrandparentCuts",
        ] if selected_index == 0 else [
            "P196.Agent104P620Witness.PrefixCertificate",
            "P196.Agent104P620Witness.ActualPrefix",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
        ])
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == ["axioms_first", "batched"][selected_index],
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
                and len(result["endpoints"]) == [3, 6][selected_index]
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
        if old_row.get("audit_layout", "batched") == "axioms_first":
            audit = old_row["audit_header"] + "\n".join(
                "#print axioms " + endpoint for endpoint in result["endpoints"]) + "\n\n" + \
                "\n".join(old_row["type_examples"])
        else:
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


def restore_extended_clock_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy ten accepted history dependencies with their complete original contexts."""
    pins = spec["extended_clock_acceptances"]
    expected_modules = [
        "P196.Direct196Nongrowth.FocusedSixIncomingClock0111",
        "P196.Direct196Nongrowth.EarlierFiveAncestryCuts",
        "P196.Direct196Nongrowth.EarlierSixAncestryCuts",
        "P196.Direct196Nongrowth.FocusedTenIncomingDeepCases",
        "P196.Direct196Nongrowth.OlderFiveForcedHistory",
        "P196.Direct196Nongrowth.OldestSixLiftedFork",
        "P196.Direct196Nongrowth.FocusedTenOlderRows",
        "P196.Direct196Nongrowth.FocusedTenSixForkCuts",
        "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories",
        "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts",
    ]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "All ten genuine original history-module acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_ten_seven_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        available_dependencies = {**original_dependencies, **restored}
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 21,
                "Exactly twenty-one previously copied accepted imports are required")
        original_five = {
            "P196.Foundations.LychrelDigitSums",
            "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
            "P196.Agent104P620Witness.PrefixInverse",
            "P196.Agent104P620Witness.PrefixCertificate",
            "P196.Agent104P620Witness.ActualPrefix",
        }
        original_six = original_five | {"P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"}
        expected_dependencies = [
            set(original_dependencies), original_six,
            original_six | {"P196.Direct196Nongrowth.EarlierFiveAncestryCuts"},
            set(available_dependencies),
            original_six,
            original_six | {"P196.Direct196Nongrowth.OlderFiveForcedHistory"},
            set(original_dependencies) | set(EXTENDED_CLOCK[:4]),
            original_six | {"P196.Direct196Nongrowth.EarlierFiveAncestryCuts",
                            "P196.Direct196Nongrowth.EarlierSixAncestryCuts",
                            "P196.Direct196Nongrowth.OlderFiveForcedHistory",
                            "P196.Direct196Nongrowth.OldestSixLiftedFork"},
            set(original_dependencies) | set(EXTENDED_CLOCK[:8]),
            original_five - {"P196.Agent104P620Witness.PrefixCertificate"},
        ][selected_index]
        require(len(expected_dependencies) == [21, 6, 7, 24, 6, 7, 25, 10, 29, 4][selected_index]
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] ==
                    {dependency: available_dependencies[dependency] for dependency in expected_dependencies},
                "Complete original incoming-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/extended-clock-acceptance" / name.split(".")[-1]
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
                ["ONE_MODULE_THREE_ENDPOINTS_PASS", "ONE_MODULE_SEVEN_ENDPOINTS_PASS",
                 "ONE_MODULE_SIX_ENDPOINTS_PASS", "ONE_MODULE_THREE_ENDPOINTS_PASS",
                 "ONE_MODULE_FOUR_ENDPOINTS_PASS", "ONE_MODULE_SIX_ENDPOINTS_PASS",
                 "ONE_MODULE_FIVE_ENDPOINTS_PASS", "ONE_MODULE_FIVE_ENDPOINTS_PASS",
                 "ONE_MODULE_ONE_ENDPOINT_PASS", "ONE_MODULE_THREE_ENDPOINTS_PASS"][selected_index]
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
                    {dependency: available_dependencies[dependency] for dependency in expected_dependencies}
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
            ["P196.Direct196Nongrowth.FocusedSixGrandparents",
             "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"],
            ["P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"],
            ["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"],
            ["P196.Direct196Nongrowth.EarlierSixAncestryCuts",
             "P196.Direct196Nongrowth.FocusedSixIncomingClock0111"],
            ["P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"],
            ["P196.Direct196Nongrowth.OlderFiveForcedHistory"],
            ["P196.Direct196Nongrowth.FocusedTenIncomingDeepCases"],
            ["P196.Direct196Nongrowth.EarlierSixAncestryCuts",
             "P196.Direct196Nongrowth.OldestSixLiftedFork"],
            ["P196.Direct196Nongrowth.FocusedTenOlderRows",
             "P196.Direct196Nongrowth.FocusedTenSixForkCuts"],
            ["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
             "P196.Agent104P620Witness.ActualPrefix"],
        ][selected_index]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == ["batched", "batched", "batched", "batched", "batched", "batched", "batched", "batched", "batched", "batched"][selected_index],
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
                and len(result["endpoints"]) == [3, 7, 6, 3, 4, 6, 5, 5, 1, 3][selected_index]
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
        if old_row.get("audit_layout", "batched") == "axioms_first":
            audit = old_row["audit_header"] + "\n".join(
                "#print axioms " + endpoint for endpoint in result["endpoints"]) + "\n\n" + \
                "\n".join(old_row["type_examples"])
        else:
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


def restore_terminal_history_acceptances(repo, spec, packet, directory, original_dependencies):
    """Copy four accepted actual-history dependencies with complete original contexts."""
    pins = spec["terminal_history_acceptances"]
    expected_modules = [
        "P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111",
        "P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111",
        "P196.Direct196Nongrowth.FocusedTenSevenLiftHistory",
        "P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory",
    ]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "All four genuine original history-module acceptances are required")
    helper_spec = importlib.util.spec_from_file_location("r91_actual_terminal_history_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Accepted-receipt inspection cannot run proofs")
    restored = {}
    for selected_index, pin in enumerate(pins):
        name = pin["module"]
        available_dependencies = {**original_dependencies, **restored}
        original_index = 0
        require(pin["folder"] == "modules/%02d-" % original_index + name.split(".")[-1],
                "Selected original target index differs")
        require(len(original_dependencies) == 31,
                "Exactly thirty-one previously copied accepted imports are required")
        expected_dependencies = [
            (set(original_dependencies) - {"P196.Direct196Nongrowth.FocusedTenIncomingDeepCases", "P196.Direct196Nongrowth.OldestSixLiftedFork", "P196.Direct196Nongrowth.FocusedTenOlderRows", "P196.Direct196Nongrowth.FocusedTenSixForkCuts", "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories", "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts"}),
            (set(original_dependencies) - {"P196.Direct196Nongrowth.FocusedTenIncomingDeepCases", "P196.Direct196Nongrowth.FocusedTenOlderRows", "P196.Direct196Nongrowth.FocusedTenSixForkCuts", "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories", "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts"} | {"P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111"}),
            (set(original_dependencies)),
            (set(original_dependencies) - {"P196.Direct196Nongrowth.FocusedTenIncomingDeepCases", "P196.Direct196Nongrowth.FocusedTenOlderRows", "P196.Direct196Nongrowth.FocusedTenSixForkCuts", "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories"} | {"P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111", "P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111"}),
        ][selected_index]
        require(len(expected_dependencies) == [25, 27, 31, 29][selected_index]
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] ==
                    {dependency: available_dependencies[dependency] for dependency in expected_dependencies},
                "Complete original incoming-module dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/terminal-history-acceptance" / name.split(".")[-1]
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
                ["ONE_MODULE_THREE_ENDPOINTS_PASS", "ONE_MODULE_ONE_ENDPOINT_PASS",
                 "ONE_MODULE_ONE_ENDPOINT_PASS", "ONE_MODULE_ONE_ENDPOINT_PASS"][selected_index]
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
                    {dependency: available_dependencies[dependency] for dependency in expected_dependencies}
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
            ["P196.Direct196Nongrowth.EarlierSixAncestryCuts","P196.Direct196Nongrowth.FocusedSixIncomingClock0111","P196.Direct196Nongrowth.OlderFiveForcedHistory"],
            ["P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111","P196.Direct196Nongrowth.OldestSixLiftedFork"],
            ["P196.Direct196Nongrowth.FocusedTenIncomingSixHistories","P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts"],
            ["P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111","P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts"],
        ][selected_index]
        require(old_row["imports"] == pin["expected_imports"] == expected_imports
                and old_row.get("audit_layout", "batched") == ["batched", "batched", "batched", "batched"][selected_index],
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
                and len(result["endpoints"]) == [3, 1, 1, 1][selected_index]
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
        if old_row.get("audit_layout", "batched") == "axioms_first":
            audit = old_row["audit_header"] + "\n".join(
                "#print axioms " + endpoint for endpoint in result["endpoints"]) + "\n\n" + \
                "\n".join(old_row["type_examples"])
        else:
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

def restore_terminal_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy the accepted terminal interface with its complete original five-import context."""
    pins = spec["terminal_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.FixedIncomingSevenTerminal"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original terminal-interface acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_incoming_terminal_receipt_helper",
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
        require(len(original_dependencies) == 5,
                "Exactly five previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 5
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original terminal-interface dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/terminal-interface-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "Lean",
            "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts",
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
                and len(result["endpoints"]) == 2
                and result["explicit_type_examples"] == entry["explicit_type_examples"] ==
                    old_row["type_examples"]
                and result["full_type_examples"] == len(result["endpoints"])
                and result["source_sha256"] == entry["source_sha256"] == old_row["source_sha256"]
                and result["object_sha256"] == entry["object_sha256"]
                and result["native_processes"] == entry["new_native_processes"] == 1
                and result["reused_stage_count"] == entry["reused_stage_count"] == 2
                and result["logical_stage_count"] == 3
                and publication["new_native_processes"] == 1
                and publication["accepted_reused_stage_count"] == 2
                and publication["accepted_logical_stage_count"] == 3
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
        require(old_control["terminal_stage_reuse"] == pin["expected_stage_reuse"],
                "Original mixed-stage provenance differs")
        reuse_driver_pin = pin["reuse_driver"]
        require(reuse_driver_pin["path"] == pin["publication_root"] +
                "/frozen-input/" + pin["driver_filename"],
                "Original accepted audit-continuation driver path differs")
        reuse_driver_raw = copy_selected("reuse-controller.py", reuse_driver_pin)
        require(digest(reuse_driver_raw) == result["driver_sha256"],
                "Original accepted audit-continuation driver identity differs")
        original_packet = provenance / "validated-original-packet"
        history = original_packet / "provenance/terminal-stage-reuse"
        history.mkdir(parents=True)
        for historical_name, historical_pin in pin["expected_stage_reuse"]["files"].items():
            require(len(safe_path(historical_name).parts) == 1,
                    "Original partial-stage member must be one safe component")
            with (history / historical_name).open("xb") as handle:
                handle.write(descriptor(repo, historical_pin))
        original_audit = original_packet / safe_path(old_row["audit_path"])
        original_audit.parent.mkdir(parents=True, exist_ok=True)
        with original_audit.open("xb") as handle:
            handle.write(raws["ImportedAudit.lean"])
        reuse_spec = importlib.util.spec_from_file_location(
            "r91_original_terminal_audit_continuation", provenance / "reuse-controller.py")
        receipt_driver = importlib.util.module_from_spec(reuse_spec)
        reuse_spec.loader.exec_module(receipt_driver)
        require(receipt_driver.MODULES == [name],
                "Original accepted audit-continuation module differs")
        historical_records = receipt_driver.validate_terminal_reuse(original_packet, old_control, helper)
        require(result["stage_origins"] == receipt_driver.stage_origins(
                    name, old_control, pin["source_commit"], pin["workflow_run"], result["audit_sha256"])
                and entry["stage_origins"] == result["stage_origins"],
                "Original accepted logical-stage origins differ")
        require(len(result["records"]) == 3, "Three original logical records required")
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
            expected_audit_hash = result["audit_sha256"]
            expected_reuse_hash = digest(raws["evidence/dependency-reuse.json"])
            if stage_index < 2:
                require(record == historical_records[stage_index],
                        "Original completed compile/replay record was rewritten")
                for suffix in [".json", ".log"]:
                    require(raws["evidence/" + stage + suffix] ==
                            (history / (stage + suffix)).read_bytes(),
                            "Original completed compile/replay bytes were rewritten")
                expected_audit_hash = pin["expected_stage_reuse"]["original_audit_sha256"]
                expected_reuse_hash = pin["expected_stage_reuse"]["files"]["dependency-reuse.json"]["sha256"]
            require(record == result["records"][stage_index]
                    and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                    and record["command"] == commands[stage_index]
                    and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                    and record["limits"] == helper.LIMITS
                    and record["source_sha256"] == result["source_sha256"]
                    and record["object_sha256"] == result["object_sha256"]
                    and record["object_bytes"] == len(material[".olean"])
                    and record["audit_source_sha256"] == expected_audit_hash
                    and record["dependency_reuse_sha256"] == expected_reuse_hash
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

def restore_finite_terminal_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted finite terminal cuts with their complete original six-import context."""
    pins = spec["finite_terminal_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.FixedIncomingSeventhTerminalCuts"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original finite-terminal acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_finite_terminal_receipt_helper",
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
        require(len(original_dependencies) == 6,
                "Exactly six previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 6
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original finite-terminal dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/finite-terminal-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "P196.Direct196Nongrowth.FixedIncomingSevenTerminal",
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


def restore_actual_terminal_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy the accepted actual terminal histories with their complete original thirty-seven-import context."""
    pins = spec["actual_terminal_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original actual terminal-history acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_actual_terminal_receipt_helper",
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
        require(len(original_dependencies) == 37,
                "Exactly thirty-seven previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 37
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original actual terminal-history dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/actual-terminal-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "P196.Direct196Nongrowth.FocusedTenSevenLiftHistory",
            "P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory",
            "P196.Direct196Nongrowth.FixedIncomingSeventhTerminalCuts",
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


def restore_eight_history_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy the accepted eight-history classifier with its complete original thirty-eight-import context."""
    pins = spec["eight_history_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original eight-history acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_eight_history_receipt_helper",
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
        require(len(original_dependencies) == 38,
                "Exactly thirty-eight previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 38
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original eight-history dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/eight-history-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories",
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


def restore_oldest_seventh_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted oldest-seventh consequences with their complete original six-import context."""
    pins = spec["oldest_seventh_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.TenEightOldestSeventh"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original oldest-seventh acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_oldest_seventh_receipt_helper",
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
        require(len(original_dependencies) == 6,
                "Exactly six previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 6
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original oldest-seventh dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/oldest-seventh-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "P196.Direct196Nongrowth.FixedIncomingSevenTerminal",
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


def restore_future_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy the accepted future core with its complete original five-import context."""
    pins = spec["future_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.FutureSixLowSeventh"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original future-core acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_clock_family_future_receipt_helper",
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
        require(len(original_dependencies) == 5,
                "Exactly five previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 5
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original future-core dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/future-core-acceptance" / name.split(".")[-1]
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
        expected_imports = ["Lean", "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts"]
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

def restore_oldest_width_thirteen_acceptance(repo, spec, packet, directory, original_dependencies):
    """Copy accepted oldest-width13-mod11 consequences with their complete original six-import context."""
    pins = spec["oldest_width_thirteen_acceptances"]
    expected_modules = ["P196.Direct196Nongrowth.TenEightOldestWidthThirteen"]
    require([pin["module"] for pin in pins] == expected_modules
            and all(pin["status"] == "READY_ORIGINAL_ACCEPTANCE"
                    and pin["source_commit"] == pin["expected_original_source_commit"]
                    and str(pin["workflow_run"]) == str(pin["expected_original_workflow_run"])
                    for pin in pins),
            "The genuine original oldest-width13-mod11 acceptance is required")
    helper_spec = importlib.util.spec_from_file_location("r91_oldest_width_thirteen_receipt_helper",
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
        require(len(original_dependencies) == 6,
                "Exactly six previously copied original accepted imports are required")
        expected_dependencies = set(original_dependencies)
        require(len(expected_dependencies) == 6
                and set(pin["expected_dependencies"]) == set(pin["original_dependencies"]) == expected_dependencies
                and pin["original_dependencies"] == original_dependencies,
                "Complete original oldest-width13-mod11 dependency context differs")
        require(set(pin["files"]) ==
                {"publication-manifest.json", "control.json", "runtime-receipt.json"},
                "Exact selected original acceptance metadata required")
        require(set(pin["module_files"]) ==
                {"result.json", "ImportedAudit.lean", "evidence/control.json",
                 "evidence/dependency-reuse.json", "evidence/compile.json", "evidence/compile.log",
                 "evidence/replay.json", "evidence/replay.log", "evidence/audit.json", "evidence/audit.log"},
                "All three original stage receipts and logs required")
        provenance = packet / "provenance/oldest-width13-mod11-acceptance" / name.split(".")[-1]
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
        expected_imports = [
            "P196.Direct196Nongrowth.FutureSixLowSeventh",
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
    require(manifest["schema"] == "p196-r91-actual-ten-eight-width-eighteen-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["branch"] == BRANCH and [r["module"] for r in spec["modules"]] == MODULES,
            "Wrong actual width-eighteen target scope")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 1, "One distinct endpoint required")
    require([len(r["endpoints"]) for r in spec["modules"]] == [1],
            "Original per-module endpoint counts differ")
    require("PENDING" not in repr(spec), "Frozen source, full-type audit and independent review are required")
    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("8881615b6ac81939440a4c82c31ee21efed7093a",
              "0d4bc1b3201bb1cac98394ed1dc01c8b8797ec8e4bb08ecbc2a3802ffa775794")],
            "The independently frozen focused consumer source must remain unchanged")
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
    for name in ["width_eighteen_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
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
    dependencies.update(restore_a6_selected(args.repo, spec, packet, report, args.a6_archive))
    dependencies.update(restore_extra_acceptances(args.repo, spec, packet, directory, dependencies))
    dependencies.update(restore_two_incoming_acceptances(args.repo, spec, packet, directory, dependencies))
    dependencies.update(restore_clock_acceptances(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION} | set(SUPPORT) | set(SELECTED) | set(GENERIC) | set(EXTRA) | set(INCOMING) | set(CLOCK),
            "Exactly twenty-one copied accepted imports required")
    dependencies.update(restore_extended_clock_acceptances(args.repo, spec, packet, directory, dependencies))
    require(set(dependencies) == {PREFIX, FOUNDATION} | set(SUPPORT) | set(SELECTED) | set(GENERIC) | set(EXTRA) | set(INCOMING) | set(CLOCK) | set(EXTENDED_CLOCK),
            "Exactly thirty-one copied accepted imports required")
    prior_history = dict(dependencies)
    dependencies.update(restore_terminal_history_acceptances(args.repo, spec, packet, directory, prior_history))
    require(set(dependencies) == set(prior_history) | set(TERMINAL_HISTORIES),
            "Exactly thirty-five copied accepted history imports required")
    terminal_context = {name: dependencies[name] for name in [
        FOUNDATION, PREFIX, GENERIC[0], GENERIC[2],
        "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts",
    ]}
    dependencies.update(restore_terminal_acceptance(args.repo, spec, packet, directory, terminal_context))
    require(set(dependencies) == set(prior_history) | set(TERMINAL_HISTORIES) | {TERMINAL},
            "Exactly thirty-six copied accepted imports required")
    finite_context = {**terminal_context, TERMINAL: dependencies[TERMINAL]}
    dependencies.update(restore_finite_terminal_acceptance(args.repo, spec, packet, directory, finite_context))
    require(set(dependencies) == set(prior_history) | set(TERMINAL_HISTORIES) | {TERMINAL, FINITE_TERMINAL},
            "Exactly thirty-seven copied accepted imports required")
    actual_terminal_context = dict(dependencies)
    dependencies.update(restore_actual_terminal_acceptance(args.repo, spec, packet, directory, actual_terminal_context))
    require(set(dependencies) == set(actual_terminal_context) | {ACTUAL_TERMINAL}
            and len(dependencies) == 38,
            "Exactly thirty-eight copied accepted imports required")
    eight_history_context = dict(dependencies)
    dependencies.update(restore_eight_history_acceptance(args.repo, spec, packet, directory, eight_history_context))
    require(set(dependencies) == set(eight_history_context) | {EIGHT_HISTORY}
            and len(dependencies) == 39,
            "Exactly thirty-nine copied accepted imports required")
    dependencies.update(restore_oldest_seventh_acceptance(args.repo, spec, packet, directory, finite_context))
    require(set(dependencies) == set(eight_history_context) | {EIGHT_HISTORY, OLDEST_SEVENTH}
            and len(dependencies) == 40,
            "Exactly forty copied accepted imports required")
    dependencies.update(restore_future_acceptance(args.repo, spec, packet, directory, terminal_context))
    require(set(dependencies) == set(eight_history_context) | {EIGHT_HISTORY, OLDEST_SEVENTH, FUTURE_CORE}
            and len(dependencies) == 41,
            "Exactly forty-one copied accepted imports required")
    oldest_width_thirteen_context = {**terminal_context, FUTURE_CORE: dependencies[FUTURE_CORE]}
    dependencies.update(restore_oldest_width_thirteen_acceptance(
        args.repo, spec, packet, directory, oldest_width_thirteen_context))
    require(set(dependencies) == set(eight_history_context) | {EIGHT_HISTORY, OLDEST_SEVENTH, FUTURE_CORE, OLDEST_WIDTH_THIRTEEN}
            and len(dependencies) == 42,
            "Exactly forty-two copied accepted imports required")
    control = {"schema": "p196-r91-actual-ten-eight-width-eighteen-control-v1", "modules": modules,
               "dependencies": dependencies, "toolchain": spec["toolchain"],
               "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
               "dependency_compilations": 0, "dependency_replays": 0, "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            raw = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": digest(raw)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_ACTUAL_TEN_EIGHT_WIDTH_EIGHTEEN_PACKET_PREPARED_NO_NATIVE_EXECUTION", "modules": MODULES,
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
    parser.add_argument("--a6-archive", type=Path, required=True)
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
