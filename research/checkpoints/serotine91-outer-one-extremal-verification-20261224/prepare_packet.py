#!/usr/bin/env python3
"""Prepare the exact Extremal packet from three accepted imports; no native process."""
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

ROOT = "research/checkpoints/serotine91-outer-one-extremal-verification-20261224"
BRANCH = "research/serotine91-outer-one-extremal-verify-20261224"
MODULE = "P196.Direct196Nongrowth.OuterOneExtremal"
SCALAR = "P196.Direct196Nongrowth.OuterOneSupportScalar"
sys.dont_write_bytecode = True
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

def restore_scalar_acceptance(repo, pin, spec, packet, directory):
    """Copy an already accepted Scalar object and validate its immutable receipts."""
    require(pin["status"] == "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT"
            and isinstance(pin["acceptance"], dict), "PENDING_SCALAR_AUDIT")
    acceptance = pin["acceptance"]
    required = {"publication-manifest.json", "result.json", "control.json", "audit.lean",
                "audit.json", "audit.log", "compile.json", "compile.log",
                "replay.json", "replay.log", "dependency-reuse.json", "runtime-receipt.json"}
    require(set(acceptance["files"]) == required, "Exact Scalar acceptance evidence required")
    provenance = packet / "provenance/scalar-acceptance"
    provenance.mkdir(parents=True)
    raws = {}
    for name, file_pin in acceptance["files"].items():
        require(file_pin["commit"] == acceptance["carrier_commit"]
                and file_pin["encoding"] == "raw"
                and file_pin["path"].startswith(acceptance["publication_root"] + "/"),
                "Scalar acceptance carrier/path differs")
        raws[name] = descriptor(repo, file_pin)
        (provenance / name).write_bytes(raws[name])
    read = lambda name: json.loads(raws[name])
    publication, result, control = (read(n) for n in
        ["publication-manifest.json", "result.json", "control.json"])
    require(publication["source_commit"] == acceptance["source_commit"]
            and publication["workflow_run"] == acceptance["workflow_run"]
            and publication["branch"] == "research/serotine91-outer-one-support-verify-20261224",
            "Scalar publication source/run differs")
    for name, file_pin in acceptance["files"].items():
        if name != "publication-manifest.json":
            rel = file_pin["path"][len(acceptance["publication_root"]) + 1:]
            require(publication["files"][rel] ==
                    {"bytes": file_pin["bytes"], "sha256": file_pin["sha256"]},
                    "Scalar publication member binding differs")
    entries = [row for row in publication["accepted_modules"] if row["module"] == SCALAR]
    require(len(entries) == 1 and entries[0]["result_sha256"] == digest(raws["result.json"]),
            "Scalar has no independently retained full acceptance")
    endpoints = ["P196.Direct196Nongrowth.OuterOneSupport." + name for name in
                 ["scalar_sound", "scalar_complete", "supportedPairs_count"]]
    require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
            and result["module"] == SCALAR and result["endpoints"] == endpoints
            and result["source_commit"] == acceptance["source_commit"]
            and str(result["workflow_run"]) == str(acceptance["workflow_run"])
            and result["control_sha256"] == digest(raws["control.json"])
            and result["native_processes"] == 1 and result["reused_stage_count"] == 2
            and result["dependency_compilations"] == result["dependency_replays"] == 0,
            "Scalar strict/replay/type-audit acceptance is incomplete")
    require(entries[0]["endpoints"] == endpoints
            and all(name in publication["accepted_endpoints"] for name in endpoints),
            "Scalar accepted endpoint inventory differs")
    row = control["modules"][0]
    require(row["module"] == SCALAR and row["imports"] == ["Std"]
            and row["source_sha256"] == result["source_sha256"] == pin["source_sha256"]
            and row["source_bytes"] == pin["source_bytes"]
            and result["object_sha256"] == pin["object_sha256"]
            and result["explicit_type_examples"] == row["type_examples"]
            and entries[0]["explicit_type_examples"] == row["type_examples"],
            "Scalar source/object/full-type binding differs")
    original_dependencies = {
        name: {key: spec["dependencies"][name][key] for key in
               ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
        for name in [FOUNDATION, PREFIX]}
    require(control["dependencies"] == original_dependencies
            and all(control[key] == spec[key] for key in ["toolchain", "checker_commit", "runtime"]),
            "Scalar accepted dependency/runtime identity differs")
    audit = "import " + SCALAR + "\nopen P196.Direct196Nongrowth.OuterOneSupport\n"
    audit += "set_option autoImplicit false\n\n" + "\n".join(row["type_examples"]) + "\n"
    audit += "".join("#print axioms " + name + "\n" for name in endpoints)
    require(raws["audit.lean"] == audit.encode()
            and len(raws["audit.lean"]) == pin["corrected_audit_bytes"]
            and digest(raws["audit.lean"]) == result["audit_sha256"] == pin["corrected_audit_sha256"],
            "Scalar corrected explicit imported audit differs")
    history = pin["completed_stage_reference"]
    old = control["scalar_reuse"]
    require(all(old[key] == history[key] for key in
                ["source_commit", "workflow_run", "original_control_sha256",
                 "original_audit_sha256", "carrier_commit"])
            and all(old["files"][name] == file_pin for name, file_pin in history["files"].items()),
            "Scalar historical completed-stage origin differs")
    helper_spec = importlib.util.spec_from_file_location("r91_extremal_receipt_helper",
                                                        directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    require(helper.NATIVE_PROCESSES == 0, "Receipt inspection must not launch native proof processes")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    require(len(result["records"]) == 3, "Exactly three completed Scalar logical stages required")
    for index, stage in enumerate(["compile", "replay", "audit"]):
        record = read(stage + ".json")
        work = Path(record["cwd"])
        source = work / (SCALAR.replace(".", "/") + ".lean")
        obj = source.with_suffix(".olean")
        audit_path = work.parent / "modules/00-OuterOneSupportScalar/ImportedAudit.lean"
        commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                    [checker, "-v", SCALAR],
                    [compiler, "-DwarningAsError=true", "-j1", str(audit_path)]]
        old_stage = index < 2
        expected_audit = history["original_audit_sha256"] if old_stage else pin["corrected_audit_sha256"]
        expected_dependency = history["files"]["dependency-reuse.json"]["sha256"] if old_stage \
                              else digest(raws["dependency-reuse.json"])
        require(record == result["records"][index]
                and record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                and record["command"] == commands[index]
                and record["cwd"] == record["LEAN_PATH"] and record["LEAN_NUM_THREADS"] == "1"
                and record["limits"] == helper.LIMITS
                and record["source_sha256"] == pin["source_sha256"]
                and record["object_sha256"] == pin["object_sha256"]
                and record["object_bytes"] == pin["object_bytes"]
                and record["audit_source_sha256"] == expected_audit
                and record["dependency_reuse_sha256"] == expected_dependency
                and record["log_sha256"] == digest(raws[stage + ".log"]),
                "Scalar strict/replay/audit receipt differs: " + stage)
        if stage in {"replay", "audit"}:
            require(record["input_object_sha256"] == pin["object_sha256"],
                    "Scalar replay/audit did not consume the same emitted object")
        origin = result["stage_origins"][stage]
        if old_stage:
            for suffix in [".json", ".log"]:
                file_pin = history["files"][stage + suffix]
                require(len(raws[stage + suffix]) == file_pin["bytes"]
                        and digest(raws[stage + suffix]) == file_pin["sha256"],
                        "Historical Scalar completed bytes were rewritten")
            expected_origin = {"kind": "reused-completed-stage", "source_commit": history["source_commit"],
                               "workflow_run": str(history["workflow_run"]),
                               "control_sha256": history["original_control_sha256"],
                               "audit_source_sha256": history["original_audit_sha256"],
                               "receipt": history["files"][stage + ".json"],
                               "log": history["files"][stage + ".log"]}
        else:
            expected_origin = {"kind": "current-run", "source_commit": acceptance["source_commit"],
                               "workflow_run": str(acceptance["workflow_run"]),
                               "audit_source_sha256": pin["corrected_audit_sha256"]}
        require(origin == expected_origin, "Scalar historical/current stage provenance differs")
    axioms = helper.parse_axioms(raws["audit.log"].decode(), endpoints)
    require(axioms == result["axioms"], "Scalar imported axiom audit differs")
    reuse = read("dependency-reuse.json")
    require(reuse["original_dependencies"] == original_dependencies
            and reuse["accepted_new_dependencies"] == []
            and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
            "Scalar audit reused different dependencies")
    runtime = read("runtime-receipt.json")
    require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
            and runtime["native_processes_launched"] == 0
            and all(runtime[key] == spec["runtime"][key] for key in
                    ["manifest_sha256", "export_receipt_sha256"]),
            "Scalar accepted runtime hydration differs")
    material = {".lean": descriptor(repo, pin["source"]), ".olean": descriptor(repo, pin["object"])}
    for ext, kind in [(".lean", "source"), (".olean", "object")]:
        require(len(material[ext]) == pin[kind + "_bytes"]
                and digest(material[ext]) == pin[kind + "_sha256"],
                "Scalar source/object transport differs")
        published_path = "new-targets/" + SCALAR.replace(".", "/") + ext
        require(publication["files"][published_path] ==
                {"bytes": pin[kind + "_bytes"], "sha256": pin[kind + "_sha256"]},
                "Scalar acceptance does not bind the restored object")
    return material, {"status": pin["status"], "source_sha256": pin["source_sha256"],
                      "object_sha256": pin["object_sha256"],
                      "acceptance_result_sha256": digest(raws["result.json"]),
                      "acceptance_publication_sha256": digest(raws["publication-manifest.json"]),
                      "acceptance_origin": acceptance,
                      "dependency_compilations": 0, "dependency_replays": 0}

def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-outer-one-extremal-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"], "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["schema"] == "p196-r91-outer-one-extremal-input-v1"
            and spec["module"] == MODULE and spec["branch"] == BRANCH, "Wrong target scope")
    require(spec["imports"] == [SCALAR, PREFIX], "Exact direct imports required")
    require(len(spec["endpoints"]) == len(set(spec["endpoints"])) == 6
            and len(spec["type_examples"]) == 6, "Six endpoints and six full type examples required")
    require(set(spec["dependencies"]) == {SCALAR, PREFIX, FOUNDATION}, "Three imports required")
    require(spec["dependency_compilations"] == spec["dependency_replays"] == 0, "No import execution")
    require(all(spec["dependencies"][name]["status"] == "READY_ORIGINAL" for name in [PREFIX, FOUNDATION]),
            "Original Prefix/Foundation imports must remain accepted")
    require(spec["dependencies"][SCALAR]["status"] == "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT"
            and spec["dependencies"][SCALAR]["acceptance"] is not None, "PENDING_SCALAR_AUDIT")
    require(spec["state"] == "READY_FOR_ISOLATED_GATE", "Packet activation state is pending")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong execution branch")
    source = file_bytes(directory / spec["source"]["path"])
    require(len(source) == spec["source"]["bytes"] == 8849
            and digest(source) == spec["source"]["sha256"]
            == "ef84a610cc70a67a4f0748c0adea57b5aa84e3c6ed91091180a835c56f982ccc",
            "Exact two-site repaired Extremal source differs")
    repair_raw = file_bytes(directory / "repair2.json")
    require(spec["proof_repair"]["path"] == "repair2.json"
            and len(repair_raw) == spec["proof_repair"]["bytes"]
            and digest(repair_raw) == spec["proof_repair"]["sha256"], "Exact repair-chain metadata differs")
    repair = json.loads(repair_raw)
    previous_pin = repair["previous_repair_metadata"]
    previous_raw = file_bytes(directory / "repair1.json")
    require(previous_pin["path"] == "repair1.json"
            and len(previous_raw) == previous_pin["bytes"] == 1600
            and digest(previous_raw) == previous_pin["sha256"]
            == "73e73f86baf85431807e2fb7d9fdbf7b2b19f1e1ed79dce267fc58ee343c03bd",
            "First proof-repair record must remain unchanged")
    previous = json.loads(previous_raw)
    owner_source = git_file(args.repo, spec["source"]["original_commit"], spec["source"]["original_path"])
    require(owner_source == file_bytes(directory / "sources/OuterOneExtremal.original.lean.txt")
            and len(owner_source) == repair["original_source"]["bytes"] == 8823
            and digest(owner_source) == repair["original_source"]["sha256"]
            == "acf8e56761a236e570711aaa07dd203c2f8174eaa9c35929e972e6d86267bcb2"
            and repair["original_source"] == previous["original_source"]
            and repair["original_source"]["commit"] == spec["source"]["original_commit"]
            and repair["original_source"]["path"] == spec["source"]["original_path"],
            "Original reviewed source identity differs")
    intermediate_pin = repair["intermediate_source"]
    intermediate = file_bytes(directory / "sources/OuterOneExtremal.r1.lean.txt")
    require(intermediate_pin["preserved_path"] == "sources/OuterOneExtremal.r1.lean.txt"
            and len(intermediate) == intermediate_pin["bytes"] == 8842
            and digest(intermediate) == intermediate_pin["sha256"]
            == "d63178c3300364aac990c45d5e029d9f507f3afdf43e63082cab895f0097e527"
            and previous["repaired_source"]["sha256"] == intermediate_pin["sha256"]
            and intermediate_pin["commit"] == "788a4307d4baf032984df14cc0459a06225ee1e6"
            and intermediate == git_file(args.repo, intermediate_pin["commit"], intermediate_pin["path"]),
            "Exact intermediate failed source must remain intact")
    old_line = "  · unfold scalarFirst scalarSecond at he ⊢"
    new_lines = "  · unfold scalarFirst scalarSecond at he\n    unfold scalarFirst"
    old_refine = "        refine ⟨rfl, ?_, hten, ?_⟩"
    new_refine = "        refine ⟨True.intro, ?_, hten, ?_⟩"
    require(repair["proof_deltas"] == [{"before": old_line, "after": new_lines},
                                      {"before": old_refine, "after": new_refine}]
            and previous["proof_delta"] == repair["proof_deltas"][0]
            and owner_source.decode().count(old_line) == 1
            and intermediate == owner_source.decode().replace(old_line, new_lines, 1).encode()
            and intermediate.decode().count(old_refine) == 1
            and source == intermediate.decode().replace(old_refine, new_refine, 1).encode()
            and repair["repaired_source"]["path"] == spec["source"]["path"]
            and repair["repaired_source"]["bytes"] == spec["source"]["bytes"]
            and repair["repaired_source"]["sha256"] == spec["source"]["sha256"],
            "Only the two reported proof-site repairs are allowed")
    failures = repair["actual_failures"]
    require(len(failures) == 2 and failures[0] == previous["actual_failure"],
            "Both actual failure records are required")
    diagnostics = {}
    expected_failures = [
        ("actual-failure.log", "2776bc8fdc6a1fec49c28e7203d44d60697cdec8", 978,
         "cf5cdb351f8f4afade2059d3df14366edf6515de38cf5e44074f2c5bbb6f61cc"),
        ("actual-failure2.log", "62a774a3905c5ae7b39f836103f8116bf4cfd443", 952,
         "52cf56f777c176c0f89c549f754ab42d169e6c270996025b70385aee135a6c0c")]
    for (name, commit, size, expected_hash), failure in zip(expected_failures, failures):
        diagnostic = file_bytes(directory / name)
        require(len(diagnostic) == failure["log_bytes"] == size
                and digest(diagnostic) == failure["log_sha256"] == expected_hash
                and failure["commit"] == commit
                and diagnostic == git_file(args.repo, commit, failure["log_path"]),
                "Actual failed diagnostic must remain intact: " + name)
        diagnostics[name] = diagnostic
    audit = file_bytes(directory / "ImportedAudit.lean.txt")
    audit_pin = spec["imported_audit"]
    require(audit_pin["path"] == "ImportedAudit.lean.txt"
            and audit_pin["full_type_examples"] == 6 and audit_pin["axiom_endpoints"] == spec["endpoints"]
            and len(audit) == audit_pin["bytes"] and digest(audit) == audit_pin["sha256"],
            "Exact full-type audit pin differs")
    report_pin = spec["original_report"]
    report_raw = git_file(args.repo, report_pin["commit"], report_pin["path"])
    require(len(report_raw) == report_pin["bytes"] and digest(report_raw) == report_pin["sha256"],
            "Original full92af report differs")
    report = json.loads(report_raw)
    require(report["status"] == "passed" and report["source_commit"] == report_pin["source_commit"]
            and report["toolchain"] == spec["toolchain"]
            and report["phases"]["kernel_replay"]["status"] == "passed"
            and report["phases"]["axioms"]["status"] == "passed",
            "Original full92af acceptance is missing")
    original73 = args.output / "original73"
    restore_original73(args.repo, spec["original73"], original73)
    packet = args.output / "packet"
    packet.mkdir()
    repair_dir = packet / "provenance/target-proof-repair"
    repair_dir.mkdir(parents=True)
    (repair_dir / "repair2.json").write_bytes(repair_raw)
    (repair_dir / "repair1.json").write_bytes(previous_raw)
    (repair_dir / "original-source.lean").write_bytes(owner_source)
    (repair_dir / "intermediate-source.lean").write_bytes(intermediate)
    for name, raw in diagnostics.items():
        (repair_dir / name).write_bytes(raw)
    for name in ["extremal_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py",
                 "ImportedAudit.lean.txt"]:
        shutil.copyfile(directory / name, packet / name)
    target = packet / "work" / (MODULE.replace(".", "/") + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(source)
    dependencies = {}
    for name in [FOUNDATION, PREFIX]:
        pin = spec["dependencies"][name]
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
            material, recovery_files = restore_repository_tar(args.repo, transport, pin)
            for filename, body in recovery_files.items():
                dest = packet / "provenance" / filename
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(body)
        for ext, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            require(digest(material[ext]) == pin[key], "Dependency identity differs: " + name + ext)
            dest = packet / "work" / (name.replace(".", "/") + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(material[ext])
        recomputed = digest(spec["toolchain"].encode() + material[".olean"] + material[".trace"])
        require(recomputed == pin["accepted_key"], "Original canonical replay key differs: " + name)
        dependencies[name] = {key: pin[key] for key in
                             ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
    excerpt = {"status": "EXACT_ORIGINAL_ACCEPTED_IMPORTS_REUSED", "original_report": report_pin,
               "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0}
    save(packet / "provenance" / "original92af-reuse.json", excerpt)
    scalar_material, scalar_binding = restore_scalar_acceptance(
        args.repo, spec["dependencies"][SCALAR], spec, packet, directory)
    for ext, raw in scalar_material.items():
        dest = packet / "work" / (SCALAR.replace(".", "/") + ext)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    dependencies[SCALAR] = scalar_binding
    control = {"module": MODULE, "source_sha256": spec["source"]["sha256"],
               "original_source_commit": spec["source"]["original_commit"],
               "proof_repair": spec["proof_repair"],
               "source_bytes": spec["source"]["bytes"], "imports": spec["imports"],
               "endpoints": spec["endpoints"], "type_examples": spec["type_examples"],
               "imported_audit": spec["imported_audit"], "dependencies": dependencies,
               "toolchain": spec["toolchain"], "checker_commit": spec["checker_commit"],
               "runtime": spec["runtime"], "dependency_replay_only": [],
               "dependency_compilations": 0, "dependency_replays": 0,
               "dependency_replay_reason": "Two original full92af imports plus the separately accepted Scalar object are copied by exact immutable identity.",
               "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            body = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(body), "sha256": digest(body)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_EXTREMAL_PACKET_PREPARED_NO_NATIVE_EXECUTION", "module": MODULE,
              "source_sha256": digest(source), "control_sha256": control_hash,
              "payload_manifest_sha256": args.expected_manifest, "dependencies": dependencies,
              "native_processes": 0, "source_commit": os.environ.get("GITHUB_SHA")}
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
