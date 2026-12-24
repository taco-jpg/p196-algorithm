#!/usr/bin/env python3
"""Prepare the exact three-module support packet; no native process."""
from __future__ import annotations
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile

ROOT = "research/checkpoints/serotine91-outer-one-support-verification-20261224"
BRANCH = "research/serotine91-outer-one-support-verify-20261224"
MODULES = ["P196.Direct196Nongrowth.OuterOneSupportScalar",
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

def verify_witness_repair(repo, directory, spec, owner_source, source):
    pin = spec["witness_repair"]
    require(pin["status"] == "READY_PINNED_PROOF_REPAIR", "Witness repair remains pending")
    require(descriptor(repo, pin["original"]) == owner_source
            and descriptor(repo, pin["repaired"]) == source, "Original/repaired Witness bytes differ")
    raw = descriptor(repo, pin["proof_diff"])
    require(file_bytes(directory / "WitnessProofRepair.json") == raw, "Frozen Witness proof-diff differs")
    proof = json.loads(raw)
    require(proof["schema"] == "p196-r91-support-witness-proof-repair-v1"
            and proof["source_module"] == MODULES[1] and len(proof["changes"]) == 3
            and proof["original_source"] == {k: pin["original"][k] for k in ["commit", "path", "bytes", "sha256"]}
            and proof["repaired_source"]["sha256"] == digest(source), "Witness repair scope differs")
    text = owner_source.decode()
    for change in proof["changes"]:
        require(set(change) == {"before", "after"} and text.count(change["before"]) == 1,
                "Witness proof-site replacement is not unique")
        text = text.replace(change["before"], change["after"], 1)
    require(text.encode() == source, "Witness differs beyond the three recorded proof sites")
    require(set(pin["failure_files"]) == {"source.lean", "compile.json", "compile.log", "module-result.json"},
            "Exact failed Witness evidence required")
    failed = {name: descriptor(repo, item) for name, item in pin["failure_files"].items()}
    require(failed["source.lean"] == owner_source, "Failed Witness source differs from owner source")
    compile_record, result = json.loads(failed["compile.json"]), json.loads(failed["module-result.json"])
    require(compile_record["stage"] == "compile" and compile_record["status"] == "FAIL"
            and compile_record["exit_code"] == 1
            and compile_record["source_sha256"] == digest(owner_source)
            and compile_record["log_sha256"] == digest(failed["compile.log"])
            and result["status"] == "FAILED" and result["module"] == MODULES[1]
            and result["completed_records"] == []
            and result["source_commit"] == pin["failure_source_commit"]
            and str(result["workflow_run"]) == str(pin["failure_workflow_run"]),
            "Actual failed Witness compilation provenance differs")
    failure = proof["actual_failure"]
    require(failure["commit"] == pin["failure_files"]["compile.log"]["commit"]
            and failure["workflow_run"] == pin["failure_workflow_run"]
            and failure["log_path"] == pin["failure_files"]["compile.log"]["path"]
            and failure["log_bytes"] == len(failed["compile.log"])
            and failure["log_sha256"] == digest(failed["compile.log"]), "Witness failure reference differs")
    artifacts = {"original.lean": owner_source, "proof-repair.json": raw}
    artifacts.update({"failed-" + name: body for name, body in failed.items()})
    return artifacts

def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-outer-one-support-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["branch"] == BRANCH and [r["module"] for r in spec["modules"]] == MODULES,
            "Wrong three-module target scope")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 15, "Fifteen distinct endpoints required")
    require([len(r["endpoints"]) for r in spec["modules"]] == [3, 5, 7],
            "Original per-module endpoint counts differ")
    original_endpoints = json.loads(descriptor(args.repo, spec["original_endpoints"]))
    expected_endpoints = [
        {"module": g["module"], "endpoints": [original_endpoints["namespace"] + "." + n for n in g["names"]]}
        for g in original_endpoints["groups"]
    ]
    require(expected_endpoints == [{"module": r["module"], "endpoints": r["endpoints"]} for r in spec["modules"]],
            "Original fifteen-endpoint inventory differs")
    require(set(spec["dependencies"]) == {PREFIX, FOUNDATION}, "Exactly two old imports required")
    require(spec["dependency_compilations"] == spec["dependency_replays"] == 0, "No old import execution")
    require(all(row["status"] == "READY_ORIGINAL" for row in spec["dependencies"].values()),
            "An original dependency remains pending")
    require(spec["state"] == "READY_FOR_ISOLATED_GATE", "Packet readiness is pending")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong execution branch")
    require(spec["continuation_native_stages"] == 6, "Exactly six continuation stages required")
    sources = {}
    witness_artifacts = {}
    for row in spec["modules"]:
        source = file_bytes(directory / safe_path(row["source"]["path"]))
        require(len(source) == row["source"]["bytes"] and digest(source) == row["source"]["sha256"],
                "Frozen target source identity differs: " + row["module"])
        owner_source = git_file(args.repo, row["source"]["original_commit"], row["source"]["original_path"])
        if row["module"] == MODULES[1]:
            witness_artifacts = verify_witness_repair(args.repo, directory, spec, owner_source, source)
        else:
            require(owner_source == source, "Original source byte correspondence failed")
        require(len(row["type_examples"]) == len(row["endpoints"]), "Explicit intended types required")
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
    for name in ["run_support.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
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
    scalar_reuse = spec["scalar_reuse"]
    require(scalar_reuse["module"] == MODULES[0]
            and scalar_reuse["reused_stages"] == ["compile", "replay"],
            "Only exact completed Scalar stages may be restored")
    history = packet / "provenance/scalar-reuse"
    history.mkdir(parents=True)
    for name, pin in scalar_reuse["files"].items():
        require(len(safe_path(name).parts) == 1, "Historical member must have one safe component")
        with (history / name).open("xb") as handle:
            handle.write(descriptor(args.repo, pin))
    scalar_object = packet / "work" / (MODULES[0].replace(".", "/") + ".olean")
    require(not scalar_object.exists(), "Do not replace a target object")
    shutil.copyfile(history / "object.olean", scalar_object)
    accepted_history = packet / "provenance/scalar-accepted"
    accepted_history.mkdir()
    for name, pin in spec["scalar_acceptance"]["files"].items():
        require(len(safe_path(name).parts) == 1, "Accepted member must have one safe component")
        with (accepted_history / name).open("xb") as handle:
            handle.write(descriptor(args.repo, pin))
    repair_history = packet / "provenance/witness-repair"
    repair_history.mkdir()
    for name, body in witness_artifacts.items():
        with (repair_history / name).open("xb") as handle:
            handle.write(body)
    excerpt = {"status": "EXACT_ORIGINAL_ACCEPTED_IMPORTS_REUSED", "original_report": report_pin,
               "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0,
               "prefix_recovery_provenance": spec["dependencies"][PREFIX]["transport"]["recovery_provenance"]}
    save(packet / "provenance" / "original92af-reuse.json", excerpt)
    control = {"schema": "p196-r91-outer-one-support-control-v1", "modules": modules,
               "scalar_reuse": scalar_reuse, "scalar_acceptance": spec["scalar_acceptance"],
               "witness_repair": spec["witness_repair"], "continuation_native_stages": 6,
               "dependencies": dependencies, "toolchain": spec["toolchain"],
               "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
               "dependency_compilations": 0, "dependency_replays": 0, "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            raw = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": digest(raw)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_SUPPORT_PACKET_PREPARED_NO_NATIVE_EXECUTION", "modules": MODULES,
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
