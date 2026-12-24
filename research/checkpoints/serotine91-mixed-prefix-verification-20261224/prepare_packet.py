#!/usr/bin/env python3
"""Prepare only the exact r91 MixedPredecessorPrefix packet; no native process."""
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

ROOT = "research/checkpoints/serotine91-mixed-prefix-verification-20261224"
BRANCH = "research/serotine91-mixed-prefix-verify-20261224"
MODULE = "P196.Actual196NongrowthAdjacency.MixedPredecessorPrefix"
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

def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-mixed-prefix-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"], "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["module"] == MODULE and spec["branch"] == BRANCH, "Wrong target scope")
    require(len(spec["endpoints"]) == len(set(spec["endpoints"])) == 6, "Six endpoints required")
    require(set(spec["dependencies"]) == {PREFIX, FOUNDATION}, "Two imports required")
    require(spec["dependency_compilations"] == spec["dependency_replays"] == 0, "No import execution")
    pending = [name for name, row in spec["dependencies"].items() if row["status"] != "READY_ORIGINAL"]
    require(not pending, "UNRESOLVED_IMPORTS: " + ", ".join(pending))
    require(spec["state"] == "READY_FOR_ISOLATED_GATE", "Packet activation state is pending")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong execution branch")
    source_pin = spec["source"]
    source = file_bytes(directory / source_pin["path"])
    require(len(source) == source_pin["bytes"] == source_pin["repaired"]["bytes"]
            and digest(source) == source_pin["sha256"] == source_pin["repaired"]["sha256"],
            "Frozen repaired target source differs")
    owner_source = descriptor(args.repo, source_pin["original"])
    require(len(owner_source) == 9000 and digest(owner_source) ==
            "00067a389ce984b8df1042246cbba456c014ce6b79c96d079b62b6274d4c95d8",
            "Original owner source identity differs")
    require(file_bytes(directory / "sources/MixedPredecessorPrefix.original.lean.txt") == owner_source,
            "Preserved original source differs")
    require(descriptor(args.repo, source_pin["repaired"]) == source, "Immutable repaired source differs")
    repair_raw = descriptor(args.repo, source_pin["proof_diff"])
    require(file_bytes(directory / "repair1.json") == repair_raw, "Frozen proof-diff record differs")
    repair = json.loads(repair_raw)
    require(repair["schema"] == "p196-r91-mixed-six-proof-repair-v1"
            and repair["original_source_commit"] == source_pin["original"]["commit"]
            and repair["original_source_sha256"] == source_pin["original"]["sha256"]
            and repair["original_statement_count"] == 6
            and repair["statements_changed"] == repair["imports_changed"] == 0
            and repair["changed_endpoint"] == "no_output_prefix_five_four_zero"
            and repair["original_line"] == 64, "Unexpected proof-repair scope")
    owner_text = owner_source.decode()
    require(owner_text.splitlines()[63] == repair["before"] and owner_text.count(repair["before"]) == 1
            and owner_text.replace(repair["before"], repair["after"], 1).encode() == source,
            "Repaired source is not exactly the recorded single proof-block replacement")
    failed_log = descriptor(args.repo, source_pin["failure_log"])
    require(repair["failure_commit"] == source_pin["failure_log"]["commit"]
            and repair["failure_log"] == source_pin["failure_log"]["path"]
            and repair["compile_exit_code"] == 1 and repair["accepted_endpoint_count"] == 0,
            "Original failed verification provenance differs")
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
    for filename, body in {"owner10-MixedPredecessorPrefix.lean.txt": owner_source,
                           "repair1.json": repair_raw, "original-compile-failure.log": failed_log}.items():
        dest = packet / "provenance" / filename
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(body)
    for name in ["prefix_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py",
                 "ImportedAudit.lean.txt"]:
        shutil.copyfile(directory / name, packet / name)
    target = packet / "work" / (MODULE.replace(".", "/") + ".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(source)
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
    control = {"module": MODULE, "source_sha256": spec["source"]["sha256"],
               "original_source_commit": spec["source"]["original"]["commit"],
               "source_provenance": spec["source"], "imported_audit": spec["imported_audit"],
               "source_bytes": spec["source"]["bytes"], "imports": spec["imports"],
               "endpoints": spec["endpoints"], "dependencies": dependencies,
               "toolchain": spec["toolchain"], "checker_commit": spec["checker_commit"],
               "runtime": spec["runtime"], "dependency_replay_only": [],
               "dependency_replay_reason": "Both original source/object/trace keys match the unchanged full92af accepted report.",
               "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            body = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(body), "sha256": digest(body)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_MIXED_PACKET_PREPARED_NO_NATIVE_EXECUTION", "module": MODULE,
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
