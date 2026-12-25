#!/usr/bin/env python3
"""Prepare the two frozen finite sources and copy two original accepted imports."""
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
ROOT = "research/checkpoints/serotine91-actual196-continuation-verification-20261224"
BRANCH = "research/serotine91-actual196-continuation-verify-20261224"
MODULES = ["P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000",
           "P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor"]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
ANCHOR_IMPORT = "P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls"
SOURCE_COMMIT = "5493c9209c69a1615a7b60f227b69a60154e0a1d"
CARRIER = "f157829d6c63a74b5bdde245592b111718f8c672"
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

def descriptor(repo, pin):
    require(set(pin) == {"commit", "path", "encoding", "bytes", "sha256"},
            "Exact repository-file descriptor required")
    body = git_file(repo, pin["commit"], pin["path"])
    require(pin["encoding"] in {"raw", "base64"}, "Unsupported import encoding")
    if pin["encoding"] == "base64":
        body = base64.b64decode(body, validate=True)
    require(len(body) == pin["bytes"] and digest(body) == pin["sha256"], "Import transport differs")
    return body

def restore_f157_acceptance(repo, spec, directory, packet):
    """Copy original source/object/trace material; execute no proof process."""
    pin = spec["f157_descriptor"]
    descriptor_raw = descriptor(repo, pin)
    require(descriptor_raw == file_bytes(directory / "f157-accepted-import.json"),
            "Frozen independent import descriptor differs")
    desc = json.loads(descriptor_raw)
    require(desc["schema"] == "p196-r91-f157-actualzero-accepted-import-v1"
            and desc["status"] == "ORIGINAL_ACCEPTED_IMPORT_CLOSURE_VERIFIED_COPY_ONLY"
            and desc["module"] == ANCHOR_IMPORT
            and desc["toolchain"] == spec["toolchain"]
            and desc["original_source_commit"] == "05b415150c46f9f9b2b3cd83716baea0f2fc8858",
            "Original accepted anchor identity differs")
    archive_pin = desc["archive"]
    require(archive_pin["commit"] == CARRIER
            and archive_pin["path"] == "research/checkpoints/serotine92-outer11-earlier-controls/evidence/run-51674239828-1/actual-evidence.tar.gz"
            and archive_pin["bytes"] == 5467051
            and archive_pin["sha256"] == "f772db073f2399f7977545735974506131db4408ee010f6b32a6abc26e423dd5",
            "Original f157 archive pin differs")
    # The descriptor records the connector's base64 response encoding.
    # git show returns the original compressed bytes, requiring no decoding.
    archive_raw = git_file(repo, archive_pin["commit"], archive_pin["path"])
    require(len(archive_raw) == archive_pin["bytes"] and digest(archive_raw) == archive_pin["sha256"],
            "Original f157 archive bytes differ")
    member_pins = dict(desc["members"])
    for role in ["source", "object", "trace"]:
        member_pins["foundation_" + role] = desc["accepted_dependency"][role]
    wanted = {row["path"] for row in member_pins.values()}
    require(len(wanted) == len(member_pins) == 19, "Exactly nineteen selected original members required")
    material, observed = {}, {}
    total = 0
    with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r:gz") as archive:
        for item in archive:
            safe_path(item.name)
            require(item.isfile() and item.name not in observed and 0 <= item.size,
                    "Only unique ordinary archive members are permitted")
            total += item.size
            require(len(observed) < 2000 and total <= 64 * 1024**2, "Original archive bounds exceeded")
            raw = archive.extractfile(item).read()
            require(len(raw) == item.size, "Original archive member length differs")
            observed[item.name] = {"bytes": len(raw), "sha256": digest(raw)}
            if item.name in wanted:
                material[item.name] = raw
    require(len(observed) == 182 and set(material) == wanted, "Exact original member set differs")
    for role, row in member_pins.items():
        require(row["kind"] == "repository-tar-member"
                and observed[row["path"]] == {"bytes": row["bytes"], "sha256": row["sha256"]},
                "Original selected member differs: " + role)
    raw = lambda role: material[member_pins[role]["path"]]
    manifest = json.loads(raw("manifest"))
    require(len(manifest) == 181 and set(manifest) == set(observed) - {member_pins["manifest"]["path"]}
            and all(observed[path] == item for path, item in manifest.items()),
            "Original complete SHA256SUMS binding differs")
    acceptance, report, ledger = (json.loads(raw(role)) for role in
                                  ["acceptance", "verification", "original_ledger"])
    require(acceptance["status"] == report["status"] == "passed"
            and acceptance["source_commit"] == report["source_commit"] == desc["original_source_commit"]
            and acceptance["dependency_compilations"] == acceptance["dependency_replays"] == 0
            and acceptance["ledger_manually_changed"] is False,
            "Original acceptance provenance differs")
    require(report["toolchain"] == spec["toolchain"]
            and all(report["phases"][phase]["status"] == "passed"
                    for phase in ["build", "kernel_replay", "axioms", "rules"])
            and report["phases"]["kernel_replay"]["incomplete_count"] == 0
            and report["phases"]["kernel_replay"]["errors"] == [],
            "Original canonical verification did not pass")
    result = acceptance["module_results"][ANCHOR_IMPORT]
    require(result == desc["original_module_result"]
            and result["strict_build"] == result["same_object_official_replay"]
                == result["expanded_imported_type_axiom_audit"] == "passed"
            and result["endpoints"] == desc["endpoints"],
            "Original selected module result differs")
    expected_endpoints = [ANCHOR_IMPORT + ".actual196_second_zero_at_9",
                          ANCHOR_IMPORT + ".actual196_second_zero_at_422"]
    require(desc["endpoints"] == expected_endpoints
            and report["endpoint_audits"]["Actual196OuterElevenActualZeroControls"]["requested"] == expected_endpoints
            and report["endpoint_audits"]["Actual196OuterElevenActualZeroControls"]["observed_axioms"] == desc["axioms"]
            and all(acceptance["axioms"][name] == desc["axioms"][name] == ["propext", "Quot.sound"]
                    for name in expected_endpoints),
            "Original two imported endpoint audits differ")
    checker = json.loads(raw("official_checker"))
    require(checker["source_commit"] == spec["checker_commit"]
            and checker["executable_sha256"] == spec["runtime"]["checker_sha256"]
            and checker["toolchain"] == spec["toolchain"]
            and checker["fresh_clone"] is True and checker["tracked_tree_clean"] is True,
            "Original official checker identity differs")
    receipts = {}
    for receipt_role, log_role in [("build_receipt", "build_log"),
                                   ("imported_audit_receipt", "imported_audit_log"),
                                   ("canonical_receipt", "canonical_log")]:
        record = json.loads(raw(receipt_role))
        require(record["returncode"] == 0 and record["timeout"] is False
                and record["log_sha256"] == digest(raw(log_role)),
                "Original native receipt/log binding differs: " + receipt_role)
        receipts[receipt_role] = record
    require(receipts["build_receipt"]["command"] == ["lake", "build", ANCHOR_IMPORT],
            "Original target build command differs")
    audit_command = receipts["imported_audit_receipt"]["command"]
    require(audit_command == ["lake", "env", "lean", "-DwarningAsError=true",
            "/home/runner/work/_temp/r92-outer11-earlier-controls-evidence/target-imported-type-audit-OuterElevenActualZeroControls.lean"],
            "Original strict imported audit command differs")
    require(receipts["canonical_receipt"]["command"] ==
            ["python3", "tools/verify.py", "--changed", "793c0c948b04a6ad7ff1bdfd664791996b615c65",
             "--report-json", "/home/runner/work/_temp/r92-outer11-earlier-controls-evidence/verification.json"],
            "Original canonical verifier command differs")
    require(raw("toolchain").decode().strip() == spec["toolchain"], "Original toolchain file differs")
    policy_spec = importlib.util.spec_from_file_location("r91_finite_import_policy", directory / "lean_source.py")
    policy = importlib.util.module_from_spec(policy_spec)
    policy_spec.loader.exec_module(policy)
    require(policy.imports(raw("source").decode()) == [FOUNDATION]
            and not any(name.startswith("P196.") for name in policy.imports(raw("foundation_source").decode())),
            "Original selected project-import closure differs")
    foundation_pin = spec["original_foundation_report"]
    foundation_report_raw = git_file(repo, foundation_pin["commit"], foundation_pin["path"])
    require(len(foundation_report_raw) == foundation_pin["bytes"]
            and digest(foundation_report_raw) == foundation_pin["sha256"],
            "Original full92af Foundation report differs")
    foundation_report = json.loads(foundation_report_raw)
    require(foundation_report["status"] == "passed"
            and foundation_report["source_commit"] == foundation_pin["source_commit"]
            and foundation_report["toolchain"] == spec["toolchain"]
            and foundation_report["phases"]["kernel_replay"]["status"] == "passed"
            and foundation_report["phases"]["axioms"]["status"] == "passed",
            "Original Foundation acceptance is absent")
    dependencies = {}
    for name, prefix in [(FOUNDATION, "foundation_"), (ANCHOR_IMPORT, "")]:
        pin = spec["dependencies"][name]
        parts = {suffix: raw(prefix + role) for suffix, role in
                 [(".lean", "source"), (".olean", "object"), (".trace", "trace")]}
        for suffix, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            require(digest(parts[suffix]) == pin[key], "Original dependency identity differs: " + name + suffix)
        key = digest(spec["toolchain"].encode() + parts[".olean"] + parts[".trace"])
        require(key == pin["accepted_key"], "Original accepted replay key differs: " + name)
        require(report["source_modules_sha256"][name] == pin["source_sha256"],
                "Original source-to-report binding differs")
        if name == FOUNDATION:
            require(key == acceptance["reused_import_keys"][name]
                    == desc["accepted_dependency"]["accepted_key"]
                    == foundation_report["phases"]["kernel_replay"]["accepted_module_keys"][name]
                    and foundation_report["source_modules_sha256"][name] == pin["source_sha256"],
                    "Original reused Foundation acceptance key differs")
        else:
            require(key == desc["accepted_key"] == result["accepted_key"]
                    == ledger[name] == report["phases"]["kernel_replay"]["accepted_module_keys"][name],
                    "Original target acceptance/report/ledger key differs")
        for suffix, body in parts.items():
            dest = packet / "work" / (name.replace(".", "/") + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(body)
        dependencies[name] = pin
    provenance = packet / "provenance/f157"
    provenance.mkdir(parents=True)
    for role, row in desc["members"].items():
        if role not in {"source", "object", "trace"}:
            (provenance / Path(row["path"]).name).write_bytes(raw(role))
    (provenance / "f157-accepted-import.json").write_bytes(descriptor_raw)
    (provenance / "original-foundation-report.json").write_bytes(foundation_report_raw)
    save(provenance / "copy-only-receipt.json", {
        "status": "ORIGINAL_ACCEPTED_SOURCE_OBJECT_TRACE_COPIED_UNCHANGED",
        "carrier_commit": CARRIER, "archive_sha256": digest(archive_raw),
        "descriptor_sha256": digest(descriptor_raw), "members_observed": len(observed),
        "original_source_commit": desc["original_source_commit"],
        "dependencies": dependencies, "original_target_accepted_key": result["accepted_key"],
        "dependency_compilations": 0, "dependency_replays": 0,
        "new_mathematical_credit": 0, "ledger_manually_changed": False,
    })
    return dependencies

def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-actual196-continuation-payload-v1",
            "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["schema"] == "p196-r91-actual196-continuation-input-v1"
            and spec["branch"] == BRANCH
            and [row["module"] for row in spec["modules"]] == MODULES,
            "Exact finite source order required")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 3
            and [len(row["endpoints"]) for row in spec["modules"]] == [2, 1],
            "Exactly three intended endpoints required")
    require("PENDING" not in repr(spec), "All source and import descriptors must be complete")
    require(spec["state"] == "READY_FOR_ISOLATED_GATE" and spec["new_native_stages"] == 6,
            "Exact finite packet readiness required")
    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("3db1129917cfde761e6bd8dd88de7b30e6d34c2e", "3f12781214c650a94128da7c6939422e7788ee22902bcb0a10de7db6ddde6a4f"),
             (SOURCE_COMMIT, "f1758b42280e805ff24c8a9b6e31184d38ffe7a1099df27fcfece3bd0334c8b2")],
            "Both reviewed finite mathematical sources must remain unchanged")
    require(set(spec["dependencies"]) == {FOUNDATION, ANCHOR_IMPORT}
            and all(pin["status"] == "ORIGINAL_ACCEPTED_SOURCE_OBJECT_TRACE"
                    for pin in spec["dependencies"].values()),
            "Only two original accepted dependencies required")
    require(spec["dependency_compilations"] == spec["dependency_replays"] == 0,
            "No old dependency execution")
    if os.environ.get("GITHUB_ACTIONS") == "true":
        require(os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong isolated execution branch")
    sources = {}
    for row in spec["modules"]:
        source = file_bytes(directory / safe_path(row["source"]["path"]))
        require(len(source) == row["source"]["bytes"] and digest(source) == row["source"]["sha256"],
                "Frozen mathematical source differs")
        require(git_file(args.repo, row["source"]["original_commit"], row["source"]["original_path"]) == source,
                "Original source byte correspondence differs")
        audit = file_bytes(directory / safe_path(row["audit_path"]))
        require(len(audit) == row["audit"]["bytes"] and digest(audit) == row["audit"]["sha256"]
                and git_file(args.repo, row["audit"]["original_commit"], row["audit"]["original_path"]) == audit,
                "Original full intended-type audit bytes differ")
        require(len(row["type_examples"]) == len(row["endpoints"])
                and row["audit_layout"] == "interleaved", "Frozen interleaved type examples required")
        sources[row["module"]] = source
    packet = args.output / "packet"
    packet.mkdir()
    for name in ["continuation_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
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
            "module": name, "source_sha256": row["source"]["sha256"], "source_bytes": row["source"]["bytes"],
            "original_source_commit": row["source"]["original_commit"],
            "imports": row["imports"], "endpoints": row["endpoints"],
            "type_examples": row["type_examples"], "audit_path": row["audit_path"],
            "audit_header": row["audit_header"], "audit_layout": row["audit_layout"],
            "audit_bytes": row["audit"]["bytes"], "audit_sha256": row["audit"]["sha256"],
        })
    dependencies = restore_f157_acceptance(args.repo, spec, directory, packet)
    control = {
        "schema": "p196-r91-actual196-continuation-control-v1", "modules": modules,
        "dependencies": dependencies, "toolchain": spec["toolchain"],
        "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
        "original_import_descriptor_sha256": spec["f157_descriptor"]["sha256"],
        "dependency_compilations": 0, "dependency_replays": 0, "files": {},
    }
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            body = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(body), "sha256": digest(body)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {
        "status": "EXACT_FINITE_CONTINUATION_PACKET_PREPARED_NO_NATIVE_EXECUTION",
        "modules": MODULES, "control_sha256": control_hash,
        "payload_manifest_sha256": args.expected_manifest, "dependencies": dependencies,
        "native_processes": 0, "source_commit": os.environ.get("GITHUB_SHA"),
    }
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
