#!/usr/bin/env python3
"""Prepare the two unfinished targets and preserve prior Sharpness acceptance without rerunning it."""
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

ROOT = "research/checkpoints/serotine91-five-prefix-controls-verification-20261224"
BRANCH = "research/serotine91-five-prefix-controls-verify-20261224"
MODULES = [
    "P196.Direct196Nongrowth.NeighborFivePortCycles",
    "P196.Direct196Nongrowth.FivePrefixCarryCouplingControl"
]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
GENERIC = [
    "P196.Agent104P620Witness.PrefixInverse",
    "P196.Agent104P620Witness.PrefixCertificate"
]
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

def retain_accepted_sharpness(repo, spec, packet, directory, dependencies):
    """Retain the historical accepted target verbatim, outside the current work closure."""
    pin = spec["retained_sharpness"]
    name = "P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness"
    folder = "modules/00-OuterOne1715NeighborFifthSharpness"
    source_rel = "actual-files/P196/Direct196Nongrowth/OuterOne1715NeighborFifthSharpness.lean"
    object_rel = source_rel[:-5] + ".olean"
    carrier = "c031fe109a2429fcc40bea11b415445049eb6b93"
    root = "reports/research/Serotine91FivePrefixControls/51686104763_1"
    require(pin["carrier_commit"] == carrier and pin["publication_root"] == root
            and pin["module"] == name and pin["folder"] == folder
            and pin["source_commit"] == "62196794417bbcc821b15b5faa16d9489264697f"
            and pin["workflow_run"] == "51686104763"
            and pin["current_native_calls"] == 0 and pin["current_work_import"] is False,
            "Exact historical Sharpness acceptance required")
    expected = {"publication-manifest.json", "prepared-control.json", "runtime-receipt.json",
                folder + "/result.json", folder + "/ImportedAudit.lean", source_rel, object_rel}
    expected |= {folder + "/evidence/" + leaf for leaf in
                 ["control.json", "dependency-reuse.json", "compile.json", "compile.log",
                  "replay.json", "replay.log", "audit.json", "audit.log"]}
    require(set(pin["files"]) == expected and len(expected) == 15,
            "Exactly fifteen historical acceptance files required")
    output = packet / "provenance/accepted-sharpness"
    material = {}
    for relative, descriptor_pin in pin["files"].items():
        require(descriptor_pin["commit"] == carrier
                and descriptor_pin["path"] == root + "/" + relative
                and descriptor_pin["encoding"] == "raw", "Historical origin differs")
        raw = descriptor(repo, descriptor_pin)
        dest = output / safe_path(relative)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as handle:
            handle.write(raw)
        material[relative] = raw
    publication = json.loads(material["publication-manifest.json"])
    require(publication["status"] == publication["gate_status"] == "FAILED"
            and publication["validation_errors"] == []
            and publication["source_commit"] == pin["source_commit"]
            and str(publication["workflow_run"]) == pin["workflow_run"]
            and len(publication["accepted_modules"]) == 1,
            "Historical overall failure and sole accepted target must remain distinct")
    for relative, raw in material.items():
        if relative != "publication-manifest.json":
            require(publication["files"][relative] ==
                    {"bytes": len(raw), "sha256": digest(raw)},
                    "Historical publication member differs")
    result = json.loads(material[folder + "/result.json"])
    control = json.loads(material["prepared-control.json"])
    row = json.loads(material[folder + "/evidence/control.json"])
    entry = publication["accepted_modules"][0]
    require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
            and result["module"] == entry["module"] == row["module"] == name
            and result["source_commit"] == pin["source_commit"]
            and str(result["workflow_run"]) == pin["workflow_run"]
            and result["original_source_commit"] == row["original_source_commit"] ==
                "7cce331ffcfd4f1734b250c431bc7764de1461fa"
            and result["native_processes"] == 3
            and result["dependency_compilations"] == result["dependency_replays"] == 0,
            "Original accepted result identity differs")
    require(entry["result_path"] == folder + "/result.json"
            and entry["result_sha256"] == digest(material[folder + "/result.json"])
            and entry["endpoints"] == result["endpoints"] == row["endpoints"] == pin["expected_endpoints"]
            and len(result["endpoints"]) == result["full_type_examples"] == 3
            and entry["explicit_type_examples"] == result["explicit_type_examples"] == row["type_examples"],
            "Historical endpoint/full-type acceptance differs")
    require(control["modules"][0] == row and control["dependencies"] == dependencies
            and control["dependency_compilations"] == control["dependency_replays"] == 0
            and all(control[key] == spec[key] for key in ["toolchain", "checker_commit", "runtime"])
            and digest(material["prepared-control.json"]) == result["control_sha256"]
            and control["files"]["controls_gate.py"]["sha256"] == result["driver_sha256"],
            "Historical control, runtime or copied imports differ")
    require(len(material[source_rel]) == row["source_bytes"] == 3710
            and digest(material[source_rel]) == row["source_sha256"] == result["source_sha256"] ==
                entry["source_sha256"] ==
                "53cb5b8b14a91d197a90737a303e8c85049e760f8c6c5a330100e21c3fbb1b98"
            and len(material[object_rel]) == result["object_bytes"] == 86624
            and digest(material[object_rel]) == result["object_sha256"] == entry["object_sha256"] ==
                "a7481b7d60fdf8e73154f3c56fb4553ef5bac1293e0b65d769d3c0720b0382a2",
            "Historical source or emitted object differs")
    audit = material[folder + "/ImportedAudit.lean"]
    expected_audit = (row["audit_header"] + "\n".join(row["type_examples"]) + "\n" +
                      "".join("#print axioms " + endpoint + "\n" for endpoint in row["endpoints"]))
    require(row.get("audit_layout", "batched") == "batched"
            and audit.decode() == expected_audit and len(audit) == row["audit_bytes"] == 2684
            and digest(audit) == row["audit_sha256"] == result["audit_sha256"] ==
                "4e86c44000925d2566e20e34b259129a218c8785d59f385be83c744e36e2c546",
            "Original three explicit type examples and axiom audit differ")
    reuse_raw = material[folder + "/evidence/dependency-reuse.json"]
    reuse = json.loads(reuse_raw)
    require(reuse["original_dependencies"] == dependencies and reuse["accepted_prior_targets"] == []
            and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
            "Historical import provenance differs")
    helper_spec = importlib.util.spec_from_file_location("r129_historical_receipt_parser",
                                                       directory / "successor_gate.py")
    helper = importlib.util.module_from_spec(helper_spec)
    helper_spec.loader.exec_module(helper)
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    old_root = "/home/runner/work/_temp/r91-five-controls-run"
    old_work = old_root + "/work"
    old_source = old_work + "/" + name.replace(".", "/") + ".lean"
    old_object = old_source[:-5] + ".olean"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", old_object, old_source],
                [checker, "-v", name],
                [compiler, "-DwarningAsError=true", "-j1", old_root + "/" + folder + "/ImportedAudit.lean"]]
    require(len(result["records"]) == 3, "Three historical actual records required")
    for stage, command, record in zip(["compile", "replay", "audit"], commands, result["records"]):
        require(json.loads(material[folder + "/evidence/" + stage + ".json"]) == record
                and record["stage"] == stage and record["status"] == "PASS"
                and record["exit_code"] == 0 and record["command"] == command
                and record["cwd"] == record["LEAN_PATH"] == old_work
                and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == helper.LIMITS,
                "Historical actual stage command/limits differ")
        require(record["source_sha256"] == result["source_sha256"]
                and record["object_sha256"] == result["object_sha256"]
                and record["object_bytes"] == result["object_bytes"]
                and record["audit_source_sha256"] == result["audit_sha256"]
                and record["dependency_reuse_sha256"] == digest(reuse_raw)
                and record["log_sha256"] == digest(material[folder + "/evidence/" + stage + ".log"]),
                "Historical actual stage bindings differ")
        if stage in {"replay", "audit"}:
            require(record["input_object_sha256"] == result["object_sha256"],
                    "Historical replay/audit must bind the same emitted object")
    axioms = helper.parse_axioms(material[folder + "/evidence/audit.log"].decode(), result["endpoints"])
    require(axioms == result["axioms"] and helper.NATIVE_PROCESSES == 0,
            "Historical imported axioms differ or a forbidden proof process occurred")
    for suffix in [".lean", ".olean", ".trace"]:
        require(not (packet / "work" / (name.replace(".", "/") + suffix)).exists(),
                "Historical Sharpness must remain outside the work closure")
    return {"status": "HISTORICAL_ACCEPTANCE_RETAINED_VERBATIM_NO_NEW_PROOF_EXECUTION",
            "carrier_commit": carrier, "publication_root": root, "module": name,
            "source_commit": result["source_commit"], "workflow_run": result["workflow_run"],
            "source_sha256": result["source_sha256"], "object_sha256": result["object_sha256"],
            "result_sha256": digest(material[folder + "/result.json"]),
            "endpoints": result["endpoints"], "explicit_type_examples": result["explicit_type_examples"],
            "original_native_processes": result["native_processes"],
            "current_native_calls": 0, "working_import": False,
            "retained_files": {relative: {"bytes": len(raw), "sha256": digest(raw)}
                               for relative, raw in material.items()}}

def prepare(args):
    require(not args.output.exists(), "Every preparation requires a fresh output")
    args.output.mkdir(parents=True, mode=0o700)
    directory = args.repo / ROOT
    manifest_raw = file_bytes(directory / "payload_manifest.json")
    require(digest(manifest_raw) == args.expected_manifest, "Payload manifest differs")
    manifest = json.loads(manifest_raw)
    require(manifest["schema"] == "p196-r91-five-prefix-controls-payload-v1", "Unexpected manifest schema")
    for name, pin in manifest["files"].items():
        body = file_bytes(directory / safe_path(name))
        require(len(body) == pin["bytes"] and digest(body) == pin["sha256"],
                "Frozen payload differs: " + name)
    require(digest(file_bytes(Path(__file__))) == manifest["files"]["prepare_packet.py"]["sha256"],
            "Preparation controller differs")
    spec = json.loads(file_bytes(directory / "input.json"))
    require(spec["branch"] == BRANCH and [r["module"] for r in spec["modules"]] == MODULES,
            "Exact remaining model3 then carry-control1 target order required")
    endpoints = [name for row in spec["modules"] for name in row["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 4, "Four distinct endpoints required")
    require([len(r["endpoints"]) for r in spec["modules"]] == [3, 1],
            "Original per-module endpoint counts differ")
    require("PENDING" not in repr(spec), "Frozen source, full-type audit and independent review are required")
    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("67fa58634502b7bd05b6e6f0f315a4dc6b338216",
              "5fccf80f16d14cb8d6b81e4e16a36335cf59c6bacce39a4fed9f120ee92e8e46"),
             ("a20ff05fcff2ff4d47eacab825522d18c3077499",
              "5c9bb09780aba4fcc0cab87fe97509f152a02636f00df94f08406b0cda75a68c")],
            "Only the frozen one-line Cycle repair and unchanged carry-control source are permitted")
    require(set(spec["dependencies"]) == {FOUNDATION}, "Exactly the original Foundation import required")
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
    repair = json.loads(file_bytes(directory / "repairs/NeighborFivePortCycles.r2.json"))
    require(repair["status"] == "SOURCE_REPAIR_UNCOMPILED_AFTER_ACTUAL_FAILURE"
            and repair["module"] == MODULES[0], "Exact actual-error Cycle repair required")
    original = repair["original"]
    require(original["commit"] == "c031fe109a2429fcc40bea11b415445049eb6b93"
            and original["path"] ==
                "reports/research/Serotine91FivePrefixControls/51686104763_1/frozen-input/sources/NeighborFivePortCycles.lean.txt"
            and original["sha256"] == "c103ed71dfc459b500eda9b38e1af682d1094e6042d9f0feeb1c3cf94e41b2a4"
            and original["bytes"] == 12576, "Actual failed source identity differs")
    old_source = git_file(args.repo, original["commit"], original["path"])
    require(len(old_source) == original["bytes"] and digest(old_source) == original["sha256"],
            "Actual failed source retention differs")
    replacement = repair["exact_replacement"]
    require(replacement["before"] ==
                "  simp only [remainingRoots, List.mem_cons, List.mem_singleton] at hp"
            and replacement["after"] ==
                "  simp only [remainingRoots, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp"
            and replacement["occurrences"] == 1
            and old_source.count(replacement["before"].encode()) == 1,
            "Only the unique empty-membership simplification may change")
    require(old_source.replace(replacement["before"].encode(), replacement["after"].encode()) ==
            sources[MODULES[0]], "Statements, data, Edge proofs and other source bytes must stay unchanged")
    failure = repair["actual_failure"]
    require(failure["carrier"] == "c031fe109a2429fcc40bea11b415445049eb6b93"
            and failure["source_commit"] == "62196794417bbcc821b15b5faa16d9489264697f"
            and failure["workflow_run"] == 51686104763 and failure["module_status"] == "FAILED",
            "Actual failed Cycle attempt must remain a failure")
    log = file_bytes(directory / "repairs/CycleR1Compile.log")
    receipt_raw = file_bytes(directory / "repairs/CycleR1Compile.json")
    receipt = json.loads(receipt_raw)
    require(len(log) == failure["log"]["bytes"] == 716
            and digest(log) == failure["log"]["sha256"] ==
                "a362beccbcb761f9bf122307ce50d6f3184ad612638332c7904e0c573445fc18"
            and len(receipt_raw) == failure["receipt"]["bytes"] == 1082
            and digest(receipt_raw) == failure["receipt"]["sha256"] ==
                "1e5eb551dd989864952545c19c182d5af90d79f8184f5785cd57076797c282c7"
            and receipt["status"] == "FAIL" and receipt["exit_code"] == 1
            and receipt["source_sha256"] == original["sha256"]
            and receipt["audit_source_sha256"] == spec["modules"][0]["audit"]["sha256"]
            and receipt["log_sha256"] == digest(log), "Actual Cycle error evidence differs")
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
    for name in ["controls_gate.py", "successor_gate.py", "lean_source.py", "consumer_runtime_hydrate.py"]:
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
        require(name == FOUNDATION
                and report["source_modules_sha256"][name] == pin["source_sha256"]
                and report["phases"]["kernel_replay"]["accepted_module_keys"][name] == pin["accepted_key"],
                "Original accepted Foundation source/key differs")
        transport = pin["transport"]
        require(transport == {"kind": "original73-packet", "prefix": "work/P196/Foundations/LychrelDigitSums"},
                "Foundation transport differs")
        material = {ext: file_bytes(original73 / (transport["prefix"] + ext))
                    for ext in [".lean", ".olean", ".trace"]}
        for ext, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            require(digest(material[ext]) == pin[key], "Dependency identity differs: " + name + ext)
            dest = packet / "work" / (name.replace(".", "/") + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as handle:
                handle.write(material[ext])
        recomputed = digest(spec["toolchain"].encode() + material[".olean"] + material[".trace"])
        require(recomputed == pin["accepted_key"], "Original canonical replay key differs: " + name)
        dependencies[name] = {key: pin[key] for key in
                             ["source_sha256", "object_sha256", "trace_sha256", "accepted_key"]}
    provenance = packet / "provenance" / "foundation-original"
    provenance.mkdir(parents=True)
    original73_manifest = git_file(args.repo, spec["original73"]["commit"],
                                   spec["original73"]["directory"] + "/manifest.json")
    require(digest(original73_manifest) == spec["original73"]["manifest_sha256"],
            "Retained original73 manifest differs")
    originals = {"full92af-verification.json": report_raw,
                 "original73-control.json": file_bytes(original73 / "control.json"),
                 "original73-manifest.json": original73_manifest}
    for name, raw in originals.items():
        with (provenance / name).open("xb") as handle:
            handle.write(raw)
    save(provenance / "selected-reuse.json", {
        "status": "EXACT_ORIGINAL_ACCEPTED_FOUNDATION_COPIED",
        "original_report": report_pin, "original73": spec["original73"],
        "selected_module_count": 1, "selected_dependencies": dependencies,
        "retained_provenance": {name: {"bytes": len(raw), "sha256": digest(raw)}
                                for name, raw in originals.items()},
        "dependency_compilations": 0, "dependency_replays": 0,
    })
    dependencies.update(restore_a6_selected(args.repo, spec, packet, report, args.a6_archive))
    require(set(dependencies) == {FOUNDATION} | set(GENERIC), "Exact three-old import closure differs")
    retained_sharpness = retain_accepted_sharpness(args.repo, spec, packet, directory, dependencies)
    control = {"schema": "p196-r91-five-prefix-controls-control-v1", "modules": modules,
               "dependencies": dependencies, "toolchain": spec["toolchain"],
               "checker_commit": spec["checker_commit"], "runtime": spec["runtime"],
               "retained_sharpness": retained_sharpness,
               "dependency_compilations": 0, "dependency_replays": 0, "files": {}}
    for file in sorted(packet.rglob("*")):
        if file.is_file():
            raw = file_bytes(file)
            control["files"][file.relative_to(packet).as_posix()] = {"bytes": len(raw), "sha256": digest(raw)}
    save(packet / "control.json", control)
    control_hash = digest(file_bytes(packet / "control.json"))
    result = {"status": "EXACT_FIVE_PREFIX_CONTROLS_PACKET_PREPARED_NO_NATIVE_EXECUTION", "modules": MODULES,
              "control_sha256": control_hash, "payload_manifest_sha256": args.expected_manifest,
              "dependencies": dependencies, "retained_sharpness": retained_sharpness,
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
