#!/usr/bin/env python3
"""Strictly verify the three frozen support modules in dependency order."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
MODULES = [
    "P196.Direct196Nongrowth.OuterOneSupportScalar",
    "P196.Direct196Nongrowth.OuterOneSupportWitness",
    "P196.Direct196Nongrowth.OuterOneSupport",
]
COUNTS = [3, 5, 7]
BRANCH = "research/serotine91-outer-one-support-verify-20261224"

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def expected_audit(row):
    header = "import " + row["module"] + "\n"
    header += "open P196.Direct196Nongrowth.OuterOneSupport\n"
    if row["module"] != MODULES[0]:
        header += "open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n"
    header += "set_option autoImplicit false\n\n"
    return header + "\n".join(row["type_examples"]) + "\n" + \
        "".join("#print axioms " + name + "\n" for name in row["endpoints"])

def validate_scalar_reuse(packet, control, h):
    """Read-only validation of two completed stages from the immutable failed run."""
    spec = control["scalar_reuse"]
    h.require(spec["schema"] == "p196-r91-scalar-completed-stages-reuse-v1"
              and spec["module"] == MODULES[0] and spec["reused_stages"] == ["compile", "replay"]
              and spec["new_native_stages"] == 7, "Exact Scalar partial-stage reuse required")
    history = packet / "provenance/scalar-reuse"
    required = {"source.lean", "object.olean", "old-audit.lean", "compile.json", "compile.log",
                "replay.json", "replay.log", "failed-audit.json", "failed-audit.log",
                "dependency-reuse.json", "module-result.json", "run-result.json",
                "control.json", "runtime-receipt.json", "publication-manifest.json"}
    h.require(set(spec["files"]) == required, "Exact historical file set required")
    for name, pin in spec["files"].items():
        path = history / name
        h.require(pin["commit"] == spec["carrier_commit"] and pin["encoding"] == "raw"
                  and pin["path"].startswith(spec["publication_root"] + "/")
                  and path.is_file() and not path.is_symlink()
                  and path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"],
                  "Historical bytes or carrier differ: " + name)
    read = lambda name: json.loads((history / name).read_text())
    publication = read("publication-manifest.json")
    h.require(publication["status"] == "FAILED" and publication["accepted_modules"] == []
              and publication["accepted_endpoints"] == []
              and publication["source_commit"] == spec["source_commit"]
              and publication["workflow_run"] == spec["workflow_run"],
              "Original failed publication differs")
    for name, pin in spec["files"].items():
        if name != "publication-manifest.json":
            rel = pin["path"][len(spec["publication_root"]) + 1:]
            h.require(publication["files"][rel] == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
                      "Historical publication member binding differs")
    original = read("control.json")
    h.require(digest(history / "control.json") == spec["original_control_sha256"]
              and original["dependencies"] == control["dependencies"]
              and all(original[k] == control[k] for k in ["toolchain", "checker_commit", "runtime"]),
              "Original control/runtime/dependency identity differs")
    row, old_row = control["modules"][0], original["modules"][0]
    h.require(all(row[k] == old_row[k] for k in
                  ["module", "source_sha256", "source_bytes", "original_source_commit", "imports", "endpoints"]),
              "Scalar source or statement inventory drift")
    h.require(digest(history / "source.lean") == row["source_sha256"] == spec["source_sha256"]
              and (history / "source.lean").stat().st_size == row["source_bytes"]
              and digest(history / "object.olean") == spec["object_sha256"]
              and (history / "object.olean").stat().st_size == spec["object_bytes"],
              "Original Scalar source/object differs")
    old_audit = (history / "old-audit.lean").read_text()
    h.require(old_audit == expected_audit(old_row)
              and digest(history / "old-audit.lean") == spec["original_audit_sha256"],
              "Original audit source differs")
    renamed = old_audit
    for name in ["hx", "hc", "hu", "h"]:
        token = "(" + name + " :"
        h.require(renamed.count(token) == 1, "Exact Scalar binder repair differs")
        renamed = renamed.replace(token, "(_" + name + " :", 1)
    h.require(renamed == expected_audit(row)
              and (packet / row["audit_path"]).read_text() == renamed
              and digest(packet / row["audit_path"]) == spec["corrected_audit_sha256"],
              "Corrected audit is not the exact binder-only repair")
    dependency = read("dependency-reuse.json")
    h.require(dependency["original_dependencies"] == control["dependencies"]
              and dependency["accepted_new_dependencies"] == []
              and dependency["dependency_compilations"] == dependency["dependency_replays"] == 0,
              "Original Scalar dependency reuse differs")
    runtime = read("runtime-receipt.json")
    h.require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
              and runtime["native_processes_launched"] == 0
              and all(runtime[k] == control["runtime"][k] for k in
                      ["manifest_sha256", "export_receipt_sha256"]),
              "Original accepted runtime hydration differs")
    records = [read("compile.json"), read("replay.json")]
    old_work = Path(records[0]["cwd"])
    lean = old_work / (MODULES[0].replace(".", "/") + ".lean")
    obj = lean.with_suffix(".olean")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
                [checker, "-v", MODULES[0]]]
    for stage, command, record in zip(["compile", "replay"], commands, records):
        h.require(record["stage"] == stage and record["command"] == command
                  and record["status"] == "PASS" and record["exit_code"] == 0
                  and record["cwd"] == record["LEAN_PATH"] == str(old_work)
                  and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == h.LIMITS
                  and record["source_sha256"] == spec["source_sha256"]
                  and record["object_sha256"] == spec["object_sha256"]
                  and record["object_bytes"] == spec["object_bytes"]
                  and record["audit_source_sha256"] == spec["original_audit_sha256"]
                  and record["dependency_reuse_sha256"] == digest(history / "dependency-reuse.json")
                  and record["log_sha256"] == digest(history / (stage + ".log")),
                  "Original completed stage binding differs: " + stage)
    h.require(records[1]["input_object_sha256"] == spec["object_sha256"],
              "Original replay input object differs")
    failed = read("failed-audit.json")
    h.require(failed["stage"] == "audit" and failed["status"] == "FAIL" and failed["exit_code"] == 1
              and failed["source_sha256"] == spec["source_sha256"]
              and failed["input_object_sha256"] == failed["object_sha256"] == spec["object_sha256"]
              and failed["audit_source_sha256"] == spec["original_audit_sha256"]
              and failed["log_sha256"] == digest(history / "failed-audit.log"),
              "Original failed audit was not retained")
    module_result, run_result = read("module-result.json"), read("run-result.json")
    for result in [module_result, run_result]:
        h.require(result["status"] == "FAILED" and result["source_commit"] == spec["source_commit"]
                  and str(result["workflow_run"]) == str(spec["workflow_run"]),
                  "Original failed run identity differs")
    h.require(module_result["module"] == MODULES[0] and module_result["completed_records"] == records
              and module_result["native_processes_total"] == 3
              and run_result["failed_module"] == MODULES[0] and run_result["accepted_modules"] == []
              and run_result["native_processes"] == 3, "Original partial completion differs")
    return records

def stage_origins(module, control, source_commit, workflow_run, audit_hash):
    origins = {stage: {"kind": "current-run", "source_commit": source_commit,
                       "workflow_run": str(workflow_run), "audit_source_sha256": audit_hash}
               for stage in ["compile", "replay", "audit"]}
    if module == MODULES[0]:
        spec = control["scalar_reuse"]
        for stage in ["compile", "replay"]:
            origins[stage] = {"kind": "reused-completed-stage",
                              "source_commit": spec["source_commit"],
                              "workflow_run": str(spec["workflow_run"]),
                              "control_sha256": spec["original_control_sha256"],
                              "audit_source_sha256": spec["original_audit_sha256"],
                              "receipt": spec["files"][stage + ".json"],
                              "log": spec["files"][stage + ".log"]}
    return origins

def validate_scalar_acceptance(packet, control, h, original_records):
    """Validate complete Scalar acceptance without launching a native stage."""
    spec = control["scalar_acceptance"]
    history = packet / "provenance/scalar-accepted"
    required = {"publication-manifest.json", "result.json", "control.json", "module-control.json",
                "audit.lean", "audit.json", "audit.log", "compile.json", "compile.log",
                "replay.json", "replay.log", "dependency-reuse.json", "runtime-receipt.json"}
    h.require(set(spec["files"]) == required, "Exact complete Scalar evidence set required")
    for name, pin in spec["files"].items():
        path = history / name
        h.require(pin["commit"] == spec["carrier_commit"] and pin["encoding"] == "raw"
                  and pin["path"].startswith(spec["publication_root"] + "/")
                  and path.is_file() and not path.is_symlink()
                  and path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"],
                  "Accepted Scalar carrier bytes differ: " + name)
    read = lambda name: json.loads((history / name).read_text())
    publication, result, original_control = read("publication-manifest.json"), read("result.json"), read("control.json")
    selected = [r for r in publication["accepted_modules"] if r["module"] == MODULES[0]]
    h.require(len(selected) == 1 and selected[0]["result_sha256"] == digest(history / "result.json")
              and publication["source_commit"] == spec["source_commit"]
              and publication["workflow_run"] == spec["workflow_run"], "Scalar acceptance entry differs")
    for name, pin in spec["files"].items():
        if name != "publication-manifest.json":
            rel = pin["path"][len(spec["publication_root"]) + 1:]
            h.require(publication["files"][rel] == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
                      "Accepted Scalar publication binding differs")
    row = control["modules"][0]
    h.require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
              and result["module"] == MODULES[0] and result["endpoints"] == row["endpoints"]
              and result["explicit_type_examples"] == row["type_examples"]
              and result["source_sha256"] == row["source_sha256"]
              and result["object_sha256"] == control["scalar_reuse"]["object_sha256"]
              and result["source_commit"] == spec["source_commit"]
              and str(result["workflow_run"]) == str(spec["workflow_run"])
              and result["native_processes"] == 1 and result["reused_stage_count"] == 2,
              "Complete accepted Scalar result differs")
    h.require(result["control_sha256"] == digest(history / "control.json")
              and result["driver_sha256"] == original_control["files"]["run_support.py"]["sha256"]
              and original_control["modules"][0] == row
              and all(original_control[k] == control[k] for k in
                      ["dependencies", "toolchain", "checker_commit", "runtime", "scalar_reuse"]),
              "Accepted Scalar original control identity differs")
    h.require(read("module-control.json") == row and (history / "audit.lean").read_text() == expected_audit(row)
              and digest(history / "audit.lean") == result["audit_sha256"]
              and result["audit_sha256"] == control["scalar_reuse"]["corrected_audit_sha256"],
              "Accepted Scalar full-type audit differs")
    records = [read(stage + ".json") for stage in ["compile", "replay", "audit"]]
    h.require(records == result["records"] and records[:2] == original_records,
              "Previously accepted logical stage records were rewritten")
    for stage, record in zip(["compile", "replay", "audit"], records):
        h.require(record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0
                  and record["source_sha256"] == result["source_sha256"]
                  and record["object_sha256"] == result["object_sha256"]
                  and record["log_sha256"] == digest(history / (stage + ".log")),
                  "Accepted Scalar stage binding differs")
    audit = records[2]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    old_audit_path = str(Path(audit["cwd"]).parent / "modules/00-OuterOneSupportScalar/ImportedAudit.lean")
    h.require(audit["command"] == [compiler, "-DwarningAsError=true", "-j1", old_audit_path]
              and audit["input_object_sha256"] == result["object_sha256"]
              and audit["audit_source_sha256"] == result["audit_sha256"]
              and audit["dependency_reuse_sha256"] == digest(history / "dependency-reuse.json")
              and audit["limits"] == h.LIMITS and audit["LEAN_NUM_THREADS"] == "1",
              "Accepted Scalar strict imported audit command differs")
    h.require(result["stage_origins"] == stage_origins(MODULES[0], control, spec["source_commit"],
                                                       spec["workflow_run"], result["audit_sha256"])
              and h.parse_axioms((history / "audit.log").read_text(), row["endpoints"]) == result["axioms"],
              "Accepted Scalar stage origins or axioms differ")
    h.require(read("dependency-reuse.json") ==
              json.loads((packet / "provenance/scalar-reuse/dependency-reuse.json").read_text()),
              "Accepted Scalar original dependencies changed")
    runtime = read("runtime-receipt.json")
    h.require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
              and all(runtime[k] == control["runtime"][k] for k in
                      ["manifest_sha256", "export_receipt_sha256"]),
              "Accepted Scalar runtime identity differs")
    return result

def complete_scalar_reuse_receipt(control, source_commit, workflow_run):
    spec = control["scalar_acceptance"]
    return {"status": "COMPLETE_ACCEPTED_MODULE_REUSED_NO_NATIVE_EXECUTION", "module": MODULES[0],
            "source_commit": source_commit, "workflow_run": str(workflow_run),
            "accepted_source_commit": spec["source_commit"], "accepted_workflow_run": str(spec["workflow_run"]),
            "accepted_result": spec["files"]["result.json"],
            "source_sha256": control["modules"][0]["source_sha256"],
            "object_sha256": control["scalar_reuse"]["object_sha256"],
            "new_native_processes": 0, "reused_logical_stages": 3}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, required=True)
    p.add_argument("--expected-control", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--prepare-only", action="store_true")
    args = p.parse_args()
    packet = args.packet.resolve()
    if digest(packet / "control.json") != args.expected_control:
        raise ValueError("Control hash mismatch")
    control = json.loads((packet / "control.json").read_text())
    actual = {f.relative_to(packet).as_posix() for f in packet.rglob("*") if f.is_file()}
    if actual != set(control["files"]) | {"control.json"}:
        raise ValueError("Packet member set mismatch")
    for rel, pin in control["files"].items():
        f = packet / rel
        if f.is_symlink() or not f.resolve().is_relative_to(packet):
            raise ValueError("Unsafe packet path")
        if f.stat().st_size != pin["bytes"] or digest(f) != pin["sha256"]:
            raise ValueError("Packet identity mismatch: " + rel)
    if digest(__file__) != control["files"]["run_support.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_support_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_support_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exact three-module order required")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 15, "Exactly fifteen distinct endpoints required")
    h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,
              "Old dependencies must not execute")
    sources, audits = {}, {}
    available = set(control["dependencies"])
    for row, count in zip(rows, COUNTS):
        name = row["module"]
        rel = Path("work") / (name.replace(".", "/") + ".lean")
        body = (packet / rel).read_bytes()
        h.require(len(body) == row["source_bytes"] and digest(packet / rel) == row["source_sha256"],
                  "Frozen source identity mismatch: " + name)
        h.validate_source(body, policy, row["imports"])
        h.require(len(row["endpoints"]) == count, "Module endpoint scope differs")
        h.require(len(row["type_examples"]) == count, "Explicit imported type examples required")
        project_imports = {m for m in row["imports"] if m.startswith("P196.")}
        h.require(project_imports <= available, "Forward or missing project dependency")
        sources[name] = body
        audit = packet / row["audit_path"]
        h.require(audit.read_text() == expected_audit(row), "Exact type/axiom audit differs")
        audits[name] = audit.read_bytes()
        available.add(name)
        target_object = (packet / rel).with_suffix(".olean")
        if name == MODULES[0]:
            h.require(target_object.is_file() and digest(target_object) == control["scalar_reuse"]["object_sha256"],
                      "Exact completed Scalar object required")
        else:
            h.require(not target_object.exists(), "Unexecuted target object must be absent")
    for name, pin in control["dependencies"].items():
        rel = Path("work") / (name.replace(".", "/") + ".lean")
        for suffix, key in [(".lean", "source_sha256"), (".olean", "object_sha256"), (".trace", "trace_sha256")]:
            h.require(digest((packet / rel).with_suffix(suffix)) == pin[key],
                      "Old dependency identity mismatch: " + name + suffix)
        sources[name] = (packet / rel).read_bytes()
    todo, closure = MODULES[:], set()
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        h.require(name in sources, "Missing project import: " + name)
        closure.add(name)
        todo.extend(m for m in policy.imports(sources[name].decode()) if m.startswith("P196."))
    h.require(closure == set(sources) and len(closure) == 5, "Exact three-new/two-old closure differs")
    h.require(control["continuation_native_stages"] == 6, "Six continuation stages required")
    scalar_records = validate_scalar_reuse(packet, control, h)
    scalar_accepted = validate_scalar_acceptance(packet, control, h, scalar_records)
    output = args.output.absolute()
    h.require(not output.exists(), "Each attempt needs a fresh output directory")
    output.mkdir(parents=True, mode=0o700)
    snapshots = {str(packet / "control.json"): args.expected_control}
    accepted = []
    current = None
    module_output = None
    records = []
    try:
        work = output / "work"
        for rel, pin in control["files"].items():
            src = packet / rel
            snapshots[str(src)] = pin["sha256"]
            if rel.startswith("work/"):
                dest = output / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.suffix in {".olean", ".trace"}:
                    try:
                        os.link(src, dest)
                    except OSError:
                        shutil.copyfile(src, dest)
                else:
                    shutil.copyfile(src, dest)
                snapshots[str(dest)] = pin["sha256"]
        h.save(output / "control.json", control)
        if args.prepare_only:
            h.save(output / "result.json", {
                "status": "PREPARED_ONLY", "modules": MODULES, "endpoints": endpoints,
                "native_processes": 0, "accepted_modules": [],
            })
            return 0
        h.require(os.environ.get("GITHUB_ACTIONS") == "true"
                  and os.environ.get("GITHUB_REF_NAME") == BRANCH,
                  "Only assigned isolated hosted execution is allowed")
        rt = Path("/workspace/scratch/ffba608bf883/native_runtime")
        args.compiler = rt / "runtime/toolchain/bin/lean"
        args.checker = rt / "runtime/checker/.lake/build/bin/lean4checker"
        args.runtime_receipt = rt / "export_evidence/export_receipt.json"
        h.validate_runtime(args, control)
        compiler, checker = str(args.compiler), str(args.checker)
        env = dict(os.environ, PATH=str(args.compiler.parent) + os.pathsep + os.environ.get("PATH", ""),
                   LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        for index, row in enumerate(rows):
            current = row["module"]
            module_output = output / "modules" / ("%02d-" % index + current.split(".")[-1])
            module_output.mkdir(parents=True)
            (module_output / "evidence").mkdir()
            source = work / (current.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            if index == 0:
                h.require(h.NATIVE_PROCESSES == 0 and digest(obj) == scalar_accepted["object_sha256"],
                          "Complete Scalar reuse must launch zero native stages")
                history = packet / "provenance/scalar-accepted"
                copies = {"result.json": "result.json", "audit.lean": "ImportedAudit.lean",
                          "module-control.json": "evidence/control.json",
                          "dependency-reuse.json": "evidence/dependency-reuse.json"}
                for stage in ["compile", "replay", "audit"]:
                    for suffix in [".json", ".log"]:
                        copies[stage + suffix] = "evidence/" + stage + suffix
                for old_name, new_name in copies.items():
                    destination = module_output / new_name
                    shutil.copyfile(history / old_name, destination)
                    snapshots[str(destination)] = digest(history / old_name)
                h.save(module_output / "reuse.json", complete_scalar_reuse_receipt(
                    control, os.environ.get("GITHUB_SHA"), os.environ.get("GITHUB_RUN_ID")))
                snapshots[str(module_output / "reuse.json")] = digest(module_output / "reuse.json")
                h.check_snapshots(snapshots)
                item = dict(scalar_accepted)
                item.update(result_path=(module_output / "result.json").relative_to(output).as_posix(),
                            result_sha256=digest(module_output / "result.json"),
                            complete_module_reused=True, current_run_native_processes=0,
                            current_run_reused_stage_count=3)
                accepted.append(item)
                h.save(output / "progress.json", {"status": "IN_PROGRESS", "accepted_modules": accepted,
                       "next_module": MODULES[1], "native_processes": 0})
                current, module_output = None, None
                continue
            audit = module_output / "ImportedAudit.lean"
            audit.write_bytes(audits[current])
            snapshots[str(audit)] = digest(audit)
            h.require(not obj.exists(), "New target object must be absent")
            reuse = {
                "original_dependencies": control["dependencies"],
                "accepted_new_dependencies": [
                    {"module": item["module"], "source_sha256": item["source_sha256"],
                     "object_sha256": item["object_sha256"],
                     "result_sha256": item["result_sha256"]}
                    for item in accepted
                ],
                "dependency_compilations": 0, "dependency_replays": 0,
            }
            h.save(module_output / "evidence/dependency-reuse.json", reuse)
            snapshots[str(module_output / "evidence/dependency-reuse.json")] = digest(
                module_output / "evidence/dependency-reuse.json")
            h.save(module_output / "evidence/control.json", row)
            stage_args = argparse.Namespace(**vars(args))
            stage_args.output = module_output
            records = []
            before = h.NATIVE_PROCESSES
            records.append(h.run_stage("compile",
                [compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                work, stage_args, env, source, obj, audit, snapshots))
            h.require(obj.is_file(), "Compilation produced no object")
            object_hash = digest(obj)
            snapshots[str(obj)] = object_hash
            records.append(h.run_stage("replay", [checker, "-v", current],
                work, stage_args, env, source, obj, audit, snapshots))
            records.append(h.run_stage("audit", [compiler, "-DwarningAsError=true", "-j1", str(audit)],
                work, stage_args, env, source, obj, audit, snapshots))
            axioms = h.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])
            h.require(digest(obj) == object_hash, "Target object changed between proof stages")
            h.check_snapshots(snapshots)
            h.validate_runtime(args, control)
            result = {
                "status": "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS",
                "module": current, "source_sha256": digest(source), "object_sha256": object_hash,
                "control_sha256": args.expected_control, "driver_sha256": digest(__file__),
                "original_source_commit": row["original_source_commit"],
                "source_commit": os.environ.get("GITHUB_SHA"),
                "workflow_run": os.environ.get("GITHUB_RUN_ID"),
                "records": records, "endpoints": row["endpoints"], "axioms": axioms,
                "explicit_type_examples": row["type_examples"], "audit_sha256": digest(audit),
                "native_processes": h.NATIVE_PROCESSES - before,
                "reused_stage_count": 0,
                "stage_origins": stage_origins(current, control, os.environ.get("GITHUB_SHA"),
                                               os.environ.get("GITHUB_RUN_ID"), digest(audit)),
                "dependency_compilations": 0, "dependency_replays": 0,
                "scope": "This exact module only; no complete-repository or P196 verdict",
            }
            h.save(module_output / "result.json", result)
            item = dict(result)
            item["result_path"] = (module_output / "result.json").relative_to(output).as_posix()
            item["result_sha256"] = digest(module_output / "result.json")
            accepted.append(item)
            h.save(output / "progress.json", {
                "status": "IN_PROGRESS" if index < len(rows) - 1 else "ALL_MODULES_ACCEPTED",
                "accepted_modules": accepted, "next_module": MODULES[index + 1] if index + 1 < len(rows) else None,
                "native_processes": h.NATIVE_PROCESSES,
            })
            current = None
            module_output = None
        h.require(h.NATIVE_PROCESSES == 6, "Exactly six new native proof stages required")
        h.save(output / "result.json", {
            "status": "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "reused_stage_count": 3, "logical_stage_count": 9,
            "dependency_compilations": 0, "dependency_replays": 0,
            "scope": "Exact one-step prefix support and stated consumers only; P196 remains unresolved",
        })
        print(json.dumps({"status": "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS", "native_processes": 6,
                          "reused_stage_count": 3, "logical_stage_count": 9}))
        return 0
    except Exception as error:
        if module_output is not None:
            h.save(module_output / "result.json", {
                "status": "FAILED", "module": current, "error": repr(error), "completed_records": records,
                "native_processes_total": h.NATIVE_PROCESSES,
                "reused_stage_count": 0,
                "source_commit": os.environ.get("GITHUB_SHA"),
                "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            })
        h.save(output / "result.json", {
            "status": "FAILED", "error": repr(error), "failed_module": current,
            "accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES,
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "scope": "Only separately completed module results retain acceptance",
        })
        raise

if __name__ == "__main__":
    sys.exit(main())
