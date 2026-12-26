#!/usr/bin/env python3
"""Compile only the hosted suffix15; copy admitted old62 without old native execution."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
sys.dont_write_bytecode = True
import frozen_input_binding as binding


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--expected-control", required=True)
    parser.add_argument("--output", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare-only", action="store_true")
    mode.add_argument("--execute-hosted", action="store_true")
    args = parser.parse_args()
    packet = args.packet.absolute()
    control_raw = binding.ordinary(packet / "control.json").read_bytes()
    binding.require(hashlib.sha256(control_raw).hexdigest() == args.expected_control, "Control hash mismatch")
    control = json.loads(control_raw)
    binding.require(binding.members(packet) == set(control["files"]) | {"control.json"}, "Packet member set mismatch")
    for name, expected in control["files"].items():
        binding.relative(name)
        binding.require(binding.file_pin(packet / name) == expected, "Packet bytes differ: " + name)
    binding.require(digest(__file__) == control["files"]["actual_paired_gate.py"]["sha256"], "Driver identity mismatch")
    context = binding.read_context(packet)
    rows, selected, validation = binding.validate_texts(packet, context)
    actual_copy = binding.actual_copy_receipt(packet, context, selected)
    manifest_raw = binding.exact(packet / "payload_manifest.json", control["payload_manifest"])
    manifest = json.loads(manifest_raw)
    expected_control, generated = binding.prepare_model(packet, manifest, manifest_raw, context, rows, selected, validation)
    binding.require(binding.dumps(expected_control) == control_raw, "Actual prepared control reconstruction differs")
    binding.require(generated["evidence/OLD62_COPY_RECEIPT.json"] == binding.dumps(actual_copy), "Actual old copy receipt differs")
    for name, raw in generated.items():
        binding.require((packet / name).read_bytes() == raw, "Prepared generated receipt differs: " + name)
    h = binding.load_module("actual20_unchanged_stage_helper", packet / "successor_gate.py")
    h.require(h.NATIVE_PROCESSES == 0, "No proof process is allowed during validation")
    h.require(control["schema"] == "p196-actual20-suffix15-full17-control-v1" and control["scope"] == binding.SCOPE,
              "Exact new15/full17/old62/closure77 scope required")
    h.require(control["dependency_compilations"] == control["dependency_replays"] == control["dependency_audits"] == 0,
              "Old native execution is forbidden")
    MODULES = control["new_order"]
    BRANCH = binding.BRANCH
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(MODULES) == 15 and len(endpoints) == len(set(endpoints)) == 17, "Full target scope differs")
    audits = {row["module"]: (packet / row["audit_path"]).read_bytes() for row in rows}
    for row in rows:
        source = packet / row["source_path"]
        h.require(binding.file_pin(source) == {"bytes": row["source_bytes"], "sha256": row["source_sha256"],
                                               "git_blob": row["source_git_blob"]}, "Installed new source differs")
        h.require(not source.with_suffix(".olean").exists(), "New object already present before native execution")
    GROUPS = ["actual_paired_ancestry_" + row["module"].rsplit(".", 1)[1] + "_full" + str(row["full_endpoint_count"])
              for row in rows]
    SCOPES = ["Only this frozen target is newly compiled, same-object replayed and fully audited. All original old57 plus Root-admitted first5 are copied; earlier suffix targets are reused only after their own three successful stages."] * 15
    output = args.output.absolute()
    h.require(not output.exists() and not any(p.is_symlink() for p in [output, *output.parents]),
              "Each attempt needs a fresh ordinary output directory")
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
        h.install(output / "control.json", control_raw)
        snapshots[str(output / "control.json")] = args.expected_control
        if args.prepare_only:
            h.save(output / "result.json", {
                "status": "PREPARED_ONLY", "modules": MODULES, "endpoints": endpoints,
                "native_processes": 0, "accepted_modules": [], "scope": binding.SCOPE,
                "old_native_stages": 0, "new_acceptance": False,
            })
            return 0
        h.require(args.execute_hosted, "Explicit Root-owned hosted execution required")
        h.require(os.environ.get("GITHUB_ACTIONS") == "true"
                  and os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
                  and os.environ.get("GITHUB_EVENT_NAME") == "push"
                  and os.environ.get("GITHUB_REF_NAME") == BRANCH
                  and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
                  "Only the assigned isolated hosted push is allowed")
        h.require(len(os.environ.get("GITHUB_SHA", "")) == 40
                  and all(c in "0123456789abcdef" for c in os.environ.get("GITHUB_SHA", ""))
                  and os.environ.get("GITHUB_RUN_ID", "").isdigit()
                  and os.environ.get("GITHUB_RUN_ATTEMPT", "").isdigit()
                  and int(os.environ["GITHUB_RUN_ATTEMPT"]) == 1,
                  "Exact hosted source/run/first-attempt identity required")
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
            records = []
            current = row["module"]
            module_output = output / "modules" / ("%02d-" % index + current.split(".")[-1])
            module_output.mkdir(parents=True)
            (module_output / "evidence").mkdir()
            source = work / (current.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit = module_output / "ImportedAudit.lean"
            audit.write_bytes(audits[current])
            snapshots[str(audit)] = digest(audit)
            h.require(not obj.exists(), "New target object must be absent")
            reuse = {
                "original_dependencies": control["dependencies"],
                "accepted_prior_targets": [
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
                "original_source_authority": row["source_origin"],
                "canonical_source": row["canonical_source"],
                "source_plan": binding.PLAN_PIN, "accepted_inputs": binding.OLD_PIN,
                "source_commit": os.environ["GITHUB_SHA"], "execution_environment": "ROOT_OWNED_GITHUB_ACTIONS",
                "workflow_run": os.environ["GITHUB_RUN_ID"], "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "workflow_branch": BRANCH,
                "records": records, "endpoints": row["endpoints"], "axioms": axioms,
                "explicit_type_examples": row["type_examples"], "audit_sha256": digest(audit),
                "full_type_examples": len(row["type_examples"]), "object_bytes": obj.stat().st_size,
                "native_processes": h.NATIVE_PROCESSES - before,
                "dependency_compilations": 0, "dependency_replays": 0,
                "scope": SCOPES[index], "mathematical_group": GROUPS[index],
            }
            h.require(result["native_processes"] == 3, "Exactly three stages for this target required")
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
        h.require(h.NATIVE_PROCESSES == 45, "Exactly forty-five new native proof stages required")
        h.save(output / "result.json", {
            "status": "FIFTEEN_MODULES_SEVENTEEN_ENDPOINTS_PASS",
            "source_commit": os.environ["GITHUB_SHA"], "execution_environment": "ROOT_OWNED_GITHUB_ACTIONS",
            "workflow_run": os.environ["GITHUB_RUN_ID"], "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "workflow_branch": BRANCH,
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": binding.SCOPE, "old_native_stages": 0,
            "original_intake": "Root-exclusive ONE_ZIP_ARTIFACT intake; controller provider-original acquisitions0",
        })
        print(json.dumps({"status": "FIFTEEN_MODULES_SEVENTEEN_ENDPOINTS_PASS", "native_processes": 45}))
        return 0
    except Exception as error:
        if module_output is not None:
            h.save(module_output / "result.json", {
                "status": "FAILED", "module": current, "error": repr(error), "completed_records": records,
                "native_processes_total": h.NATIVE_PROCESSES,
                "source_commit": os.environ["GITHUB_SHA"], "execution_environment": "ROOT_OWNED_GITHUB_ACTIONS",
                "workflow_run": os.environ["GITHUB_RUN_ID"], "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "workflow_branch": BRANCH,
            })
        h.save(output / "result.json", {
            "status": "FAILED", "error": repr(error), "failed_module": current,
            "accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES,
            "source_commit": os.environ["GITHUB_SHA"], "execution_environment": "ROOT_OWNED_GITHUB_ACTIONS",
            "workflow_run": os.environ["GITHUB_RUN_ID"], "workflow_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "workflow_branch": BRANCH,
            "scope": "Only separately completed three-stage module results form the completed prefix; Root admission remains separate",
            "new_order": MODULES, "old_native_stages": 0,
            "uncompleted_modules": MODULES[len(accepted):],
        })
        raise

if __name__ == "__main__":
    sys.exit(main())
