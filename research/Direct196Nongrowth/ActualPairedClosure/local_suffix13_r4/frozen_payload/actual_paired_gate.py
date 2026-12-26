#!/usr/bin/env python3
"""Root-only LOCAL suffix13; copy admitted old64 without old native execution."""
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


def validate_root_local_activation(args, packet, output, control):
    binding.require(args.root_activation is not None and args.expected_root_activation
                    and args.source_commit, "Explicit Root local activation/hash/source commit required")
    binding.require(len(args.source_commit) == 40
                    and all(c in "0123456789abcdef" for c in args.source_commit),
                    "Exact Root controller source commit required")
    binding.require(os.environ.get("GITHUB_ACTIONS") != "true",
                    "This distinct gate is local; hosted identity must not be fabricated")
    raw = binding.ordinary(args.root_activation).read_bytes()
    binding.require(hashlib.sha256(raw).hexdigest() == args.expected_root_activation,
                    "Root local activation bytes differ")
    activation = json.loads(raw)
    binding.require(activation["schema"] == "p196-root-local-suffix13-activation-v1"
                    and activation["authority"] == "Root129"
                    and activation["status"] == "AUTHORIZED_LOCAL_NATIVE_ONCE"
                    and activation["execution_environment"] == "ROOT_OWNED_LOCAL",
                    "Distinct Root local activation required")
    binding.require(activation["source_commit"] == args.source_commit
                    and activation["control_sha256"] == args.expected_control
                    and activation["driver_sha256"] == digest(__file__)
                    and activation["payload_manifest_sha256"] == control["payload_manifest"]["sha256"],
                    "Root activation source/control/driver/payload differs")
    binding.require(activation["packet"] == str(packet)
                    and activation["output"] == str(output)
                    and activation["scope"] == binding.SCOPE
                    and activation["new_order"] == control["new_order"]
                    and activation["max_new_native_stages"] == 39
                    and activation["old_native_stages"] == 0,
                    "Root activation exact local scope/path differs")
    binding.require(activation["root_prefix2_admission"] == binding.ROOT_PREFIX2_ADMISSION_PIN
                    and activation["runtime"] == control["runtime"],
                    "Root activation admitted suppliers/runtime differs")
    binding.require(activation.get("github_run") is None
                    and activation.get("github_attempt") is None,
                    "No fake provider identity is permitted")
    return raw, activation


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--expected-control", required=True)
    parser.add_argument("--output", type=Path, required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare-only", action="store_true")
    mode.add_argument("--execute-local", action="store_true")
    parser.add_argument("--root-activation", type=Path)
    parser.add_argument("--expected-root-activation")
    parser.add_argument("--source-commit")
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
    binding.require(generated["evidence/OLD64_COPY_RECEIPT.json"] == binding.dumps(actual_copy), "Actual old copy receipt differs")
    for name, raw in generated.items():
        binding.require((packet / name).read_bytes() == raw, "Prepared generated receipt differs: " + name)
    h = binding.load_module("actual20_unchanged_stage_helper", packet / "successor_gate.py")
    h.require(h.NATIVE_PROCESSES == 0, "No proof process is allowed during validation")
    h.require(control["schema"] == "p196-actual20-local-suffix13-full14-control-v1" and control["scope"] == binding.SCOPE,
              "Exact new13/full14/old64/closure77 scope required")
    h.require(control["dependency_compilations"] == control["dependency_replays"] == control["dependency_audits"] == 0,
              "Old native execution is forbidden")
    MODULES = control["new_order"]
    BRANCH = binding.BRANCH
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(MODULES) == 13 and len(endpoints) == len(set(endpoints)) == 14, "Full target scope differs")
    audits = {row["module"]: (packet / row["audit_path"]).read_bytes() for row in rows}
    for row in rows:
        source = packet / row["source_path"]
        h.require(binding.file_pin(source) == {"bytes": row["source_bytes"], "sha256": row["source_sha256"],
                                               "git_blob": row["source_git_blob"]}, "Installed new source differs")
        h.require(not source.with_suffix(".olean").exists(), "New object already present before native execution")
    GROUPS = ["actual_paired_ancestry_" + row["module"].rsplit(".", 1)[1] + "_full" + str(row["full_endpoint_count"])
              for row in rows]
    SCOPES = ["Only this frozen target is newly compiled, same-object replayed and fully audited. All old57 plus Root-admitted first5 and first2 are copied; earlier current suffix targets are reused only after their own three successful stages."] * 13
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
        h.require(args.execute_local, "Explicit Root-owned local execution required")
        activation_raw, activation = validate_root_local_activation(args, packet, output, control)
        h.install(output / "ROOT_LOCAL_ACTIVATION.json", activation_raw)
        snapshots[str(output / "ROOT_LOCAL_ACTIVATION.json")] = args.expected_root_activation
        args.compiler = Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/bin/lean')
        args.checker = Path('/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/checker/.lake/build/bin/lean4checker')
        args.runtime_receipt = Path('/workspace/scratch/ab208c869d0b/original_artifacts/actual20_r1_original_full/runtime-provenance/export_receipt.json')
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
                "source_commit": args.source_commit, "execution_environment": "ROOT_OWNED_LOCAL",
                "workflow_run": None, "workflow_attempt": None,
                "workflow_branch": None, "root_local_activation_sha256": args.expected_root_activation,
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
        h.require(h.NATIVE_PROCESSES == 39, "Exactly thirty-nine new native proof stages required")
        h.save(output / "result.json", {
            "status": "THIRTEEN_MODULES_FOURTEEN_ENDPOINTS_PASS",
            "source_commit": args.source_commit, "execution_environment": "ROOT_OWNED_LOCAL",
            "workflow_run": None, "workflow_attempt": None,
            "workflow_branch": None, "root_local_activation_sha256": args.expected_root_activation,
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": binding.SCOPE, "old_native_stages": 0,
            "original_intake": "Root-preserved complete LOCAL originals; controller provider-original acquisitions0",
        })
        print(json.dumps({"status": "THIRTEEN_MODULES_FOURTEEN_ENDPOINTS_PASS", "native_processes": 39}))
        return 0
    except Exception as error:
        if module_output is not None:
            h.save(module_output / "result.json", {
                "status": "FAILED", "module": current, "error": repr(error), "completed_records": records,
                "native_processes_total": h.NATIVE_PROCESSES,
                "source_commit": args.source_commit, "execution_environment": "ROOT_OWNED_LOCAL",
                "workflow_run": None, "workflow_attempt": None,
                "workflow_branch": None, "root_local_activation_sha256": args.expected_root_activation,
            })
        h.save(output / "result.json", {
            "status": "FAILED", "error": repr(error), "failed_module": current,
            "accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES,
            "source_commit": args.source_commit, "execution_environment": "ROOT_OWNED_LOCAL",
            "workflow_run": None, "workflow_attempt": None,
            "workflow_branch": None, "root_local_activation_sha256": args.expected_root_activation,
            "scope": "Only separately completed three-stage module results form the completed prefix; Root admission remains separate",
            "new_order": MODULES, "old_native_stages": 0,
            "uncompleted_modules": MODULES[len(accepted):],
        })
        raise

if __name__ == "__main__":
    sys.exit(main())
