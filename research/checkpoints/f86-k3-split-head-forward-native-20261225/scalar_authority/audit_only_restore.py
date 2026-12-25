#!/usr/bin/env python3
"""Authenticate one original compiled/replayed Scalar object; run no native process."""
import json
from pathlib import Path
import restore_imports as original

SCHEMA = "p196-r64-scalar-compiled-replayed-object-v1"
MODULE = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
OBJECT_SHA = "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5"
RUN_SHA = "9f1c98f3efb54161ebf6b54bc984dd4da26a6281cfdcf0a8bd79fea55764fe8d"
OUTER_SHA = "9835b89ff7bad2e407cfb33bf2615fee6172499a3a7c4f31e54c3d3f72f705e7"
RUNTIME_ROWS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"

def need(value, message):
    original.need(value, "Retained Scalar object: " + message)

def runtime_guard(value, pins, parent_modes=None):
    need(value.get("status") == "passed", "original runtime did not pass")
    need(value.get("manifest_sha256") == pins["runtime"]["inventory"]["sha256"],
         "original runtime manifest differs")
    need(value.get("declared_records") == 5145 and value.get("actual_entries") == 5151
         and value.get("declared_regular_files") == 4672, "runtime counts differ")
    need(value.get("expected_records_sha256") == value.get("actual_records_sha256")
         == RUNTIME_ROWS_SHA, "complete runtime identities differ")
    need(value.get("missing") == value.get("extra") == value.get("changed") == [],
         "original runtime contains changes")
    parents = value.get("hydrator_parent_directories")
    need(isinstance(parents, dict) and len(parents) == 6, "runtime parent modes missing")
    if parent_modes is not None:
        need(parents == parent_modes, "original runtime parent modes changed")
    return parents

def object_guard(value, relative):
    need(value.get("status") == "passed" and value.get("accepted_import_count") == 210
         and value.get("actual_link_count") == 210 and value.get("failures") == [],
         "original 210-input guard failed")
    need(value.get("new_object_hashes") == {relative: OBJECT_SHA},
         "original selected object identity differs")

def restore_compiled_replayed(packet, pins, cache_root, object_root, source_root,
                              evidence_root, plan, graph, original207, additional3):
    packet, cache_root, object_root, source_root, evidence_root = map(
        original.clean_root, (packet, cache_root, object_root, source_root, evidence_root))
    spec = pins["original_compiled_replayed"]
    need(spec["file"] == "ORIGINAL_COMPILED_REPLAYED.json"
         and pins["files"].get(spec["file"]) == spec["sha256"], "manifest binding differs")
    raw = original.pinned_file(packet, spec["file"], pins)
    manifest = original.parse_json(raw)
    need(manifest.get("schema") == SCHEMA
         and manifest.get("status") == "ORIGINAL_COMPILE_REPLAY_PASSED_IMPORTED_AUDIT_FAILED",
         "original authority class differs")
    need(manifest.get("toolchain") == pins["toolchain"]
         and manifest.get("module") == MODULE, "module/toolchain differs")
    need(manifest.get("original_run_id") == 51734759374
         and manifest.get("original_job_id") == 159931729616
         and manifest.get("original_attempt") == 1
         and manifest.get("original_bootstrap") == "6969b8170e4e92d139f4efbdb0dbbd400fc3ec97",
         "original run identity differs")
    need(manifest.get("new_compilations") == manifest.get("new_official_replays")
         == manifest.get("native_commands_by_restorer") == 0,
         "restorer must not execute a compiler/checker")
    need(manifest.get("current_native_stage_count") == 1
         and manifest.get("original_native_stage_count") == 3
         and manifest.get("new_canonical_replay_key") is None, "stage/key scope differs")
    need(manifest["providers"]["scalar_outer"]["artifact_id"] == 17828407257
         and manifest["providers"]["scalar_outer"]["bytes"] == 4731242
         and manifest["providers"]["scalar_outer"]["sha256"] == OUTER_SHA,
         "original carrier differs")
    need(set(manifest["evidence"]) == {
        "run", "source", "object", "failed_audit_source", "compile_log", "replay_log",
        "failed_audit_log", "original207_intake", "additional3_intake", "pins",
        "original_controller", "runtime_inventory", "export_record"},
        "exact original evidence set differs")
    need(manifest["evidence"]["run"]["sha256"] == RUN_SHA
         and manifest["evidence"]["object"]["sha256"] == OBJECT_SHA,
         "original receipt/object pins differ")
    need(len(pins["targets"]) == 1 and pins["targets"][0]["module"] == MODULE,
         "exact target differs")
    target = pins["targets"][0]
    need(target["audit_sha256"] == manifest["corrected_audit_sha256"]
         == "51a93f2c03ab718396d7e1a9e8914ac1a98ba56130d0386963313a5c1e2a233f",
         "corrected literal audit differs")
    original.mkdir(evidence_root)
    original.preserve_bytes(evidence_root / "ORIGINAL_COMPILED_REPLAYED.json", raw)
    receipt = {"schema": SCHEMA, "status": "restoring", "native_commands_run": 0,
               "original_full_type_audit_passed": False, "current_audit_passed": False,
               "new_canonical_replay_key": None, "records": {}, "downloads": []}
    resolver = None
    try:
        resolver = original.Resolver(manifest, cache_root)
        paths, frozen = {}, {str(evidence_root / "ORIGINAL_COMPILED_REPLAYED.json"): spec["sha256"]}
        outer = resolver.materialize(manifest["providers"]["scalar_outer"])
        carrier = evidence_root / "ORIGINAL_ARTIFACT.zip"
        original.copy_exact(outer, carrier, OUTER_SHA, 4731242)
        frozen[str(carrier)] = OUTER_SHA
        for key, record in manifest["evidence"].items():
            path = resolver.materialize(record)
            if key != "object":
                kept = evidence_root / (key + ".bin")
                original.copy_exact(path, kept, record["sha256"], record["bytes"])
                path = kept
            paths[key] = path
            frozen[str(path)] = record["sha256"]
            receipt["records"][key] = {"path": str(path), "sha256": record["sha256"],
                                      "bytes": record["bytes"], "original_member": record["member"]}
        run = original.parse_json(paths["run"].read_bytes())
        original_pins = original.parse_json(paths["pins"].read_bytes())
        export = original.parse_json(paths["export_record"].read_bytes())
        for key, record in manifest["evidence"].items():
            if key == "export_record":
                continue
            entry = export["members"].get(record["member"])
            need(entry == {"bytes": record["bytes"], "sha256": record["sha256"]},
                 "original export binding differs: " + key)
        need(run.get("status") == "failed" and run.get("targets") == []
             and run.get("failure") == manifest["expected_failure"],
             "original incomplete run disposition differs")
        need(run.get("source_commit") == manifest["original_bootstrap"]
             and run.get("pins_sha256") == original.digest(paths["pins"]),
             "original source/bootstrap binding differs")
        need(original_pins.get("limits") == pins["limits"]
             and run.get("runtime") == original_pins.get("runtime") == pins["runtime"],
             "original/current runtime or limits differ")
        need(original_pins["files"]["run_gate.py"]
             == original.digest(paths["original_controller"]),
             "original controller binding differs")
        need(run.get("native_processes_started") == run.get("native_launch_attempts") == 3,
             "original native count differs")
        stages = run.get("stages")
        need(isinstance(stages, list)
             and [(s.get("stage"), s.get("status"), s.get("returncode")) for s in stages]
             == [("compile", "passed", 0), ("official_replay", "passed", 0),
                 ("imported_audit", "failed", 1)], "original stage outcomes differ")
        relative = original.module_path(MODULE, ".olean")
        parents = runtime_guard(run["runtime_inventory_before_native"], pins)
        logs = {"compile": "compile_log", "official_replay": "replay_log",
                "imported_audit": "failed_audit_log"}
        for stage in stages:
            name = stage["stage"]
            need(stage.get("module") == MODULE and not stage.get("timeout", False)
                 and stage.get("command") == manifest["original_stage_commands"][name],
                 "original actual stage command differs")
            need(stage.get("log_sha256") == original.digest(paths[logs[name]]),
                 "original raw stage log differs")
            object_guard(stage["postcheck"], relative)
            runtime_guard(stage["postcheck"]["runtime"], pins, parents)
        object_guard(run["latest_postcheck"], relative)
        object_guard(run["failure_postcheck"], relative)
        runtime_guard(run["latest_postcheck"]["runtime"], pins, parents)
        runtime_guard(run["failure_runtime_postcheck"], pins, parents)
        need(run.get("accepted_import_count") == 210
             and run.get("original207_import_count") == 207
             and run.get("additional_import_count") == 3,
             "original separate import authority counts differ")
        need(run["accepted_import_snapshot"] == original207 and len(original207) == 207
             and run["additional_import_snapshot"] == additional3 and len(additional3) == 3
             and not set(original207) & set(additional3),
             "current original207/additional3 objects differ")
        old_objects = {k: v["object_sha256"] for k, v in run["accepted_import_links"].items()}
        current_objects = {k: v["object_sha256"] for k, v in plan.items()}
        need(old_objects == current_objects and len(current_objects) == 210,
             "current 210-object same-import context differs")
        need(run["source_graph"] == graph and len(graph) == 211,
             "full original/current 211-node source graph differs")
        need(run["intake_sha256"] == original.digest(paths["original207_intake"])
             and run["additional_intake_sha256"] == original.digest(paths["additional3_intake"]),
             "original separate intake receipts differ")
        current_source = source_root / original.module_path(MODULE, ".lean")
        current_audit = source_root / "Audits/K3NotNineScalarHeadRefinement.lean"
        need(current_source.read_bytes() == paths["source"].read_bytes()
             and original.digest(current_source) == target["source_sha256"],
             "compiled original source differs from current source")
        original_audit = paths["failed_audit_source"].read_bytes()
        repaired = current_audit.read_bytes()
        qualified = b"Direct196Nongrowth.DoubleLowGuard"
        need(repaired.count(qualified) == 1
             and repaired.replace(qualified, b"DoubleLowGuard", 1) == original_audit
             and original.digest(current_audit) == target["audit_sha256"],
             "literal audit inverse is not the sole reviewed identifier qualification")
        need(paths["replay_log"].read_bytes() == b"", "original successful replay log changed")
        need(b"unknown identifier 'DoubleLowGuard'" in paths["failed_audit_log"].read_bytes(),
             "actual prior audit failure differs")
        destination = object_root / relative
        need(not destination.exists() and not destination.is_symlink(),
             "refusing an existing selected object")
        original.copy_exact(paths["object"], destination, OBJECT_SHA,
                            manifest["evidence"]["object"]["bytes"])
        need(original.digest(destination) == OBJECT_SHA, "restored object changed")
        receipt.update(status="passed", downloads=resolver.downloads,
                       original_run_sha256=RUN_SHA, original_artifact_sha256=OUTER_SHA,
                       original_bootstrap=manifest["original_bootstrap"],
                       original_compile=stages[0], original_official_replay=stages[1],
                       original_failed_audit=stages[2],
                       source_sha256=target["source_sha256"],
                       corrected_audit_sha256=target["audit_sha256"],
                       object_sha256=OBJECT_SHA, object_bytes=destination.stat().st_size,
                       original207_objects=207, additional3_objects=3,
                       preserved_current_import_objects=210, source_graph_nodes=211,
                       full_endpoint_acceptance_pending_current_audit=True)
        receipt_path = evidence_root / "RESTORATION_RECEIPT.json"
        original.write_json(receipt_path, receipt)
        frozen[str(receipt_path)] = original.digest(receipt_path)
        return {"relative_object": relative, "object_sha256": OBJECT_SHA,
                "object_bytes": destination.stat().st_size, "frozen_files": frozen,
                "receipt_path": str(receipt_path),
                "receipt_sha256": original.digest(receipt_path),
                "original_run_sha256": RUN_SHA,
                "original_compile_returncode": 0, "original_replay_returncode": 0,
                "original_failed_audit_returncode": 1,
                "new_canonical_replay_key": None}
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        if resolver is not None:
            receipt["downloads"] = resolver.downloads
        original.write_json(evidence_root / "RESTORATION_RECEIPT.json", receipt)
        raise
    finally:
        if resolver is not None:
            resolver.close()
