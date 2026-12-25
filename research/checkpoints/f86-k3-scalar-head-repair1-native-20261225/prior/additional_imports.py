"""Data-only validation of five original accepted inputs; never executes a proof."""
from pathlib import Path
import hashlib
import re
import restore_imports as original

SCHEMA = "p196-r64-k3-additional-original-inputs-v1"
GLOBAL_NAMES = (
    "P196.Direct196Nongrowth.OneNineEntryFrontier",
    "P196.Direct196Nongrowth.ThreeEntryEarlierGrowth",
    "P196.Direct196Nongrowth.OneNineClockFrontier",
)
THIRD = "P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn"
FORWARD = "P196.Actual196NongrowthAdjacency.OuterElevenForwardPrefix"
EXACT_NAMES = GLOBAL_NAMES + (THIRD, FORWARD)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.19.0"


def need(condition, message):
    original.need(condition, "additional5: " + message)


def read_json(path):
    return original.parse_json(Path(path).read_bytes())


def pinned(packet, pins, name):
    return original.parse_json(original.pinned_file(packet, name, pins))


def check_global_acceptance(packet, pins, manifest, paths, baseline, snapshot):
    """Authenticate original Global3 receipt against unchanged original207."""
    review = pinned(packet, pins, manifest["original_global_review"]["file"])
    receipt = read_json(paths["global_run"])
    old_pins = read_json(paths["global_gate_pins"])
    export = read_json(paths["global_export_manifest"])
    need(review.get("status") == "PASS_ACTUAL_GLOBAL_THREE_NINE"
         and review.get("global_three_nine_accepted") is True
         and review.get("actual_run_id") == 51684378235
         and review.get("actual_job_id") == 159767242335
         and review.get("actual_artifact_id") == 17808049315
         and review.get("actual_run_conclusion") == review.get("actual_job_conclusion") == "success",
         "original Global actual acceptance differs")
    need(original.digest(paths["global_run"]) == review["actual_controller_receipt_sha256"]
         and original.digest(paths["global_gate_pins"]) == review["pins_sha256"],
         "Global receipt/pins differ from original independent review")
    for key, local in (("global_gate_pins", "original/gate_pins.json"),
                       ("global_controller", "original/run_gate.py"),
                       ("global_original207", "accepted_imports.json")):
        need(Path(paths[key]).read_bytes() == (packet / local).read_bytes(),
             "Original Global input bytes differ: " + key)
    need(receipt.get("status") == "passed" and "failure" not in receipt
         and receipt.get("source_commit") == review["source_commit"]
         and receipt.get("pins_sha256") == review["pins_sha256"]
         and receipt.get("runtime") == old_pins["runtime"] == pins["runtime"],
         "Global actual source/runtime/status differs")
    need(receipt.get("accepted_import_count") == 207
         and receipt.get("accepted_import_snapshot") == snapshot and len(baseline) == 207,
         "Global accepted original207 object snapshot differs")
    need(review.get("native_processes_started") == review.get("native_launch_attempts") == 9
         and receipt.get("native_processes_started") == receipt.get("native_launch_attempts") == 9
         and review.get("old_source_compilations") == review.get("old_object_replays") == 0
         and review.get("version_probes") == receipt.get("version_probes") == 0,
         "Global original native scope differs")
    need(export.get("job_status") == "success"
         and export.get("old_import_roots_exported") is False
         and export.get("provider_cache_exported") is False
         and export.get("runtime_binary_archive_exported") is False,
         "Global original export scope differs")
    for key, spec in manifest["evidence"].items():
        if spec.get("archive") == "global_inner" and key != "global_export_manifest":
            need(export["members"].get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "Global evidence export binding differs: " + key)
    for row in manifest["imports"][:3]:
        for role in ("source", "object"):
            spec = row[role]
            need(export["members"].get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "Global source/object export binding differs")
        need(row["trace"] is None and row["replay_key"] is None,
             "Standalone Global acceptance must not invent trace/ledger keys")
    targets, stages = receipt.get("targets"), receipt.get("stages")
    need(isinstance(targets, list) and len(targets) == 3
         and [t.get("module") for t in targets] == list(GLOBAL_NAMES)
         and isinstance(stages, list) and len(stages) == 9,
         "Global original target/stage cardinality differs")
    need(targets == review["completed_targets"], "Global completed target records differ")
    for target, spec, imported in zip(targets, old_pins["targets"], manifest["imports"][:3]):
        need(target.get("status") == "passed" and target["module"] == imported["module"]
             and target["source_sha256"] == spec["source_sha256"] == imported["source"]["sha256"]
             and target["audit_sha256"] == spec["audit_sha256"]
             and target["object_sha256"] == imported["object"]["sha256"]
             and set(target["endpoint_axioms"]) == set(spec["endpoints"]),
             "Global original source/object/full-endpoint binding differs")
        need(all(isinstance(v, list) and set(v) <= ALLOWED_AXIOMS
                 for v in target["endpoint_axioms"].values()), "Global original axiom policy differs")
    for i, (stage, reviewed) in enumerate(zip(stages, review["stage_results"])):
        name = GLOBAL_NAMES[i // 3]
        role = ("compile", "official_replay", "imported_audit")[i % 3]
        log_path = paths["global_log_" + name.split(".")[-1] + "." + role]
        need(stage.get("module") == reviewed.get("module") == name
             and stage.get("stage") == reviewed.get("stage") == role
             and stage.get("status") == reviewed.get("status") == "passed"
             and type(stage.get("returncode")) is int and stage["returncode"] == reviewed.get("returncode") == 0
             and stage.get("timeout", False) is False and "launch_error" not in stage,
             "Global original stage did not succeed")
        need(original.digest(log_path) == stage["log_sha256"] == reviewed["log_sha256"]
             and Path(log_path).stat().st_size == reviewed["log_bytes"]
             and stage.get("seconds") == reviewed.get("seconds"),
             "Global original log/timing binding differs")
        state = stage.get("postcheck", {})
        need(state.get("status") == "passed" and state.get("accepted_import_count") == 207
             and state.get("failures") == [] and state.get("runtime", {}).get("status") == "passed",
             "Global original postcheck failed")
    need(receipt.get("latest_postcheck", {}).get("status") == "passed"
         and receipt["latest_postcheck"].get("runtime", {}).get("status") == "passed"
         and review.get("final_runtime_guards_passed") is True,
         "Global original final guards differ")
    expected_graph = {n: [x for x in r["imports"] if x.startswith(("P196.", "P196Research13."))]
                      for n, r in baseline.items()}
    expected_graph.update({r["module"]: r["imports"] for r in manifest["imports"][:3]})
    need(receipt.get("source_graph") == expected_graph, "Global actual source graph differs")
    return {"status": "ORIGINAL_GLOBAL_THREE_NINE_ACCEPTANCE_BOUND",
            "original_run_id": 51684378235, "original_artifact_id": 17808049315,
            "original_receipt_sha256": original.digest(paths["global_run"]),
            "original_review_sha256": original.digest(packet / manifest["original_global_review"]["file"]),
            "original207_objects_match": True, "standalone_trace_keys": None,
            "new_native_commands": 0}


def check_outer_acceptance(packet, pins, manifest, paths, baseline):
    """Use original Outer receipts and source/object/trace identities unchanged."""
    acceptance = read_json(paths["outer_acceptance"])
    third_acceptance = read_json(paths["outer_third_original_acceptance"])
    prior = read_json(paths["outer_preflight"])
    intake = read_json(paths["outer_import_intake"])
    inventory = pinned(packet, pins, "original/outer/SHA256SUMS.original.json")
    union = pinned(packet, pins, "original/outer_union.json")
    comparisons = pinned(packet, pins, "original/outer_bindings.json")
    need(acceptance.get("status") == third_acceptance.get("status") == "passed"
         and prior.get("status") == intake.get("status") == "passed"
         and acceptance.get("source_commit") == "89c248142d3add21a1c128ff9b5d3b591091d043"
         and acceptance.get("ledger_manually_changed") is False
         and intake.get("ledger_manually_changed") is False,
         "Outer original acceptance/intake failed or changed")
    need(acceptance.get("old_modules_built") == acceptance.get("old_modules_replayed") == []
         and intake.get("old_modules_built") == intake.get("old_modules_replayed") == [],
         "Outer original reuse scope changed")
    need(union.get("same_name_conflicts") == []
         and union["counts"]["shared_core_identity_matches"] == 9,
         "Outer original shared-context comparison differs")
    shared = {r["module"]: r for r in comparisons["records"] if r["global207_present"]}
    need(len(shared) == 9 and set(shared) == set(manifest["outer_shared_names"]),
         "Outer exact nine shared modules differ")
    for name, record in shared.items():
        need(name in baseline and record["conflicting_fields"] == [], "Outer shared module conflict")
        row, ident = baseline[name], record["outer_identity"]
        need(row["source_sha256"] == ident["source_sha256"]
             and row["source_bytes"] == ident["source_bytes"]
             and row["object_sha256"] == ident["object_sha256"]
             and row["object_bytes"] == ident["object_bytes"],
             "Outer shared original source/object pair differs: " + name)
        for role, field in (("source", "source_sha256"), ("olean", "object_sha256")):
            key = "outer_shared_" + name + "_" + role
            need(original.digest(paths[key]) == row[field], "Outer shared payload identity differs")
        original_key = row["original_acceptance"].get("replay_key")
        if original_key is not None:
            need(original_key == acceptance["reused_import_keys"][name],
                 "Existing original shared key differs")
    for row in manifest["imports"][3:]:
        name, key = row["module"], row["replay_key"]
        need(name in (THIRD, FORWARD) and isinstance(key, str)
             and re.fullmatch("[0-9a-f]{64}", key) is not None, "Outer key scope differs")
        accepted = third_acceptance if name == THIRD else acceptance
        need(accepted["target_keys"][name] == key
             and accepted["source_modules_sha256"][name] == row["source"]["sha256"],
             "Original Outer target/source/key binding differs")
        if name == THIRD:
            need(intake["keys"][name] == acceptance["reused_import_keys"][name] == key
                 and prior["config"]["accepted_eleven_carrier"]["target_keys"][name] == key,
                 "Third-column original inherited key differs")
        for role in ("source", "object", "trace"):
            spec = row[role]
            need(inventory.get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "Outer original product inventory differs")
    need(original.digest(paths["outer_original_ledger"]) == intake["original_ledger_sha256"],
         "Original Outer ledger byte identity differs")
    return {"status": "ORIGINAL_OUTER_TWO_SOURCE_OBJECT_TRACE_KEYS_BOUND",
            "original_run_id": 51673994948,
            "original_acceptance_sha256": original.digest(paths["outer_acceptance"]),
            "third_original_acceptance_sha256": original.digest(paths["outer_third_original_acceptance"]),
            "actual_ledger_sha256": original.digest(paths["outer_actual_ledger"]),
            "original_ledger_sha256": original.digest(paths["outer_original_ledger"]),
            "shared_source_object_pairs": 9, "ledger_installed_or_merged": False,
            "excluded_unused_modules": manifest["excluded_unused_names"], "new_native_commands": 0}


def restore_additional_imports(packet, pins, cache_root, import_root, evidence_root,
                               original_evidence, original_snapshot):
    packet, cache_root, import_root, evidence_root = map(
        original.clean_root, (packet, cache_root, import_root, evidence_root))
    need(not import_root.exists(), "Additional physical root must be absent")
    for other in (packet, cache_root, evidence_root, original_evidence):
        need(import_root != other and import_root not in other.parents
             and other not in import_root.parents, "Additional root overlaps another authority")
    spec = pins["additional_imports"]
    need(spec["file"] == "ADDITIONAL_INPUTS.json"
         and spec["sha256"] == pins["files"][spec["file"]], "Additional manifest pin differs")
    raw = original.pinned_file(packet, spec["file"], pins)
    manifest = original.parse_json(raw)
    need(manifest.get("schema") == SCHEMA and manifest.get("toolchain") == TOOLCHAIN
         and manifest.get("expected_import_count") == 5
         and manifest.get("expected_combined_import_count") == 212
         and manifest.get("old_native_processes_permitted") == 0,
         "Additional manifest scope differs")
    rows = manifest.get("imports")
    need(isinstance(rows, list) and [r.get("module") for r in rows] == list(EXACT_NAMES),
         "Exact additional five module set/order differs")
    need(manifest["original207_manifest_sha256"] == pins["closure"]["sha256"]
         == original.digest(packet / "accepted_imports.json"), "Original207 manifest changed")
    baseline_intake = read_json(original_evidence / "intake.json")
    baseline = {r["module"]: r for r in baseline_intake["modules"]}
    need(baseline_intake.get("status") == "passed" and len(baseline) == len(original_snapshot) == 207
         and not set(baseline) & set(EXACT_NAMES), "Original207 restoration is incomplete")
    original.mkdir(import_root); original.mkdir(evidence_root)
    original.preserve_bytes(evidence_root / "ADDITIONAL_INPUTS.json", raw)
    intake = {"schema": "p196-r64-k3-additional-intake-v1", "status": "restoring",
              "native_commands_run": 0, "original207_receipt_unchanged": True,
              "modules": [], "records": {}, "downloads": []}
    resolver = None
    try:
        resolver = original.Resolver(manifest, cache_root)
        paths, frozen = {}, {}
        for key, record in manifest["evidence"].items():
            path = resolver.materialize(record)
            # Shared old object payloads stay only in the omitted provider cache.
            keep = not (key.startswith("outer_shared_") and key.endswith("_olean"))
            if keep:
                target = evidence_root / "original-evidence" / (key + ".bin")
                original.copy_exact(path, target, record["sha256"], record["bytes"])
                path = target
            paths[key] = path
            frozen[str(path)] = record["sha256"]
            intake["records"][key] = {"path": str(path), "bytes": record["bytes"],
                                      "sha256": record["sha256"], "provider": record,
                                      "export_payload": keep}
        global_acceptance = check_global_acceptance(
            packet, pins, manifest, paths, baseline, original_snapshot)
        outer_acceptance = check_outer_acceptance(packet, pins, manifest, paths, baseline)
        snapshot = {}
        for row in rows:
            name = row["module"]
            source = resolver.materialize(row["source"])
            obj = resolver.materialize(row["object"])
            need(original.lean_imports(source.read_bytes()) == row["imports"],
                 "Actual additional source imports differ: " + name)
            source_path = evidence_root / original.module_path(name, ".lean")
            object_path = import_root / original.module_path(name, ".olean")
            original.copy_exact(source, source_path, row["source"]["sha256"], row["source"]["bytes"])
            original.copy_exact(obj, object_path, row["object"]["sha256"], row["object"]["bytes"])
            item = {"module": name, "imports": row["imports"],
                    "source_path": str(source_path), "source_sha256": row["source"]["sha256"],
                    "source_bytes": row["source"]["bytes"],
                    "object_path": str(object_path), "object_sha256": row["object"]["sha256"],
                    "object_bytes": row["object"]["bytes"],
                    "original_acceptance_kind": row["acceptance_kind"],
                    "original_replay_key": row["replay_key"], "original_trace": row["trace"]}
            if row["trace"] is not None:
                trace = resolver.materialize(row["trace"])
                value = hashlib.sha256(TOOLCHAIN.encode())
                for path in (obj, trace):
                    with path.open("rb") as stream:
                        for block in iter(lambda: stream.read(1048576), b""):
                            value.update(block)
                need(value.hexdigest() == row["replay_key"], "Original Outer object/trace key differs")
                trace_path = evidence_root / "original-traces" / (name + ".trace")
                original.copy_exact(trace, trace_path, row["trace"]["sha256"], row["trace"]["bytes"])
                frozen[str(trace_path)] = row["trace"]["sha256"]
                item["original_trace_path"] = str(trace_path)
            else:
                need(row["replay_key"] is None and name in GLOBAL_NAMES, "Unexpected absent trace/key")
            frozen[str(source_path)] = row["source"]["sha256"]
            snapshot[original.module_path(name, ".olean")] = row["object"]["sha256"]
            intake["modules"].append(item)
        original.freeze_imports(import_root)
        original.verify_unchanged(import_root, snapshot)
        acceptance = {"global3": global_acceptance, "outer2": outer_acceptance}
        intake.update(status="passed", snapshot=snapshot, acceptance=acceptance,
                      downloads=resolver.downloads, frozen_files=frozen)
        original.write_json(evidence_root / "intake.json", intake)
        return {"root": str(import_root), "evidence": str(evidence_root), "snapshot": snapshot,
                "acceptance": acceptance, "manifest_sha256": hashlib.sha256(raw).hexdigest()}
    except Exception as error:
        intake.update(status="failed", error_type=type(error).__name__, error=str(error))
        if resolver is not None:
            intake["downloads"] = resolver.downloads
        original.write_json(evidence_root / "intake.json", intake)
        raise
    finally:
        if resolver is not None:
            resolver.close()


def bind_additional_imports(packet, pins, additional, baseline, original_snapshot, frozen):
    need(len(baseline) == len(original_snapshot) == 207, "Original207 subset changed")
    root, evidence = Path(additional["root"]), Path(additional["evidence"])
    receipt_path = evidence / "intake.json"
    receipt = read_json(receipt_path)
    need(receipt.get("status") == "passed" and receipt.get("native_commands_run") == 0
         and [r["module"] for r in receipt["modules"]] == list(EXACT_NAMES),
         "Additional restoration did not pass")
    need(receipt["snapshot"] == additional["snapshot"]
         and receipt["acceptance"] == additional["acceptance"],
         "Additional receipt/snapshot differs")
    original.verify_unchanged(root, additional["snapshot"])
    frozen[str(receipt_path)] = original.digest(receipt_path)
    frozen.update(receipt["frozen_files"])
    plan, graph = {}, {}
    for row in receipt["modules"]:
        name = row["module"]
        relative = original.module_path(name, ".olean")
        source = evidence / original.module_path(name, ".lean")
        obj = root / relative
        need(row["source_path"] == str(source) and row["object_path"] == str(obj)
             and original.digest(source) == row["source_sha256"]
             and original.digest(obj) == row["object_sha256"] == additional["snapshot"][relative],
             "Additional source/object binding changed")
        deps = original.lean_imports(source.read_bytes())
        need(deps == row["imports"], "Additional source graph changed")
        graph[name] = [n for n in deps if n.startswith(("P196.", "P196Research13."))]
        plan[relative] = {"target": str(obj), "object_sha256": row["object_sha256"]}
    return plan, graph
