"""Prepare native009 text and metadata only. This program never invokes Lean.
Without a hash-bound genuine007 intake it writes only a pending proposal.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import ast
import copy
import difflib
import hashlib
import json
import re

CP = Path(__file__).resolve().parent.parent
V = CP / "verification"
MOD = "P196.Direct196Nongrowth.FourZero13IndexFourTenSecondMarker"
PRE = "P196.Direct196Nongrowth.FourZero13IndexFourTenMarker"
R90 = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerSecondGrowth"
END = "Direct196Nongrowth.FourZero13IndexFourTenSecondMarker.actual196_four_run_zero13_index_four_ten_second_marker"
PRE_END = "Direct196Nongrowth.FourZero13IndexFourTenMarker.actual196_four_run_zero13_index_four_ten_marker"
SOURCE_SHA = "17fa4abf97e84cd34640e3e0a5661919efc6a2a6d2fab5311c2fc99ee89cfd00"
PRE_SHA = "19cfba3165061de01aca7b91973025ed22cf98204cdc506baebed3752e37dd4f"
BASE_SHA = "2aa6313a0673a1237125ad17b1c2ee43d41d8afdc247b4191d2dc0f43cac92c6"
CONTROLLER_SHA = "2c997bc9e8b3be1b2a3efeedebe4e83c7bfc58a91f5340a38d24321ee2baac4d"
R90_INTAKE_SHA = "2513e3a32d35f633cd93cb718660db72a703525b339032f12528f413c72a4688"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def binding(path):
    path = Path(path)
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": sha(data)}


def pinned(path, expected):
    item = binding(path)
    assert item["sha256"] == expected, (str(path), item["sha256"], expected)
    return item


def save_bytes(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, "Refusing to replace different prior bytes: " + str(path)
    else:
        with path.open("xb") as f:
            f.write(data)
    return binding(path)


def save_json(path, value):
    return save_bytes(path, (json.dumps(value, indent=2) + "\n").encode())


def source_imports(text):
    return re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", text, re.M)


def class_text(text):
    tree = ast.parse(text)
    node = next(n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "Bundle")
    return ast.get_source_segment(text, node)


def substitute_once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--accepted007-intake")
    parser.add_argument("--accepted007-intake-sha256")
    args = parser.parse_args()
    assert bool(args.accepted007_intake) == bool(args.accepted007_intake_sha256)
    final = bool(args.accepted007_intake)
    baseline_path = V / "short-bundle-007-manifest.json"
    baseline_binding = pinned(baseline_path, BASE_SHA)
    baseline = json.loads(baseline_path.read_text())
    controller_path = V / "run_short_bundle_007.py"
    controller_binding = pinned(controller_path, CONTROLLER_SHA)
    original_controller = controller_path.read_text()
    original_source = CP / "P196/Direct196Nongrowth/FourZero13IndexFourTenSecondMarker.lean.txt"
    source_binding = pinned(original_source, SOURCE_SHA)
    text = original_source.read_text()
    assert source_imports(text) == [PRE, R90]
    assert re.findall(r"^theorem\s+([A-Za-z0-9_]+)", text, re.M) == [END.rsplit(".", 1)[1]]
    assert re.findall(r"^#print axioms\s+(\S+)", text, re.M) == [END.rsplit(".", 1)[1]]
    assert not re.search(r"\b(sorry|admit|native_decide)\b", text)
    assert not re.search(r"^\s*(?:axiom|opaque)\s+", text, re.M)
    snapshot = V / "short-bundle-009-sources" / (MOD.replace(".", "/") + ".lean")
    snapshot_binding = save_bytes(snapshot, original_source.read_bytes())
    snapshot_txt = save_bytes(Path(str(snapshot) + ".txt"), original_source.read_bytes())
    original_status = V / "four-zero13-ten-second-marker-source-only-001.json"
    pinned(original_status, "8192a4d1d92001bcca146384d8dcdc4914328f80ad5991c924979feb0ee39627")
    review = CP / "review/four-zero13-ten-second-marker-source-review-root-002.json"
    assert review.exists(), "Root's source-bound independent review is required."
    review_binding = pinned(review, "edd1c1034874f7e0ac5fdb9d3ccfb38bf2e1126f1231c29c71b141ffbe9cd928")
    review_text = review.read_text()
    assert SOURCE_SHA in review_text
    source_record_path = V / "short-bundle-009-source-preparation.json"
    if source_record_path.exists():
        prepared = json.loads(source_record_path.read_text())["prepared_at_utc"]
    else:
        prepared = datetime.now(timezone.utc).isoformat()
    source_record = {
        "schema": "p196-native009-source-preparation-v1",
        "status": "SOURCE_SNAPSHOTS_ONLY_NOT_NATIVE_VERIFIED",
        "prepared_at_utc": prepared,
        "original_source": source_binding,
        "snapshots": [snapshot_binding, snapshot_txt],
        "original_source_status": binding(original_status),
        "independent_source_review": review_binding,
        "endpoints": [END], "public_theorem_count": 1,
        "native_commands_run": [],
    }
    source_record_binding = save_json(source_record_path, source_record)
    audit = ("import " + MOD + "\n\nset_option pp.all true in\n#check @" + END
             + "\n#print axioms " + END + "\n")
    audit_binding = save_bytes(V / "short-bundle-009-imported-audit.lean.txt", audit.encode())
    old_rows = copy.deepcopy(baseline["dependencies"])
    assert len(old_rows) == 157
    known = {x["module"]: x for x in old_rows}
    assert len(known) == 157
    r90_intake_path = V / "r90-zero-gap-second-growth2-low-exit1-run51667518395/accepted-intake.json"
    r90_intake_binding = pinned(r90_intake_path, R90_INTAKE_SHA)
    r90_intake = json.loads(r90_intake_path.read_text())
    assert r90_intake["status"] == "ACCEPTED_FROM_ORIGINAL_EVIDENCE"
    assert r90_intake["errors"] == []
    item = next(x for x in r90_intake["accepted_targets"] if x["module"] == R90)
    pinned(item["source"]["path"], item["source"]["sha256"])
    r90_object_present = Path(item["object"]["path"]).is_file()
    if r90_object_present:
        pinned(item["object"]["path"], item["object"]["sha256"])
    assert item["source"]["sha256"] == "415c8d86fbf84cce949464c37cb4d472e2961ecc8c0f7807000790b54644d08d"
    assert item["object"]["sha256"] == "7677f7228ff5d35d6b41bf1de565e40d711ea0aacd9fcdde9b87c1b1a471a9f6"
    assert source_imports(Path(item["source"]["path"]).read_text()) == item["imports"]
    r90_row = {
        "module": R90,
        "source_path": item["source"]["path"],
        "source_sha256": item["source"]["sha256"],
        "source_bytes": item["source"]["bytes"],
        "imports": item["imports"],
        "object_relative_path": R90.replace(".", "/") + ".olean",
        "object_path": item["object"]["path"],
        "object_sha256": item["object"]["sha256"],
        "object_bytes": item["object"]["bytes"],
        "acceptance_record": str(r90_intake_path),
        "acceptance_record_sha256": R90_INTAKE_SHA,
    }
    for name, prior in r90_intake["unchanged_old_project_inputs"].items():
        assert known[name]["source_sha256"] == prior["source"]["sha256"]
        assert known[name]["object_sha256"] == prior["object"]["sha256"]
    pre_source_row = next(x for x in baseline["targets"] if x["module"] == PRE)
    assert pre_source_row["source_sha256"] == PRE_SHA
    pinned(pre_source_row["source_path"], PRE_SHA)
    pending_row = {
        "module": PRE,
        "source_path": pre_source_row["source_path"],
        "source_sha256": PRE_SHA,
        "source_bytes": pre_source_row["source_bytes"],
        "imports": pre_source_row["imports"],
        "status": "PENDING_GENUINE_ORIGINAL007_INTAKE_NO_OBJECT_OR_ACCEPTANCE_BOUND",
    }
    dependencies = old_rows + [r90_row]
    pre_intake_binding = None
    pre_intake = None
    if final:
        pre_intake_path = Path(args.accepted007_intake).resolve()
        pre_intake_binding = pinned(pre_intake_path, args.accepted007_intake_sha256)
        pre_intake = json.loads(pre_intake_path.read_text())
        assert pre_intake["status"] == "EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE"
        assert pre_intake["original_frozen_manifest_sha256"] == BASE_SHA
        assert pre_intake["original_controller_sha256"] == CONTROLLER_SHA
        assert pre_intake["new_compilations"] == 0
        assert pre_intake["new_replays"] == 0
        assert pre_intake["new_endpoint_audits"] == 0
        assert pre_intake["native_commands_run_by_intake"] == []
        assert pre_intake["original_native_process_count"] == 5
        assert pre_intake["endpoint_count"] == 2
        assert pre_intake["original_native_wall_seconds"] <= 60.0
        accepted = next(x for x in pre_intake["modules"] if x["module"] == PRE)
        assert accepted["source_sha256"] == PRE_SHA
        assert accepted["source_bytes"] == pre_source_row["source_bytes"]
        assert accepted["imports"] == pre_source_row["imports"]
        assert accepted["endpoints"] == [PRE_END]
        assert accepted["verification_status"] == "COMPILED_OFFICIAL_SAME_OBJECT_REPLAYED_FULL_IMPORTED_AUDIT_PASSED"
        for category in ["source", "object"]:
            b = pinned(accepted[category + "_path"], accepted[category + "_sha256"])
            assert b["bytes"] == accepted[category + "_bytes"]
        for kind in ["compile", "replay"]:
            stage = accepted["stages"][kind]
            assert stage["exit_code"] == 0
            receipt = stage["original_receipt"]
            assert receipt["source_hashes_before"][PRE] == PRE_SHA
            assert receipt["source_hashes_after"][PRE] == PRE_SHA
            assert receipt["object_hashes_after"][PRE] == accepted["object_sha256"]
            if kind == "replay":
                assert receipt["object_hashes_before"][PRE] == accepted["object_sha256"]
        audited = pre_intake["imported_audit"]
        assert audited["exit_code"] == 0
        assert PRE_END in audited["endpoint_axioms"]
        assert set(audited["endpoint_axioms"][PRE_END]) <= set(baseline["policy"]["allowed_axioms"])
        pre_row = {key: accepted[key] for key in [
            "module", "source_path", "source_sha256", "source_bytes", "imports",
            "object_path", "object_sha256", "object_bytes"]}
        pre_row["object_relative_path"] = PRE.replace(".", "/") + ".olean"
        pre_row["acceptance_record"] = str(pre_intake_path)
        pre_row["acceptance_record_sha256"] = pre_intake_binding["sha256"]
        dependencies.append(pre_row)
    graph = {x["module"]: x for x in dependencies}
    if not final:
        graph[PRE] = pending_row
    seen = set()
    todo = [PRE, R90]
    standard = {x["module"] for x in baseline["standard_imports"]}
    while todo:
        name = todo.pop()
        if name in seen or name in standard:
            continue
        assert name in graph, "Unbound project import: " + name
        seen.add(name)
        todo.extend(graph[name]["imports"])
    assert seen == set(graph) and len(seen) == 159
    assert dependencies[:157] == baseline["dependencies"]
    resolution = {
        "schema": "p196-native009-dependency-resolution-v1",
        "status": "ALL_INPUTS_ACCEPTED_NO_NATIVE_RUN" if final else "PENDING_ORIGINAL007_INTAKE",
        "baseline157": baseline_binding,
        "unchanged_old_rows": 157,
        "new_accepted_r90": r90_intake_binding,
        "r90_input_source_object_identities_match_existing_five": True,
        "r90_source_physically_hash_checked": True,
        "r90_object_physically_hash_checked": r90_object_present,
        "r90_object_status": "PRESENT_EXACT" if r90_object_present else "ABSENT_AFTER_RESET_ORIGINAL_ACCEPTANCE_BOUND_HOSTED_PREFLIGHT_MUST_RESTORE_AND_REHASH",
        "new_accepted007": pre_intake_binding,
        "pending007": None if final else pending_row,
        "logical_closure_count": 159,
        "accepted_dependency_count": len(dependencies),
        "omitted_old_rows": [], "unbound_project_imports": [],
        "local_historical_cache_rebuilt_or_restored": False,
        "native_commands_run": [],
    }
    resolution_name = "short-bundle-009-dependency-resolution.json" if final else "short-bundle-009-pending-dependency-resolution-001.json"
    resolution_binding = save_json(V / resolution_name, resolution)
    manifest = copy.deepcopy(baseline)
    manifest.update({
        "schema": "p196-fixed-short-native-bundle-v9",
        "status": "PINNED_NOT_ALLOCATED_NOT_RUN" if final else "PROVISIONAL_PENDING007_NOT_EXECUTABLE",
        "target_verification_status": "ONE_NEW_TARGET_NOT_YET_COMPILED",
        "prepared_at_utc": prepared,
        "allocation_request": None,
        "serotine_claim": {"owner": "researcher11", "task_id": "p196-r11-zero13-ten-actual-second-marker-transport", "fence": 1},
        "targets": [{
            "module": MOD, "source_path": str(snapshot),
            "source_sha256": SOURCE_SHA, "source_bytes": source_binding["bytes"],
            "imports": [PRE, R90],
            "object_relative_path": MOD.replace(".", "/") + ".olean",
            "endpoints": [END], "verification_status": "NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED"}],
        "endpoint_inventory": [END], "type_inventory": [END],
        "dependencies": dependencies, "audit_source": audit_binding,
        "audit_specification": {
            "full_type_commands": ["#check @" + END],
            "full_type_pretty_printing": "pp.all=true",
            "axiom_commands": ["#print axioms " + END],
            "scope": "One full theorem type and the exact sole endpoint axiom inventory."},
        "prepared_source_snapshot_record": source_record_binding,
        "exact_accepted_input_set_reference": {
            "baseline_manifest": baseline_binding,
            "unchanged_row_count": 157,
            "all_prior_dependency_rows_unchanged": True,
            "new_r90_accepted_count": 1,
            "new007_accepted_count": 1 if final else 0,
            "pending_count": 0 if final else 1,
            "required_total": 159,
            "resolution_record": resolution_binding},
        "local_dependency_materialization": "No historical cache restoration. New accepted sources are hash-checked. The R90 object is checked if present, otherwise bound through its genuine original acceptance; hosted preflight must restore and hash every exact accepted input.",
        "out_of_scope_source": "No earlier-predecessor, actual LowExit, first-hit cases, additional controls, or pending family target.",
        "native_stage_labels": ["01-compile", "01-replay", "04-full-imported-audit"],
        "native_stage_label_note": "Label04 preserves the unchanged Bundle class; it is the third and last native process.",
        "expected_maximum_native_process_count": 3,
        "native_commands_run": [],
    })
    manifest["accepted_dependency_provenance"]["native009_resolution"] = resolution_binding
    if not final:
        manifest["pending_dependencies"] = [pending_row]
    controller = original_controller.replace("short-bundle-007", "short-bundle-009")
    controller = substitute_once(controller, "sealed two-target bundle", "sealed single-target bundle")
    controller = substitute_once(controller,
        "'FourZero13IndexFourSmall', 'FourZero13IndexFourTenMarker'",
        "'FourZero13IndexFourTenSecondMarker'")
    controller = substitute_once(controller, "len(plan['endpoint_inventory']) == 2", "len(plan['endpoint_inventory']) == 1")
    controller = substitute_once(controller, "len(plan['dependencies']) == 157", "len(plan['dependencies']) == 159")
    controller = substitute_once(controller, "Only these two targets;", "Only this single target;")
    assert class_text(controller) == class_text(original_controller)
    controller_file = V / ("run_short_bundle_009.py" if final else "run_short_bundle_009.provisional.py.txt")
    new_controller_binding = save_bytes(controller_file, controller.encode())
    controller_diff = "".join(difflib.unified_diff(
        original_controller.splitlines(True), controller.splitlines(True),
        fromfile="run_short_bundle_007.py", tofile="run_short_bundle_009.py"))
    diff_binding = save_bytes(V / "short-bundle-009-controller-diff.txt", controller_diff.encode())
    manifest_name = "short-bundle-009-manifest.json" if final else "short-bundle-009-provisional-manifest-001.json"
    manifest_binding = save_json(V / manifest_name, manifest)
    static = {
        "schema": "p196-native009-static-preparation-v1",
        "status": "STATIC_PREPARATION_PASSED_NOT_NATIVE_RUN" if final else "PROVISIONAL_STATIC_CHECKS_PASSED_PENDING007",
        "source": snapshot_binding, "source_record": source_record_binding,
        "baseline_manifest": baseline_binding,
        "baseline_controller": controller_binding,
        "controller": new_controller_binding,
        "controller_diff": diff_binding,
        "bundle_class_byte_identical": True,
        "bundle_class_sha256": sha(class_text(controller).encode()),
        "python_ast_parsed": True,
        "endpoints": [END], "full_type_audits": 1,
        "logical_dependency_closure_count": 159,
        "accepted_input_count": len(dependencies),
        "pending_input_count": 0 if final else 1,
        "address_space_limit_bytes": 2147483648,
        "aggregate_native_wall_seconds": 60.0,
        "expected_maximum_native_process_count": 3,
        "strict_compiler_flags_preserved": True,
        "official_same_object_checker_preserved": True,
        "both_serial_environment_variables_preserved": True,
        "first_failure_stop_and_exclusive_attempts_preserved": True,
        "exact_imported_axiom_inventory_preserved": True,
        "historical_dependency_rebuilds": False,
        "original007_sources_manifest_controller_and_seal_unchanged": True,
        "native_commands_run": [],
    }
    static_name = "short-bundle-009-static-preparation.json" if final else "short-bundle-009-provisional-static-preparation-001.json"
    static_binding = save_json(V / static_name, static)
    all_bindings = [
        manifest_binding, new_controller_binding, audit_binding, diff_binding,
        source_record_binding, resolution_binding, static_binding,
        snapshot_binding, snapshot_txt, binding(Path(__file__))]
    if final:
        seal = {
            "schema": "p196-short-bundle-seal-v9",
            "prepared_at_utc": datetime.now(timezone.utc).isoformat(),
            "manifest_path": str(V / "short-bundle-009-manifest.json"),
            "manifest_sha256": manifest_binding["sha256"],
            "runner_path": str(controller_file),
            "runner_sha256": new_controller_binding["sha256"],
            "audit_sha256": audit_binding["sha256"],
            "preparation_script_sha256": binding(Path(__file__))["sha256"],
            "source_preparation_sha256": source_record_binding["sha256"],
            "static_preparation_sha256": static_binding["sha256"],
            "dependency_resolution_sha256": resolution_binding["sha256"],
            "controller_diff_sha256": diff_binding["sha256"],
            "targets": 1, "endpoints": 1, "full_type_audits": 1,
            "accepted_dependencies": 159,
            "expected_maximum_native_process_count": 3,
            "accepted_input_receipts": [r90_intake_binding, pre_intake_binding],
            "new_targets_accepted": False,
            "native_commands_run": [],
            "status": "SEALED_SOURCE_PREPARATION_ONLY_NOT_ALLOCATED_NOT_RUN",
        }
        all_bindings.append(save_json(V / "short-bundle-009-seal.json", seal))
    else:
        assert not (V / "short-bundle-009-seal.json").exists()
        assert not (V / "short-bundle-009-manifest.json").exists()
        assert not (V / "run_short_bundle_009.py").exists()
    pinned(baseline_path, BASE_SHA)
    pinned(controller_path, CONTROLLER_SHA)
    handoff = {
        "schema": "p196-native009-handoff-v1",
        "status": "READY_FOR_INDEPENDENT_PREPARATION_REVIEW_NOT_NATIVE_EXECUTED" if final else "PENDING_GENUINE007_INTAKE_NO_EXECUTABLE_MANIFEST_OR_SEAL",
        "target": MOD, "source_sha256": SOURCE_SHA,
        "endpoint_count": 1, "logical_dependency_count": 159,
        "accepted_dependency_count": len(dependencies),
        "expected_maximum_native_process_count": 3,
        "files": all_bindings,
        "independent_source_review": review_binding,
        "accepted_input_resolution": resolution_binding,
        "controller_scope": "The entire Bundle class is byte-identical to007; only batch names, target/count constants and human scope labels differ.",
        "preserved_prior_frozen007": baseline_binding,
        "execution_route": "HOSTED_EXACT_ACCEPTED_BYTES_RESTORATION",
        "no_native_execution_by_preparation": True,
        "native_commands_run": [],
    }
    handoff_name = "short-bundle-009-handoff.json" if final else "short-bundle-009-provisional-handoff-001.json"
    handoff_binding = save_json(V / handoff_name, handoff)
    print(json.dumps({"status": handoff["status"], "handoff": handoff_binding,
        "manifest": manifest_binding, "controller": new_controller_binding,
        "audit": audit_binding, "resolution": resolution_binding,
        "accepted_dependencies": len(dependencies), "logical_dependencies": 159,
        "native_commands_run": []}, indent=2))


if __name__ == "__main__":
    main()

