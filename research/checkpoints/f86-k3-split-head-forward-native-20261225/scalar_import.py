"""Restore one completed Scalar import from linked original stages; execute no proof."""
from pathlib import Path
import re
import restore_imports as original
from scalar_original_validator import runtime_guard, object_guard

MODULE = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
ENDPOINT = "Direct196Nongrowth.K3NotNineHeadRefinement.scalar_head_cases"
SOURCE_SHA = "f3e4bfdda1f655c11ac794db5528fe3f875978418d63eab1295ab2154b2822d4"
AUDIT_SHA = "51a93f2c03ab718396d7e1a9e8914ac1a98ba56130d0386963313a5c1e2a233f"
OBJECT_SHA = "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5"
OBJECT_BYTES = 1375184
ORIGINAL_MANIFEST_SHA = "95dbfca3022b619b91073ceb90fb4f8df56138d69d2c35f71f90b4da67fb2d83"
AUDIT_CONTROLLER_SHA = "244be5c302d4ff4f5e41cc737f29b9ecd3ee56c6d7821dad061715bb7d984367"
AUDIT_RESTORER_SHA = "c28b9eb862b6b047337629f1e1ccd6dc6d525dfbf680fb74dc090ab7a1b00664"
AUDIT_CONTROL_REVIEW_SHA = "6771a2bded3c67341dcef6ab6347e6bf8fbacc25c2ba77dbe078693a8d88c51b"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
IMPORTS = ["P196.Direct196Nongrowth.OneNineClockFrontier"]
GLOBAL_NAMES = (
    "P196.Direct196Nongrowth.OneNineEntryFrontier",
    "P196.Direct196Nongrowth.ThreeEntryEarlierGrowth",
    "P196.Direct196Nongrowth.OneNineClockFrontier",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FIXED_CODE = {
    "run_gate.py": AUDIT_CONTROLLER_SHA,
    "restore_compiled_replayed.py": AUDIT_RESTORER_SHA,
    "additional_imports.py": "6d99e587f88b945654375ab2e257da296c5b3afed404e19ef0ed7b5aded639de",
    "restore_imports.py": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802",
    "consumer_runtime_hydrate.py": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
}
CURRENT_RECORDS = (
    "audit_run", "audit_pins", "audit_export", "audit_source", "audit_type_source",
    "audit_object", "audit_log", "audit_controller", "audit_restorer",
    "audit_original207_manifest", "audit_additional_manifest", "audit_runtime_manifest",
    "audit_source_closure", "audit_original_manifest", "audit_restoration_receipt",
    "audit_original207_intake", "audit_additional3_intake", "audit_control_review",
    "original_carrier",
)
ORIGINAL_ROLES = (
    "run", "source", "failed_audit_source", "compile_log", "replay_log",
    "failed_audit_log", "original207_intake", "additional3_intake", "pins",
    "original_controller", "runtime_inventory", "export_record",
)


def need(value, message):
    original.need(value, "Accepted Scalar import: " + message)


def read_json(path):
    return original.parse_json(Path(path).read_bytes())


def exact_sha(value):
    need(isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None,
         "unresolved SHA256 authority")
    return value


def preflight_scalar_requirement(packet, pins):
    """Missing actual audit acceptance stops before any provider operation."""
    spec = pins.get("scalar_import")
    need(isinstance(spec, dict) and spec.get("file") == "SCALAR_INPUT.json"
         and spec.get("expected_import_count") == 1
         and pins["files"].get(spec["file"]) == spec.get("sha256"),
         "Scalar input pin differs")
    raw = original.pinned_file(packet, spec["file"], pins)
    m = original.parse_json(raw)
    need(m.get("schema") == "p196-r64-linked-scalar-acceptance-import-v2"
         and m.get("status") == "GENUINE_SCALAR_LINKED_ACCEPTANCE_BOUND"
         and m.get("ready") is True, "genuine corrected audit acceptance remains unresolved")
    need(m.get("repository") == "taco-jpg/p196-algorithm"
         and m.get("toolchain") == TOOLCHAIN and m.get("module") == MODULE
         and m.get("endpoint") == ENDPOINT and m.get("imports") == IMPORTS
         and m.get("source_sha256") == SOURCE_SHA and m.get("audit_sha256") == AUDIT_SHA
         and m.get("object_sha256") == OBJECT_SHA and m.get("object_bytes") == OBJECT_BYTES,
         "exact source/object/type identity differs")
    need(m.get("trace") is None and m.get("replay_key") is None
         and m.get("acceptance_kind") == "ORIGINAL_COMPILE_REPLAY_PLUS_CORRECTED_IMPORTED_AUDIT"
         and m.get("old_native_processes_permitted") == 0,
         "do not synthesize a trace/key or execute an old proof")
    need(m.get("upstream_scope") == {
             "accepted_inputs": 210, "retained_compiled_replayed_objects": 1,
             "new_modules": 0, "new_endpoints": 1, "native_stages": 1}
         and m.get("consumer_scope") == {
             "accepted_inputs": 213, "new_modules": 2, "new_endpoints": 2, "native_stages": 6},
         "audit-only authority or consumer scope differs")
    a = m.get("audit_authority")
    need(isinstance(a, dict)
         and all(type(a.get(k)) is int and a[k] > 0 for k in ("run_id", "job_id", "artifact_id"))
         and a.get("attempt") == 1 and isinstance(a.get("source_commit"), str)
         and re.fullmatch("[0-9a-f]{40}", a["source_commit"]) is not None,
         "actual audit run/job/artifact/bootstrap is unresolved")
    for key in ("run_sha256", "pins_sha256", "export_sha256", "restoration_receipt_sha256"):
        exact_sha(a.get(key))
    providers, records = m.get("providers"), m.get("records")
    need(isinstance(providers, dict) and set(providers) == {"scalar_actual", "scalar_inner"}
         and isinstance(records, dict)
         and set(records) == set(CURRENT_RECORDS) | {"original_" + k for k in ORIGINAL_ROLES},
         "complete actual provider/member inventory is unresolved")
    outer, inner = providers["scalar_actual"], providers["scalar_inner"]
    need(outer.get("kind") == "artifact" and outer.get("repository") == m["repository"]
         and outer.get("artifact_id") == a["artifact_id"] and outer.get("format") == "zip"
         and inner.get("kind") == "nested_archive" and inner.get("archive") == "scalar_actual"
         and inner.get("format") == "zip", "actual nested carrier binding differs")
    for row in list(providers.values()) + list(records.values()):
        need(isinstance(row, dict), "unresolved actual member")
        exact_sha(row.get("sha256"))
        need(type(row.get("bytes")) is int and row["bytes"] >= 0, "unresolved member size")
        if row.get("kind") in ("archive_member", "nested_archive"):
            original.relative(row.get("member"))
    need(all(x.get("kind") == "archive_member" and x.get("archive") == "scalar_inner"
             for x in records.values()), "members must belong to the single actual carrier")
    fixed = {
        "audit_source": SOURCE_SHA, "audit_type_source": AUDIT_SHA,
        "audit_object": OBJECT_SHA, "audit_controller": AUDIT_CONTROLLER_SHA,
        "audit_restorer": AUDIT_RESTORER_SHA, "audit_original_manifest": ORIGINAL_MANIFEST_SHA,
        "audit_control_review": AUDIT_CONTROL_REVIEW_SHA,
        "audit_original207_manifest": pins["closure"]["sha256"],
        "audit_runtime_manifest": pins["runtime"]["inventory"]["sha256"],
    }
    fixed.update(audit_run=a["run_sha256"], audit_pins=a["pins_sha256"],
                 audit_export=a["export_sha256"],
                 audit_restoration_receipt=a["restoration_receipt_sha256"])
    for key, value in fixed.items():
        need(records[key]["sha256"] == value, "actual evidence pin differs: " + key)
    need(records["audit_object"]["bytes"] == OBJECT_BYTES, "retained object size differs")
    original_spec = original.parse_json(original.pinned_file(
        packet, "scalar_authority/ORIGINAL_COMPILED_REPLAYED.json", pins))
    need(pins["files"]["scalar_authority/ORIGINAL_COMPILED_REPLAYED.json"]
         == ORIGINAL_MANIFEST_SHA, "original compile/replay manifest changed")
    for role in ORIGINAL_ROLES:
        expected, actual = original_spec["evidence"][role], records["original_" + role]
        need((actual["sha256"], actual["bytes"]) == (expected["sha256"], expected["bytes"]),
             "original evidence identity differs: " + role)
    carrier = original_spec["providers"]["scalar_outer"]
    need((records["original_carrier"]["sha256"], records["original_carrier"]["bytes"])
         == (carrier["sha256"], carrier["bytes"]), "original carrier identity differs")
    for key in ("independent_actual_review", "independent_control_review"):
        review = m.get(key)
        need(isinstance(review, dict) and isinstance(review.get("file"), str)
             and review.get("sha256") == pins["files"].get(review["file"])
             and isinstance(review.get("required_status"), str)
             and review["required_status"].startswith("PASS_"),
             "genuine source/control/actual review is unresolved: " + key)
        content = original.parse_json(original.pinned_file(packet, review["file"], pins))
        need(content.get("status") == review["required_status"], "review status differs: " + key)
    need(m["independent_control_review"]["sha256"] == AUDIT_CONTROL_REVIEW_SHA,
         "reviewed one-audit controller authority changed")
    return m, raw, original_spec

def project_scalar_context(packet, paths, old_evidence, old_snapshot, additional, plan, graph):
    """Use original207 plus Global3, excluding the two Outer imports."""
    old = read_json(Path(old_evidence) / "intake.json")
    extra = read_json(Path(additional["evidence"]) / "intake.json")
    baseline = {r["module"]: r for r in old["modules"]}
    extras = {r["module"]: r for r in extra["modules"]}
    need(old.get("status") == extra.get("status") == "passed"
         and len(baseline) == len(old_snapshot) == 207 and len(extras) == 5
         and set(GLOBAL_NAMES) <= set(extras) and len(plan) == len(graph) == 212,
         "original212 restoration must pass first")
    for name, expected in (("audit_original207_manifest", "accepted_imports.json"),
                           ("audit_runtime_manifest", "runtime_manifest.json"),
                           ("audit_additional_manifest", "scalar_authority/audit_only_ADDITIONAL_INPUTS.json"),
                           ("audit_source_closure", "scalar_authority/audit_only_EXACT_SOURCE_CLOSURE.json"),
                           ("audit_original_manifest", "scalar_authority/ORIGINAL_COMPILED_REPLAYED.json")):
        need(paths[name].read_bytes() == (packet / expected).read_bytes(),
             "original immutable Scalar input differs: " + name)
    global_snapshot = {original.module_path(n, ".olean"): extras[n]["object_sha256"]
                       for n in GLOBAL_NAMES}
    combined = dict(old_snapshot)
    need(not set(combined) & set(global_snapshot), "overlapping original authorities")
    combined.update(global_snapshot)
    need(len(combined) == 210, "Scalar context count differs")
    projected_plan = {n: plan[n] for n in combined}
    need(all(projected_plan[n]["object_sha256"] == h for n, h in combined.items()),
         "current Scalar-context object differs")
    projected_graph = {n: graph[n] for n in set(baseline) | set(GLOBAL_NAMES)}
    projected_graph[MODULE] = IMPORTS
    need(len(projected_graph) == 211, "Scalar graph projection differs")
    gm = read_json(paths["audit_additional_manifest"])
    current = original.parse_json((packet / "ADDITIONAL_INPUTS.json").read_bytes())
    need(gm.get("expected_import_count") == 3 and gm.get("expected_combined_import_count") == 210
         and [r["module"] for r in gm["imports"]] == list(GLOBAL_NAMES)
         and gm["imports"] == current["imports"][:3],
         "original Global3 source/object/null-key authority differs")
    for role, actual_rows, count in (
            ("original207_intake", baseline, 207),
            ("additional3_intake", {n: extras[n] for n in GLOBAL_NAMES}, 3)):
        for prefix in ("original_", "audit_"):
            receipt = read_json(paths[prefix + role])
            rows = receipt.get("modules")
            need(receipt.get("status") == "passed" and isinstance(rows, list)
                 and len(rows) == count and len({r["module"] for r in rows}) == count
                 and set(r["module"] for r in rows) == set(actual_rows),
                 "intake module set differs: " + prefix + role)
            for row in rows:
                now = actual_rows[row["module"]]
                for key in ("imports", "source_sha256", "object_sha256"):
                    need(row[key] == now[key], "source/object/context differs: " + row["module"])
    return projected_plan, projected_graph, global_snapshot

def check_original_stages(packet, pins, original_spec, all_paths, plan, graph,
                          original207, additional3):
    """Reuse the reviewed original stage guards without calling its restorer."""
    manifest = original_spec
    paths = {k: all_paths["audit_object"] if k == "object" else all_paths["original_" + k]
             for k in manifest["evidence"]}
    run, original_pins, export = (read_json(paths[k]) for k in ("run", "pins", "export_record"))
    for key, row in manifest["evidence"].items():
        if key != "export_record":
            need(export["members"].get(row["member"]) ==
                 {"bytes": row["bytes"], "sha256": row["sha256"]},
                 "original export evidence differs: " + key)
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
    need(paths["replay_log"].read_bytes() == b""
         and b"unknown identifier 'DoubleLowGuard'" in paths["failed_audit_log"].read_bytes(),
         "original successful replay or failed audit log differs")
    return run, stages


def parse_actual_axioms(text):
    pattern = (r"'" + re.escape(ENDPOINT)
               + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
    hits = list(re.finditer(pattern, text))
    need(len(hits) == 1, "missing/duplicate actual Scalar axiom report")
    values = [v.strip() for v in (hits[0].group(1) or "").split(",") if v.strip()]
    need(set(values) <= ALLOWED_AXIOMS, "forbidden actual Scalar axiom")
    reports = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text)
    need(len(reports) == 1, "unexpected actual audit report")
    return {ENDPOINT: values}

def check_completed_audit(packet, pins, m, paths, plan, graph, original207, additional3, original_run):
    a = m["audit_authority"]
    run, audit_pins, export = (read_json(paths[k]) for k in ("audit_run", "audit_pins", "audit_export"))
    need(export.get("schema") == "p196-r64-k3-scalar-audit-only-evidence-export-v1"
         and export.get("job_status") == "success"
         and export.get("planned_new_native_stages") == 1
         and export.get("selected_module_compilations_planned") == 0
         and export.get("official_replays_planned") == 0
         and export.get("new_canonical_replay_key") is None
         and export.get("original_compiled_replayed_artifact_id") == 17828407257
         and export.get("original_compiled_replayed_artifact_sha256") ==
             "9835b89ff7bad2e407cfb33bf2615fee6172499a3a7c4f31e54c3d3f72f705e7",
         "actual one-audit export scope differs")
    need(export.get("allowed_retained_objects") == [m["records"]["audit_object"]["member"]],
         "actual export selected-object scope differs")
    for key, spec in m["records"].items():
        if key != "audit_export":
            need(export["members"].get(spec["member"]) ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "actual export member differs: " + key)
    need(audit_pins.get("enabled") is True and audit_pins.get("schema") == 1
         and audit_pins.get("toolchain") == TOOLCHAIN
         and audit_pins.get("runtime") == pins["runtime"]
         and audit_pins.get("limits") == pins["limits"]
         and audit_pins.get("context_conflicts") == []
         and audit_pins.get("activation_blockers") == []
         and audit_pins.get("new_scope") == m["upstream_scope"],
         "actual enabled audit scope/runtime/limits differ")
    need(audit_pins.get("closure") == pins["closure"]
         and audit_pins.get("dependency_bindings") == pins["dependency_bindings"],
         "original207 acceptance authorities differ")
    for name, digest in FIXED_CODE.items():
        need(audit_pins["files"].get(name) == digest, "actual audit runtime pin differs: " + name)
    need(audit_pins["control_review"]["sha256"] == AUDIT_CONTROL_REVIEW_SHA
         and audit_pins["files"].get(audit_pins["control_review"]["file"]) == AUDIT_CONTROL_REVIEW_SHA,
         "actual one-audit review binding differs")
    targets = audit_pins.get("targets")
    need(isinstance(targets, list) and len(targets) == 1, "actual audit target count differs")
    target = targets[0]
    need(target.get("module") == MODULE and target.get("source_sha256") == SOURCE_SHA
         and target.get("audit_sha256") == AUDIT_SHA and target.get("source_imports") == IMPORTS
         and target.get("audit_imports") == [MODULE] and target.get("endpoints") == [ENDPOINT]
         and target.get("audit_print_names") == {ENDPOINT: ENDPOINT},
         "actual source/full-type audit endpoint differs")
    need(audit_pins["additional_imports"]["sha256"] ==
             original.digest(paths["audit_additional_manifest"])
         and audit_pins["files"][target["source_file"]] == SOURCE_SHA
         and audit_pins["files"][target["audit_file"]] == AUDIT_SHA,
         "actual source or additional authority pin differs")
    need(paths["audit_source"].read_bytes() == paths["original_source"].read_bytes()
         == (packet / "scalar_authority/K3NotNineScalarHeadRefinement.lean.txt").read_bytes()
         and original.lean_imports(paths["audit_source"].read_bytes()) == IMPORTS,
         "exact compiled Scalar source differs")
    repaired = paths["audit_type_source"].read_bytes()
    qualified = b"Direct196Nongrowth.DoubleLowGuard"
    need(repaired == (packet / "scalar_authority/FullTypeAudit.lean.txt").read_bytes()
         and repaired.count(qualified) == 1
         and repaired.replace(qualified, b"DoubleLowGuard", 1) == paths["original_failed_audit_source"].read_bytes(),
         "literal audit inverse differs")
    need(run.get("status") == "passed" and "failure" not in run
         and run.get("source_commit") == a["source_commit"]
         and run.get("pins_sha256") == a["pins_sha256"]
         and run.get("source_ancestry") == audit_pins["source_ancestry"]
         and run.get("runtime") == audit_pins["runtime"]
         and run.get("canonical_activation") is False
         and run.get("new_compilations") == run.get("new_official_replays") == 0
         and run.get("new_canonical_replay_key") is None
         and run.get("original_compile_replay_reused") is True
         and run.get("native_processes_started") == run.get("native_launch_attempts") == 1
         and run.get("version_probes") == 0, "actual one-audit success receipt differs")
    need(run.get("accepted_import_count") == 210
         and run.get("original207_import_count") == 207 and run.get("additional_import_count") == 3
         and run.get("accepted_import_snapshot") == original207
         and run.get("additional_import_snapshot") == additional3
         and run.get("source_graph") == graph, "actual Scalar import/graph context differs")
    need({k: v["object_sha256"] for k, v in run["accepted_import_links"].items()} ==
         {k: v["object_sha256"] for k, v in plan.items()},
         "actual Scalar210 object context differs")
    need(run["intake_sha256"] == original.digest(paths["audit_original207_intake"])
         and run["additional_intake_sha256"] == original.digest(paths["audit_additional3_intake"]),
         "actual audit intake receipt binding differs")

    stages = run.get("stages")
    need(isinstance(stages, list) and len(stages) == 1, "actual audit stage count differs")
    stage = stages[0]
    need(stage.get("module") == MODULE and stage.get("stage") == "imported_audit"
         and stage.get("status") == "passed" and stage.get("returncode") == 0
         and not stage.get("timeout", False)
         and stage.get("command") == original_run["stages"][2]["command"]
         and stage.get("log_sha256") == original.digest(paths["audit_log"]),
         "actual corrected audit command/outcome differs")
    relative = original.module_path(MODULE, ".olean")
    parents = runtime_guard(run["runtime_inventory_before_native"], pins)
    for state in (stage["postcheck"], run["latest_postcheck"]):
        object_guard(state, relative)
        runtime_guard(state["runtime"], pins, parents)
    restoration = read_json(paths["audit_restoration_receipt"])
    need(restoration.get("status") == "passed" and restoration.get("native_commands_run") == 0
         and restoration.get("original_compile") == original_run["stages"][0]
         and restoration.get("original_official_replay") == original_run["stages"][1]
         and restoration.get("original_failed_audit") == original_run["stages"][2]
         and restoration.get("source_sha256") == SOURCE_SHA
         and restoration.get("corrected_audit_sha256") == AUDIT_SHA
         and restoration.get("object_sha256") == OBJECT_SHA
         and restoration.get("object_bytes") == OBJECT_BYTES
         and restoration.get("original_full_type_audit_passed") is False
         and restoration.get("current_audit_passed") is False
         and restoration.get("full_endpoint_acceptance_pending_current_audit") is True
         and restoration.get("new_canonical_replay_key") is None,
         "original pre-audit restoration receipt differs")
    retained = run.get("retained_original_authority")
    need(isinstance(retained, dict) and retained.get("relative_object") == relative
         and retained.get("object_sha256") == OBJECT_SHA
         and retained.get("object_bytes") == OBJECT_BYTES
         and retained.get("receipt_sha256") == a["restoration_receipt_sha256"]
         and retained.get("original_run_sha256") == original.digest(paths["original_run"])
         and retained.get("original_compile_returncode") == 0
         and retained.get("original_replay_returncode") == 0
         and retained.get("original_failed_audit_returncode") == 1
         and retained.get("new_canonical_replay_key") is None,
         "actual audit does not bind the authentic original stages")
    completed = run.get("targets")
    need(isinstance(completed, list) and len(completed) == 1, "actual completed target count differs")
    result = completed[0]
    axioms = parse_actual_axioms(paths["audit_log"].read_text())
    need(result.get("module") == MODULE and result.get("status") == "passed"
         and result.get("source_sha256") == SOURCE_SHA and result.get("audit_sha256") == AUDIT_SHA
         and result.get("object_sha256") == OBJECT_SHA and result.get("endpoint_axioms") == axioms
         and result.get("original_run_sha256") == original.digest(paths["original_run"])
         and result.get("restoration_receipt_sha256") == a["restoration_receipt_sha256"]
         and result.get("original_compile_returncode") == 0
         and result.get("original_official_replay_returncode") == 0
         and result.get("current_imported_audit_returncode") == 0
         and result.get("new_canonical_replay_key") is None,
         "completed literal-type/axiom target does not bind all actual stages")
    return {"status": "GENUINE_LINKED_SCALAR_ACCEPTANCE_VALIDATED",
            "module": MODULE, "endpoint": ENDPOINT, "endpoint_axioms": axioms,
            "original_run_id": 51734759374,
            "original_run_sha256": original.digest(paths["original_run"]),
            "audit_run_id": a["run_id"], "audit_job_id": a["job_id"],
            "audit_run_sha256": a["run_sha256"], "audit_source_commit": a["source_commit"],
            "source_sha256": SOURCE_SHA, "object_sha256": OBJECT_SHA,
            "audit_sha256": AUDIT_SHA, "original_compile_returncode": 0,
            "original_official_replay_returncode": 0, "corrected_imported_audit_returncode": 0,
            "native_commands_run_by_this_importer": 0,
            "trace": None, "replay_key": None, "new_canonical_replay_key": None}

def restore_scalar_import(packet, pins, cache_root, import_root, evidence_root,
                          old_evidence, old_snapshot, additional, plan, graph, frozen):
    packet, cache_root, import_root, evidence_root = map(
        original.clean_root, (packet, cache_root, import_root, evidence_root))
    manifest, raw, original_spec = preflight_scalar_requirement(packet, pins)
    need(not import_root.exists() and not import_root.is_symlink(),
         "Scalar import root must be fresh")
    need(not evidence_root.exists() and not evidence_root.is_symlink(),
         "Scalar evidence root must be fresh")
    original.mkdir(import_root)
    original.mkdir(evidence_root)
    original.preserve_bytes(evidence_root / "SCALAR_INPUT.json", raw)
    receipt = {"schema": "p196-r64-linked-scalar-import-receipt-v2",
               "status": "restoring", "native_commands_run": 0, "modules": [],
               "records": {}, "downloads": [], "new_canonical_replay_key": None}
    held = {str(evidence_root / "SCALAR_INPUT.json"): pins["scalar_import"]["sha256"]}
    resolver = None
    try:
        resolver = original.Resolver(manifest, cache_root)
        carrier = resolver.materialize(manifest["providers"]["scalar_actual"])
        spec = manifest["providers"]["scalar_actual"]
        kept = evidence_root / "ORIGINAL_SCALAR_AUDIT_ARTIFACT.zip"
        original.copy_exact(carrier, kept, spec["sha256"], spec["bytes"])
        held[str(kept)] = spec["sha256"]
        paths = {}
        for key, spec in manifest["records"].items():
            path = resolver.materialize(spec)
            if key != "audit_object":
                kept = evidence_root / "records" / (key + ".bin")
                original.copy_exact(path, kept, spec["sha256"], spec["bytes"])
                path = kept
            paths[key] = path
            held[str(path)] = spec["sha256"]
            receipt["records"][key] = {"path": str(path), "sha256": spec["sha256"],
                                       "bytes": spec["bytes"], "member": spec["member"]}
        subset_plan, subset_graph, global3 = project_scalar_context(
            packet, paths, old_evidence, old_snapshot, additional, plan, graph)
        original_run, original_stages = check_original_stages(
            packet, pins, original_spec, paths, subset_plan, subset_graph, old_snapshot, global3)
        acceptance = check_completed_audit(
            packet, pins, manifest, paths, subset_plan, subset_graph, old_snapshot, global3, original_run)
        relative = original.module_path(MODULE, ".olean")
        source = evidence_root / original.module_path(MODULE, ".lean")
        obj = import_root / relative
        original.copy_exact(paths["audit_source"], source, SOURCE_SHA, 10050)
        original.copy_exact(paths["audit_object"], obj, OBJECT_SHA, OBJECT_BYTES)
        held[str(source)] = SOURCE_SHA
        snapshot = {relative: OBJECT_SHA}
        original.freeze_imports(import_root)
        original.verify_unchanged(import_root, snapshot)
        row = {"module": MODULE, "imports": IMPORTS, "source_path": str(source),
               "source_sha256": SOURCE_SHA, "source_bytes": 10050,
               "object_path": str(obj), "object_sha256": OBJECT_SHA, "object_bytes": OBJECT_BYTES,
               "original_acceptance_kind": manifest["acceptance_kind"],
               "original_trace": None, "original_replay_key": None}
        receipt.update(status="passed", modules=[row], snapshot=snapshot,
                       acceptance=acceptance, downloads=resolver.downloads,
                       original_compile=original_stages[0],
                       original_official_replay=original_stages[1],
                       original_failed_audit=original_stages[2], frozen_files=held)
        receipt_path = evidence_root / "intake.json"
        original.write_json(receipt_path, receipt)
        frozen.update(held)
        frozen[str(receipt_path)] = original.digest(receipt_path)
        need(original.lean_imports(source.read_bytes()) == IMPORTS,
             "restored Scalar source imports changed")
        return ({relative: {"target": str(obj), "object_sha256": OBJECT_SHA}},
                {MODULE: IMPORTS},
                {"root": str(import_root), "evidence": str(evidence_root),
                 "snapshot": snapshot, "acceptance": acceptance,
                 "manifest_sha256": pins["scalar_import"]["sha256"],
                 "intake_sha256": original.digest(receipt_path)})
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        if resolver is not None:
            receipt["downloads"] = resolver.downloads
        original.write_json(evidence_root / "intake.json", receipt)
        raise
    finally:
        if resolver is not None:
            resolver.close()
