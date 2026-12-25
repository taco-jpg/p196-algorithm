#!/usr/bin/env python3
"""INACTIVE custody adapter: original24 plus actual3, after the accepted Scalar.
No downloader, subprocess, compiler, checker, ledger writer, or acceptance inference.
Actual original24 context and all genuine prerequisite bodies are mandatory.
"""
import hashlib
import json
import os
import stat
from pathlib import Path, PurePosixPath

import restore_imports as original

SCHEMA = "p196-r64-k3-future27-inputs-v1"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PENDING_NAMES = (
    "P196.Direct196Nongrowth.K3NotNineHeadRefinement",
    "P196.Direct196Nongrowth.K3NotNineForwardRefinement",
    "P196.Direct196Nongrowth.K3NotNinePredecessorRefinement",
)


def need(condition, message):
    if not condition:
        raise RuntimeError("Future27: " + message)


def pinned_json(packet, pins, name):
    return original.parse_json(original.pinned_file(packet, name, pins))


def packet_record(packet, pins, spec):
    need(isinstance(spec, dict), "Missing reviewed resolution body")
    raw = original.pinned_file(packet, spec["file"], pins)
    need(hashlib.sha256(raw).hexdigest() == spec["sha256"]
         and len(raw) == spec["bytes"], "Resolution body differs")
    return original.parse_json(raw)


def bounded_file(root, spec):
    name = original.relative(spec["file"])
    path = Path(root) / name
    need(path.resolve(strict=True) == path, "Linked/noncanonical payload path")
    original.regular(path)
    need(path.stat().st_size == spec["bytes"]
         and original.digest(path) == spec["sha256"], "Payload bytes differ: " + name)
    if "mode" in spec:
        need(stat.S_IMODE(path.stat().st_mode) == spec["mode"], "Payload mode differs: " + name)
    return path


def require_resolution(packet, pins):
    manifest = pinned_json(packet, pins, "FUTURE_INPUTS.json")
    need(manifest.get("schema") == SCHEMA
         and manifest.get("original212_count") == 212
         and manifest.get("known_residual_count") == 24
         and manifest.get("accepted_scalar_count") == 1
         and manifest.get("current_base_count") == 213
         and manifest.get("known_original_total") == 237
         and manifest.get("pending_prerequisite_count") == 0
         and manifest.get("resolved_prerequisite_count") == 3
         and manifest.get("eventual_import_count") == 240
         and manifest.get("old_native_processes_permitted") == 0
         and manifest.get("ledger_merge_permitted") is False,
         "Exact original212 + Scalar1 + original24 + pending3 scope differs")
    pending = manifest["prerequisite_requirements"]
    need(tuple(r["module"] for r in pending) == PENDING_NAMES
         and all(r["status"] == "ACTUAL_ACCEPTED_IDENTITY_REQUIRED"
                 and r["trace"] is None and r["replay_key"] is None for r in pending),
         "Exact accepted prerequisite requirements differ")
    # The original acceptances are bound separately from this future gate approval.
    blockers = [name for name in ("prerequisite_resolution",
                "source_runtime_compatibility_review") if manifest.get(name) is None]
    if pins.get("control_review") is None:
        blockers.append("control_review")
    need(not blockers, "Unresolved requirements: " + ", ".join(blockers))
    need(manifest.get("enabled") is True and manifest.get("status") == "REVIEWED_INPUTS_BOUND",
         "Future input specification remains inactive")
    need(manifest["current_execution_runtime"] == pins["runtime"],
         "Current runtime pins differ")
    runtime_review = packet_record(packet, pins, manifest["source_runtime_compatibility_review"])
    context_spec = manifest.get("context_compatibility")
    need(isinstance(context_spec, dict)
         and context_spec.get("original_run_id") == 51742886431
         and context_spec.get("original_job_id") == 159957709645
         and context_spec.get("original_artifact_id") == 17832265855,
         "Completed original24 context authority is absent")
    context = packet_record(packet, pins, context_spec["run"])
    need(runtime_review.get("status") == "PASS_R92_ORIGINAL24_CURRENT_CONTEXT_ACTUAL_REVIEW"
         and runtime_review.get("scope") == {
             "current_context_objects": 35, "unchanged_current212_boundary": 11,
             "original_same_object_replays": 24, "completed": 24, "pending": 0,
             "new_source_compilations": 0, "new_theorem_credit": 0, "new_canonical_keys": 0}
         and runtime_review["original"]["run"] == context_spec["original_run_id"]
         and runtime_review["original"]["job"] == context_spec["original_job_id"]
         and runtime_review["original"]["artifact"] == context_spec["original_artifact_id"]
         and runtime_review["original"]["run_receipt"] == {
             "sha256": context_spec["run"]["sha256"], "bytes": context_spec["run"]["bytes"]}
         and context.get("source_commit") == runtime_review["original"]["bootstrap"]
         and context.get("status") == "passed" and context.get("runtime") == pins["runtime"]
         and context.get("completed_original_context_targets") == 24
         and context.get("pending_original_context_targets") == 0
         and context.get("original_compiler_binary_sha256") is None
         and context.get("original_full_std_inventory") is None
         and context.get("original_unknown_runtime_fields_preserved") is True
         and runtime_review.get("historical_unknowns") == {
             "original_compiler_binary_sha256": None, "original_full_std_inventory": None}
         and runtime_review.get("canonical_integration") is False
         and runtime_review.get("P196_resolved") is False,
         "Exact actual24/current-runtime authority is absent or different")
    resolution = packet_record(packet, pins, manifest["prerequisite_resolution"])
    need(resolution.get("schema") == "p196-k3-genuine-prerequisite-resolution-v1"
         and resolution.get("status") == "ALL_THREE_GENUINE_ACCEPTANCES_BOUND"
         and [r["module"] for r in resolution.get("modules", [])] == list(PENDING_NAMES)
         and resolution.get("ledger_merged") is False,
         "Three authentic prerequisite acceptances remain unresolved")
    review = packet_record(packet, pins, pins["control_review"])
    need(review.get("status") == "PASS_K3_HIGH_SECOND242_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_immutable_input_sha256") == {
             n: value for n, value in pins["files"].items()
             if n != pins["control_review"]["file"]}
         and review.get("prerequisite_resolution_sha256") == manifest["prerequisite_resolution"]["sha256"]
         and review.get("runtime_compatibility_review_sha256") ==
             manifest["source_runtime_compatibility_review"]["sha256"]
         and review.get("approved_scope") == {"accepted_inputs": 242, "new_modules": 2,
                                             "new_endpoints": 5, "native_stages": 6}
         and review.get("approved_runtime_sha256") == {
             n: pins["files"][n] for n in ("run_gate.py", "future_imports.py",
                 "restore_imports.py", "additional_imports.py", "consumer_runtime_hydrate.py",
                 "scalar_import.py", "scalar_original_validator.py", "incoming_imports.py",
                 "trace_boundary.py", "materialize_originals.py")},
         "Exact future control/runtime review is missing")
    return manifest, resolution

def authenticate_original_context(packet, pins, manifest, all35, existing, frozen):
    """Bind the completed original24 receipt without executing its old objects."""
    spec = manifest["context_compatibility"]
    report = packet_record(packet, pins, spec["run"])
    review = packet_record(packet, pins, manifest["source_runtime_compatibility_review"])
    exports = packet_record(packet, pins, spec["export_manifest"])
    need(exports.get("source_commit") == report["source_commit"]
         and str(exports.get("run_id")) == str(spec["original_run_id"])
         and str(exports.get("run_attempt")) == "1"
         and review["original"]["export_manifest"] == {
             "sha256": spec["export_manifest"]["sha256"],
             "bytes": spec["export_manifest"]["bytes"]},
         "Original24 export/report authority differs")
    old = {row["module"]: row for row in all35}
    need(len(old) == len(all35) == 35 and len(existing) == 213,
         "Original35/current213 scope differs")
    names = [name for name in report["source_graph"] if name not in existing]
    expected_sources = {n: row["source_sha256"] for n, row in old.items()}
    expected_objects = {
        original.module_path(n, ".olean"): row["object"]["sha256"] for n, row in old.items()}
    expected_graph = {
        n: [d for d in row["imports"] if d.startswith(("P196.", "P196Research13."))]
        for n, row in old.items()}
    need(report.get("selected_source_hashes") == expected_sources
         and report.get("selected_object_hashes") == expected_objects
         and report.get("source_graph") == expected_graph
         and len(names) == 24 and report.get("affected_consumers") == names
         and report.get("current_boundary_modules") == 11
         and report.get("old_source_compilations") == 0
         and report.get("new_theorem_credit") == 0
         and report.get("canonical_key_updates") == 0
         and report.get("native_processes_started") == 24
         and report.get("native_launch_attempts") == 24,
         "Original24 source/object/graph/native scope differs")
    stages = report.get("stages")
    need(isinstance(stages, list) and [row.get("module") for row in stages] == names,
         "Original24 stage order differs")
    for index, stage in enumerate(stages, 1):
        name = stage["module"]
        log_name = "%02d-compatibility-replay.log" % index
        log = exports["members"].get("r64-r92-context/evidence/" + log_name)
        need(stage.get("status") == "passed" and stage.get("returncode") == 0
             and stage.get("command") == [
                 "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker",
                 name]
             and stage.get("cwd") == "/home/runner/work/_temp/r64-r92-context/lean"
             and stage.get("log") == log_name and isinstance(log, dict)
             and stage.get("log_sha256") == log["sha256"]
             and stage.get("object_sha256_before") == old[name]["object"]["sha256"]
             and stage.get("object_sha256_after") == old[name]["object"]["sha256"],
             "Original24 same-object checker receipt differs")
    current_runtime = review["current_runtime"]
    need(current_runtime.get("manifest_sha256") == pins["runtime"]["inventory"]["sha256"]
         and current_runtime.get("records") == 5145
         and current_runtime.get("actual_entries") == 5151
         and current_runtime.get("regular_files") == 4672
         and current_runtime.get("record_digest") ==
             "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229",
         "Complete reviewed current runtime differs")
    states = [report["before_native"]] + [x["postcheck"] for x in stages]
    states += [report["latest_postcheck"], report["final_postcheck"]]
    need(len(states) == 27, "Original guard count differs")
    for state in states:
        runtime = state.get("runtime", {})
        need(state.get("status") == "passed"
             and state.get("accepted_import_count") == state.get("actual_link_count") == 35
             and state.get("new_object_hashes") == {} and state.get("failures") == []
             and state.get("restored_objects") == {"status": "passed", "object_count": 35}
             and runtime.get("status") == "passed"
             and runtime.get("manifest_sha256") == current_runtime["manifest_sha256"]
             and runtime.get("declared_records") == 5145
             and runtime.get("actual_entries") == 5151
             and runtime.get("declared_regular_files") == 4672
             and runtime.get("expected_records_sha256") == current_runtime["record_digest"]
             and runtime.get("actual_records_sha256") == current_runtime["record_digest"]
             and runtime.get("missing") == runtime.get("extra") == runtime.get("changed") == [],
             "Original35 or full runtime guard differs")
    compatibility = report.get("context_compatibility", {})
    need(compatibility.get("status") == "accepted_original24_in_current_context"
         and compatibility.get("selected_objects") == expected_objects
         and compatibility.get("affected_consumers") == names
         and compatibility.get("original_keys_relabelled") is False
         and compatibility.get("original_runtime_fields_remain_unknown") is True
         and compatibility.get("new_theorem_credit") == 0
         and compatibility.get("old_source_compilations") == 0
         and compatibility.get("canonical_key_updates") == 0,
         "Original compatibility receipt scope differs")
    for row in (spec["run"], spec["export_manifest"],
                manifest["source_runtime_compatibility_review"]):
        frozen[str(Path(packet) / original.relative(row["file"]))] = row["sha256"]


def authenticate_residual(packet, pins, manifest, existing, frozen):
    custody = packet_record(packet, pins, manifest["custody"])
    receipts = custody["receipts"]
    original_runtime = receipts["ORIGINAL_RUNTIME_EVIDENCE.json"]
    need(original_runtime["original_compiler_binary_sha256"] is None
         and original_runtime["original_full_std_inventory"] is None
         and original_runtime["current_runtime_binary_equality_inferred"] is False,
         "Original runtime unknowns were relabeled")
    archive = Path(os.environ[manifest["original_carrier"]["local_archive_env"]]).resolve(strict=True)
    original.regular(archive)
    carrier = manifest["original_carrier"]
    need(archive.stat().st_size == carrier["bytes"]
         and original.digest(archive) == carrier["sha256"], "Original ZIP identity differs")
    root = original.clean_root(os.environ[carrier["local_extracted_env"]])
    need(root.is_dir(), "Existing authenticated extraction is missing")
    # Authenticate every original member; no extraction, reconstruction or download.
    members = receipts["ARCHIVE_MEMBER_BINDINGS.json"]
    actual = set()
    for path in root.rglob("*"):
        need(not path.is_symlink(), "Linked carrier entry")
        if path.is_file():
            actual.add(path.relative_to(root).as_posix())
    need(len(members) == 695 and actual == set(members), "Exact original ZIP inventory differs")
    for name, row in members.items():
        bounded_file(root, dict(row, file=name))
    acceptance = original.parse_json((root / "acceptance.json").read_bytes())
    need(acceptance.get("status") == "passed"
         and acceptance.get("canonical_active_acceptance") is False
         and acceptance.get("strict_build_count") == 1
         and acceptance.get("fresh_official_replay_count") == 1
         and acceptance.get("imported_type_axiom_audit_count") == 1
         and acceptance.get("ledger_manually_changed") is False,
         "Original strict-native acceptance scope differs")
    all35 = receipts["PHYSICAL35_IMPORT_BINDINGS.json"]["records"]
    known = {r["module"]: r for r in receipts["PHYSICAL24_IMPORT_BINDINGS.json"]["records"]}
    need(len(all35) == 35 and len(known) == 24
         and {r["module"] for r in manifest["known_residual_imports"]} == set(known),
         "Original physical35/24 membership differs")
    shared = [r for r in all35 if r["current212_present"]]
    need(len(existing) == 213 and len(shared) == 11, "Original213/shared11 scope differs")
    authenticate_original_context(packet, pins, manifest, all35, existing, frozen)
    for row in shared:
        current = existing[row["module"]]
        need(current["source_sha256"] == row["source_sha256"]
             and current["object_sha256"] == row["object"]["sha256"],
             "Original shared source/object conflict: " + row["module"])
    for row in manifest["known_residual_imports"]:
        old = known[row["module"]]
        need(row["imports"] == old["imports"]
             and row["source"]["sha256"] == old["source_sha256"]
             and row["object"]["sha256"] == old["object"]["sha256"]
             and row["replay_key"] == old["original_provider_replay_key"]
             and row["acceptance_kind"] == old["original_acceptance_kind"],
             "Original24 source/object/provenance differs")
        for spec in row["all_source_records"]:
            path = bounded_file(root, spec)
            need(original.lean_imports(path.read_bytes()) == row["imports"],
                 "Original source imports differ")
        obj = bounded_file(root, row["object"])
        if row["trace"] is None:
            need(row["replay_key"] is None
                 and row["acceptance_kind"] == "ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE",
                 "Bare import acquired a synthetic trace/key")
            result = acceptance.get("module_results", {}).get(row["module"])
            recorded_object = (result or {}).get("object_sha256")
            need(acceptance["reused_bare_objects"].get(row["module"], recorded_object)
                 == row["object"]["sha256"], "Original bare acceptance object differs")
        else:
            trace = bounded_file(root, row["trace"])
            key = hashlib.sha256(TOOLCHAIN.encode())
            for path in (obj, trace):
                with path.open("rb") as stream:
                    for block in iter(lambda: stream.read(1048576), b""):
                        key.update(block)
            need(key.hexdigest() == row["replay_key"]
                 == acceptance["reused_import_keys"].get(row["module"]),
                 "Original Lake trace/key differs")
    for name in ("acceptance.json", "original-kernel-replay-ok.json",
                 "actual-kernel-replay-ok.json", "publication-result.json",
                 "official-checker-identity.json", "native-lean-version.log"):
        frozen[str(root / name)] = members[name]["sha256"]
    need(members["original-kernel-replay-ok.json"]["sha256"] ==
         manifest["original_acceptance"]["original_ledger_sha256"],
         "Original ledger identity differs")
    return root


def authenticate_actual_review(root, group, report, review, resolved, pins, frozen):
    """Read the genuine V75/31a07 schemas; do not synthesize a generic review."""
    authorities = {
        "ROOT_V75_HEAD_FORWARD": (
            51772527231, 160053078677, 17842938259,
            "1a9c106d695eecd9a94ad834232b4b2cb52a55da",
            "719d3a9b2bcb404cf81a5aceab14ba6a54ea2ed0e248e2aa4b31b5b29afd3b15",
            "5ff38704526c27db51960f18bf9da147375730c34e1800b77278448beab908f1"),
        "ROOT_PREDECESSOR_OUTCOME": (
            51791909665, 160114992361, 17851555983,
            "7c320635c4629e268eb960f3eec1ad5e84093979",
            "e23eab0769f9eb34a65e6aaa3a66884fe97704ba530988afca09c1f7b9737f04",
            "7b4631473da3bda6114e1995d00b00fa03957aab39bb902831942012bf7568aa"),
    }
    kind = group["review_kind"]
    need(kind in authorities and (
        group["run_id"], group["job_id"], group["artifact_id"],
        group["source_commit"], group["report"]["sha256"],
        group["actual_custody_review"]["sha256"]) == authorities[kind]
        and group["attempt"] == 1, "Original actual authority identity differs")
    names = group["modules"]
    selected = report["targets"]
    expected_count = 213 if kind == "ROOT_V75_HEAD_FORWARD" else 215
    if kind == "ROOT_V75_HEAD_FORWARD":
        native = review["original_native"]
        need(review.get("status") == "PASS_ROOT_INDEPENDENT_ORIGINAL_HEAD_FORWARD_ACCEPTANCE"
             and (native["run_id"], native["job_id"], native["artifact_id"],
                  native["bootstrap"], native["attempt"]) ==
                 (group["run_id"], group["job_id"], group["artifact_id"],
                  group["source_commit"], 1)
             and review["scope"] == {"accepted_inputs": 213, "new_modules": 2,
                 "new_endpoints": 2, "original_native_stages": 6,
                 "reader_native_stages": 0, "collector_native_stages": 0}
             and review["full_literal_types_inspected"] is True
             and review["source_and_audit_bytes_match_original_reviewed_targets"] is True
             and review["axioms_exactly"] == ["propext", "Classical.choice", "Quot.sound"]
             and review["latest_original_postcheck"] == report["latest_postcheck"],
             "Genuine V75 full-type/axiom/native authority differs")
        need([x["module"] for x in review["targets"]] == names,
             "Genuine V75 target order differs")
        observed = {x["path"]: x for x in review["independent_bytes"]["files"]}
        for actual in review["targets"]:
            row = resolved[actual["module"]]
            need(actual["source"]["sha256"] == row["source"]["sha256"]
                 and actual["source"]["bytes"] == row["source"]["bytes"]
                 and actual["full_type_audit"]["sha256"] == row["audit"]["sha256"]
                 and actual["full_type_audit"]["bytes"] == row["audit"]["bytes"]
                 and actual["object"]["sha256"] == row["object"]["sha256"]
                 and actual["object"]["bytes"] == row["object"]["bytes"]
                 and actual["raw_git_blob"] == row["object"]["git_blob"]
                 and actual["endpoint"] in row["endpoints"]
                 and actual["endpoint_axioms"] ==
                    next(x for x in selected if x["module"] == row["module"])["endpoint_axioms"]
                 and actual["original_trace"] is None
                 and actual["original_replay_key"] is None,
                 "V75 source/object/type/axiom/null binding differs")
        run_pin = observed["original/r64-k3-split-head-forward/evidence/run.json"]
        need(run_pin["sha256"] == group["report"]["sha256"]
             and run_pin["bytes"] == group["report"]["bytes"] and run_pin["exact"] is True,
             "V75 exact original report binding differs")
        for actual, stage in zip(review["stages"], report["stages"]):
            need(all(actual[k] == stage[k] for k in
                     ("module", "stage", "command", "cwd", "returncode", "status",
                      "seconds", "log", "log_sha256"))
                 and actual["original_postcheck_status"] == "passed",
                 "V75 original stage receipt differs")
        need(len(review["stages"]) == len(report["stages"]) == 6,
             "V75 six original stages differ")
    else:
        need(review.get("status") == "PASS_ORIGINAL_PREDECESSOR215_ALIAS_REPAIR_ROOT_ACCEPTED"
             and (review["run"], review["job"], review["attempt"], review["bootstrap"]) ==
                 (group["run_id"], group["job_id"], 1, group["source_commit"])
             and review["scope"] == {"accepted_inputs": 215, "new_modules": 1,
                                     "new_endpoints": 1, "native_stages": 3}
             and review["endpoint"] == selected[0] and len(selected) == 1
             and review["acceptance_keys"]["trace"] is None
             and review["acceptance_keys"]["replay_key"] is None
             and all(x.get("pass") is True for x in review["root_checks"])
             and len(review["root_checks"]) == 659,
             "Genuine predecessor actual acceptance differs")
        row = resolved[names[0]]
        literal = review["full_literal_type"]
        audit = bounded_file(root, row["audit"]).read_text()
        need(literal in audit and hashlib.sha256(literal.encode()).hexdigest() ==
             review["full_literal_type_sha256"]
             and review["new_incoming_hypotheses"] == [],
             "Predecessor literal full public type differs")
        custody = review["custody"]
        need(custody["artifact_id"] == group["artifact_id"]
             and custody["bootstrap"] == group["source_commit"]
             and custody["original_run"] == group["run_id"],
             "Predecessor original provider authority differs")
        for actual, stage in zip(review["stage_receipts"], report["stages"]):
            need(all(actual[k] == stage[k] for k in
                     ("module", "stage", "command", "returncode", "status",
                      "seconds", "log", "log_sha256"))
                 and actual["postcheck_status"] == actual["runtime_status"] == "passed"
                 and actual["accepted_inputs"] == 215
                 and actual["same_object_sha256"] == row["object"]["sha256"],
                 "Predecessor exact original stage/object receipt differs")
        need(len(review["stage_receipts"]) == len(report["stages"]) == 3,
             "Predecessor three original stages differ")
    export_path = bounded_file(root, group["export_manifest"])
    exports = original.parse_json(export_path.read_bytes())
    frozen[str(export_path)] = group["export_manifest"]["sha256"]
    members = exports["members"]
    for name in names:
        row = resolved[name]
        for role, member in (("source", row["original_source_member"]),
                             ("audit", row["original_audit_member"]),
                             ("object", row["object"]["original_member"])):
            actual = members[member]
            need(actual["sha256"] == row[role]["sha256"]
                 and actual["bytes"] == row[role]["bytes"],
                 "Original exported source/object/audit member differs")
    objects = {}
    for stage in report["stages"]:
        if stage["stage"] == "compile":
            name = stage["module"]
            objects[original.module_path(name, ".olean")] = resolved[name]["object"]["sha256"]
        state = stage["postcheck"]
        runtime = state["runtime"]
        need(state["status"] == "passed"
             and state["accepted_import_count"] == state["actual_link_count"] == expected_count
             and state["new_object_hashes"] == objects and state["failures"] == []
             and runtime["status"] == "passed"
             and runtime["manifest_sha256"] == pins["runtime"]["inventory"]["sha256"]
             and runtime["declared_records"] == 5145 and runtime["actual_entries"] == 5151
             and runtime["declared_regular_files"] == 4672
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] ==
                 "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original complete object/runtime postcheck differs")
    need(report["latest_postcheck"] == report["stages"][-1]["postcheck"],
         "Original final postcheck differs")


def authenticate_prerequisites(packet, pins, manifest, resolution, existing, frozen):
    root = original.clean_root(os.environ["P196_K3_PREREQUISITE_PAYLOAD_ROOT"])
    rows = resolution["modules"]
    expected = {r["module"]: r for r in manifest["prerequisite_requirements"]}
    resolved = {r["module"]: r for r in rows}
    need(len(resolved) == 3, "Duplicate prerequisite")
    for row in rows:
        old = expected[row["module"]]
        need(row["source"]["sha256"] == old["expected_source_sha256"]
             and row["imports"] == old["imports"]
             and row["endpoints"] == old["required_endpoints"]
             and row.get("trace") is None and row.get("replay_key") is None,
             "Prerequisite source/type/provenance differs")
        if old["expected_audit_sha256"] is not None:
            need(row["audit"]["sha256"] == old["expected_audit_sha256"],
                 "Original prerequisite full audit differs")
        for role in ("source", "object", "audit"):
            path = bounded_file(root, row[role])
            frozen[str(path)] = row[role]["sha256"]
        need(original.lean_imports(bounded_file(root, row["source"]).read_bytes()) == row["imports"],
             "Actual prerequisite source graph differs")
    groups = resolution.get("groups", [])
    need([g["modules"] for g in groups] == [list(PENDING_NAMES[:2]), [PENDING_NAMES[2]]],
         "Expected original two-target acceptance then predecessor one-target acceptance")
    closure = pinned_json(packet, pins, "EXACT_SOURCE_CLOSURE.json")["graph"]
    known_objects = {n: r["object_sha256"] for n, r in existing.items()}
    known_objects.update({r["module"]: r["object"]["sha256"] for r in rows})
    for group in groups:
        report_path = bounded_file(root, group["report"])
        report = original.parse_json(report_path.read_bytes())
        frozen[str(report_path)] = group["report"]["sha256"]
        names = group["modules"]
        count = len(names)
        need(report.get("status") == "passed" and not report.get("failure")
             and report.get("source_commit") == group["source_commit"]
             and report.get("pins_sha256") == group["gate_pins"]["sha256"]
             and report.get("native_processes_started") == 3 * count
             and report.get("runtime") == pins["runtime"]
             and report.get("latest_postcheck", {}).get("status") == "passed",
             "Genuine strict prerequisite run is not completely passed")
        for role in ("gate_pins", "controller_source", "actual_custody_review"):
            path = bounded_file(root, group[role])
            frozen[str(path)] = group[role]["sha256"]
        old_pins = original.parse_json(bounded_file(root, group["gate_pins"]).read_bytes())
        need(old_pins["limits"] == pins["limits"]
             and old_pins["runtime"] == pins["runtime"]
             and old_pins["files"]["run_gate.py"] == group["controller_source"]["sha256"],
             "Original prerequisite controls/runtime differ")
        review = original.parse_json(bounded_file(root, group["actual_custody_review"]).read_bytes())
        authenticate_actual_review(root, group, report, review, resolved, pins, frozen)
        selected = report.get("targets", [])
        need([r.get("module") for r in selected] == names, "Prerequisite target count/order differs")
        for actual in selected:
            row = resolved[actual["module"]]
            need(actual.get("status") == "passed"
                 and actual["source_sha256"] == row["source"]["sha256"]
                 and actual["audit_sha256"] == row["audit"]["sha256"]
                 and actual["object_sha256"] == row["object"]["sha256"]
                 and set(actual["endpoint_axioms"]) == set(row["endpoints"])
                 and all(isinstance(v, list) and set(v) <= ALLOWED_AXIOMS
                         for v in actual["endpoint_axioms"].values()),
                 "Prerequisite exact object/full-type/axiom acceptance differs")
        stages = report.get("stages", [])
        need([(r.get("module"), r.get("stage")) for r in stages] ==
             [(n, k) for n in names for k in ("compile", "official_replay", "imported_audit")],
             "Prerequisite did not execute exactly its original three stages per target")
        for stage in stages:
            need(stage.get("returncode") == 0 and stage.get("status") == "passed"
                 and not stage.get("timeout") and stage.get("postcheck", {}).get("status") == "passed",
                 "Prerequisite stage failure or missing postcheck")
            spec = group["logs"][stage["module"] + "." + stage["stage"]]
            path = bounded_file(root, spec)
            need(spec["sha256"] == stage["log_sha256"], "Original stage log differs")
            frozen[str(path)] = spec["sha256"]
        reached = set()
        def visit(name):
            if name in reached:
                return
            reached.add(name)
            for dep in closure[name]:
                if dep.startswith(("P196.", "P196Research13.")):
                    visit(dep)
        for name in names:
            visit(name)
        imports = reached - set(names)
        expected_graph = {n: [d for d in closure[n] if d.startswith(("P196.", "P196Research13."))]
                          for n in reached}
        need(report["source_graph"] == expected_graph
             and report["accepted_import_count"] == len(imports),
             "Prerequisite exact source/import context differs")
        links = report["accepted_import_links"]
        need(set(links) == {original.module_path(n, ".olean") for n in imports},
             "Prerequisite accepted object key set differs")
        for name in imports:
            need(links[original.module_path(name, ".olean")]["object_sha256"] == known_objects[name],
                 "Prerequisite source-equivalent object context conflicts")
    return root


def restore_future_imports(packet, pins, import_root, evidence_root, original_evidence, additional, scalar):
    manifest, resolution = require_resolution(packet, pins)
    packet = original.clean_root(packet)
    import_root, evidence_root = map(original.clean_root, (import_root, evidence_root))
    need(not import_root.exists() and not evidence_root.exists(), "Future roots must be new")
    base = original.parse_json((Path(original_evidence) / "intake.json").read_bytes())
    extra = original.parse_json((Path(additional["evidence"]) / "intake.json").read_bytes())
    need(base.get("status") == "passed" and extra.get("status") == "passed",
         "Original207/additional5 not restored")
    existing = {r["module"]: r for r in base["modules"] + extra["modules"]}
    need(len(existing) == 212, "Original212 union differs")
    scalar_receipt = original.parse_json((Path(scalar["evidence"]) / "intake.json").read_bytes())
    scalar_rows = scalar_receipt.get("modules", [])
    need(scalar_receipt.get("status") == "passed"
         and scalar_receipt.get("native_commands_run") == 0
         and scalar_receipt.get("new_canonical_replay_key") is None
         and len(scalar_rows) == 1
         and scalar_rows[0].get("module") == "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
         and scalar_rows[0].get("source_sha256") ==
             "f3e4bfdda1f655c11ac794db5528fe3f875978418d63eab1295ab2154b2822d4"
         and scalar_rows[0].get("object_sha256") ==
             "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5"
         and scalar_rows[0]["module"] not in existing
         and scalar_receipt.get("snapshot") == scalar["snapshot"],
         "Genuine separately restored Scalar authority differs")
    existing[scalar_rows[0]["module"]] = scalar_rows[0]
    need(len(existing) == 213, "Original213 union differs")
    frozen = {}
    raw_root = authenticate_residual(packet, pins, manifest, existing, frozen)
    pending_root = authenticate_prerequisites(packet, pins, manifest, resolution, existing, frozen)
    roots = (packet, import_root, evidence_root, raw_root, pending_root,
             Path(original_evidence), Path(additional["root"]), Path(additional["evidence"]),
             Path(scalar["root"]), Path(scalar["evidence"]))
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]),
         "Future custody/import/evidence authorities overlap")
    original.mkdir(import_root)
    original.mkdir(evidence_root)
    receipt = {"schema": "p196-k3-future27-intake-v1", "status": "restoring",
               "old_native_processes": 0, "new_ledger_keys": 0, "ledger_merged": False,
               "modules": [], "original24": 24, "resolved_prerequisite3": 3}
    try:
        authority_copies = []
        for index, (name, expected_hash) in enumerate(sorted(frozen.items())):
            original_path = Path(name)
            copy = evidence_root / "original-authorities" / ("%04d.bin" % index)
            original.copy_exact(original_path, copy, expected_hash, original_path.stat().st_size)
            authority_copies.append({"original_path": name, "path": str(copy),
                                     "sha256": expected_hash, "bytes": copy.stat().st_size})
        for item in authority_copies:
            frozen[item["path"]] = item["sha256"]
        receipt["separate_original_authority_copies"] = authority_copies
        snapshot = {}
        for root, rows in ((raw_root, manifest["known_residual_imports"]),
                           (pending_root, resolution["modules"])):
            for row in rows:
                name = row["module"]
                need(name not in existing, "Additional source/object collision")
                source = bounded_file(root, row["source"])
                obj = bounded_file(root, row["object"])
                dest_source = evidence_root / original.module_path(name, ".lean")
                dest_object = import_root / original.module_path(name, ".olean")
                original.copy_exact(source, dest_source, row["source"]["sha256"], row["source"]["bytes"])
                original.copy_exact(obj, dest_object, row["object"]["sha256"], row["object"]["bytes"])
                frozen[str(dest_source)] = row["source"]["sha256"]
                trace_record = row.get("trace")
                if trace_record is not None:
                    trace = bounded_file(root, trace_record)
                    dest_trace = evidence_root / "original-traces" / (name + ".trace")
                    original.copy_exact(trace, dest_trace, trace_record["sha256"], trace_record["bytes"])
                    frozen[str(dest_trace)] = trace_record["sha256"]
                snapshot[original.module_path(name, ".olean")] = row["object"]["sha256"]
                receipt["modules"].append({
                    "module": name, "imports": row["imports"],
                    "source_path": str(dest_source), "source_sha256": row["source"]["sha256"],
                    "object_path": str(dest_object), "object_sha256": row["object"]["sha256"],
                    "original_trace": trace_record, "original_replay_key": row.get("replay_key"),
                    "acceptance_kind": row.get("acceptance_kind", "GENUINE_PREREQUISITE_STRICT_NATIVE_ACCEPTANCE")})
        need(len(snapshot) == 27, "Future exact27 import count differs")
        original.freeze_imports(import_root)
        original.verify_unchanged(import_root, snapshot)
        receipt.update(status="passed", snapshot=snapshot, frozen_files=frozen,
                       inputs_sha256=original.digest(packet / "FUTURE_INPUTS.json"),
                       prerequisite_resolution_sha256=manifest["prerequisite_resolution"]["sha256"],
                       residual_compatibility_review_sha256=manifest["source_runtime_compatibility_review"]["sha256"])
        original.write_json(evidence_root / "intake.json", receipt)
        return {"root": str(import_root), "evidence": str(evidence_root),
                "snapshot": snapshot, "inputs_sha256": receipt["inputs_sha256"]}
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        original.write_json(evidence_root / "intake.json", receipt)
        raise


def bind_future_imports(packet, pins, future, frozen):
    require_resolution(packet, pins)
    root, evidence = Path(future["root"]), Path(future["evidence"])
    receipt_path = evidence / "intake.json"
    receipt = original.parse_json(receipt_path.read_bytes())
    need(receipt.get("status") == "passed" and receipt.get("old_native_processes") == 0
         and receipt.get("new_ledger_keys") == 0 and receipt.get("ledger_merged") is False
         and receipt["snapshot"] == future["snapshot"] and len(receipt["modules"]) == 27
         and receipt["inputs_sha256"] == original.digest(packet / "FUTURE_INPUTS.json"),
         "Future27 receipt/snapshot changed")
    original.verify_unchanged(root, future["snapshot"])
    frozen.update(receipt["frozen_files"])
    frozen[str(receipt_path)] = original.digest(receipt_path)
    graph, plan = {}, {}
    for row in receipt["modules"]:
        name = row["module"]
        relative = original.module_path(name, ".olean")
        source = evidence / original.module_path(name, ".lean")
        obj = root / relative
        need(row["source_path"] == str(source) and row["object_path"] == str(obj)
             and original.digest(source) == row["source_sha256"]
             and original.digest(obj) == row["object_sha256"] == future["snapshot"][relative],
             "Future source/object identity changed")
        dependencies = original.lean_imports(source.read_bytes())
        need(dependencies == row["imports"], "Future source graph changed")
        graph[name] = [n for n in dependencies if n.startswith(("P196.", "P196Research13."))]
        plan[relative] = {"target": str(obj), "object_sha256": row["object_sha256"]}
    return plan, graph
