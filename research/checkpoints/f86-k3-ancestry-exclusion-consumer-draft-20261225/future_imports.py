#!/usr/bin/env python3
"""INACTIVE source draft: local-only custody adapter for original24 plus pending3.
No downloader, subprocess, compiler, checker, ledger writer, or acceptance inference.
All three reviewed resolution bodies are mandatory before any payload copy.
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
         and manifest.get("known_original_total") == 236
         and manifest.get("pending_prerequisite_count") == 3
         and manifest.get("eventual_import_count") == 239
         and manifest.get("old_native_processes_permitted") == 0
         and manifest.get("ledger_merge_permitted") is False,
         "Exact original212 + original24 + pending3 scope differs")
    pending = manifest["pending_prerequisites"]
    need(tuple(r["module"] for r in pending) == PENDING_NAMES
         and all(r["object"] is None and r["trace"] is None
                 and r["replay_key"] is None and r["acceptance"] is None for r in pending),
         "Frozen unresolved requirements were relabeled or edited")
    # Required-resolution placeholders stay null in this DATA_ONLY packet.
    blockers = [name for name in ("prerequisite_resolution",
                "source_runtime_compatibility_review", "final_control_review")
                if manifest.get(name) is None]
    need(not blockers, "Unresolved requirements: " + ", ".join(blockers))
    need(manifest.get("enabled") is True and manifest.get("status") == "REVIEWED_INPUTS_BOUND",
         "Future input specification remains inactive")
    need(manifest["current_execution_runtime"] == pins["runtime"],
         "Current runtime pins differ")
    runtime_review = packet_record(packet, pins, manifest["source_runtime_compatibility_review"])
    need(runtime_review.get("status") == "PASS_RESIDUAL_SOURCE_RUNTIME_COMPATIBILITY_REVIEW"
         and runtime_review.get("current_runtime") == pins["runtime"]
         and runtime_review.get("original_compiler_binary_sha256") == "UNKNOWN"
         and runtime_review.get("original_full_std_inventory") == "UNKNOWN"
         and runtime_review.get("binary_equality_inferred_from_version_or_checker") is False
         and runtime_review.get("custody_sha256") == manifest["custody"]["sha256"]
         and runtime_review.get("original_runtime_evidence_sha256") ==
             manifest["original_runtime"]["evidence_sha256"]
         and runtime_review.get("physical24_imports") == manifest["known_residual_imports"],
         "Explicit residual source/runtime compatibility review is absent or different")
    resolution = packet_record(packet, pins, manifest["prerequisite_resolution"])
    need(resolution.get("schema") == "p196-k3-genuine-prerequisite-resolution-v1"
         and resolution.get("status") == "ALL_THREE_GENUINE_ACCEPTANCES_BOUND"
         and [r["module"] for r in resolution.get("modules", [])] == list(PENDING_NAMES)
         and resolution.get("ledger_merged") is False,
         "Three authentic prerequisite acceptances remain unresolved")
    review = packet_record(packet, pins, manifest["final_control_review"])
    need(review.get("status") == "PASS_K3_ANCESTRY_EXCLUSION_FUTURE_IMPORTS_CONTROL_REVIEW"
         and review.get("prerequisite_resolution_sha256") == manifest["prerequisite_resolution"]["sha256"]
         and review.get("runtime_compatibility_review_sha256") ==
             manifest["source_runtime_compatibility_review"]["sha256"]
         and review.get("scope") == {"old_inputs": 239, "new_modules": 2,
                                    "new_endpoints": 3, "native_stages": 6}
         and review.get("approved_runtime_sha256") == {
             n: pins["files"][n] for n in ("run_gate.py", "future_imports.py",
                 "restore_imports.py", "additional_imports.py", "consumer_runtime_hydrate.py")},
         "Exact future control/runtime review is missing")
    return manifest, resolution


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
    need(len(existing) == 212 and len(shared) == 11, "Original212/shared11 scope differs")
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


def authenticate_prerequisites(packet, pins, manifest, resolution, existing, frozen):
    root = original.clean_root(os.environ["P196_K3_PREREQUISITE_PAYLOAD_ROOT"])
    rows = resolution["modules"]
    expected = {r["module"]: r for r in manifest["pending_prerequisites"]}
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
        need(review.get("status") == "PASS_ACTUAL_K3_PREREQUISITE_CUSTODY_REVIEW"
             and review.get("run_id") == group["run_id"]
             and review.get("source_commit") == group["source_commit"]
             and review.get("report_sha256") == group["report"]["sha256"]
             and review.get("controller_sha256") == group["controller_source"]["sha256"]
             and review.get("modules") == names,
             "Exact independent actual prerequisite custody review absent")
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


def restore_future_imports(packet, pins, import_root, evidence_root, original_evidence, additional):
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
    frozen = {}
    raw_root = authenticate_residual(packet, pins, manifest, existing, frozen)
    pending_root = authenticate_prerequisites(packet, pins, manifest, resolution, existing, frozen)
    roots = (packet, import_root, evidence_root, raw_root, pending_root,
             Path(original_evidence), Path(additional["root"]), Path(additional["evidence"]))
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
