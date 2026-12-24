#!/usr/bin/env python3
"""Prepare exact recovery, restore absent accepted bytes, and gate frozen new targets."""
import argparse
import datetime
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile

BINDING_SHA = "868ab677e1b68a1c6d76b7e11ea26f46cd32c1ae194b182fe1cd072c7e3e7a92"
BASE_SHA = "ecb1858ecb558b66cbd3220f3754167cc1600747ab64c39c6c2f35bef6eb6d77"
TARGET_SHA = "a9efb7d0ebcbdf832888837a906b96d50a214340aceb9214d442c5ba61d86384"
REGISTRY_SHA = "84cdbdcd09b7a19bd2456c0188f6e6491351a53f8891afe135fbd406423c9b0d"
BUILD_SHA = "28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"
PARSER_SHA = "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
LEAN_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
SUPPORT_ZIP_SHA = "3621e368c919b248a85e20f873bc1123ab70e5d5153b12e740b658b65df01c84"
SUPPORT_ZIP_BYTES = 32948035
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXCLUDED = {"P196.UniformCapLeftTailDynamics.PhaseTwoNinePrefix",
            "P196.UniformCapLeftTailDynamics.RootEightFifthOnePhaseFour"}
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9.']*\Z")
HERE = Path(__file__).resolve().parent

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def pinned(path, wanted):
    raw = Path(path).read_bytes()
    require(digest(raw) == wanted, "Pinned file differs: " + str(path))
    return raw

def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
        temp = Path(f.name)
    os.replace(temp, path)

def safe_path(root, relative):
    path = (root / relative).resolve()
    require(root in path.parents, "Path escapes its frozen input directory")
    return path

def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists(), "Refusing an existing source/object target")
    path.write_bytes(raw)
    require(path.read_bytes() == raw, "Written bytes differ")
    path.chmod(0o444)

def exact_zip_bytes(archive, suffix, wanted, limit=128 * 1024 * 1024):
    matches = []
    for info in archive.infolist():
        if info.filename == suffix or info.filename.endswith("/" + suffix):
            require(not info.is_dir() and not info.flag_bits & 1
                    and info.file_size <= limit, "Invalid selected archive member")
            raw = archive.read(info)
            require(len(raw) == info.file_size, "Archive member size differs")
            if digest(raw) == wanted:
                matches.append(raw)
    require(matches and all(x == matches[0] for x in matches), "Exact archive bytes absent")
    return matches[0]

def load_python(path, wanted, name):
    pinned(path, wanted)
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    saved = sys.argv
    try:
        sys.argv = [str(path)]
        spec.loader.exec_module(module)
    finally:
        sys.argv = saved
    return module

def timestamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def validate_imports(parser, raw, expected, new=False):
    text = raw.decode("utf-8")
    require(list(parser.imports(text)) == expected, "Actual source imports differ")
    if new:
        clean = parser.strip(text)
        require(not list(parser.banned_matches(clean))
                and not list(parser.meta_matches(clean)), "New source violates frozen source policy")

def prepare(args):
    work = Path(args.work).resolve()
    for frozen in [Path(args.accepted_package).resolve(), Path(args.target_package).resolve(), HERE]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Work directory overlaps frozen source inputs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work / "prepare_status.json", {"status": "INCOMPLETE", "proof_execution": False})
    parser = load_python(HERE / "lean_source.py", PARSER_SHA, "p196_frozen_parser")
    require(args.binding_sha256 == BINDING_SHA, "Actual completed-inventory binding differs")
    binding_raw = pinned(args.binding, BINDING_SHA)
    binding = json.loads(binding_raw)
    require(binding["schema"] == "p196-completed-inventory-runtime-binding/v1",
            "Unexpected completed inventory binding")
    require(all(binding.get(k) for k in ["zip_sha256", "zip_bytes", "completion_sha256",
            "completed_inventory_sha256", "delta_audit_sha256"]), "Incomplete inventory binding")
    accepted_root = Path(args.accepted_package).resolve()
    targets_root = Path(args.target_package).resolve()
    base_raw = pinned(accepted_root / "manifest.json", BASE_SHA)
    target_raw = pinned(targets_root / "manifest.json", TARGET_SHA)
    registry_raw = pinned(targets_root / "registry.json", REGISTRY_SHA)
    base, target, registry = map(json.loads, [base_raw, target_raw, registry_raw])
    require(base["source_count"] == len(base["modules"]) == 222
            and target["new_module_count"] == len(target["targets"]) == 17
            and target["endpoint_audit_count"] == 33, "Frozen module/endpoint count differs")
    inventory_zip = Path(args.inventory_zip)
    require(inventory_zip.stat().st_size == binding["zip_bytes"]
            and sha(inventory_zip) == binding["zip_sha256"], "Completion artifact differs")
    with zipfile.ZipFile(inventory_zip) as outer:
        completion_raw = exact_zip_bytes(outer, "completion.json", binding["completion_sha256"], 1024*1024)
        report_raw = exact_zip_bytes(outer, "completed_inventory.json",
                                    binding["completed_inventory_sha256"], 16*1024*1024)
        audit_raw = exact_zip_bytes(outer, "delta_status.json", binding["delta_audit_sha256"], 16*1024*1024)
        completion, report, delta = map(json.loads, [completion_raw, report_raw, audit_raw])
        require(completion["status"] == report["status"] == "COMPLETE_REQUESTED_ARTIFACT_INVENTORY"
                and report["all_requested_artifacts_inspected"] is True
                and report["errors"] == [] and report["unsupported_container_entries"] == []
                and report["manifest_sha256"] == BASE_SHA
                and completion["completed_inventory_sha256"] == binding["completed_inventory_sha256"]
                and completion["delta_audit_sha256"] == binding["delta_audit_sha256"]
                and delta["status"] == "ALL_FIVE_GZIP_GAPS_RESOLVED"
                and len(delta["catalog_checks"]) == 5, "Inventory is not complete")
        storage = report["object_storage"]
        require(storage["kind"] == "PRESERVED_PRIOR_INVENTORY_ZIP"
                and storage["sha256"] == "52b7fb6f90d81a1d42db489e794e2e29d7a1695c40ca609917493cad6fad21a6"
                and storage["bytes"] == 53628597, "Prior object storage differs")
        prior_raw = exact_zip_bytes(outer, storage["path"], storage["sha256"])
    require(len(prior_raw) == storage["bytes"], "Preserved prior archive size differs")
    found = report["matched_exact_accepted_objects"]
    absent = {r["module"]: r for r in report["missing_exact_object_modules"]}
    require(len(found) == report["matched_exact_accepted_object_count"]
            and len(found) + len(absent) == 222 and not set(found).intersection(absent),
            "Inventory partition differs")
    evidence = work / "evidence"
    evidence.mkdir()
    for name, raw in [("binding.json", binding_raw), ("accepted_manifest.json", base_raw),
                      ("target_manifest.json", target_raw), ("registry.json", registry_raw),
                      ("completion.json", completion_raw), ("completed_inventory.json", report_raw),
                      ("gzip_delta.json", audit_raw)]:
        put(evidence / name, raw)
    root = work / "lean"
    root.mkdir()
    accepted = []
    emitted = set()
    require(set(found) | set(absent) == {r["module"] for r in base["modules"]},
            "Inventory module set differs from accepted222")
    with zipfile.ZipFile(io.BytesIO(prior_raw)) as previous:
        for row in base["modules"]:
            name = row["module"]
            require(name not in EXCLUDED and MODULE_RE.fullmatch(name), "Excluded/invalid module")
            require(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                    "Accepted dependency order is incomplete")
            raw = pinned(safe_path(accepted_root, row["source_path"]), row["source_sha256"])
            validate_imports(parser, raw, row["imports"])
            relative = name.replace(".", "/")
            put(root / (relative + ".lean"), raw)
            entry = dict(row)
            entry["source_relative"] = relative + ".lean"
            entry["object_relative"] = relative + ".olean"
            if name in found:
                require(found[name] and all(o["sha256"] == row["object_sha256"] for o in found[name]),
                        "Found object pin differs")
                raw_object = exact_zip_bytes(previous, found[name][0]["staged_path"],
                                             row["object_sha256"])
                put(root / entry["object_relative"], raw_object)
                entry["recovery_action"] = "EXACT_AVAILABLE_BYTES_REUSED"
            else:
                require(absent[name]["source_sha256"] == row["source_sha256"]
                        and absent[name]["object_sha256"] == row["object_sha256"]
                        and absent[name]["imports"] == row["imports"], "Absent pair pin differs")
                entry["recovery_action"] = "RESTORE_ABSENT_ACCEPTED_OBJECT_ONCE"
            accepted.append(entry)
            emitted.add(name)
    support_zip = Path(args.support_zip)
    require(support_zip.stat().st_size == SUPPORT_ZIP_BYTES and sha(support_zip) == SUPPORT_ZIP_SHA,
            "Exact available support artifact differs")
    support = target["additional_accepted_support"]
    require(len(support) == 2, "Expected exactly two accepted support modules")
    with zipfile.ZipFile(support_zip) as archive:
        for i, row in enumerate(support):
            name = row["module"]
            expected_imports = (["P196.UniformCapAccounting.AutomaticWidth"] if i == 0
                                else ["P196.UniformCapLeftTailDynamics.LeftForwardCheck"])
            relative = name.replace(".", "/")
            raw = exact_zip_bytes(archive, relative + ".lean", row["source_sha256"])
            validate_imports(parser, raw, expected_imports)
            obj = exact_zip_bytes(archive, relative + ".olean", row["object_sha256"])
            put(root / (relative + ".lean"), raw)
            put(root / (relative + ".olean"), obj)
            receipt_sha = row.get("compatibility_receipt", row.get("receipt"))
            suffix = ("gate/left_forward_frame_compatibility/receipt.json" if i == 0
                      else "gate/verification.json")
            receipt_raw = exact_zip_bytes(archive, suffix, receipt_sha, 1024*1024)
            receipt = json.loads(receipt_raw)
            require(receipt["passed"] is True, "Accepted support receipt did not pass")
            put(evidence / ("support_%d_receipt.json" % i), receipt_raw)
            accepted.append({**row, "imports": expected_imports,
                             "source_relative": relative + ".lean",
                             "object_relative": relative + ".olean",
                             "recovery_action": "EXACT_AVAILABLE_SUPPORT_BYTES_REUSED"})
            emitted.add(name)
    new_targets = []
    require(len(accepted) == 224 and len(emitted) == 224, "Accepted closure is not exact224")
    require(len(registry) == 17, "Registry scope differs")
    for row in target["targets"]:
        name = row["module"]
        require(name not in emitted and name not in EXCLUDED and MODULE_RE.fullmatch(name),
                "New target overlaps accepted/unknown scope")
        require(row["target_source_path"] == name.replace(".", "/") + ".lean",
                "New compiler path differs")
        require(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                "New target order or dependency closure is incomplete")
        project = registry[name.rsplit(".", 1)[-1]]
        require(project["modules"] == project["roots"] == [name]
                and project["endpoints"] == row["endpoints"]
                and project["endpoint_modules"] == {e: name for e in row["endpoints"]}
                and all(MODULE_RE.fullmatch(e) for e in row["endpoints"]),
                "Exact registered endpoints differ")
        raw = pinned(safe_path(targets_root, row["source_path"]), row["source_sha256"])
        validate_imports(parser, raw, row["imports"], new=True)
        put(root / row["target_source_path"], raw)
        new_targets.append(dict(row))
        emitted.add(name)
    require(len(emitted) == 241
            and sum(len(r["endpoints"]) for r in new_targets) == 33,
            "Full closure/endpoint count differs")
    lean, checker = Path(args.lean).resolve(), Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA, "Pinned proof tools differ")
    put(work / "trusted_build.py", pinned(HERE / "build.py", BUILD_SHA))
    plan = {"schema": "p196-exact224-restoration-and-new17-plan/v1",
            "status": "PREPARED_NO_PROOF_EXECUTION", "created_utc": timestamp(),
            "work": str(work), "root": str(root), "controller_sha256": sha(__file__),
            "binding_sha256": args.binding_sha256,
            "accepted_manifest_sha256": BASE_SHA, "target_manifest_sha256": TARGET_SHA,
            "registry_sha256": REGISTRY_SHA, "trusted_build_sha256": BUILD_SHA,
            "accepted": accepted, "new_targets": new_targets,
            "accepted_to_restore": [r["module"] for r in accepted
                                    if r["recovery_action"] == "RESTORE_ABSENT_ACCEPTED_OBJECT_ONCE"],
            "tools": {"lean": str(lean), "lean_sha256": LEAN_SHA,
                      "checker": str(checker), "checker_sha256": CHECKER_SHA},
            "limits": {"address_space_bytes": 8589934592, "cpu_seconds": 1200,
                       "wall_seconds": 1200, "lean_threads": 1},
            "restoration_credit": "ZERO_NEW_MATHEMATICAL_CREDIT",
            "restoration_requires_original_object_digest": True,
            "accepted_object_replays": 0,
            "excluded_unknown_modules": sorted(EXCLUDED)}
    atomic_json(work / "plan.json", plan)
    atomic_json(work / "prepare_status.json", {
        "status": "PREPARED_NO_PROOF_EXECUTION", "plan_sha256": sha(work / "plan.json"),
        "available_accepted_pairs": sum(r["recovery_action"] != "RESTORE_ABSENT_ACCEPTED_OBJECT_ONCE"
                                        for r in accepted),
        "absent_accepted_pairs": len(plan["accepted_to_restore"]),
        "new_modules": 17, "new_endpoints": 33})
    print((work / "prepare_status.json").read_text(), end="")

def read_plan(args):
    work = Path(args.work).resolve()
    raw = pinned(work / "plan.json", args.plan_sha256)
    plan = json.loads(raw)
    require(plan["schema"] == "p196-exact224-restoration-and-new17-plan/v1"
            and plan["work"] == str(work) and plan["root"] == str(work / "lean")
            and plan["controller_sha256"] == sha(__file__)
            and plan["accepted_manifest_sha256"] == BASE_SHA
            and plan["target_manifest_sha256"] == TARGET_SHA
            and plan["registry_sha256"] == REGISTRY_SHA, "Plan/control binding differs")
    require(plan["binding_sha256"] == BINDING_SHA, "Plan inventory binding changed")
    base = json.loads(pinned(work / "evidence/accepted_manifest.json", BASE_SHA))
    targets = json.loads(pinned(work / "evidence/target_manifest.json", TARGET_SHA))
    binding = json.loads(pinned(work / "evidence/binding.json", BINDING_SHA))
    report = json.loads(pinned(work / "evidence/completed_inventory.json",
                               binding["completed_inventory_sha256"]))
    require(plan["new_targets"] == targets["targets"] and len(plan["accepted"]) == 224,
            "Plan target/accepted scope changed")
    for actual, expected in zip(plan["accepted"][:222], base["modules"]):
        require(all(actual[k] == expected[k] for k in
                    ["module", "source_sha256", "object_sha256", "imports"]),
                "Accepted pair/import pin changed")
    for actual, expected in zip(plan["accepted"][222:], targets["additional_accepted_support"]):
        require(all(actual[k] == expected[k] for k in
                    ["module", "source_sha256", "object_sha256"]),
                "Accepted support pair changed")
    absent = {r["module"] for r in report["missing_exact_object_modules"]}
    require(plan["accepted_to_restore"] == [r["module"] for r in base["modules"]
                                            if r["module"] in absent],
            "Restoration set changed")
    require(sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA, "Proof tools changed")
    builder = load_python(work / "trusted_build.py", BUILD_SHA, "p196_exact_original_builder")
    builder.ROOT = work / "lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ, LEAN_PATH=str(builder.ROOT),
                       LEAN_SYSROOT=str(builder.LEAN.parent.parent), LEAN_NUM_THREADS="1")
    return work, plan, builder

def check_sources(root, plan):
    for row in plan["accepted"]:
        require(sha(root / row["source_relative"]) == row["source_sha256"],
                "Accepted source changed: " + row["module"])
    for row in plan["new_targets"]:
        require(sha(root / row["target_source_path"]) == row["source_sha256"],
                "New source changed: " + row["module"])

def check_objects(root, objects):
    for name, wanted in objects.items():
        path = root / (name.replace(".", "/") + ".olean")
        require(path.is_file() and sha(path) == wanted, "Frozen object changed: " + name)

def run_process(builder, command, log):
    started = time.monotonic()
    error = None
    try:
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=builder.ROOT, env=builder.ENV,
                                    stdout=stream, stderr=subprocess.STDOUT,
                                    preexec_fn=builder.limits, timeout=1200)
        code = result.returncode
    except subprocess.TimeoutExpired:
        code = "WALL_TIMEOUT_1200"
    except OSError as exc:
        code = "PROCESS_CREATION_ERROR"
        error = type(exc).__name__
    return {"command": command, "exit_code": code, "error_class": error,
            "seconds": time.monotonic() - started,
            "log": str(log), "log_sha256": sha(log) if log.is_file() else None}

def restore(args):
    work, plan, builder = read_plan(args)
    directory = work / "restoration"
    directory.mkdir(exist_ok=False)
    receipt = {"schema": "p196-accepted-binary-restoration/v1",
               "status": "INCOMPLETE", "plan_sha256": args.plan_sha256,
               "started_utc": timestamp(), "steps": [],
               "new_mathematical_credit": False, "official_replays": 0}
    atomic_json(directory / "receipt.json", receipt)
    objects = {r["module"]: r["object_sha256"] for r in plan["accepted"]
               if r["recovery_action"] != "RESTORE_ABSENT_ACCEPTED_OBJECT_ONCE"}
    try:
        check_sources(builder.ROOT, plan)
        check_objects(builder.ROOT, objects)
        actual_order = []
        for row in plan["accepted"]:
            name = row["module"]
            if name in objects:
                continue
            require(name in plan["accepted_to_restore"], "Unapproved accepted-module compilation")
            require(all(not d.startswith("P196.") or d in objects for d in row["imports"]),
                    "Restoration dependency is not already available")
            source = builder.ROOT / row["source_relative"]
            target = builder.ROOT / row["object_relative"]
            require(not target.exists(), "Absent accepted target unexpectedly exists")
            log = directory / (name.replace(".", "_") + ".log")
            step = run_process(builder, [str(builder.LEAN), "-j1", "-o", str(target), str(source)], log)
            step.update(module=name, source_sha256=sha(source),
                        expected_object_sha256=row["object_sha256"],
                        observed_object_sha256=sha(target) if target.is_file() else None,
                        purpose="BYTE_RESTORATION_ONLY_ZERO_NEW_MATHEMATICS")
            receipt["steps"].append(step)
            atomic_json(directory / "receipt.json", receipt)
            require(step["exit_code"] == 0 and step["source_sha256"] == row["source_sha256"],
                    "Accepted-source restoration failed")
            require(step["observed_object_sha256"] == row["object_sha256"],
                    "Restored object differs from the original accepted object")
            target.chmod(0o444)
            objects[name] = row["object_sha256"]
            actual_order.append(name)
            check_sources(builder.ROOT, plan)
            check_objects(builder.ROOT, objects)
        require(actual_order == plan["accepted_to_restore"] and len(objects) == 224,
                "Restoration scope/order differs")
        receipt["status"] = "EXACT224_OBJECT_BYTES_READY_ZERO_NEW_MATHEMATICS"
        receipt["restored_modules"] = actual_order
        receipt["available_accepted_pairs"] = len(objects)
        atomic_json(directory / "receipt.json", receipt)
        print(json.dumps({"status": receipt["status"], "restored": len(actual_order),
                          "receipt_sha256": sha(directory / "receipt.json")}), flush=True)
    except BaseException as exc:
        receipt["status"] = "FAILED_OR_INTERRUPTED_NOT_ACCEPTED"
        receipt["error_class"] = type(exc).__name__
        receipt["error"] = str(exc)[:300]
        atomic_json(directory / "receipt.json", receipt)
        raise

def parse_axioms(text):
    result = {name: [a.strip() for a in values.split(",") if a.strip()]
              for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", text)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        result[name] = []
    return result

def gate_targets(args):
    work, plan, builder = read_plan(args)
    restored = json.loads((work / "restoration/receipt.json").read_text())
    require(restored["status"] == "EXACT224_OBJECT_BYTES_READY_ZERO_NEW_MATHEMATICS"
            and restored["plan_sha256"] == args.plan_sha256
            and restored["restored_modules"] == plan["accepted_to_restore"],
            "Restoration has not completed exactly")
    directory = work / "new_target_gate"
    directory.mkdir(exist_ok=False)
    receipt = {"schema": "p196-frozen-new17-gate/v1", "status": "INCOMPLETE",
               "plan_sha256": args.plan_sha256, "started_utc": timestamp(),
               "restoration_receipt_sha256": sha(work / "restoration/receipt.json"),
               "accepted_dependency_compilations_in_this_gate": 0,
               "accepted_dependency_replays": 0, "targets": [],
               "requested_new_modules": [r["module"] for r in plan["new_targets"]],
               "requested_endpoint_audits": 33, "p196_decided": False}
    atomic_json(directory / "receipt.json", receipt)
    objects = {r["module"]: r["object_sha256"] for r in plan["accepted"]}
    try:
        check_sources(builder.ROOT, plan)
        check_objects(builder.ROOT, objects)
        for row in plan["new_targets"]:
            name = row["module"]
            require(all(not d.startswith("P196.") or d in objects for d in row["imports"]),
                    "New target lacks an accepted dependency")
            target = builder.ROOT / (name.replace(".", "/") + ".olean")
            require(not target.exists(), "New target already has an object; no silent restart")
            record = {"module": name, "source_sha256": row["source_sha256"],
                      "endpoints": row["endpoints"], "status": "INCOMPLETE"}
            receipt["targets"].append(record)
            atomic_json(directory / "receipt.json", receipt)
            builder.build(name)
            latest = builder.ROOT / "verification" / name.replace(".", "_") / "latest.json"
            original_path = Path(json.loads(latest.read_text())["receipt"]).resolve()
            require(builder.ROOT in original_path.parents, "Builder receipt escapes closure")
            original = json.loads(original_path.read_text())
            require(original["passed"] is True and original["source_unchanged"] is True
                    and original["source_sha256"] == row["source_sha256"]
                    and original["olean_sha256"] == sha(target)
                    and set(original["axioms"]) == set(row["endpoints"]),
                    "Strict build/replay or registered compile audit differs")
            require([s["name"] for s in original["steps"]]
                    == ["compile", "official_kernel_replay"]
                    and all(s["exit_code"] == 0 for s in original["steps"]),
                    "Build/replay steps are incomplete")
            object_sha = sha(target)
            audit_source = directory / (name.replace(".", "_") + "_audit.lean")
            audit_source.write_text("import " + name + "\n" +
                "".join("#print axioms " + endpoint + "\n" for endpoint in row["endpoints"]),
                encoding="utf-8")
            audit_log = audit_source.with_suffix(".log")
            audit_step = run_process(builder, [str(builder.LEAN), "-j1", str(audit_source)], audit_log)
            observed = parse_axioms(audit_log.read_text(encoding="utf-8"))
            record.update({"builder_receipt": str(original_path),
                           "builder_receipt_sha256": sha(original_path),
                           "object_sha256": object_sha, "imported_endpoint_audit": audit_step,
                           "imported_endpoint_axioms": observed})
            atomic_json(directory / "receipt.json", receipt)
            require(audit_step["exit_code"] == 0
                    and set(observed) == set(row["endpoints"])
                    and all(set(values) <= ALLOWED_AXIOMS for values in observed.values()),
                    "Imported endpoint axiom audit failed")
            require(sha(target) == object_sha, "New object changed during imported audit")
            check_sources(builder.ROOT, plan)
            check_objects(builder.ROOT, objects)
            target.chmod(0o444)
            objects[name] = object_sha
            record["status"] = "PASSED"
            atomic_json(directory / "receipt.json", receipt)
            print(json.dumps({"module": name, "status": "PASSED",
                              "object_sha256": object_sha}), flush=True)
        require(len(receipt["targets"]) == 17
                and sum(len(r["imported_endpoint_axioms"]) for r in receipt["targets"]) == 33,
                "Final new-target scope differs")
        check_objects(builder.ROOT, objects)
        receipt["status"] = "PASSED"
        receipt["accepted_object_pairs_unchanged"] = 224
        receipt["new_objects_checked"] = 17
        receipt["endpoint_audits_checked"] = 33
        atomic_json(directory / "receipt.json", receipt)
        print(json.dumps({"status": "PASSED", "new_targets": 17, "endpoint_audits": 33,
                          "receipt_sha256": sha(directory / "receipt.json")}), flush=True)
    except BaseException as exc:
        receipt["status"] = "FAILED_OR_INTERRUPTED_NOT_ACCEPTED"
        receipt["error_class"] = type(exc).__name__
        receipt["error"] = str(exc)[:300]
        atomic_json(directory / "receipt.json", receipt)
        raise

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    prepare_parser = sub.add_parser("prepare")
    for name in ["binding", "binding-sha256", "accepted-package", "target-package",
                 "inventory-zip", "support-zip", "work", "lean", "checker"]:
        prepare_parser.add_argument("--" + name, required=True)
    for mode in ["restore", "targets"]:
        action = sub.add_parser(mode)
        action.add_argument("--work", required=True)
        action.add_argument("--plan-sha256", required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        existed_before = Path(args.work).exists()
        try:
            prepare(args)
        except BaseException as exc:
            work = Path(args.work)
            if not existed_before and work.is_dir() and (work / "prepare_status.json").is_file():
                atomic_json(work / "prepare_status.json", {
                    "status": "FAILED_OR_INTERRUPTED_NO_PROOF_EXECUTION",
                    "error_class": type(exc).__name__, "error": str(exc)[:300]})
            raise
    elif args.mode == "restore":
        restore(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()
