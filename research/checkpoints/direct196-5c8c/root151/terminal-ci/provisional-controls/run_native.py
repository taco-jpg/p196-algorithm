#!/usr/bin/env python3
"""Cold materialization of22 unchanged imports, then four gates for3 new targets."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import time
from native_common import (Supervisor, VerificationError, require, identity, fingerprint,
                           bind_file, unique_json, atomic_json, safe_member, exact_write, LIMITS)
from guard import load_activation, PACKET
from restore_runtime import restore, verify_runtime

SOURCE_PLAN_PIN = {"bytes": 55190,
    "sha256": "795a181012eba50101651b81fc7dbefe9ceb0547926b56a490f3adabcba98601",
    "git_blob": "dc6fb972aedc28a7ac5087a2ad93633d705024b7"}
EXPECTED_TARGET_SOURCES = [
    "46e4b8b79620644f5e981787599049f26875683c",
    "092900c3fe86bd68ec4d91112a65ebcad634fae0",
    "002416e3d382d77d80e515dd44c75b620343dcfb"]
EXPECTED_NEW_MODULES = [
    "P196.DigitCarry.TerminalPrefixCylinderAncestry",
    "P196.DigitCarry.TerminalNineGrowingCylinders",
    "P196.DigitCarry.TerminalGrowingSixthExclusion"]
RUNTIME_SECONDS = 1200
COLD_CACHE_TOTAL_SECONDS = 7200
TARGET_TOTAL_SECONDS = 1200
RUNNER_TOTAL_SECONDS = 12000
MIB = 1024**2

def module_path(module, suffix):
    require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", module), "Invalid project module")
    return Path(*module.split(".")).with_suffix(suffix)

def object_identity(path):
    return identity(Path(path).read_bytes())

def native_environment(toolchain, objects):
    env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
           if key in os.environ}
    env.update({"PATH": str(toolchain / "bin") + ":/usr/bin:/bin",
                "LEAN_PATH": str(objects) + ":" + str(toolchain / "lib/lean"),
                "LEAN_SYSROOT": str(toolchain),
                "LD_LIBRARY_PATH": str(toolchain / "lib/lean"),
                "LEAN_NUM_THREADS": "1", "NO_COLOR": "1", "TERM": "dumb",
                "MAKEFLAGS": "-j1", "CMAKE_BUILD_PARALLEL_LEVEL": "1"})
    return env


def validate_and_materialize(packet, source_root, evidence):
    plan = unique_json(bind_file(packet / "SOURCE_PLAN.json", SOURCE_PLAN_PIN))
    original = unique_json(bind_file(packet / "ORIGINAL_SOURCE_PLAN.json", plan["base_source_plan"]))
    require(plan["providers"] == original["providers"], "Historical provider rows were altered")
    require(len(plan["providers"]) == 22 and plan["node_count"] == 25
            and plan["project_import_edges"] == 29, "Selected source closure size differs")
    require(plan["provider_build_order"] == [m for m in original["topological_order"]
                                            if m in original["providers"]],
            "Exact original dependency order differs")
    targets = plan["targets"]
    require([t["module"] for t in targets] == EXPECTED_NEW_MODULES
            and [t["source"]["git_blob"] for t in targets] == EXPECTED_TARGET_SOURCES,
            "Selected target identities differ")
    review_pin = {"bytes":13463,"sha256":"7bd11cc9720e8d0ad89b00ac35d42368b9064939779e2da6328c939ad70f67cc","git_blob":"2207e31377d4eb3680b1b9605fe97f1c77342765"}
    reviewed = unique_json(bind_file(packet / "SOURCE_REVIEWS.json", review_pin))
    require(reviewed["status"] == "THREE_SELECTED_WHOLE_SOURCE_PEERS_COMPLETE_NATIVE_NOT_RUN"
            and len(reviewed["records"]) == 3, "Incomplete original source-peer binding")
    for spec, peer in zip(targets, reviewed["records"]):
        require(peer["module"] == spec["module"] and peer["source"] == spec["source"]
                and peer["full_audit"] == spec["full_audit"]
                and peer["imported_audit"] == spec["imported_audit"]
                and peer["observed_checks"][1] == 0, "Selected source-peer scope differs")
        for role in ("map", "report"):
            bind_file(packet / safe_member(peer[role]["path"]), peer[role])
    lexical = {}
    lexical_path = packet / "reference/lean_source.py.txt"
    lexical_raw = lexical_path.read_bytes()
    require(identity(lexical_raw)["git_blob"] == "e5be91155c1263d12742047dee17bfc1a831b411",
            "Existing lexical verifier differs")
    exec(compile(lexical_raw, str(lexical_path), "exec"), lexical)
    paths, graph, input_rows = [], {}, []
    def materialize(archive, destination, pin, expected_imports, expected_commands=None):
        raw = bind_file(packet / safe_member(archive), pin)
        text = raw.decode("utf-8")
        imports = lexical["imports"](text)
        require(imports == expected_imports, "Literal source import inventory differs")
        stripped = lexical["strip"](text)
        require(not list(lexical["banned_matches"](stripped))
                and not list(lexical["meta_matches"](stripped)), "Forbidden Lean construct")
        if expected_commands is not None:
            require([line for line in text.splitlines() if line.lstrip().startswith("#")]
                    == expected_commands, "Exact Lean query inventory differs")
        dest = source_root / safe_member(destination)
        exact_write(dest, raw)
        exact_write(evidence / "source" / safe_member(destination), raw)
        paths.append(dest)
        input_rows.append({"path": str(dest), "materialized_path": destination, **identity(raw)})
        return imports

    for module in plan["provider_build_order"]:
        row = plan["providers"][module]
        relative = module_path(module, ".lean").as_posix()
        graph[module] = materialize("source/" + relative + ".txt", relative,
                                    row["source"], row["imports"])
    for spec in targets:
        require(spec["predicate_bodies"] == 0 and spec["required_stage_order"] ==
                ["strict_compile", "official_same_object_replay",
                 "imported_axiom_audit", "full_literal_audit"], "New endpoint scope differs")
        for kind in ("source", "imported_audit", "full_audit"):
            row = spec[kind]
            observed = materialize(row["archive_path"], row["materialized_path"],
                                   row, row["imports"], row["commands"])
            require(len(row["queries"]) == spec["full_type_assertions"],
                    "Incomplete new endpoint query inventory")
            if kind == "source":
                graph[spec["module"]] = observed
            if kind == "full_audit":
                text = (source_root / row["materialized_path"]).read_text()
                require(len(re.findall(r"(?m)^example(?:\s|\{|\()", text)) ==
                        spec["full_type_assertions"], "Full literal type assertion count differs")
    known, done = set(graph), set()
    for module in plan["provider_build_order"] + EXPECTED_NEW_MODULES:
        require(all(x in done or x in ("Std", "Lean") for x in graph[module]),
                "Closure order or external import differs")
        done.add(module)
    require(done == known, "Incomplete exact import graph")
    reached = set()
    def visit(module):
        if module in ("Std", "Lean") or module in reached:
            return
        require(module in graph, "Missing transitive import")
        reached.add(module)
        for parent in graph[module]:
            visit(parent)
    visit(EXPECTED_NEW_MODULES[-1])
    require(reached == known and len(known) == 25, "Source closure is not the exact minimal chain")
    edges = sum(len([p for p in parents if p in known]) for parents in graph.values())
    require(edges == 29, "Actual source edge count differs")
    atomic_json(evidence / "SOURCE_INTAKE.json", {
        "status": "PASS_EXACT_SOURCE_BYTES_AND_CLOSED_IMPORT_GRAPH",
        "source_plan": SOURCE_PLAN_PIN, "inputs": input_rows, "graph": graph,
        "cold_cache_sources": 22, "new_targets": 3, "project_edges": edges,
        "dependency_native_replays": 0, "new_native_actions": 0,
        "full_type_assertions": 10, "expanded_predicate_assertions": 0})
    return plan, paths, input_rows

def public_export(evidence, report):
    """Bounded exact result/log/new-object carrier; no provider or runtime binary."""
    selected, omitted, raw_budget = {}, [], 24*MIB
    names = ["RESULT.json", "REGISTRY.json", "COMPLETION.json"]
    for module in report["modules"]:
        label = module["module"].rsplit(".", 1)[-1]
        names.append("outcomes/" + label + ".json")
        for stage in module.get("stage_records", []):
            names.append("resources/" + stage + ".json")
            names.append("logs/" + stage + ".log")
        if module.get("compiled_object"):
            names.append("objects/" + module_path(module["module"], ".olean").as_posix())
    for name in names:
        path = evidence / safe_member(name)
        if not path.is_file() or path.is_symlink():
            continue
        raw = path.read_bytes()
        pin = identity(raw)
        if len(raw) > min(raw_budget, 12*MIB):
            omitted.append({"path": name, **pin, "reason": "bounded_public_carrier"})
            continue
        raw_budget -= len(raw)
        selected[name] = {"pin": pin, "data": base64.b64encode(raw).decode("ascii")}
    envelope = {"schema": "p196.terminal.public-evidence.v1",
                "artifact_still_required": True, "files": selected, "omitted": omitted,
                "provider_binary_exported": False, "runtime_binary_exported": False}
    raw = (json.dumps(envelope, sort_keys=True, separators=(",", ":")) + "\n").encode()
    zipped = gzip.compress(raw, compresslevel=6, mtime=0)
    if len(zipped) > 6*MIB-256*1024:
        for name in list(selected):
            if name.startswith("objects/"):
                item = selected.pop(name)
                omitted.append({"path": name, **item["pin"], "reason": "compressed_carrier_cap"})
        raw = (json.dumps(envelope, sort_keys=True, separators=(",", ":")) + "\n").encode()
        zipped = gzip.compress(raw, compresslevel=6, mtime=0)
    if len(zipped) > 6*MIB-256*1024:
        atomic_json(evidence / "PUBLIC_EXPORT.json", {
            "status": "BOUNDED_EXPORT_OMITTED_USE_ORIGINAL_ARTIFACT",
            "raw_bytes": len(raw), "compressed_bytes": len(zipped)})
        print("TERMINAL_EVIDENCE_EXPORT_OMITTED_BOUNDED_CAP", flush=True)
        return
    wire = base64.b64encode(zipped).decode("ascii")
    parts = [wire[i:i+32768] for i in range(0, len(wire), 32768)]
    start = {"schema": envelope["schema"], "raw": identity(raw), "gzip": identity(zipped),
             "part_count": len(parts), "wire_bytes": len(wire), "omitted": omitted}
    atomic_json(evidence / "PUBLIC_EXPORT.json", {"status": "EXACT_BOUNDED_LOG_CARRIER",
                                                 **start})
    print("TERMINAL_EVIDENCE_BEGIN " + json.dumps(start, sort_keys=True), flush=True)
    for index, part in enumerate(parts):
        print("TERMINAL_EVIDENCE_CHUNK " + json.dumps({
            "index": index, "bytes": len(part),
            "sha256": hashlib.sha256(part.encode("ascii")).hexdigest(),
            "data": part}, sort_keys=True), flush=True)
    print("TERMINAL_EVIDENCE_END " + json.dumps({
        "part_count": len(parts), "wire_sha256": hashlib.sha256(wire.encode("ascii")).hexdigest()},
        sort_keys=True), flush=True)


def run(checkout, root, maintenance):
    checkout, root, maintenance = Path(checkout).resolve(), Path(root).resolve(), Path(maintenance).resolve()
    require(not root.exists(), "Native context already exists; no retry or reconstruction is authorized")
    root.mkdir(parents=True, exist_ok=False)
    evidence, work, cache_export = root / "evidence", root / "work", root / "cache-export"
    evidence.mkdir()
    work.mkdir()
    cache_export.mkdir()
    started = time.monotonic_ns()
    deadline = started + RUNNER_TOTAL_SECONDS * 10**9
    report = {"schema": "p196.terminal.actual-native.v1", "status": "STARTED_NO_GATE",
              "run_id": os.environ.get("GITHUB_RUN_ID"), "commit": os.environ.get("GITHUB_SHA"),
              "started_unix_ns": time.time_ns(), "started_monotonic_ns": started,
              "limits": LIMITS, "runner_total_seconds": RUNNER_TOTAL_SECONDS,
              "cold_cache_total_seconds": COLD_CACHE_TOTAL_SECONDS,
              "per_new_module_total_seconds": TARGET_TOTAL_SECONDS,
              "dependency_builds": [], "stages": [], "accepted_modules": [],
              "original_object_identity_claimed": False, "old_provider_replay_invocations": 0,
              "old_provider_standalone_axiom_audits": 0, "new_theorem_credit_from_cache": 0,
              "unknown_prior_runs_untouched": ["6697", "30107", "8810"],
              "modules": [{"module": m, "status": "NOT_RUN", "accepted": False,
                           "stage_records": []} for m in EXPECTED_NEW_MODULES]}
    atomic_json(evidence / "RESULT.json", report)
    supervisor = None
    plan, source_paths, source_rows = None, [], []
    toolchain, checker, official, runtime_before = None, None, None, None
    cache_paths, verified_paths, integrity_errors = [], [], []
    def signal_handler(signum, frame):
        raise VerificationError("Termination signal " + str(signum))
    signal.signal(signal.SIGTERM, signal_handler)
    signal.signal(signal.SIGINT, signal_handler)
    try:
        activation, binding = load_activation(checkout, evidence / "control")
        require(activation["mode"] == "native", "Maintenance-only context cannot execute Lean")
        maintenance_raw = (maintenance / "RESULT.json").read_bytes()
        require(hashlib.sha256(maintenance_raw).hexdigest() ==
                os.environ.get("TERMINAL_MAINTENANCE_SHA256"), "Maintenance receipt pin differs")
        maintenance_result = unique_json(maintenance_raw)
        require(maintenance_result["status"] == "PASS_NATIVE_READY"
                and maintenance_result["commit"] == report["commit"]
                and maintenance_result["run_id"] == report["run_id"]
                and maintenance_result["activation_blob"] == binding["manifest"]["git_blob"]
                and maintenance_result["generated_changes"] == []
                and maintenance_result["all_required_checks_passed"] is True,
                "Required exact maintenance did not pass on this unchanged commit")
        exact_write(evidence / "control/MAINTENANCE_RESULT.json", maintenance_raw)
        report["activation"] = binding
        packet = checkout / PACKET
        source_root, objects = work / "source", work / "objects"
        source_root.mkdir()
        objects.mkdir()
        plan, source_paths, source_rows = validate_and_materialize(packet, source_root, evidence)
        report["source_plan"] = SOURCE_PLAN_PIN
        report["status"] = "EXACT_INTAKE_RUNTIME_PENDING"
        atomic_json(evidence / "RESULT.json", report)
        def check_authority():
            _, observed = load_activation(checkout, evidence / "control")
            require(observed["manifest"] == binding["manifest"]
                    and observed["commit"] == binding["commit"], "Activation changed during run")
            require((maintenance / "RESULT.json").read_bytes() == maintenance_raw,
                    "Maintenance receipt changed")
        supervisor = Supervisor(evidence, report, deadline, check_authority)
        toolchain, checker, official, runtime_before = restore(
            packet, work, evidence, min(deadline, time.monotonic_ns() + RUNTIME_SECONDS*10**9))
        lean = toolchain / "bin/lean"
        env = native_environment(toolchain, objects)
        common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]
        strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]
        native_paths = [lean, checker, toolchain / "lib/lean/libleanshared.so",
                        toolchain / "lib/lean/libleanshared_1.so", toolchain / "lib/lean/libInit_shared.so"]
        phase_deadline = min(deadline, time.monotonic_ns() + COLD_CACHE_TOTAL_SECONDS*10**9)
        report["status"] = "COLD_IMPORT_CACHE_MATERIALIZATION"
        supervisor.save()
        for index, module in enumerate(plan["provider_build_order"]):
            supervisor.stage_deadline = min(phase_deadline, time.monotonic_ns() + 1200*10**9)
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            label = "cache_%02d_" % (index+1) + module
            source = module_path(module, ".lean").as_posix()
            action = supervisor.stage(label, "dependency_cache", "unchanged_source_compile",
                [*strict, "-o", str(target), source], source_root, env,
                protected=[*source_paths, *native_paths, *cache_paths])
            require(target.is_file() and not target.is_symlink(), "Dependency cache object missing")
            target.chmod(0o444)
            object_pin = object_identity(target)
            row = {"module": module, "status": "CACHE_MATERIALIZED_FROM_UNCHANGED_SOURCE",
                   "source": plan["providers"][module]["source"], "object": object_pin,
                   "object_path": str(target), "stage": label,
                   "historical_row_unchanged": True, "old_raw_object_equality_claimed": False,
                   "new_mathematical_admission": False,
                   "measured_seconds": action["wait_elapsed_seconds"],
                   "user_seconds": action["child_user_seconds"],
                   "system_seconds": action["child_system_seconds"]}
            report["dependency_builds"].append(row)
            cache_paths.append(target)
            exact_write(cache_export / "objects" / module_path(module, ".olean"), target.read_bytes())
            atomic_json(cache_export / "CACHE_MATERIALIZATION.json", {
                "source_plan": SOURCE_PLAN_PIN, "qualification": "Import cache only; no new proof admission",
                "original_object_metadata_unchanged": True, "actual_builds": report["dependency_builds"]})
            supervisor.save()
        require(len(report["dependency_builds"]) == 22, "Incomplete exact import cache")

        for index, spec in enumerate(plan["targets"]):
            component = report["modules"][index]
            module, label = spec["module"], "new_%02d_" % (index+1) + spec["module"]
            component.update({"status": "RUNNING", "source": spec["source"],
                              "full_audit": spec["full_audit"],
                              "imported_audit": spec["imported_audit"]})
            supervisor.stage_deadline = min(deadline, time.monotonic_ns() + TARGET_TOTAL_SECONDS*10**9)
            target = objects / module_path(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            protected = [*source_paths, *native_paths, *cache_paths, *verified_paths]
            component["stage_records"].append(label + "_strict_compile")
            supervisor.save()
            supervisor.stage(label + "_strict_compile", "new_target", "strict_compile",
                [*strict, "-o", str(target), spec["source"]["materialized_path"]],
                source_root, env, spec["source"]["queries"], protected)
            require(target.is_file() and not target.is_symlink(), "New object not produced")
            target.chmod(0o444)
            object_pin = object_identity(target)
            component["compiled_object"] = object_pin
            component["stage_records"].append(label + "_official_same_object_replay")
            supervisor.save()
            supervisor.stage(label + "_official_same_object_replay", "new_target",
                "official_same_object_replay", [str(checker), module], source_root, env,
                protected=[*protected, target])
            require(object_identity(target) == object_pin, "Object changed during official replay")
            component["stage_records"].append(label + "_imported_axiom_audit")
            supervisor.save()
            supervisor.stage(label + "_imported_axiom_audit", "new_target", "imported_axiom_audit",
                [*strict, spec["imported_audit"]["materialized_path"]], source_root, env,
                spec["imported_audit"]["queries"], [*protected, target])
            require(object_identity(target) == object_pin, "Object changed during imported audit")
            component["stage_records"].append(label + "_full_literal_audit")
            supervisor.save()
            supervisor.stage(label + "_full_literal_audit", "new_target", "full_literal_audit",
                [*strict, spec["full_audit"]["materialized_path"]], source_root, env,
                spec["full_audit"]["queries"], [*protected, target])
            require(object_identity(target) == object_pin, "Object changed during full literal audit")
            component["status"] = "FOUR_GATES_PASSED_FINAL_IDENTITY_CHECK_PENDING"
            verified_paths.append(target)
            exact_write(evidence / "objects" / module_path(module, ".olean"), target.read_bytes())
            supervisor.save()
    except BaseException as error:
        report["status"] = "FAILED_PRESERVED"
        # Network exceptions never print signed artifact URLs or ephemeral tokens.
        report["failure_type"] = type(error).__name__
        report["failure"] = str(error) if isinstance(error, VerificationError) else "See original bounded stage or restoration record"
        for component in report["modules"]:
            if component["status"] == "RUNNING":
                component["status"] = "FAILED_PRESERVED"
    finally:
        try:
            if runtime_before is not None:
                require(verify_runtime(toolchain, checker, official) == runtime_before,
                        "Runtime changed during native execution")
            else:
                integrity_errors.append("runtime_restore_not_completed")
            for row in source_rows:
                require(object_identity(row["path"]) ==
                        {k: row[k] for k in ("bytes", "sha256", "git_blob")},
                        "Materialized source changed")
            for row in report["dependency_builds"]:
                require(object_identity(row["object_path"]) == row["object"],
                        "Fresh dependency cache object changed")
            if plan is None or len(report["dependency_builds"]) != 22:
                integrity_errors.append("complete_exact_cache_not_ready")
            for index, component in enumerate(report["modules"]):
                target = work / "objects" / module_path(component["module"], ".olean")
                if target.is_file() and not target.is_symlink():
                    actual = object_identity(target)
                    if component.get("compiled_object") and actual != component["compiled_object"]:
                        integrity_errors.append("new_object_changed:" + component["module"])
                    component["preserved_object"] = actual
                    destination = evidence / "objects" / module_path(component["module"], ".olean")
                    if destination.exists():
                        require(object_identity(destination) == actual, "Evidence object differs")
                    else:
                        exact_write(destination, target.read_bytes())
        except BaseException as error:
            integrity_errors.append(type(error).__name__ + ":" +
                                    (str(error) if isinstance(error, VerificationError) else "final identity check failed"))
        report["final_identity_errors"] = integrity_errors
        if not integrity_errors:
            for component in report["modules"]:
                if component["status"] == "FOUR_GATES_PASSED_FINAL_IDENTITY_CHECK_PENDING":
                    selected = [row for row in report["stages"]
                                if row["label"] in component["stage_records"]]
                    require(len(selected) == 4 and all(row["status"] == "PASS" for row in selected),
                            "Missing actual successful target actions")
                    require([row["kind"] for row in selected] ==
                            ["strict_compile", "official_same_object_replay",
                             "imported_axiom_audit", "full_literal_audit"],
                            "Target gate order differs")
                    component["status"] = "SCOPED_RESEARCH_ACCEPTANCE"
                    component["accepted"] = True
                    component["actual_actions"] = selected
                    report["accepted_modules"].append(component["module"])
        report["status"] = ("PASS_THREE_NEW_TARGETS" if len(report["accepted_modules"]) == 3
                            else "FAILED_PRESERVED_WITH_" + str(len(report["accepted_modules"])) + "_ACCEPTED_TARGETS")
        report["ended_unix_ns"] = time.time_ns()
        report["elapsed_seconds"] = (time.monotonic_ns() - started) / 10**9
        report["dependency_build_count"] = len(report["dependency_builds"])
        report["new_gate_invocations"] = sum(x["role"] == "new_target" and x["started"] for x in report["stages"])
        report["new_gate_successes"] = sum(x["role"] == "new_target" and x["status"] == "PASS" for x in report["stages"])
        report["canonical_pool_admission"] = False
        for component in report["modules"]:
            atomic_json(evidence / "outcomes" / (component["module"].rsplit(".", 1)[-1] + ".json"), component)
        atomic_json(evidence / "REGISTRY.json", {
            "schema": "p196.terminal.actual-new-acceptances.v1",
            "accepted": [x for x in report["modules"] if x["accepted"]],
            "existing_cache_builds_are_new_results": False})
        atomic_json(evidence / "COMPLETION.json", {
            "status": report["status"], "terminal_observed": True,
            "accepted_modules": report["accepted_modules"],
            "all_three_complete": len(report["accepted_modules"]) == 3,
            "dependency_build_count": report["dependency_build_count"],
            "new_gate_invocations": report["new_gate_invocations"],
            "new_gate_successes": report["new_gate_successes"],
            "unknown_prior_runs_untouched": report["unknown_prior_runs_untouched"]})
        atomic_json(evidence / "RESULT.json", report)
        summary = {"status": report["status"], "commit": report["commit"],
                   "run_id": report["run_id"], "accepted_modules": report["accepted_modules"],
                   "dependency_builds": report["dependency_build_count"],
                   "new_gate_invocations": report["new_gate_invocations"],
                   "new_gate_successes": report["new_gate_successes"],
                   "final_identity_errors": report["final_identity_errors"],
                   "targets": [{"module": c["module"], "status": c["status"],
                                "accepted": c["accepted"], "object": c.get("preserved_object"),
                                "actions": [{k: a.get(k) for k in
                                  ("label","kind","status","returncode","timed_out",
                                   "wait_elapsed_seconds","child_user_seconds","child_system_seconds",
                                   "query_status","query_outputs","log")}
                                  for a in c.get("actual_actions", [])]}
                               for c in report["modules"]]}
        print("TERMINAL_NATIVE_SUMMARY " + json.dumps(summary, sort_keys=True), flush=True)
        public_export(evidence, report)
    return 0 if report["status"] == "PASS_THREE_NEW_TARGETS" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkout", required=True)
    parser.add_argument("--root", required=True)
    parser.add_argument("--maintenance", required=True)
    args = parser.parse_args()
    return run(args.checkout, args.root, args.maintenance)

if __name__ == "__main__":
    raise SystemExit(main())
