#!/usr/bin/env python3
"""Capture complete1 prebuild output, then run the unchanged verifier.

This driver never writes the replay ledger or infers mathematical acceptance.
Thirty-three selected objects are preserved unreplayed; all157 foundations stay exact.
The separate continuous monitor covers this process and every child.
"""
from __future__ import annotations
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import resource
import runpy
import signal
import subprocess
import sys
import time

ORIGINAL_MONITOR_SHA256 = "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04"
WORKERS = {"LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
           "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
MEMORY_BYTES = 6442450944
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
ORIGINAL_SOURCE_COMMIT = "576eb99ee028459eeb21fe38e5268fd9391ec326"
REPAIR_MAP_GIT_BLOB = "1a1a1ddd8d57f8e5349c89b67f5f3e08c092a0f2"
REPAIR_MAP_SHA256 = "4f52241110f6b85d61722834fee2fd22edd5474570582b10c309abc7a4250c06"
REPAIR_MAP_BYTES = 66314
RECEIPT_NAME = "w20-prebuild-verification.json"
LOG_DIRECTORY = "w20-prebuild-logs"


def require(value, message):
    if not value:
        raise AssertionError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_pin(path):
    raw = Path(path).read_bytes()
    return {"bytes": len(raw), "sha256": digest(raw)}


def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def within(path, root):
    return path == root or root in path.parents


def safe_runtime_path(path, temp, repo):
    path = Path(path)
    require(path.is_absolute() and ".." not in path.parts, "Unsafe runtime path")
    require(within(path, temp) and path != temp and not within(path, repo),
            "Runtime output must be under RUNNER_TEMP and outside the checkout")
    current = path
    while current != temp:
        require(not current.is_symlink(), "Redirected runtime path: " + str(current))
        current = current.parent
    require(path.resolve() == path, "Runtime path does not resolve to itself")
    return path


def atomic_json(path, value):
    require(not path.is_symlink(), "Redirected receipt")
    data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    temporary = path.with_name("." + path.name + ".tmp-" + str(os.getpid()))
    made = False
    try:
        with temporary.open("xb") as stream:
            made = True
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if made and temporary.exists():
            temporary.unlink()


def load_json_file(path):
    require(path.is_file() and not path.is_symlink(), "Missing or redirected JSON: " + str(path))
    return json.loads(path.read_bytes())


def check_raw_file(path, pin, confinement=None):
    require(path.is_file() and not path.is_symlink(), "Missing or redirected file: " + str(path))
    if confinement is not None:
        require(within(path.resolve(), confinement), "File escaped its permitted root")
    raw = path.read_bytes()
    require(digest(raw) == pin["sha256"] and
            ("bytes" not in pin or len(raw) == pin["bytes"]), "File identity changed: " + str(path))
    if "git_blob" in pin:
        require(blob_id(raw) == pin["git_blob"], "Git blob identity changed: " + str(path))
    return raw


def canonical_command(cfg, temp):
    expected = ["python3", "tools/verify.py", "--changed", cfg["comparison_base_commit"],
                "--report-json", "${RUNNER_TEMP}/w20-downstream-verification.json"]
    require(cfg["canonical_command"] == expected, "Canonical six-argument command differs")
    return expected[:5] + [str(temp / "w20-downstream-verification.json")]


def load_configuration():
    repo = Path.cwd().resolve()
    require(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                                    text=True).strip() == str(repo), "Run from the repository root")
    root = Path(os.environ["GATE_ROOT"])
    require(not root.is_absolute() and ".." not in root.parts, "Unsafe gate root")
    api = runpy.run_path(str(root / "gate/gate.py"))
    cfg, checked_root = api["settings"]()
    require(root == checked_root and Path(__file__).resolve() ==
            (repo / root / "gate/prebuild_verify.py").resolve(), "Driver path differs")
    temp_raw = Path(os.environ["RUNNER_TEMP"])
    require(temp_raw.is_absolute() and not temp_raw.is_symlink() and temp_raw.is_dir(),
            "RUNNER_TEMP must be a real absolute directory")
    temp = temp_raw.resolve()
    require(not within(temp, repo) and temp == temp_raw, "RUNNER_TEMP redirects into the checkout")
    return cfg, repo, root, temp, api


def source_scope(cfg, api):
    selected = {api["module_name"](p) for p in cfg["source_files"]}
    foundation = set(cfg["expected_existing157_sha256"])
    preservation = cfg["preservation_import_closure_sha256"]
    required = cfg["required_import_closure_sha256"]
    projects = cfg["projects"]
    endpoints = [e for p in projects.values() for e in p["endpoints"]]
    require(len(selected) == len(cfg["source_files"]) == 34 and len(foundation) == 157
            and not selected & foundation, "Selected34/foundation157 source scopes differ")
    require(len(preservation) == 191 and set(preservation) == selected | foundation
            and len(required) == 91 and selected <= set(required) <= set(preservation),
            "Required91 or preserved191 source union differs")
    require(all(preservation[m] == h for m, h in cfg["expected_existing157_sha256"].items())
            and all(preservation[m] == h for m, h in required.items())
            and all(preservation[api["module_name"](p)] == pin["sha256"]
                    for p, pin in cfg["source_files"].items()), "Current source hashes disagree")
    require(len(projects) == 34 and len(endpoints) == len(set(endpoints)) == 44
            and {m for p in projects.values() for m in p["modules"]} == selected,
            "Selected34 project/endpoint union differs")
    return selected, foundation


def repair_scope(cfg, repo, root, api, selected):
    pin = cfg["repair_map"]
    require(pin["path"] == str(root / "REPAIR1_UPSTREAM_MAP.json")
            and pin["git_blob"] == REPAIR_MAP_GIT_BLOB
            and pin["sha256"] == REPAIR_MAP_SHA256
            and pin["bytes"] == REPAIR_MAP_BYTES, "Exact active-only REPAIR1_UPSTREAM map pin differs")
    repair = json.loads(check_raw_file(repo / pin["path"], pin, repo / root))
    require(repair["schema"] == "p196-post14-34-one-upstream-source-repair-map-v1"
            and repair["original_source_commit"] == ORIGINAL_SOURCE_COMMIT
            and repair["original_canonical_status"] == "not-invoked"
            and repair["original_ledger_entries"] == 6605
            and set(repair["selected_modules"]) == selected
            and len(repair["selected_modules"]) == 34
            and repair["proof_acceptance_inferred"] is False,
            "Repair map source, scope, or acceptance state differs")
    expected_counts = {"selected_modules": 34, "projects": 34, "endpoints": 44,
                       "foundation_modules": 157, "reused_unreplayed_modules": 33,
                       "preserved_modules": 190, "preserved_outputs": 1330,
                       "prebuild_modules": 1, "expected_canonical_first_replays": 34,
                       "expected_final_ledger_entries": 6639}
    require(repair["counts"] == expected_counts, "Repair map count contract differs")
    reused = set(repair["reused_unreplayed_modules"])
    fresh = set(repair["prebuild_modules"])
    require(len(reused) == len(repair["reused_unreplayed_modules"]) == 33
            and len(fresh) == len(repair["prebuild_modules"]) == 1
            and not reused & fresh and reused | fresh == selected,
            "Repair map does not partition thirty-three reused and1 prebuild module")
    replacements = repair["replacements"]
    require(len(replacements) == 1
            and len({r["module"] for r in replacements}) == 1
            and {r["module"] for r in replacements} <= fresh,
            "Repair map must contain only the reviewed UpstreamFourteen source replacement")
    for row in replacements:
        require(api["module_name"](row["path"]) == row["module"]
                and all(cfg["source_files"][row["path"]][field] == row["successor"][field]
                        for field in ("git_blob", "sha256", "bytes")),
                "Repaired source identity differs from the reviewed successor")
        check_raw_file(repo / row["path"], row["successor"], repo / "lean")
    return repair, reused



def load_partial(cfg, repo, root, temp, api, bound, selected, reused, ledger_raw):
    path = safe_runtime_path(temp / "w20-partial-retry-intake.json", temp, repo)
    partial = load_json_file(path)
    pin = file_pin(path)
    require(partial["schema"] == "p196-post14-34-thirtythree-unreplayed-intake-v1"
            and partial["status"] == "UNACCEPTED_THIRTYTHREE_OBJECTS_RESTORED"
            and partial["source_commit"] == bound["source_commit"] == os.environ["GITHUB_SHA"]
            and partial["inputs_sha256"] == os.environ["INPUTS_SHA256"]
            and partial["helper_sha256"] == cfg["support_files"]["gate/partial_retry.py"]["sha256"]
            and partial["original_source_commit"] == ORIGINAL_SOURCE_COMMIT
            and partial["original_canonical_status"] == "not-invoked"
            and partial["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
            and partial["restored_module_count"] == 33
            and partial["installed_output_count"] == 231,
            "Actual thirty-three-object partial intake contract differs")
    require(pin["sha256"] == bound["partial_retry_intake_sha256"]
            and partial["ledger_before_sha256"] == partial["ledger_after_sha256"] ==
                digest(ledger_raw), "Partial intake or unchanged ledger binding differs")
    objects, costs, outputs = (partial["objects"], partial["prior_object_resources"],
                               partial["output_files"])
    require(set(objects) == set(costs) == reused and len(outputs) == 231
            and reused <= selected
            and objects == bound["unreplayed_reused_objects"]
            and costs == bound["prior_unreplayed_object_resources"],
            "Thirty-three actual objects or their original costs differ")
    actual_files = {}
    for module in sorted(reused):
        obj, cost = objects[module], costs[module]
        seconds = cost["compile_replay_seconds"]
        require(obj["source_sha256"] == cfg["source_files"][api["module_path"](module)]["sha256"]
                and cost["actual_object_key"] == obj["actual_object_key"]
                and isinstance(seconds, (int, float)) and not isinstance(seconds, bool)
                and math.isfinite(seconds) and 0 <= seconds <= 1200,
                "A reused object's cost is not bound to its unchanged source and actual key")
        files = require_complete_outputs(repo, module)
        stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
        require(files[stem + ".olean"]["sha256"] == obj["olean_sha256"]
                and files[stem + ".trace"]["sha256"] == obj["trace_sha256"],
                "Reused actual object hashes differ")
        require(not set(actual_files) & set(files), "Overlapping reused output inventory")
        actual_files.update(files)
    require(set(actual_files) == set(outputs)
            and all(actual_files[p]["sha256"] == outputs[p]["sha256"]
                    and actual_files[p]["bytes"] == outputs[p]["bytes"] for p in outputs),
            "Actual thirty-three-module output inventory differs from all231 authenticated files")
    for name in outputs:
        require(name.startswith("lean/.lake/") and ".." not in Path(name).parts,
                "Unsafe partial output path")
    return partial, pin



def load_inputs(cfg, repo, root, temp, api):
    selected, foundation = source_scope(cfg, api)
    repair, reused = repair_scope(cfg, repo, root, api, selected)
    bound_path = safe_runtime_path(temp / "w20-downstream-cache-binding.json", temp, repo)
    intake_path = safe_runtime_path(temp / "w20-foundation157-intake.json", temp, repo)
    bound, intake = load_json_file(bound_path), load_json_file(intake_path)
    require(bound["source_commit"] == intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"],
            "Current foundation source/configuration differs")
    require(intake["schema"] == 1
            and intake["status"] == "accepted14-and-authenticated-foundation157-restored"
            and intake["helper_sha256"] == cfg["support_files"]["gate/foundation157.py"]["sha256"]
            and intake["full_closure_source_count"] == 157
            and intake["full_closure_file_count"] == 1100
            and intake["installed_output_count"] == 1099
            and intake["full_closure_ledger_written"] is True
            and intake["composed_actual_ledger_entries"] == 6605
            and intake["ledger_composed_from_exact_authenticated_original_entries"] is True
            and intake["ledger_entries_synthesized"] is False
            and intake["no_ledger_keys_synthesized"] is True
            and intake["original143_outputs_unchanged"] is True
            and intake["original143_resources_unchanged"] is True
            and intake["first_six_selected_outputs_unchanged_during_eight_adoption"] is True
            and intake["native_invocations"] == 0,
            "Actual accepted14/foundation157 contract differs")
    require(file_pin(intake_path)["sha256"] == bound["foundation_intake_sha256"],
            "Cache binding does not authenticate the actual foundation intake")
    require(set(bound["modules"]) == selected
            and set(bound["authenticated_foundation_objects"]) == foundation
            and intake["objects"] == bound["authenticated_foundation_objects"],
            "Foundation or selected object scope differs")
    require(set(intake["prior_object_resources"]) == foundation
            and intake["prior_object_resources"] == bound["prior_object_resources"]
            and intake["ledger_entries_for_closure"] == bound["foundation_ledger_entries"],
            "Foundation resource or actual ledger observations differ")
    for module, obj in intake["objects"].items():
        cost = intake["prior_object_resources"][module]
        seconds = cost["known_same_object_compile_replay_seconds"]
        require(cost["actual_object_key"] == obj["actual_object_key"]
                and obj["source_sha256"] == cfg["expected_existing157_sha256"][module]
                and isinstance(seconds, (int, float)) and not isinstance(seconds, bool)
                and math.isfinite(seconds) and 0 <= seconds <= 1200,
                "Prior foundation cost is not bound to its actual source/object")
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger_raw = ledger_path.read_bytes()
    ledger = json.loads(ledger_raw)
    require(not ledger_path.is_symlink() and isinstance(ledger, dict) and len(ledger) == 6605
            and digest(ledger_raw) == intake["composed_actual_ledger_sha256"] ==
                intake["ledger_after_closure_sha256"] == bound["prebuild_ledger_sha256"]
            and bound["prebuild_ledger_entries"] == 6605, "Actual6605-entry composed ledger differs")
    require(not selected & set(ledger), "A fresh selected first-replay key already exists")
    old_keys, new_keys = intake["accepted_prior_module_keys"], intake["accepted_module_keys"]
    require(len(old_keys) == 106 and len(new_keys) == 14 and not set(old_keys) & set(new_keys),
            "Original106 plus14 accepted-key scopes differ")
    accepted = {**old_keys, **new_keys}
    peers = intake["receipt_authenticated_unselected_keys"]
    require(accepted == bound["accepted_prior_module_keys"] and len(accepted) == 120
            and all(ledger.get(m) == k == intake["objects"][m]["actual_object_key"]
                    for m, k in accepted.items()), "Original120 accepted keys changed")
    require(peers == bound["receipt_authenticated_unselected_keys"] and len(peers) == 7
            and set(peers) <= foundation and all(m not in ledger for m in peers),
            "Seven authentic documented ledger absences changed")
    require(all(ledger.get(m) == intake["ledger_entries_for_closure"][m]
                for m in foundation)
            and {m for m in foundation if ledger.get(m) != intake["objects"][m]["actual_object_key"]}
                == set(peers), "Foundation object/ledger continuity differs")
    partial, partial_pin = load_partial(cfg, repo, root, temp, api, bound,
                                        selected, reused, ledger_raw)
    expected_files = intake["foundation_output_files"]
    require(".lake/kernel-replay-ok.json" not in expected_files
            and len(expected_files) == 1099
            and expected_files == bound["foundation_output_files"],
            "Complete157 foundation output inventory differs")
    preserved = {str(Path("lean") / p): pin for p, pin in expected_files.items()}
    require(not set(preserved) & set(partial["output_files"]),
            "Foundation and reused output inventories overlap")
    preserved.update(partial["output_files"])
    require(len(preserved) == 1330, "All190 preserved modules must have1330 outputs")
    for path in preserved:
        require(".." not in Path(path).parts and path.startswith("lean/.lake/"),
                "Unsafe preserved output path")
    source_hashes = dict(bound["preserved_files_sha256"])
    source_hashes[str(root / "REPAIR1_UPSTREAM_MAP.json")] = REPAIR_MAP_SHA256
    source_hashes.update({api["module_path"](m): h
                         for m, h in cfg["preservation_import_closure_sha256"].items()})
    for p, pin in cfg["registry_files"].items():
        source_hashes[p] = pin["sha256"]
    require(file_pin(repo / "tools/lean_source.py")["sha256"] ==
            source_hashes["tools/lean_source.py"], "Canonical import parser changed")
    parser = runpy.run_path(str(repo / "tools/lean_source.py"))["imports"]
    dependencies = {}
    for module in selected:
        dependencies[module] = parser((repo / api["module_path"](module)).read_text())
        require(set(dependencies[module]) <= set(cfg["preservation_import_closure_sha256"]) | {"Std"},
                "Unexpected selected import")
    ordered, plan = prebuild_plan(cfg["topological_layers"], selected, reused, dependencies)
    require([row["module"] for row in plan] == repair["prebuild_modules"],
            "Actual1-target topological plan differs from the immutable repair map")
    return {"cfg": cfg, "repo": repo, "root": root, "temp": temp, "api": api,
            "selected": selected, "reused": reused, "bound": bound, "intake": intake,
            "repair": repair, "partial_intake": partial, "partial_intake_pin": partial_pin,
            "bound_pin": file_pin(bound_path), "intake_pin": file_pin(intake_path),
            "ledger_raw": ledger_raw, "ledger_path": ledger_path, "preserved": preserved,
            "source_hashes": source_hashes, "dependencies": dependencies,
            "ordered": ordered, "plan": plan}


def prebuild_plan(layers, selected, reused, dependencies):
    require(isinstance(layers, list) and all(isinstance(x, list) and x for x in layers),
            "Invalid topological layers")
    ordered = [m for layer in layers for m in layer]
    require(len(ordered) == len(set(ordered)) == 34 and set(ordered) == selected
            and len(reused) == 33 and reused <= selected,
            "Topological plan must name selected34 with exactly thirty-three reused objects")
    level = {m: i for i, layer in enumerate(layers) for m in layer}
    for module in ordered:
        require(MODULE.fullmatch(module), "Invalid module name")
        for dep in set(dependencies[module]) & selected:
            require(level[dep] < level[module], "Selected import violates the pinned layer order")
        if module in reused:
            require(set(dependencies[module]) & selected <= reused,
                    "A reused object depends on an unbuilt selected source")
    plan = [{"module": m, "layer": level[m], "reason": "fresh-selected-source",
             "selected_dependencies": sorted(set(dependencies[m]) & selected)}
            for m in ordered if m not in reused]
    require(len(plan) == 1, "Exactly1 selected target needs its first successful build")
    return ordered, plan



def preserved_unchanged(context, ledger_required=True):
    repo = context["repo"]
    cache = (repo / "lean/.lake").resolve()
    require(cache == repo / "lean/.lake" and cache.is_dir(), "Cache root redirects")
    for path, pin in context["preserved"].items():
        check_raw_file(repo / path, pin, cache)
    for path, expected in context["source_hashes"].items():
        require(file_pin(repo / path)["sha256"] == expected and not (repo / path).is_symlink(),
                "Protected source/input changed: " + path)
    if ledger_required:
        require(context["ledger_path"].read_bytes() == context["ledger_raw"],
                "A prebuild altered the actual replay ledger")
    for name, expected in (("w20-downstream-cache-binding.json", context["bound_pin"]),
                           ("w20-foundation157-intake.json", context["intake_pin"]),
                           ("w20-partial-retry-intake.json", context["partial_intake_pin"])):
        require(file_pin(context["temp"] / name) == expected, "Authenticated intake changed")


def module_outputs(repo, module):
    require(MODULE.fullmatch(module), "Invalid output module")
    cache = (repo / "lean/.lake").resolve()
    result = {}
    for relative in ("lean/.lake/build/lib/lean", "lean/.lake/build/ir"):
        stem = repo / relative / module.replace(".", "/")
        require(within(stem.parent.resolve(), cache), "Output parent escapes cache")
        for path in sorted(stem.parent.glob(stem.name + ".*")):
            require(path.is_file() and not path.is_symlink()
                    and within(path.resolve(), cache), "Unsafe actual module output")
            result[path.relative_to(repo).as_posix()] = file_pin(path)
    return result


def require_complete_outputs(repo, module):
    files = module_outputs(repo, module)
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    require(len(files) == 7 and stem + ".olean" in files and stem + ".trace" in files,
            "Successful prebuild lacks seven actual outputs: " + module)
    return files


def contains_sorry(paths):
    token = b"declaration uses 'sorry'"
    for path in paths:
        carry = b""
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(65536), b""):
                data = carry + chunk
                if token in data:
                    return True
                carry = data[-len(token):]
    return False


def capture_command(command, cwd, directory, label, before_spawn=None, after_spawn=None):
    stdout_path, stderr_path = directory / (label + ".stdout.log"), directory / (label + ".stderr.log")
    require(not stdout_path.exists() and not stderr_path.exists(), "Refuse stale diagnostic logs")
    row = {"command": list(command), "working_directory": str(cwd), "status": "starting",
           "started_boot_seconds": time.clock_gettime(time.CLOCK_BOOTTIME),
           "stdout": {"path": str(stdout_path)}, "stderr": {"path": str(stderr_path)},
           "returncode": None, "full_capture": False}
    process = None
    with stdout_path.open("xb", buffering=0) as output, stderr_path.open("xb", buffering=0) as error:
        if before_spawn:
            before_spawn(row)
        try:
            process = subprocess.Popen(command, cwd=cwd, stdout=output, stderr=error)
            row.update(pid=process.pid, status="running")
            if after_spawn:
                after_spawn(row)
            row["returncode"] = process.wait()
            row["status"] = "returned"
            row["full_capture"] = True
        finally:
            row["finished_boot_seconds"] = time.clock_gettime(time.CLOCK_BOOTTIME)
            row["elapsed_wall_seconds"] = row["finished_boot_seconds"] - row["started_boot_seconds"]
            if process is not None:
                row["returncode"] = process.poll()
            output.flush()
            error.flush()
            os.fsync(output.fileno())
            os.fsync(error.fileno())
            row["stdout"].update(file_pin(stdout_path))
            row["stderr"].update(file_pin(stderr_path))
    return row


def run_schedule(plan, reused, run_target, save):
    states = {m: "preserved-unreplayed" for m in reused}
    rows = []
    for entry in plan:
        unavailable = [m for m in entry["selected_dependencies"]
                       if states.get(m) not in ("built-unreplayed", "preserved-unreplayed")]
        if unavailable:
            row = dict(entry, status="blocked-not-invoked", blocked_by=unavailable,
                       command=None, returncode=None)
        else:
            row = run_target(entry)
        rows.append(row)
        states[entry["module"]] = row["status"]
        save(rows, states)
    return rows, states


def monitor_handshake(context):
    temp, repo = context["temp"], context["repo"]
    record = load_json_file(temp / "w20-resource-monitor.json")
    expected_command = ["python3", str(context["root"] / "gate/prebuild_verify.py")]
    require(record["status"] == "running" and record["source_commit"] == os.environ["GITHUB_SHA"]
            and record["command"] == expected_command
            and record["monitor_sha256"] == ORIGINAL_MONITOR_SHA256
            and record["scope_driver_sha256"] == file_pin(Path(__file__))["sha256"]
            and record["scope_adapter_sha256"] ==
                file_pin(repo / context["root"] / "gate/prebuild_monitor.py")["sha256"]
            and record["scope_monitor_pid"] == os.getppid(),
            "An authenticated continuous scoped monitor must launch this driver")
    require(resource.getrlimit(resource.RLIMIT_AS) == (MEMORY_BYTES, MEMORY_BYTES)
            and all(os.environ.get(k) == v for k, v in WORKERS.items()),
            "Inherited memory/worker limits differ")


def execute(context, receipt_path, log_directory):
    cfg, repo, temp = context["cfg"], context["repo"], context["temp"]
    command = canonical_command(cfg, temp)
    report_path = Path(command[5])
    require(not report_path.exists() and not report_path.is_symlink(), "Stale canonical receipt exists")
    record = {"schema": "p196-post14-34-prebuild-then-canonical-v1", "status": "preparing",
              "phase": "prebuild", "source_commit": os.environ["GITHUB_SHA"],
              "inputs_sha256": os.environ["INPUTS_SHA256"],
              "driver_sha256": file_pin(Path(__file__))["sha256"],
              "canonical_verifier_sha256": file_pin(repo / "tools/verify.py")["sha256"],
              "canonical_command": command, "canonical_started": False, "canonical_returncode": None,
              "prebuild_target_count": 1, "all_selected_modules_fresh": False,
              "preserved_foundation_count": 157, "preserved_unreplayed_count": 33,
              "preserved_unreplayed_modules": sorted(context["reused"]),
              "prior_unreplayed_object_resources": context["partial_intake"]["prior_object_resources"],
              "prior_foundation_object_resources": context["intake"]["prior_object_resources"],
              "prior_failed_costs_applied_to_new_objects": False,
              "ledger_before_sha256": digest(context["ledger_raw"]), "prebuild_ledger_modified": False,
              "intake_sha256": context["intake_pin"]["sha256"],
              "partial_retry_intake_sha256": context["partial_intake_pin"]["sha256"],
              "rows": [], "errors": [],
              "mathematical_acceptance_inferred": False, "replay_keys_written_by_driver": False}
    def persist():
        atomic_json(receipt_path, record)
    persist()
    try:
        monitor_handshake(context)
        preserved_unchanged(context)
        for entry in context["plan"]:
            require(not module_outputs(repo, entry["module"]),
                    "A target to prebuild already has unbound outputs")
        record["status"] = "prebuilding"
        persist()
        def save(rows, states):
            record["rows"] = rows
            record["module_states"] = states
            persist()
        def run_target(entry):
            module = entry["module"]
            row = dict(entry, status="running")
            record["active_target"] = row
            persist()
            def running(capture):
                row["capture"] = capture
                persist()
            capture = capture_command(["lake", "build", module], repo / "lean",
                                      log_directory, module, running, running)
            row["capture"] = capture
            row["command"], row["returncode"] = capture["command"], capture["returncode"]
            row["status"] = "prebuild-failed"
            if capture["returncode"] == 0 and capture["full_capture"] and not contains_sorry(
                    [Path(capture["stdout"]["path"]), Path(capture["stderr"]["path"])]):
                try:
                    row["output_files"] = require_complete_outputs(repo, module)
                    row["status"] = "built-unreplayed"
                except AssertionError as error:
                    row["output_validation_error"] = str(error)
            require(context["ledger_path"].read_bytes() == context["ledger_raw"],
                    "Prebuild changed the replay ledger")
            record["active_target"] = None
            print("[prebuild] " + module + ": " + row["status"] +
                  " (complete stdout/stderr retained)", flush=True)
            return row
        rows, states = run_schedule(context["plan"], context["reused"], run_target, save)
        preserved_unchanged(context)
        record["prebuild_finished_boot_seconds"] = time.clock_gettime(time.CLOCK_BOOTTIME)
        failed = [m for m, state in states.items() if state != "built-unreplayed"
                  and state != "preserved-unreplayed"]
        if failed:
            record.update(status="PREBUILD_FAILED_CANONICAL_NOT_RUN", phase="complete",
                          failed_or_blocked_modules=sorted(failed))
            persist()
            return 1
        all_outputs, outputs_by_module = {}, {}
        for module in sorted(context["selected"]):
            outputs_by_module[module] = require_complete_outputs(repo, module)
            all_outputs.update(outputs_by_module[module])
        record["precanonical_selected_output_files"] = all_outputs
        record["precanonical_ledger_sha256"] = digest(context["ledger_raw"])
        record.update(status="canonical-running", phase="canonical", canonical_started=True,
                      canonical_started_boot_seconds=time.clock_gettime(time.CLOCK_BOOTTIME))
        persist()
        def running_canonical(capture):
            record["canonical_capture"] = capture
            persist()
        capture = capture_command(command, repo, log_directory, "canonical",
                                  running_canonical, running_canonical)
        record["canonical_capture"] = capture
        record["canonical_returncode"] = capture["returncode"]
        if report_path.is_file() and not report_path.is_symlink():
            record["canonical_receipt_file"] = dict(path=str(report_path), **file_pin(report_path))
        preserved_unchanged(context, ledger_required=False)
        for path, pin in all_outputs.items():
            check_raw_file(repo / path, pin, (repo / "lean/.lake").resolve())
        for module in context["selected"]:
            require(module_outputs(repo, module) == outputs_by_module[module],
                    "Canonical changed selected output membership")
        before, after = json.loads(context["ledger_raw"]), load_json_file(context["ledger_path"])
        require(all(after.get(m) == k for m, k in before.items())
                and set(after) - set(before) <= context["selected"],
                "Canonical changed an unrelated existing replay key")
        record.update(status="CANONICAL_RETURNED_ZERO" if capture["returncode"] == 0 else
                      "CANONICAL_RETURNED_NONZERO", phase="complete",
                      ledger_after_sha256=file_pin(context["ledger_path"])["sha256"],
                      canonical_added_ledger_modules=sorted(set(after) - set(before)),
                      all_preserved_outputs_unchanged=True,
                      canonical_selected_outputs_unchanged=True)
        persist()
        return capture["returncode"] if capture["returncode"] >= 0 else 128 - capture["returncode"]
    except BaseException as error:
        if not record["canonical_started"]:
            record["prebuild_ledger_modified"] = (
                context["ledger_path"].read_bytes() != context["ledger_raw"])
        record["status"] = "DRIVER_FAILED"
        record["phase"] = "failed"
        record["errors"].append({"type": type(error).__name__, "message": str(error)})
        persist()
        raise


def main():
    require(len(sys.argv) == 1, "This fixed driver accepts no extra arguments")
    cfg, repo, root, temp, api = load_configuration()
    context = load_inputs(cfg, repo, root, temp, api)
    receipt = safe_runtime_path(temp / RECEIPT_NAME, temp, repo)
    logs = safe_runtime_path(temp / LOG_DIRECTORY, temp, repo)
    require(not receipt.exists() and not logs.exists(), "Refuse to overwrite a prior prebuild attempt")
    logs.mkdir()
    termination_started = False
    def stopped(signum, _frame):
        nonlocal termination_started
        if termination_started:
            return
        termination_started = True
        raise InterruptedError("Monitor termination signal " + str(signum))
    signal.signal(signal.SIGTERM, stopped)
    signal.signal(signal.SIGINT, stopped)
    return execute(context, receipt, logs)


if __name__ == "__main__":
    sys.exit(main())
