#!/usr/bin/env python3
"""Capture complete fixed31 prebuild output, then run the unchanged verifier.

This driver never writes the replay ledger or infers mathematical acceptance.
Its only compiler targets are the reviewed two repairs and five blocked
modules. The separate continuous monitor covers this process and every child.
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

REPAIR_MAP_BLOB = "2d7bb992b57627e3e3783b596d45124aedf70393"
REPAIR_MAP_SHA256 = "aaa777397b90d8d321dc49f4847fdd5135142ddfe186e45d8f9d02c9fd8f9c7e"
REPAIR_MAP_BYTES = 8303
ORIGINAL_MONITOR_SHA256 = "69cf9bc589657b925b7bc67b4f7c07aef7c128bf857cbda365f6f69638018f04"
WORKERS = {"LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1",
           "KERNEL_REPLAY_BATCH_SIZE": "1", "KERNEL_REPLAY_CHUNK_SIZE": "1"}
MEMORY_BYTES = 6442450944
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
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


def unreplayed_modules(repair):
    cohorts = repair["unchanged_successful_objects"]
    require(isinstance(cohorts, dict), "The two preserved-object cohorts must be explicit")
    prior, additional = cohorts["prior_fourteen"], cohorts["additional_ten"]
    require(isinstance(prior, list) and isinstance(additional, list)
            and all(isinstance(m, str) and MODULE.fullmatch(m) for m in prior + additional),
            "Invalid preserved-object cohort")
    require(len(prior) == len(set(prior)) == 14
            and len(additional) == len(set(additional)) == 10
            and not set(prior) & set(additional),
            "The prior fourteen and additional ten-object cohorts must be disjoint")
    require(cohorts["total"] == 24 and cohorts["accepted_foundations"] == 112
            and cohorts["full_preserved_objects"] == 136,
            "The preserved24/foundation112 scope differs")
    return set(prior) | set(additional)


def load_inputs(cfg, repo, root, temp, api):
    selected = {api["module_name"](p) for p in cfg["source_files"]}
    repair_pin = cfg["repair_map"]
    require(repair_pin == {"path": str(root / "REPAIR2_MAP.json"),
            "git_blob": REPAIR_MAP_BLOB, "sha256": REPAIR_MAP_SHA256,
            "bytes": REPAIR_MAP_BYTES}, "Root's single repair map differs")
    repair_raw = check_raw_file(repo / repair_pin["path"], repair_pin)
    repair = json.loads(repair_raw)
    require(repair["schema"] == "p196-frozen31-third-proof-repair-map-v1"
            and repair["frozen_selected_modules"] == 31
            and repair["frozen_groups"] == 21 and repair["frozen_endpoints"] == 63,
            "Repair-map scope differs")
    revisions = {r["module"]: r for r in repair["revisions"]}
    require(len(revisions) == len(repair["revisions"]) == 2, "Repair-map duplicate or count differs")
    reused = unreplayed_modules(repair)
    require(reused <= selected and not reused & set(revisions),
            "Twenty-four genuine unreplayed modules differ")
    for module, revision in revisions.items():
        require(module in selected and cfg["source_files"][revision["path"]] == revision["replacement"],
                "Current repaired source differs from the single reviewed map")
    bound_path = safe_runtime_path(temp / "w20-downstream-cache-binding.json", temp, repo)
    intake_path = safe_runtime_path(temp / "w20-partial31-intake.json", temp, repo)
    bound, intake = load_json_file(bound_path), load_json_file(intake_path)
    require(bound["source_commit"] == intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"],
            "Current intake source/configuration differs")
    require(intake["schema"] == "p196-fixed31-twentyfour-unreplayed-intake-receipt-v1"
            and intake["status"] == "UNACCEPTED_TWENTYFOUR_OBJECTS_RESTORED"
            and intake["original_source_commit"] == repair["frozen_original_source"]
            and intake["original_canonical_status"] == "not-invoked"
            and intake["acceptance_inferred"] is False
            and intake["all_foundation_outputs_unchanged"] is True,
            "Twenty-four-object intake contract differs")
    require(file_pin(intake_path)["sha256"] == bound["partial_retry_intake_sha256"],
            "Cache binding does not authenticate the actual selective intake")
    require(set(bound["modules"]) == selected
            and set(bound["authenticated_foundation_objects"]) ==
                set(cfg["expected_existing112_sha256"])
            and len(bound["authenticated_foundation_objects"]) == 112,
            "Foundation or selected scope differs")
    require(set(intake["objects"]) == reused
            and intake["objects"] == bound["unreplayed_reused_objects"]
            and intake["prior_object_resources"] == bound["prior_unreplayed_object_resources"],
            "Genuine twenty-four objects or their original costs differ")
    require(set(intake["prior_object_resources"]) == reused and len(intake["output_files"]) == 168,
            "Twenty-four-object files/resources are incomplete")
    for module, obj in intake["objects"].items():
        cost = intake["prior_object_resources"][module]
        seconds = cost["known_same_object_compile_replay_seconds"]
        require(cost["actual_object_key"] == obj["actual_object_key"]
                and isinstance(seconds, (int, float)) and not isinstance(seconds, bool)
                and math.isfinite(seconds) and 0 <= seconds < 1200,
                "Original successful-object cost is not bound to its actual object")
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger_raw = ledger_path.read_bytes()
    require(not ledger_path.is_symlink() and len(json.loads(ledger_raw)) == 6560
            and digest(ledger_raw) == intake["ledger_before_sha256"] ==
                intake["ledger_after_sha256"] == bound["prebuild_ledger_sha256"]
            and intake["ledger_entries"] == 6560, "Actual saved ledger differs")
    require(not selected & set(json.loads(ledger_raw)), "A selected first-replay key already exists")
    preserved = {str(Path("lean") / p): pin for p, pin in bound["foundation_output_files"].items()}
    for p, pin in intake["output_files"].items():
        require(p.startswith("lean/.lake/") or p.startswith(".lake/"),
                "Selective output path escaped the cache")
        path = p if p.startswith("lean/") else str(Path("lean") / p)
        require(path not in preserved, "Selective output overlaps a foundation")
        preserved[path] = pin
    require(len(preserved) == 952, "112 plus twenty-four complete output files differ")
    for path in preserved:
        require(".." not in Path(path).parts and path.startswith("lean/.lake/"),
                "Unsafe preserved output path")
    source_hashes = dict(bound["preserved_files_sha256"])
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
    ordered, plan = prebuild_plan(cfg["topological_layers"], selected, reused,
                                 set(revisions), dependencies)
    return {"cfg": cfg, "repo": repo, "root": root, "temp": temp, "api": api,
            "selected": selected, "reused": reused, "repaired": set(revisions),
            "repair_map": repair, "repair_pin": repair_pin, "bound": bound, "intake": intake,
            "bound_pin": file_pin(bound_path), "intake_pin": file_pin(intake_path),
            "ledger_raw": ledger_raw, "ledger_path": ledger_path, "preserved": preserved,
            "source_hashes": source_hashes, "dependencies": dependencies,
            "ordered": ordered, "plan": plan}


def prebuild_plan(layers, selected, reused, repaired, dependencies):
    require(isinstance(layers, list) and all(isinstance(x, list) and x for x in layers),
            "Invalid topological layers")
    ordered = [m for layer in layers for m in layer]
    require(len(ordered) == len(set(ordered)) == 31 and set(ordered) == selected,
            "Topological plan must name exactly the selected31")
    level = {m: i for i, layer in enumerate(layers) for m in layer}
    for module in ordered:
        require(MODULE.fullmatch(module), "Invalid module name")
        for dep in set(dependencies[module]) & selected:
            require(level[dep] < level[module], "Selected import violates the pinned layer order")
        if module in reused:
            require((set(dependencies[module]) & selected) <= reused,
                    "A saved successful object depends on a changed or blocked object")
    todo = [m for m in ordered if m not in reused]
    require(len(todo) == 7 and len(repaired) == 2 and repaired <= set(todo)
            and len(set(todo) - repaired) == 5, "Exact2 plus5 prebuild scope differs")
    return ordered, [{"module": m, "layer": level[m],
                      "reason": "reviewed-source-repair" if m in repaired else "previously-blocked",
                      "selected_dependencies": sorted(set(dependencies[m]) & selected)}
                     for m in todo]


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
                           ("w20-partial31-intake.json", context["intake_pin"])):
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
    record = {"schema": "p196-fixed31-prebuild-then-canonical-v1", "status": "preparing",
              "phase": "prebuild", "source_commit": os.environ["GITHUB_SHA"],
              "inputs_sha256": os.environ["INPUTS_SHA256"],
              "driver_sha256": file_pin(Path(__file__))["sha256"],
              "canonical_verifier_sha256": file_pin(repo / "tools/verify.py")["sha256"],
              "canonical_command": command, "canonical_started": False, "canonical_returncode": None,
              "repair_map": context["repair_pin"], "prebuild_target_count": 7,
              "preserved_foundation_count": 112, "preserved_unreplayed_count": 24,
              "preserved_unreplayed_modules": sorted(context["reused"]),
              "prior_unreplayed_object_resources": context["intake"]["prior_object_resources"],
              "old_failed_source_diagnostic_history": {
                  r["module"]: {"original_source": r["original"], "history": r["diagnostic"]}
                  for r in context["repair_map"]["revisions"]},
              "prior_failed_costs_applied_to_new_objects": False,
              "ledger_before_sha256": digest(context["ledger_raw"]), "prebuild_ledger_modified": False,
              "intake_sha256": context["intake_pin"]["sha256"], "rows": [], "errors": [],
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
    def stopped(signum, _frame):
        raise InterruptedError("Monitor termination signal " + str(signum))
    signal.signal(signal.SIGTERM, stopped)
    signal.signal(signal.SIGINT, stopped)
    return execute(context, receipt, logs)


if __name__ == "__main__":
    sys.exit(main())
