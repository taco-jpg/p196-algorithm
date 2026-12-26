#!/usr/bin/env python3
"""Capture one exact failed-target Lake build. This never accepts native proofs."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import stat
import subprocess
import sys
import time

SELF = Path(__file__).resolve()
CONTROL = SELF.parent
PLAN_NAME = "failed-build-diagnostic-plan.json"
PLAN_PIN = {"bytes":13477,"sha256":"8c1e4887b9b9936f3355daa913291090f3dec3de85cbaf627d598dcc54269b33","git_blob":"6574107b50e9bc47d5cb77ca24f4b16b0bee3b1d"}
GATE_PIN = {"bytes":26477,"sha256":"a95f2fd3292b414c44422cf83fdd090d47ca8ac6b021ee720bb47397152095b2","git_blob":"ced5ebd19608f7d88fca3786277ec43f341b9235"}
PHASE_PIN = {"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"}
PHASE = "diagnostic-build"
CAPTURE_LIMIT = 8 * 1024 * 1024
CHUNK = 65536


def require(value, message):
    if not value:
        raise ValueError(message)


def stable(s):
    return (s.st_dev, s.st_ino, s.st_mode, s.st_uid, s.st_gid,
            s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def read_file(path, keep=False, maximum=1024 * 1024 * 1024):
    path = Path(path)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and before.st_size <= maximum,
            "A selected input is not a bounded regular file")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    parts, count = [], 0
    try:
        require(stable(os.fstat(fd)) == stable(before), "Input changed during open")
        while True:
            block = os.read(fd, CHUNK)
            if not block:
                break
            count += len(block)
            require(count <= maximum, "Input exceeded its finite read bound")
            sha.update(block)
            git.update(block)
            if keep:
                parts.append(block)
        require(count == before.st_size and
                stable(os.fstat(fd)) == stable(before) == stable(path.lstat()),
                "Input changed during its complete read")
    finally:
        os.close(fd)
    return ({"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()},
            b"".join(parts) if keep else None)


def pinned(path, expected, maximum=2 * 1024 * 1024):
    actual, raw = read_file(path, True, maximum)
    require(actual == expected, "Exact input identity differs: " + Path(path).name)
    return raw


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    value = json.loads(raw, object_pairs_hook=pairs,
                       parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))
    require(type(value) is dict, "Expected one JSON object")
    return value


def write_new(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC |
                 os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(fd)
    finally:
        os.close(fd)


def real_directory(path):
    path = Path(path)
    require(path.is_absolute() and path.resolve(strict=True) == path,
            "Directory must be its exact absolute real path")
    require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
            "Directory is not regular")
    return path


def load_common(args, launching):
    root, evidence = real_directory(args.root), real_directory(args.evidence)
    require(not evidence.is_relative_to(root), "Evidence must be outside the candidate")
    require(CONTROL.resolve(strict=True) == CONTROL and not CONTROL.is_relative_to(root),
            "Control source must be outside the candidate")
    self_pin, _ = read_file(SELF)
    plan = parse(pinned(CONTROL / PLAN_NAME, PLAN_PIN))
    require(plan["schema"] == "p196.exact-failed-native-build-diagnostic.plan.v1",
            "Diagnostic plan schema differs")
    require(len(plan["targets"]) == 18 and len({x["module"] for x in plan["targets"]}) == 18,
            "The exact failure selection must contain 18 distinct targets")
    argv = ["lake", "build"] + [x["module"] for x in plan["targets"]]
    require(plan["command"]["argv"] == argv and plan["command"]["count"] == 1
            and plan["command"]["repeat"] is False
            and plan["command"]["phase_timeout_seconds"] == 18480,
            "Diagnostic command or phase budget differs")
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == plan["repository"]
            and os.environ.get("GITHUB_REF") == plan["branch"]
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "Actual provider/repository/branch/attempt differs")
    auth_sha = os.environ.get("P196_DIAGNOSTIC_AUTHORIZATION_SHA256", "")
    require(re.fullmatch(r"[0-9a-f]{64}", auth_sha) is not None,
            "Genuine Root diagnostic authorization remains unbound")
    auth_pin, auth_raw = read_file(CONTROL / "diagnostic-authorization.json", True, 65536)
    require(auth_pin["sha256"] == auth_sha, "Root authorization identity differs")
    auth = parse(auth_raw)
    require(auth.get("schema") == "p196.exact-failed-native-build-diagnostic.authorization.v1"
            and auth.get("status") == "ROOT_AUTHORIZED_SINGLE_DIAGNOSTIC"
            and auth.get("purpose") == "EXACT_FAILED18_DIAGNOSTIC_ONLY"
            and auth.get("executor") == "301" and auth.get("assembly_fence") == 15
            and auth.get("plan") == PLAN_PIN and auth.get("helper") == self_pin
            and auth.get("candidate") == plan["candidate"]
            and auth.get("branch") == plan["branch"]
            and auth.get("original_failure_run_id") == 51988809668
            and auth.get("single_run") is True and auth.get("attempt") == 1
            and auth.get("native_acceptance") is False
            and auth.get("full_verification") is False,
            "Root authorization does not bind this exact diagnostic-only source")
    for name in ("root_source_approval", "root_input_approval"):
        item = auth.get(name)
        require(type(item) is dict and set(item) == {"bytes", "sha256", "git_blob"}
                and type(item["bytes"]) is int and item["bytes"] > 0
                and re.fullmatch(r"[0-9a-f]{64}", item["sha256"]) is not None
                and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]) is not None,
                "Root authorization lacks its genuine external approval descriptor")
    if launching:
        now = datetime.datetime.now(datetime.timezone.utc)
        lower = datetime.datetime.fromisoformat(auth["not_before_utc"])
        upper = datetime.datetime.fromisoformat(auth["expires_at_utc"])
        require(lower.tzinfo is not None and upper.tzinfo is not None and
                lower <= now <= upper and (upper - lower).total_seconds() <= 7 * 3600,
                "Finite Root execution authorization is not currently valid")
    pinned(CONTROL / "final_full_gate.py", GATE_PIN)
    pinned(CONTROL / "run_phase.py", PHASE_PIN)
    require(not list(CONTROL.rglob("*.pyc")) and not list(CONTROL.rglob("__pycache__")),
            "Unexpected controller bytecode")
    sys.path.insert(0, str(CONTROL))
    spec = importlib.util.spec_from_file_location("diagnostic_original_final_gate",
                                                CONTROL / "final_full_gate.py")
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    require(os.environ.get("P196_FINAL_BINDING_SHA256") == plan["final_binding_sha256"],
            "Original full binding differs")
    return root, evidence, plan, argv, self_pin, auth_pin, gate


def source_state(root, evidence, plan, gate):
    binding_path = CONTROL / "final-binding.json"
    binding = gate.load_binding(binding_path)
    source = gate.assert_source(root, binding)
    runtime_key, runtime = gate.runtime_identity(evidence / "runtime/runtime-preparation.json")
    gate.check_environment(binding, runtime)
    before = gate.strict_json(evidence / "source-before.json")
    require(before["source"] == source and before["runtime"] == runtime_key
            and before["provider_context"] == gate.provider_context(),
            "Candidate source/runtime/provider changed after original preflight")
    selected = []
    for item in plan["targets"]:
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", item["module"]) is not None
                and item["path"] == "lean/" + item["module"].replace(".", "/") + ".lean",
                "Unsafe selected module path")
        path = root / item["path"]
        require(path.resolve(strict=True) == path and stat.S_IMODE(path.lstat().st_mode) == 0o644,
                "Selected source path or mode differs")
        actual, _ = read_file(path)
        require(actual["sha256"] == item["sha256"], "Selected original source bytes differ")
        selected.append({"module": item["module"], "path": item["path"],
                         "identity": actual, "mode": "100644"})
    return {"source": source, "runtime": runtime_key, "selected": selected,
            "provider": gate.provider_context()}


def selected_cache(root, targets):
    result = []
    base = root / "lean/.lake/build"
    for target in targets:
        rel = target["module"].replace(".", "/")
        names = ["lib/lean/" + rel + suffix for suffix in
                 (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")]
        names += ["ir/" + rel + suffix for suffix in (".c", ".c.hash")]
        for name in names:
            path = base / name
            if not path.exists() and not path.is_symlink():
                result.append({"path": "lean/.lake/build/" + name, "status": "absent"})
                continue
            require(path.resolve(strict=True) == path, "Selected cache artifact path is indirect")
            identity, _ = read_file(path)
            result.append({"path": "lean/.lake/build/" + name, "status": "observed",
                           "identity": identity, "mode": oct(stat.S_IMODE(path.lstat().st_mode))})
    return result


def run(args):
    root, evidence, plan, argv, self_pin, auth_pin, gate = load_common(args, True)
    phase = None
    phase_deadline = time.monotonic() + 1.0
    while True:
        try:
            phase = parse(read_file(evidence / (PHASE + ".json"), True, 65536)[1])
            if phase.get("pid") == os.getpid():
                break
        except (OSError, ValueError):
            phase = None
        require(time.monotonic() < phase_deadline,
                "Original phase did not publish this owned child identity")
        time.sleep(0.02)
    require(phase["status"] == "running" and phase["pid"] == os.getpid()
            and os.getsid(0) == os.getpid() and phase["argv_exact"] is True
            and phase["timeout_seconds"] == 18480
            and phase["phase"] == PHASE,
            "Diagnostic must be the owned direct child of the unchanged bounded phase runner")
    state = source_state(root, evidence, plan, gate)
    cache = parse(read_file(evidence / "strict-cache-continuation.json", True, 65536)[1])
    require(cache["status"] == "EXACT_ORIGINAL_CACHE_AND_RESUME_ACTION_CONFIRMED"
            and cache["original_native_run"] == 51988809668
            and cache["original_controller"] == plan["original_failure"]["controller"]
            and cache["restore_key"] == plan["restore"]["key"]
            and cache["cache_hit"] == "true"
            and cache["cache_matched_key"] == plan["restore"]["key"]
            and {k: cache["original_marker"][k] for k in ("bytes", "sha256")} == plan["restore"]["marker"]
            and cache["native_acceptance"] is False,
            "Exact newly saved cache was not admitted by the unchanged strict cache guard")
    lake = shutil.which("lake")
    require(lake is not None and Path(lake).is_absolute(), "Actual Lake executable is unavailable")
    start = {"schema": "p196.exact-failed-native-build-diagnostic.start.v1",
             "status": "READY_FOR_ONE_DIAGNOSTIC_COMMAND", "plan": PLAN_PIN,
             "helper": self_pin, "authorization": auth_pin, "state": state,
             "argv": argv, "cwd": str(root / "lean"), "lake_selector": lake,
             "selected_cache_before": selected_cache(root, plan["targets"]),
             "owned_session": os.getsid(0), "phase_direct_pid": os.getpid(),
             "native_acceptance": False, "full_verification": False,
             "p196_kernel_replay_requested": False, "endpoint_axiom_audit_requested": False}
    write_new(evidence / "diagnostic-command-start.json", start)
    streams, selector = {}, selectors.DefaultSelector()
    process, exit_seen, reason = None, None, None
    began = time.monotonic()
    capture = {"schema": "p196.exact-failed-native-build-diagnostic.capture.v1",
               "status": "INCOMPLETE", "native_acceptance": False,
               "full_verification": False, "actual_lake_returncode": None,
               "capture_limit_bytes": CAPTURE_LIMIT, "read_chunk_bytes": CHUNK,
               "argv": argv, "cwd": str(root / "lean")}
    result_code = 74
    try:
        for name in ("stdout", "stderr"):
            path = evidence / ("diagnostic-build." + name)
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                         os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
            streams[name] = {"fd": fd, "path": path, "bytes": 0, "sha": hashlib.sha256()}
        process = subprocess.Popen(argv, cwd=root / "lean", env=os.environ.copy(),
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=False, bufsize=0)
        capture["actual_lake_pid"] = process.pid
        for name in ("stdout", "stderr"):
            pipe = getattr(process, name)
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
        while selector.get_map() or process.poll() is None:
            if process.poll() is not None:
                exit_seen = exit_seen or time.monotonic()
                if selector.get_map() and time.monotonic() - exit_seen > 3:
                    reason = "OUTPUT_PIPE_HELD_AFTER_LAKE_EXIT"
                    break
            for key, _ in selector.select(0.1):
                block = os.read(key.fd, CHUNK)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                item = streams[key.data]
                offset = 0
                while offset < len(block):
                    count = os.write(item["fd"], block[offset:])
                    require(count > 0, "Output file write did not progress")
                    offset += count
                item["sha"].update(block)
                item["bytes"] += len(block)
                if sum(x["bytes"] for x in streams.values()) > CAPTURE_LIMIT:
                    reason = "FINITE_CAPTURE_LIMIT_EXCEEDED"
                    break
            if reason is not None:
                break
        if reason is None:
            actual = process.wait()
            capture["actual_lake_returncode"] = actual
            capture["status"] = "COMPLETE_STREAMS_CAPTURED"
            result_code = actual if actual >= 0 else 128 - actual
        else:
            capture["actual_lake_returncode"] = process.poll()
            capture["stop_reason"] = reason
            capture["cleanup_owner"] = "Unchanged run_phase.py final session cleanup after this direct child exits"
    except Exception as error:
        capture["stop_reason"] = "CAPTURE_EXCEPTION"
        capture["error"] = {"type": type(error).__name__,
                            "errno": getattr(error, "errno", None)}
        if process is not None:
            capture["actual_lake_returncode"] = process.poll()
    finally:
        selector.close()
        for name, item in streams.items():
            try:
                os.fsync(item["fd"])
            finally:
                os.close(item["fd"])
        capture["elapsed_seconds"] = round(time.monotonic() - began, 6)
        capture["streams"] = {name: {"path": item["path"].name, "bytes": item["bytes"],
                                    "sha256": item["sha"].hexdigest()}
                              for name, item in streams.items()}
        write_new(evidence / "diagnostic-capture.json", capture)
    return result_code


def finalize(args):
    root, evidence, plan, argv, self_pin, auth_pin, gate = load_common(args, False)
    result = {"schema": "p196.exact-failed-native-build-diagnostic.finalization.v1",
              "status": "INCOMPLETE", "plan": PLAN_PIN, "helper": self_pin,
              "authorization": auth_pin, "native_acceptance": False,
              "full_verification": False, "p196_kernel_replay_requested": False,
              "endpoint_axiom_audit_requested": False, "missing": [], "originals": {}}
    values = {}
    for name in ("diagnostic-command-start.json", "diagnostic-capture.json",
                 "diagnostic-build.json", "diagnostic-build.log",
                 "diagnostic-build.stdout", "diagnostic-build.stderr"):
        path = evidence / name
        if not path.exists() and not path.is_symlink():
            result["missing"].append(name)
            continue
        pin, raw = read_file(path, name.endswith(".json"), CAPTURE_LIMIT + CHUNK)
        result["originals"][name] = pin
        if name.endswith(".json"):
            values[name] = parse(raw)
    phase = values.get("diagnostic-build.json")
    capture = values.get("diagnostic-capture.json")
    result["actual_phase_status"] = None if phase is None else phase.get("status")
    result["actual_phase_returncode"] = None if phase is None else phase.get("returncode")
    result["actual_runner_exit_code"] = None if phase is None else phase.get("runner_exit_code")
    result["actual_lake_returncode"] = None if capture is None else capture.get("actual_lake_returncode")
    try:
        after = source_state(root, evidence, plan, gate)
        result["state_after"] = after
        result["selected_cache_after"] = selected_cache(root, plan["targets"])
        start = values["diagnostic-command-start.json"]
        require(start["state"] == after and start["helper"] == self_pin
                and start["authorization"] == auth_pin and start["plan"] == PLAN_PIN,
                "Source/runtime/authorization changed during diagnostics")
        require(not result["missing"] and capture["status"] == "COMPLETE_STREAMS_CAPTURED"
                and type(capture["actual_lake_returncode"]) is int
                and phase["status"] in ("passed", "failed")
                and phase["interruption_signal"] is None
                and phase["phase"] == PHASE and phase["timeout_seconds"] == 18480,
                "Diagnostic command or complete stream capture did not finish")
        expected_exit = capture["actual_lake_returncode"]
        expected_exit = expected_exit if expected_exit >= 0 else 128 - expected_exit
        require(phase["returncode"] == expected_exit and
                phase["runner_exit_code"] == expected_exit,
                "Actual Lake/capture/phase outcomes do not correspond")
        for name in ("stdout", "stderr"):
            pin = result["originals"]["diagnostic-build." + name]
            item = capture["streams"][name]
            require(pin["bytes"] == item["bytes"] and pin["sha256"] == item["sha256"],
                    "A complete raw stream changed after capture")
        require(sum(result["originals"]["diagnostic-build." + name]["bytes"]
                    for name in ("stdout", "stderr")) <= CAPTURE_LIMIT,
                "Complete capture exceeds the admitted output bound")
        result["status"] = "COMPLETE_COMMAND_DIAGNOSTIC_NATIVE_UNACCEPTED"
    except Exception as error:
        result["qualification"] = {"type": type(error).__name__, "message": str(error)}
    write_new(evidence / "diagnostic-finalization.json", result)
    return 0 if result["status"] == "COMPLETE_COMMAND_DIAGNOSTIC_NATIVE_UNACCEPTED" else 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("run", "finalize"))
    parser.add_argument("--root", required=True)
    parser.add_argument("--evidence", required=True)
    args = parser.parse_args()
    try:
        return run(args) if args.action == "run" else finalize(args)
    except Exception as error:
        print("Diagnostic control failed: " + type(error).__name__, file=sys.stderr)
        return 74


if __name__ == "__main__":
    raise SystemExit(main())
