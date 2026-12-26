#!/usr/bin/env python3
"""Compare exactly two isolated compiler resource observations; never accept native proofs."""
from __future__ import annotations

import argparse
import datetime
import ctypes
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import selectors
import signal
import shutil
import stat
import subprocess
import sys
import time

SELF = Path(__file__).resolve()
CONTROL = SELF.parent
PLAN_NAME = "shortboundary-resource-plan.json"
PLAN_PIN = {"bytes":11392,"sha256":"46742a625e5a4756a6e455ade104e89f4da67a3cd19b234e4e66e1ddc90cf0a7","git_blob":"f068f992ab984d96e330e42ddb8143b640af8f06"}
GATE_PIN = {"bytes":26477,"sha256":"a95f2fd3292b414c44422cf83fdd090d47ca8ac6b021ee720bb47397152095b2","git_blob":"ced5ebd19608f7d88fca3786277ec43f341b9235"}
PHASE_PIN = {"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"}
PHASE = "resource-probe"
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


STOP_SIGNAL = None


def check_stop():
    require(STOP_SIGNAL is None, "Probe was interrupted")


def interrupt(signum, _frame):
    global STOP_SIGNAL
    STOP_SIGNAL = signum


def load_common(args, launching):
    root, evidence = real_directory(args.root), real_directory(args.evidence)
    require(not evidence.is_relative_to(root), "Evidence must be outside the candidate")
    require(CONTROL.resolve(strict=True) == CONTROL and not CONTROL.is_relative_to(root),
            "Control source must be outside the candidate")
    self_pin, _ = read_file(SELF)
    plan = parse(pinned(CONTROL / PLAN_NAME, PLAN_PIN))
    require(plan["schema"] == "p196.shortboundary-resource-probe.plan.v1",
            "Diagnostic plan schema differs")
    require([x["name"] for x in plan["arms"]] == ["original", "single-worker"]
            and [x["additional_args"] for x in plan["arms"]] == [[], ["-j1"]]
            and plan["command"]["phase_timeout_seconds"] == 18480
            and plan["command"]["count"] == 2 and plan["command"]["retry"] is False,
            "The exact two-arm plan differs")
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
    require(auth.get("schema") == "p196.shortboundary-resource-probe.authorization.v1"
            and auth.get("status") == "ROOT_AUTHORIZED_SINGLE_RESOURCE_PROBE"
            and auth.get("purpose") == "SHORTBOUNDARY_TWO_ARM_RESOURCE_DIAGNOSIS_ONLY"
            and auth.get("executor") == "301" and auth.get("assembly_fence") == 15
            and auth.get("plan") == PLAN_PIN and auth.get("helper") == self_pin
            and auth.get("candidate") == plan["candidate"]
            and auth.get("branch") == plan["branch"]
            and auth.get("original_diagnostic_run_id") == 51997108897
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
    binding_pin, binding_raw = read_file(CONTROL / "final-binding.json", True, 32 * 1024 * 1024)
    require(binding_pin["sha256"] == plan["final_binding_sha256"], "Original binding bytes differ")
    binding_value = parse(binding_raw)
    for name, expected in binding_value["control_files"].items():
        relative = Path(name)
        require(not relative.is_absolute() and ".." not in relative.parts
                and relative.as_posix() == name, "Unsafe original control path")
        path = CONTROL / relative
        require(path.resolve(strict=True) == path, "Indirect original control source")
        observed, _ = read_file(path)
        require({k: observed[k] for k in ("bytes", "sha256")} == expected,
                "Original control source changed before import")
    sys.path.insert(0, str(CONTROL))
    spec = importlib.util.spec_from_file_location("diagnostic_original_final_gate",
                                                CONTROL / "final_full_gate.py")
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    require(os.environ.get("P196_FINAL_BINDING_SHA256") == plan["final_binding_sha256"],
            "Original full binding differs")
    return root, evidence, plan, self_pin, auth_pin, gate


def source_state(root, evidence, plan, gate):
    check_stop()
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
    for item in [plan["target"]]:
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", item["module"]) is not None
                and item["path"] == "lean/" + item["module"].replace(".", "/") + ".lean",
                "Unsafe selected module path")
        path = root / item["path"]
        require(path.resolve(strict=True) == path and stat.S_IMODE(path.lstat().st_mode) == 0o644,
                "Selected source path or mode differs")
        actual, _ = read_file(path)
        require(actual == item["identity"] and item["mode"] == "100644", "Selected original source bytes differ")
        selected.append({"module": item["module"], "path": item["path"],
                         "identity": actual, "mode": "100644"})
    wrapper = Path(runtime["lean"]["wrapper"]["path"])
    native = Path(runtime["lean"]["native"]["path"])
    for executable, record in ((wrapper, runtime["lean"]["wrapper"]),
                               (native, runtime["lean"]["native"])):
        require(executable.resolve(strict=True) == executable, "Indirect compiler selector")
        actual, _ = read_file(executable)
        require(actual["bytes"] == record["bytes"] and actual["sha256"] == record["sha256"]
                and oct(stat.S_IMODE(executable.lstat().st_mode)) == record["mode"],
                "Prepared compiler bytes or mode changed")
    return {"source": source, "runtime": runtime_key, "selected": selected,
            "provider": gate.provider_context(), "wrapper": str(wrapper), "native": str(native),
            "runtime_receipt": read_file(evidence / "runtime/runtime-preparation.json")[0]}


def open_exclusive(path):
    return os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL |
                   os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)


def write_all(fd, raw):
    offset = 0
    while offset < len(raw):
        count = os.write(fd, raw[offset:])
        require(count > 0, "Evidence write made no progress")
        offset += count


def json_line(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def cache_snapshot(root, evidence, label, bounds):
    check_stop()
    base = real_directory(root / "lean/.lake")
    ledger = base / "kernel-replay-ok.json"
    require(not ledger.exists() and not ledger.is_symlink(),
            "No accepted replay ledger may be used by this diagnostic")
    path = evidence / ("cache-" + label + ".jsonl")
    fd = open_exclusive(path)
    began = time.monotonic()
    entries, total, written = 1, 0, 0
    digest = hashlib.sha256()
    rows = [{"path": ".", "kind": "directory", "mode": oct(stat.S_IMODE(base.lstat().st_mode))}]
    pending = [base]
    try:
        raw = json_line(rows[0])
        write_all(fd, raw)
        written += len(raw)
        while pending:
            check_stop()
            require(time.monotonic() - began <= bounds["cache_scan_seconds"],
                    "Cache census exceeded its finite deadline")
            directory = pending.pop()
            require(directory.resolve(strict=True) == directory, "Indirect cache directory")
            before_directory = directory.lstat()
            require(stat.S_ISDIR(before_directory.st_mode), "Non-directory cache node")
            children = []
            with os.scandir(directory) as iterator:
                for entry in iterator:
                    check_stop()
                    require(time.monotonic() - began <= bounds["cache_scan_seconds"],
                            "Cache enumeration exceeded its finite deadline")
                    entries += 1
                    require(entries <= bounds["cache_entries"], "Cache entry bound exceeded")
                    child = directory / entry.name
                    info = child.lstat()
                    require(not stat.S_ISLNK(info.st_mode), "Indirect cache node")
                    relative = child.relative_to(base).as_posix()
                    if stat.S_ISDIR(info.st_mode):
                        children.append(child)
                        row = {"path": relative, "kind": "directory",
                               "mode": oct(stat.S_IMODE(info.st_mode))}
                    else:
                        require(stat.S_ISREG(info.st_mode), "Special cache node")
                        total += info.st_size
                        require(total <= bounds["cache_total_bytes"], "Cache byte bound exceeded")
                        identity, _ = read_file(child, False, bounds["cache_file_bytes"])
                        row = {"path": relative, "kind": "file", "identity": identity,
                               "mode": oct(stat.S_IMODE(info.st_mode))}
                    raw = json_line(row)
                    written += len(raw)
                    require(written <= bounds["cache_census_bytes"], "Cache census byte bound exceeded")
                    write_all(fd, raw)
                    rows.append(row)
            require(stable(directory.lstat()) == stable(before_directory),
                    "Cache directory changed during enumeration")
            pending.extend(sorted(children, reverse=True))
        for row in sorted(rows, key=lambda x: x["path"]):
            check_stop()
            require(time.monotonic() - began <= bounds["cache_scan_seconds"],
                    "Cache census deadline exceeded")
            digest.update(json_line(row))
    finally:
        os.fsync(fd)
        os.close(fd)
    return {"complete": True, "entries": entries, "content_bytes": total,
            "content_fingerprint_sha256": digest.hexdigest(),
            "inventory": {"path": path.name, "identity": read_file(
                path, False, bounds["cache_census_bytes"])[0]},
            "replay_ledger": "absent", "elapsed_seconds": round(time.monotonic() - began, 6)}


def same_cache(left, right):
    return all(left[k] == right[k] for k in
               ("complete", "entries", "content_bytes", "content_fingerprint_sha256", "replay_ledger"))


def child_environment(plan):
    require("LD_PRELOAD" not in os.environ, "Unbound loader override")
    environ = {key: os.environ[key] for key in
               plan["command"]["child_environment_allowlist"] if key in os.environ}
    require(environ.get("LEAN_NUM_THREADS") == "1"
            and environ.get("ELAN_TOOLCHAIN") == "leanprover/lean4:v4.19.0"
            and bool(environ.get("PATH")) and bool(environ.get("HOME")),
            "Required observed compiler environment differs")
    environ["LEAN_PATH"] = plan["command"]["lean_path"]
    require(all(type(v) is str and "\0" not in v and "\n" not in v and "\r" not in v
                for v in environ.values()), "Unsafe child environment")
    return environ


def setup_subreaper():
    require(sys.platform == "linux" and hasattr(os, "pidfd_open")
            and hasattr(signal, "pidfd_send_signal") and hasattr(os, "P_PIDFD"),
            "The required owned-process primitives are unavailable")
    libc = ctypes.CDLL(None, use_errno=True)
    require(libc.prctl(36, 1, 0, 0, 0) == 0, "Cannot become a child subreaper")
    observed = ctypes.c_int(0)
    require(libc.prctl(37, ctypes.byref(observed), 0, 0, 0) == 0 and observed.value == 1,
            "Subreaper observation differs")


def proc_read(path, maximum=65536):
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    try:
        raw = os.read(fd, maximum + 1)
        require(len(raw) <= maximum, "A proc observation exceeded its finite bound")
        return raw.decode("ascii", errors="strict")
    finally:
        os.close(fd)


def proc_identity(pid):
    try:
        fields = proc_read("/proc/" + str(pid) + "/stat").rsplit(") ", 1)[1].split()
        return {"pid": pid, "state": fields[0], "parent_pid": int(fields[1]),
                "process_group": int(fields[2]), "session": int(fields[3]),
                "starttime": int(fields[19])}
    except (FileNotFoundError, ProcessLookupError):
        return None


def fd_pid(fd):
    value = proc_read("/proc/self/fdinfo/" + str(fd))
    selected = [line.split(":", 1)[1].strip() for line in value.splitlines()
                if line.startswith("Pid:")]
    require(len(selected) == 1, "Kernel pidfd identity is unavailable")
    return int(selected[0])


def scan_owned(owned, bounds, details=False):
    result, count, seen = [], 0, set()
    deadline = time.monotonic() + bounds["proc_scan_seconds"]
    with os.scandir("/proc") as iterator:
        for entry in iterator:
            count += 1
            require(count <= bounds["proc_entries_per_scan"] and time.monotonic() <= deadline,
                    "Owned-session observation exceeded its finite scan bound")
            if not entry.name.isdigit():
                continue
            pid = int(entry.name)
            if pid == os.getpid():
                continue
            item = proc_identity(pid)
            if item is None or (item["session"] != os.getsid(0)
                                and item["parent_pid"] != os.getpid()):
                continue
            item["ownership_basis"] = ("owned-session" if item["session"] == os.getsid(0)
                                       else "direct-or-subreaper-adopted-child")
            key = (pid, item["starttime"])
            if key not in owned:
                require(len(owned) < bounds["owned_processes_per_arm"],
                        "Owned process identity bound exceeded")
                try:
                    fd = os.pidfd_open(pid, 0)
                except ProcessLookupError:
                    continue
                after = proc_identity(pid)
                if (after is None or after["starttime"] != item["starttime"]
                        or (after["session"] != os.getsid(0) and after["parent_pid"] != os.getpid())
                        or fd_pid(fd) != pid):
                    os.close(fd)
                    continue
                owned[key] = {"pid": pid, "starttime": item["starttime"], "fd": fd}
            if details:
                try:
                    status = proc_read("/proc/" + str(pid) + "/status", bounds["proc_file_bytes"])
                    limits = proc_read("/proc/" + str(pid) + "/limits", bounds["proc_file_bytes"])
                    after = proc_identity(pid)
                except (FileNotFoundError, ProcessLookupError):
                    continue
                if (after is None or after["starttime"] != item["starttime"]
                        or after["session"] != item["session"]):
                    continue
                fields = {}
                allowed = {"Name", "State", "Pid", "PPid", "Threads", "VmPeak", "VmSize",
                           "VmHWM", "VmRSS", "VmData", "VmStk", "VmExe", "VmLib", "VmPTE", "VmSwap"}
                for line in status.splitlines():
                    key_name, _, value = line.partition(":")
                    if key_name in allowed:
                        fields[key_name] = value.strip()
                item["status"] = fields
                item["limits"] = [line for line in limits.splitlines()
                                  if line.startswith(("Max cpu time", "Max stack size",
                                                      "Max address space", "Max processes"))]
            result.append(item)
            seen.add(key)
    # Already acquired pidfds remain owned even if a descendant changes session.
    for key, tracked in owned.items():
        if key in seen or fd_pid(tracked["fd"]) != tracked["pid"]:
            continue
        item = proc_identity(tracked["pid"])
        if item is not None and item["starttime"] == tracked["starttime"]:
            item["previously_owned_pidfd"] = True
            item["session_changed"] = item["session"] != os.getsid(0)
            result.append(item)
    return sorted(result, key=lambda x: (x["pid"], x["starttime"]))


def system_observation():
    result = {"cgroup": {}, "meminfo": {}}
    try:
        for line in proc_read("/proc/meminfo").splitlines():
            key, _, value = line.partition(":")
            if key in ("MemTotal", "MemAvailable", "SwapTotal", "SwapFree"):
                result["meminfo"][key] = value.strip()
    except OSError as error:
        result["meminfo"] = {"unavailable_errno": error.errno}
    for name in ("memory.current", "memory.peak", "memory.max", "memory.events",
                 "pids.current", "pids.max"):
        try:
            result["cgroup"][name] = {"path": "/sys/fs/cgroup/" + name,
                                      "raw": proc_read("/sys/fs/cgroup/" + name, 4096)}
        except OSError as error:
            result["cgroup"][name] = {"unavailable_errno": error.errno}
    result["scope"] = "Observed job cgroup mount and host memory; not proof of allocation cause."
    return result


def signal_owned(owned, signum, signalled):
    affected = []
    for item in list(owned.values()):
        token = (item["pid"], item["starttime"], signum)
        if token in signalled or fd_pid(item["fd"]) != item["pid"]:
            continue
        current = proc_identity(item["pid"])
        if current is None or current["starttime"] != item["starttime"] or current["state"] == "Z":
            continue
        try:
            signal.pidfd_send_signal(item["fd"], signum, None, 0)
            signalled.add(token)
            affected.append({"pid": item["pid"], "starttime": item["starttime"],
                             "signal": signum, "observed_session": current["session"]})
        except ProcessLookupError:
            pass
    return affected


def reap_owned(process, owned):
    if process is not None:
        process.poll()
    for item in list(owned.values()):
        if process is not None and item["pid"] == process.pid:
            continue
        try:
            os.waitid(os.P_PIDFD, item["fd"], os.WEXITED | os.WNOHANG)
        except (ChildProcessError, ProcessLookupError):
            pass


def cleanup_owned(process, owned, bounds):
    started = time.monotonic()
    signalled, signals = set(), []
    empty_scans = 0
    observed = []
    while time.monotonic() - started < bounds["cleanup_seconds"]:
        reap_owned(process, owned)
        observed = scan_owned(owned, bounds)
        live = [x for x in observed if x["state"] != "Z"]
        if not observed and (process is None or process.poll() is not None):
            empty_scans += 1
            if empty_scans >= 2:
                return {"complete": True, "signals": signals, "remaining": [],
                        "empty_scans": empty_scans, "elapsed_seconds": round(time.monotonic() - started, 6)}
        else:
            empty_scans = 0
        if live:
            signum = (signal.SIGKILL if STOP_SIGNAL is not None or
                      time.monotonic() - started >= bounds["cleanup_term_grace_seconds"]
                      else signal.SIGTERM)
            signals.extend(signal_owned(owned, signum, signalled))
        reap_owned(process, owned)
        time.sleep(0.05)
    reap_owned(process, owned)
    return {"complete": False, "signals": signals, "remaining": observed,
            "empty_scans": empty_scans, "elapsed_seconds": round(time.monotonic() - started, 6),
            "fallback_owner": "Unchanged original971 phase cleanup of its owned session."}


def output_inventory(directory, bounds):
    result, total = [], 0
    with os.scandir(directory) as iterator:
        for index, entry in enumerate(iterator):
            require(index < 3 and entry.name in
                    ("ShortBoundary.olean", "ShortBoundary.ilean", "ShortBoundary.c"),
                    "Unexpected isolated compiler output")
            path = directory / entry.name
            observed = path.lstat()
            require(stat.S_ISREG(observed.st_mode) and not path.is_symlink(),
                    "Compiler output is not a regular file")
            total += observed.st_size
            require(total <= bounds["output_total_bytes_per_arm"], "Isolated output byte bound exceeded")
            identity, _ = read_file(path, False, bounds["output_file_bytes"])
            result.append({"path": path.name, "identity": identity,
                           "mode": oct(stat.S_IMODE(observed.st_mode))})
    return sorted(result, key=lambda x: x["path"])


def run_arm(root, evidence, plan, arm, wrapper, environ):
    bounds = plan["bounds"]
    directory = evidence / ("arm-" + arm["name"])
    directory.mkdir(mode=0o700)
    output = directory / "outputs"
    output.mkdir(mode=0o700)
    require(real_directory(output) == output and not output.is_relative_to(root),
            "Compiler outputs must be external and newly isolated")
    argv = [wrapper, *arm["additional_args"], plan["command"]["source_arg"],
            "-R", "./././.", "-o", str(output / "ShortBoundary.olean"),
            "-i", str(output / "ShortBoundary.ilean"),
            "-c", str(output / "ShortBoundary.c"), "--json"]
    record = {"schema": "p196.shortboundary-resource-probe.arm.v1",
              "arm": arm["name"], "status": "INCOMPLETE", "argv": argv,
              "cwd": str(root / "lean"), "environment": environ,
              "actual_wrapper_pid": None, "actual_wrapper_returncode": None,
              "native_exit_inferred": False, "native_acceptance": False,
              "full_verification": False, "control_error": None, "stop_reason": None}
    write_new(directory / "command-start.json", record)
    streams, owned = {}, {}
    process = None
    selector = selectors.DefaultSelector()
    observations_fd = None
    samples = observation_bytes = 0
    observation_sha = hashlib.sha256()
    started = time.monotonic()
    last_sample, exit_seen = None, None
    reason = None
    cleanup = {"complete": False, "status": "not-started", "signals": []}
    outputs = None
    try:
        for name in ("stdout", "stderr"):
            path = directory / ("compiler." + name)
            streams[name] = {"fd": open_exclusive(path), "path": path,
                             "bytes": 0, "sha": hashlib.sha256()}
        observations_fd = open_exclusive(directory / "process-observations.jsonl")
        process = subprocess.Popen(argv, cwd=root / "lean", env=environ,
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, start_new_session=False, bufsize=0)
        record["actual_wrapper_pid"] = process.pid
        write_new(directory / "spawn.json",
                  {"pid": process.pid, "owned_session": os.getsid(0), "argv": argv,
                   "cwd": str(root / "lean"), "native_acceptance": False})
        for name in ("stdout", "stderr"):
            pipe = getattr(process, name)
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, name)
        while selector.get_map() or process.poll() is None:
            moment = time.monotonic()
            if STOP_SIGNAL is not None:
                reason = "INTERRUPTED"
                break
            if moment - started > bounds["arm_capture_deadline_seconds"]:
                reason = "WRAPPER_CAPTURE_DEADLINE"
                break
            if last_sample is None or moment - last_sample >= bounds["sample_interval_seconds"]:
                require(samples < bounds["samples_per_arm"], "Observation sample bound exceeded")
                sample = {"elapsed_seconds": round(moment - started, 6),
                          "owned": scan_owned(owned, bounds, True), "system": system_observation()}
                raw = json_line(sample)
                require(len(raw) <= bounds["observation_record_bytes"],
                        "One observation exceeded its finite record bound")
                require(observation_bytes + len(raw) <= bounds["observation_bytes_per_arm"],
                        "Observation byte bound exceeded")
                write_all(observations_fd, raw)
                observation_sha.update(raw)
                observation_bytes += len(raw)
                samples += 1
                last_sample = moment
                if samples % 10 == 0:
                    os.fsync(observations_fd)
                    for item in streams.values():
                        os.fsync(item["fd"])
            if process.poll() is not None:
                exit_seen = exit_seen or moment
                if selector.get_map() and moment - exit_seen > 3.0:
                    reason = "OUTPUT_PIPE_HELD_AFTER_WRAPPER_EXIT"
                    break
            for key, _ in selector.select(0.1):
                block = os.read(key.fd, CHUNK)
                if not block:
                    selector.unregister(key.fileobj)
                    continue
                item = streams[key.data]
                write_all(item["fd"], block)
                item["sha"].update(block)
                item["bytes"] += len(block)
                if sum(x["bytes"] for x in streams.values()) > CAPTURE_LIMIT:
                    reason = "FINITE_CAPTURE_LIMIT_EXCEEDED"
                    break
            if reason is not None:
                break
        record["actual_wrapper_returncode"] = process.poll()
    except Exception as error:
        record["control_error"] = {"type": type(error).__name__,
                                   "message": str(error), "errno": getattr(error, "errno", None)}
        reason = "CONTROL_OR_CAPTURE_EXCEPTION"
    finally:
        try:
            cleanup = cleanup_owned(process, owned, bounds)
            if cleanup["signals"]:
                reason = reason or "DESCENDANTS_REQUIRED_TERMINATION"
            if process is not None:
                record["actual_wrapper_returncode"] = process.poll()
            drain_deadline = time.monotonic() + 1.0
            while (selector.get_map() and time.monotonic() < drain_deadline
                   and sum(x["bytes"] for x in streams.values()) <= CAPTURE_LIMIT):
                for key, _ in selector.select(0.05):
                    block = os.read(key.fd, CHUNK)
                    if not block:
                        selector.unregister(key.fileobj)
                        continue
                    item = streams[key.data]
                    write_all(item["fd"], block)
                    item["sha"].update(block)
                    item["bytes"] += len(block)
                    if sum(x["bytes"] for x in streams.values()) > CAPTURE_LIMIT:
                        reason = reason or "FINITE_CAPTURE_LIMIT_EXCEEDED"
                        break
                if sum(x["bytes"] for x in streams.values()) > CAPTURE_LIMIT:
                    break
            if selector.get_map():
                reason = reason or "STREAM_EOF_NOT_OBSERVED"
        except Exception as error:
            cleanup = {"complete": False, "error_type": type(error).__name__,
                       "errno": getattr(error, "errno", None),
                       "fallback_owner": "Unchanged original971 phase session cleanup"}
            reason = reason or "OWNED_CLEANUP_EXCEPTION"
        selector.close()
        for item in streams.values():
            try:
                os.fsync(item["fd"])
            finally:
                os.close(item["fd"])
        if observations_fd is not None:
            try:
                os.fsync(observations_fd)
            finally:
                os.close(observations_fd)
        for item in owned.values():
            os.close(item["fd"])
        if process is not None:
            for name in ("stdout", "stderr"):
                pipe = getattr(process, name)
                if pipe is not None:
                    pipe.close()
        try:
            outputs = output_inventory(output, bounds)
        except Exception as error:
            reason = reason or "ISOLATED_OUTPUT_INVENTORY_FAILED"
            record["output_inventory_error"] = {"type": type(error).__name__, "message": str(error)}
        record.update(elapsed_seconds=round(time.monotonic() - started, 6),
                      interruption_signal=STOP_SIGNAL, stop_reason=reason, cleanup=cleanup, outputs=outputs,
                      streams={name: {"path": item["path"].name, "bytes": item["bytes"],
                                      "sha256": item["sha"].hexdigest()}
                               for name, item in streams.items()},
                      observations={"path": "process-observations.jsonl", "samples": samples,
                                    "bytes": observation_bytes, "sha256": observation_sha.hexdigest()})
        if (reason is None and cleanup["complete"]
                and type(record["actual_wrapper_returncode"]) is int
                and len(record["streams"]) == 2 and outputs is not None):
            record["status"] = "COMPLETE_COMMAND_DIAGNOSTIC_NATIVE_UNACCEPTED"
        write_new(directory / "capture.json", record)
    return record


def verify_owned_phase(evidence):
    deadline = time.monotonic() + 1.0
    while True:
        try:
            phase = parse(read_file(evidence / (PHASE + ".json"), True, 65536)[1])
            if phase.get("pid") == os.getpid():
                break
        except (OSError, ValueError):
            phase = None
        require(time.monotonic() < deadline, "Original971 did not publish this owned child")
        time.sleep(0.02)
    require(phase["status"] == "running" and phase["pid"] == os.getpid()
            and os.getsid(0) == os.getpid() and phase["argv_exact"] is True
            and phase["timeout_seconds"] == 18480 and phase["phase"] == PHASE,
            "Probe must be the direct owned child of the unchanged original971 runner")


def run(args):
    previous = {signum: signal.getsignal(signum) for signum in (signal.SIGTERM, signal.SIGINT)}
    for signum in previous:
        signal.signal(signum, interrupt)
    root, evidence, plan, self_pin, auth_pin, gate = load_common(args, True)
    verify_owned_phase(evidence)
    setup_subreaper()
    state = source_state(root, evidence, plan, gate)
    cache_receipt = parse(read_file(evidence / "strict-cache-continuation.json", True, 65536)[1])
    require(cache_receipt["status"] == "EXACT_ORIGINAL_CACHE_AND_RESUME_ACTION_CONFIRMED"
            and cache_receipt["original_native_run"] == plan["restore"]["original_run_id"]
            and cache_receipt["original_controller"] == plan["restore"]["original_controller"]
            and cache_receipt["restore_key"] == plan["restore"]["key"]
            and cache_receipt["cache_hit"] == "true"
            and cache_receipt["cache_matched_key"] == plan["restore"]["key"]
            and {k: cache_receipt["original_marker"][k] for k in ("bytes", "sha256")}
                == plan["restore"]["marker"] and cache_receipt["native_acceptance"] is False,
            "The exact sealed dependency cache was not admitted")
    environ = child_environment(plan)
    initial_cache = cache_snapshot(root, evidence, "before", plan["bounds"])
    write_new(evidence / "probe-start.json",
              {"schema": "p196.shortboundary-resource-probe.start.v1", "plan": PLAN_PIN,
               "helper": self_pin, "authorization": auth_pin, "state": state, "cache": initial_cache,
               "environment": environ, "owned_session": os.getsid(0), "arms": plan["arms"],
               "native_acceptance": False, "full_verification": False})
    result = {"schema": "p196.shortboundary-resource-probe.result.v1",
              "status": "INCOMPLETE", "plan": PLAN_PIN, "helper": self_pin,
              "authorization": auth_pin, "arms": [], "source_cache_checks": [],
              "native_acceptance": False, "full_verification": False,
              "actual_compiler_outcomes": [], "control_error": None}
    return_code = 74
    try:
        for arm in plan["arms"]:
            check_stop()
            require(source_state(root, evidence, plan, gate) == state,
                    "Source/runtime changed before the next arm")
            require(read_file(SELF)[0] == self_pin and read_file(CONTROL / PLAN_NAME)[0] == PLAN_PIN
                    and read_file(CONTROL / "diagnostic-authorization.json")[0] == auth_pin,
                    "Probe control source changed")
            capture = run_arm(root, evidence, plan, arm, state["wrapper"], environ)
            result["arms"].append({"name": arm["name"], "capture":
                                    read_file(evidence / ("arm-" + arm["name"]) / "capture.json")[0],
                                    "status": capture["status"]})
            result["actual_compiler_outcomes"].append(
                {"arm": arm["name"], "actual_wrapper_returncode": capture["actual_wrapper_returncode"]})
            check_stop()
            after_state = source_state(root, evidence, plan, gate)
            after_cache = cache_snapshot(root, evidence, "after-" + arm["name"], plan["bounds"])
            check = {"arm": arm["name"], "source_runtime_equal": after_state == state,
                     "cache_equal": same_cache(initial_cache, after_cache),
                     "cache": after_cache, "state": after_state}
            result["source_cache_checks"].append(check)
            write_new(evidence / ("guard-after-" + arm["name"] + ".json"), check)
            require(check["source_runtime_equal"] and check["cache_equal"],
                    "Probe changed protected source/runtime/cache")
            require(capture["status"] == "COMPLETE_COMMAND_DIAGNOSTIC_NATIVE_UNACCEPTED",
                    "A bounded capture or owned cleanup did not complete")
        require(read_file(SELF)[0] == self_pin and read_file(CONTROL / PLAN_NAME)[0] == PLAN_PIN
                and read_file(CONTROL / "diagnostic-authorization.json")[0] == auth_pin,
                "Probe controls changed before completion")
        result["status"] = "COMPLETE_TWO_ARM_DIAGNOSTIC_NATIVE_UNACCEPTED"
        return_code = 0 if all(x["actual_wrapper_returncode"] == 0
                               for x in result["actual_compiler_outcomes"]) else 1
    except Exception as error:
        result["control_error"] = {"type": type(error).__name__, "message": str(error),
                                   "errno": getattr(error, "errno", None)}
    finally:
        result["interruption_signal"] = STOP_SIGNAL
        result["coordinator_exit_code"] = return_code
        result["coordinator_exit_semantics"] = "0 both commands returned0; 1 complete diagnosis with a nonzero command; 74 incomplete control/custody. None is native acceptance."
        write_new(evidence / "probe-result.json", result)
        for signum, old in previous.items():
            signal.signal(signum, old)
    return return_code


def finalize(args):
    root, evidence, plan, self_pin, auth_pin, gate = load_common(args, False)
    result = {"schema": "p196.shortboundary-resource-probe.finalization.v1",
              "status": "INCOMPLETE", "plan": PLAN_PIN, "helper": self_pin,
              "authorization": auth_pin, "originals": {}, "missing": [],
              "native_acceptance": False, "full_verification": False,
              "cache_saved": False, "canonical_output_installation": False}
    names = ["probe-start.json", "probe-result.json", "resource-probe.json",
             "resource-probe.log", "cache-before.jsonl"]
    for arm in plan["arms"]:
        base = "arm-" + arm["name"] + "/"
        names.extend([base + "command-start.json", base + "spawn.json", base + "capture.json",
                      base + "compiler.stdout", base + "compiler.stderr",
                      base + "process-observations.jsonl", "cache-after-" + arm["name"] + ".jsonl",
                      "guard-after-" + arm["name"] + ".json"])
    values = {}
    for name in names:
        path = evidence / name
        if not path.exists() and not path.is_symlink():
            result["missing"].append(name)
            continue
        identity, raw = read_file(path, name.endswith(".json"), 16 * 1024 * 1024 + CHUNK)
        result["originals"][name] = identity
        if name.endswith(".json"):
            values[name] = parse(raw)
    try:
        require(not result["missing"], "The probe has explicitly missing original members")
        start, summary, phase = (values[name] for name in
                                  ("probe-start.json", "probe-result.json", "resource-probe.json"))
        state = source_state(root, evidence, plan, gate)
        cache = cache_snapshot(root, evidence, "final", plan["bounds"])
        result["state_after"], result["cache_after"] = state, cache
        require(start["state"] == state and same_cache(start["cache"], cache),
                "Final source/runtime/cache differs")
        require(start["helper"] == self_pin and start["plan"] == PLAN_PIN
                and start["authorization"] == auth_pin
                and summary["helper"] == self_pin and summary["plan"] == PLAN_PIN
                and summary["authorization"] == auth_pin
                and summary["status"] == "COMPLETE_TWO_ARM_DIAGNOSTIC_NATIVE_UNACCEPTED"
                and len(summary["arms"]) == 2 and len(summary["source_cache_checks"]) == 2,
                "The complete two-arm source/custody result is unavailable")
        require(phase["phase"] == PHASE and phase["timeout_seconds"] == 18480
                and phase["status"] in ("passed", "failed")
                and phase["interruption_signal"] is None
                and phase["returncode"] == summary["coordinator_exit_code"]
                and phase["runner_exit_code"] == summary["coordinator_exit_code"]
                and summary["coordinator_exit_code"] in (0, 1),
                "Actual coordinator/phase results do not correspond")
        outcomes = []
        for index, arm in enumerate(plan["arms"]):
            base = "arm-" + arm["name"] + "/"
            capture = values[base + "capture.json"]
            command = values[base + "command-start.json"]
            require(summary["arms"][index]["name"] == arm["name"]
                    and summary["arms"][index]["capture"] == result["originals"][base + "capture.json"],
                    "Arm order or original capture identity differs")
            require(capture["status"] == "COMPLETE_COMMAND_DIAGNOSTIC_NATIVE_UNACCEPTED"
                    and capture["cleanup"]["complete"] is True
                    and capture["cleanup"]["empty_scans"] >= 2
                    and not capture["cleanup"]["signals"]
                    and capture["interruption_signal"] is None
                    and type(capture["actual_wrapper_returncode"]) is int,
                    "An arm lacks a complete diagnostic outcome")
            output = evidence / ("arm-" + arm["name"]) / "outputs"
            expected_argv = [state["wrapper"], *arm["additional_args"], plan["command"]["source_arg"],
                             "-R", "./././.", "-o", str(output / "ShortBoundary.olean"),
                             "-i", str(output / "ShortBoundary.ilean"),
                             "-c", str(output / "ShortBoundary.c"), "--json"]
            require(capture["argv"] == command["argv"] == expected_argv
                    and capture["environment"] == command["environment"] == start["environment"]
                    and capture["cwd"] == command["cwd"] == str(root / "lean"),
                    "Actual command or common environment differs")
            for stream in ("stdout", "stderr"):
                actual, recorded = (result["originals"][base + "compiler." + stream],
                                    capture["streams"][stream])
                require(actual["bytes"] == recorded["bytes"] and actual["sha256"] == recorded["sha256"],
                        "A retained raw compiler stream changed")
            actual = result["originals"][base + "process-observations.jsonl"]
            require(actual["bytes"] == capture["observations"]["bytes"]
                    and actual["sha256"] == capture["observations"]["sha256"]
                    and 0 < capture["observations"]["samples"] <= plan["bounds"]["samples_per_arm"],
                    "Retained process observations changed")
            observed_outputs = output_inventory(output, plan["bounds"])
            require(observed_outputs == capture["outputs"], "Isolated compiler outputs changed")
            if capture["actual_wrapper_returncode"] == 0:
                require(len(observed_outputs) == 3, "Successful invocation did not retain all three outputs")
            result["originals"][base + "outputs"] = observed_outputs
            guard = values["guard-after-" + arm["name"] + ".json"]
            require(guard == summary["source_cache_checks"][index]
                    and guard["state"] == state and guard["source_runtime_equal"]
                    and guard["cache_equal"] and same_cache(start["cache"], guard["cache"]),
                    "An intermediate source/cache guard differs")
            outcomes.append({"arm": arm["name"],
                             "actual_wrapper_returncode": capture["actual_wrapper_returncode"]})
        require(summary["actual_compiler_outcomes"] == outcomes
                and summary["coordinator_exit_code"] == (0 if all(
                    x["actual_wrapper_returncode"] == 0 for x in outcomes) else 1),
                "Actual compiler outcome aggregation differs")
        result["actual_compiler_outcomes"] = outcomes
        result["actual_phase_status"] = phase["status"]
        result["actual_runner_exit_code"] = phase["runner_exit_code"]
        result["status"] = "COMPLETE_REPRESENTATIVE_DIAGNOSIS_NATIVE_UNACCEPTED"
        result["scope"] = "Exactly two isolated invocations; no Lake build, replay, axiom audit, global resource remedy or native acceptance."
    except Exception as error:
        result["qualification"] = {"type": type(error).__name__, "message": str(error),
                                    "errno": getattr(error, "errno", None)}
    try:
        require(read_file(SELF)[0] == self_pin and read_file(CONTROL / PLAN_NAME)[0] == PLAN_PIN
                and read_file(CONTROL / "diagnostic-authorization.json")[0] == auth_pin,
                "Probe controls changed during finalization")
    except Exception as error:
        result["status"] = "INCOMPLETE"
        result["source_recheck_error"] = {"type": type(error).__name__, "message": str(error)}
    write_new(evidence / "probe-finalization.json", result)
    return 0 if result["status"] == "COMPLETE_REPRESENTATIVE_DIAGNOSIS_NATIVE_UNACCEPTED" else 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("run", "finalize"))
    parser.add_argument("--root", required=True)
    parser.add_argument("--evidence", required=True)
    args = parser.parse_args()
    try:
        return run(args) if args.action == "run" else finalize(args)
    except Exception as error:
        print("Resource probe control failed: " + type(error).__name__, file=sys.stderr)
        return 74


if __name__ == "__main__":
    raise SystemExit(main())
