#!/usr/bin/env python3
"""Run only fixed synthetic migration fixtures and retain complete diagnostics."""
from pathlib import Path
import ast
import ctypes
import hashlib
import json
import os
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback

ROOT = Path(__file__).resolve().parent
MANIFEST_PATH = ROOT / "normalized60_repair_manifest.json"
MANIFEST_RAW = MANIFEST_PATH.read_bytes()
MANIFEST = json.loads(MANIFEST_RAW)
REPORT = Path(sys.argv[1]).resolve()
RUNNER_TEMP = Path(os.environ["RUNNER_TEMP"]).resolve()
if not REPORT.is_relative_to(RUNNER_TEMP) or REPORT.is_relative_to(ROOT):
    raise ValueError("External RUNNER_TEMP evidence is required")
REPORT.mkdir(mode=0o700, parents=False, exist_ok=False)
STARTED = time.monotonic()
PARENT_PID = os.getpid()
if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:
    raise OSError(ctypes.get_errno(), "Cannot enable owned descendant reaping")
LOG_CAP = 16 * 1024 * 1024
DISK_CAP = 4 * 1024**3

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def write(name, value):
    with (REPORT / name).open("xb") as stream:
        stream.write(encoded(value))
        stream.flush()
        os.fsync(stream.fileno())

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

CONTROL_BEFORE = {"runner": pin(Path(__file__).read_bytes()), "manifest": pin(MANIFEST_RAW)}

def owned_children():
    rows = {}
    for item in Path("/proc").iterdir():
        if not item.name.isdecimal():
            continue
        try:
            text = (item / "stat").read_text("ascii")
            fields = text[text.rfind(")") + 2:].split()
            rows[int(item.name)] = {"ppid": int(fields[1]), "state": fields[0], "start": fields[19]}
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    owned, parents = set(), {PARENT_PID}
    while True:
        added = {pid for pid, row in rows.items() if row["ppid"] in parents and pid not in owned}
        if not added:
            break
        owned.update(added)
        parents.update(added)
    return {pid: rows[pid] for pid in owned}

def cleanup_owned():
    killed = []
    deadline = time.monotonic() + 5
    while True:
        for pid, row in owned_children().items():
            if row["state"] == "Z":
                continue
            try:
                fd = os.pidfd_open(pid)
                try:
                    observed = owned_children().get(pid)
                    if observed is not None and observed["start"] == row["start"]:
                        signal.pidfd_send_signal(fd, signal.SIGKILL)
                        killed.append({"pid": pid, "start": row["start"]})
                finally:
                    os.close(fd)
            except ProcessLookupError:
                pass
        while True:
            try:
                pid, _status = os.waitpid(-1, os.WNOHANG)
                if pid == 0:
                    break
            except ChildProcessError:
                break
        remaining = owned_children()
        if not remaining or time.monotonic() >= deadline:
            return {"killed": killed, "remaining": remaining}
        time.sleep(0.05)

def disk_bytes():
    total = 0
    for path in REPORT.rglob("*"):
        state = path.lstat()
        if stat.S_ISREG(state.st_mode):
            total += state.st_size
    return total

def authenticate():
    if MANIFEST["schema"] != "p196.normalized60.fixture-repair-selection.v1":
        raise ValueError("Exact current fixture schema required")
    observed = set()
    for prefix in ("normalized60",):
        base = ROOT / prefix
        if not base.is_dir() or base.is_symlink():
            raise ValueError("Ordinary fixture directory required")
        for path in base.rglob("*"):
            state = path.lstat()
            if stat.S_ISLNK(state.st_mode):
                raise ValueError("No fixture symlinks")
            if stat.S_ISDIR(state.st_mode):
                continue
            if not stat.S_ISREG(state.st_mode):
                raise ValueError("No special fixture files")
            observed.add(path.relative_to(ROOT).as_posix())
    if observed != {row["path"] for row in MANIFEST["files"]}:
        raise ValueError("Complete fixed fixture namespace required")
    if {"runner": pin(Path(__file__).read_bytes()), "manifest": pin(MANIFEST_PATH.read_bytes())} != CONTROL_BEFORE:
        raise ValueError("Runner or manifest changed")
    checked = []
    for row in MANIFEST["files"]:
        relative = Path(row["path"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("unsafe fixture path")
        path = ROOT / relative
        for parent in (path, *path.parents):
            if parent == ROOT.parent:
                break
            if parent.is_symlink():
                raise ValueError("fixture symlink")
        state = path.stat()
        if not stat.S_ISREG(state.st_mode) or state.st_mode & 0o111:
            raise ValueError("fixture is not a nonexecutable regular file")
        identity = pin(path.read_bytes())
        if identity != row["identity"] or row["mode"] != "100644":
            raise ValueError("complete fixture identity mismatch: " + row["path"])
        checked.append({"path": row["path"], "identity": identity})
    if len(checked) != 55 or len({r["path"] for r in checked}) != 55:
        raise ValueError("exact 55-file domain required")
    return checked

def child_limits(seconds, address_bytes):
    def apply():
        for kind, limit in ((resource.RLIMIT_AS, address_bytes),
                            (resource.RLIMIT_CPU, seconds),
                            (resource.RLIMIT_STACK, 64 * 1024 * 1024),
                            (resource.RLIMIT_NOFILE, 256),
                            (resource.RLIMIT_FSIZE, 128 * 1024 * 1024),
                            (resource.RLIMIT_CORE, 0)):
            soft, hard = resource.getrlimit(kind)
            if hard != resource.RLIM_INFINITY and hard < limit:
                raise ValueError("host resource limit is insufficient")
            resource.setrlimit(kind, (limit, limit))
    return apply

def read_report(name):
    path = REPORT / name
    if not path.is_file() or path.is_symlink() or path.stat().st_size > 2 * 1024 * 1024:
        raise ValueError("missing or oversized owned result")
    return json.loads(path.read_bytes())

def validate(name, log):
    selected = [s for s in MANIFEST["suites"] if s["name"] == name]
    if len(selected) != 1:
        raise ValueError("Exact fixed suite selection required")
    suite = selected[0]
    source = ast.parse((ROOT / suite["test_file"]).read_bytes())
    classes = [n for n in source.body if isinstance(n, ast.ClassDef) and n.name == suite["class_name"]]
    if len(classes) != 1:
        raise ValueError("Exact owned fixture class required")
    methods = sorted(n.name for n in classes[0].body
                     if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name.startswith("test"))
    if methods != suite["expected_methods"] or len(methods) != suite["case_count"]:
        raise ValueError("Exact current source method domain required")
    result = read_report(suite["report"])
    if result.get("schema") != suite["report_schema"]:
        raise ValueError("Exact report schema required")
    def integer(key, expected):
        return type(result.get(key)) is int and result[key] == expected
    n = suite["case_count"]
    kind = suite["kind"]
    if kind == "native_class":
        expected = ["__main__." + suite["class_name"] + "." + method for method in methods]
        if not (result.get("status") == "passed" and result.get("synthetic_only") is True
                and integer("expected_count", n) and integer("actual_count", n)
                and result.get("selected_tests") == expected
                and integer("network_calls", 0) and integer("native_invocations", 0)
                and result.get("native_acceptance") is False
                and all(result.get(k) == [] for k in ("failures", "errors", "skips", "expected_failures", "unexpected_successes"))):
            raise ValueError("Current native class fixture report failed")
        if name == "native-policy" and result.get("production_approval") is not False:
            raise ValueError("No production approval may be inferred")
        if name == "native-controller" and result.get("actual_authority", "missing") is not None:
            raise ValueError("Actual authority must remain null")
    elif kind == "native_cases":
        cases = result.get("cases")
        if not (result.get("status") == "PASS" and integer("expected", n) and integer("run", n)
                and integer("failed", 0) and result.get("exact_case_domain") is True
                and integer("network_requests", 0) and integer("original_artifact_requests", 0)
                and result.get("native_execution") is False and result.get("native_acceptance") is False
                and type(cases) is list and len(cases) == n
                and all(type(x) is dict and set(x) == {"name", "status"} and x["status"] == "PASS" for x in cases)
                and sorted(x["name"] for x in cases) == methods):
            raise ValueError("Current native case report failed")
    elif kind == "normalized_suffix":
        if not (result.get("status") == "PASS" and integer("cases", 60) and integer("ran", 60)
                and all(integer(k, 0) for k in ("failures", "errors", "skipped", "original_requests", "native_commands"))
                and result.get("fixture_names") == methods
                and result.get("synthetic_DATA_is_not_genuine_admission") is True
                and result.get("current_production_input_admitted") is False):
            raise ValueError("Current normalized suffix report failed")
    else:
        raise ValueError("Unknown fixed report domain")
    return n

def run_stage(name, argv, cwd, seconds, address_bytes):
    log_path = REPORT / (name + ".log")
    started = time.monotonic()
    row = {"name": name, "argv": argv, "cwd": str(cwd.relative_to(ROOT)),
           "timeout_seconds": seconds, "address_space_bytes": address_bytes,
           "status": "FAILED", "cases_passed": 0}
    temporary = REPORT / (name + "-temporary")
    temporary.mkdir(mode=0o700)
    environment = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL") if key in os.environ}
    environment.update(RUNNER_TEMP=str(RUNNER_TEMP), TMPDIR=str(temporary),
                       PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
    process = None
    try:
        if owned_children():
            raise ValueError("No prior owned children may enter a new suite")
        with log_path.open("xb") as output:
            process = subprocess.Popen(argv, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                    stdout=output, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=child_limits(seconds, address_bytes))
            while process.poll() is None:
                if time.monotonic() - started > seconds:
                    raise TimeoutError("fixture wall-time bound exceeded")
                if time.monotonic() - STARTED > 960:
                    raise TimeoutError("whole fixture task wall-time bound exceeded")
                if log_path.stat().st_size > LOG_CAP or disk_bytes() > DISK_CAP:
                    raise ValueError("fixture log or disk bound exceeded")
                time.sleep(0.2)
            output.flush()
            os.fsync(output.fileno())
        row["exit_code"] = process.returncode
        if process.returncode != 0:
            raise ValueError("owned fixture process failed")
        if log_path.stat().st_size > LOG_CAP or disk_bytes() > DISK_CAP:
            raise ValueError("fixture log or disk bound exceeded")
        if owned_children():
            raise ValueError("fixture left owned descendants after parent exit")
        log = log_path.read_text("utf-8")
        row["cases_passed"] = validate(name, log)
        row["status"] = "PASSED"
    except BaseException as exc:
        row["failure"] = {"type": type(exc).__name__, "message": str(exc),
                          "traceback": traceback.format_exc()}
    finally:
        if process is not None:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            process.wait()
            row.setdefault("exit_code", process.returncode)
        row["cleanup"] = cleanup_owned()
        if row["cleanup"]["remaining"]:
            row["status"] = "FAILED"
            row["cases_passed"] = 0
        row["duration_seconds"] = round(time.monotonic() - started, 3)
        if log_path.exists():
            row["complete_log"] = pin(log_path.read_bytes())
        write(name + "-phase.json", row)
        print(json.dumps({"phase": name, "status": row["status"], "cases": row["cases_passed"]}), flush=True)
    return row

record = {"schema": "p196.normalized60.fixture-repair-result.v1",
          "scope": "Current60 normalized-ledger synthetic fixtures with isolated negative-case construction.",
          "production_authority": None, "production_input_admitted": False,
          "native_acceptance": False, "original_endpoint_requests": 0,
          "publication_from_job": False, "status": "FAILED", "phases": [],
          "provider": {key: os.environ.get(key) for key in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}}
try:
    before = authenticate()
    write("input-authentication.json", {"files": before, "count": len(before)})
    python = str(Path(sys.executable).resolve())
    if (len(MANIFEST["suites"]) != 1 or MANIFEST["expected_total"] != 60
            or MANIFEST["suites"][0]["name"] != "normalized-suffix"
            or MANIFEST["suites"][0]["kind"] != "normalized_suffix"):
        raise ValueError("Exact one-suite60-case selection required")
    stages = []
    for suite in MANIFEST["suites"]:
        argv = [python, *suite["python_flags"], str(ROOT / suite["test_file"])]
        if suite["kind"] == "normalized_suffix":
            argv.extend(("--result", str(REPORT / suite["report"])))
        else:
            argv.extend(("--evidence", str(REPORT)))
        stages.append((suite["name"], argv, ROOT / suite["cwd"],
                       suite["wall_seconds"], suite["address_space_bytes"]))
    for arguments in stages:
        record["phases"].append(run_stage(*arguments))
    after = authenticate()
    if after != before:
        raise ValueError("fixture source changed during execution")
    write("unchanged-inputs.json", {"files": after, "count": len(after), "unchanged": True})
    record["expected_cases"] = MANIFEST["expected_total"]
    record["passed_cases"] = sum(row["cases_passed"] for row in record["phases"])
    if (len(record["phases"]) == 1 and all(row["status"] == "PASSED" for row in record["phases"])
            and record["passed_cases"] == record["expected_cases"] == 60
            and time.monotonic() - STARTED <= 960):
        record["status"] = "PASS_SYNTHETIC_ONLY"
except BaseException as exc:
    record["failure"] = {"type": type(exc).__name__, "message": str(exc), "traceback": traceback.format_exc()}
finally:
    record["elapsed_seconds"] = round(time.monotonic() - STARTED, 3)
    write("result.json", record)
    print(json.dumps(record), flush=True)
sys.exit(0 if record["status"] == "PASS_SYNTHETIC_ONLY" else 1)
