#!/usr/bin/env python3
"""Run 36 new wrapper fixtures in each of four exact isolated profiles; retain complete diagnostics."""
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
MANIFEST_PATH = ROOT / "continuation144_manifest.json"
MANIFEST_RAW = MANIFEST_PATH.read_bytes()
MANIFEST = json.loads(MANIFEST_RAW)
SOURCE_MAP_PATH = ROOT / "continuation144_source_maps.json"
SOURCE_MAP_RAW = SOURCE_MAP_PATH.read_bytes()
SOURCE_MAP = json.loads(SOURCE_MAP_RAW)
SOURCE_PIN = {"bytes":2643132,"sha256":"343b9796b7235de054135bae19567326fa29ac41adb5031f7632c2bc30142b17","git_blob":"b732dbbd34f11af4b2dba09d8c54171a7bb6d5b3"}
SOURCE_MAP_PIN = {"bytes":33794,"sha256":"46b02cce1f85ce0fc3ad7e27963e9553219daa4afdf304755ddddded9fa208b2","git_blob":"ade116fd3ea61fd0526e38a40539d488d9b2e9a0"}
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

CONTROL_BEFORE = {"runner": pin(Path(__file__).read_bytes()), "manifest": pin(MANIFEST_RAW),
                  "source_map": pin(SOURCE_MAP_RAW)}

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
        try:
            state = path.lstat()
        except FileNotFoundError:
            # A child can remove a temporary entry after enumeration.
            continue
        if stat.S_ISREG(state.st_mode):
            total += state.st_size
    return total

def authenticate():
    order = ["batch", "suffix", "normalized", "archive"]
    if (MANIFEST["schema"] != "p196.continuation144.synthetic-fixture-selection.v1"
            or MANIFEST.get("source") != SOURCE_PIN or MANIFEST.get("source_map") != SOURCE_MAP_PIN
            or pin(SOURCE_MAP_RAW) != SOURCE_MAP_PIN
            or SOURCE_MAP.get("schema") != "p196.continuation144.fixture-maps.v1"
            or SOURCE_MAP.get("status") != "EXACT_FOUR_PROFILES_SOURCE_ONLY_CURRENT_PYTHON_UNRUN"
            or SOURCE_MAP.get("source") != SOURCE_PIN
            or SOURCE_MAP.get("stage_order") != order or MANIFEST.get("stage_order") != order
            or SOURCE_MAP.get("counts") != {"profiles":4,"files":91,"unique_blobs":40,
                                         "bytes":4941483,"cases_each":36,"cases_total":144}
            or MANIFEST.get("file_count") != 91 or MANIFEST.get("unique_blob_count") != 40
            or MANIFEST.get("total_fixture_bytes") != 4941483 or MANIFEST.get("source_total_cap") != 16777216
            or MANIFEST.get("expected_total") != 144 or MANIFEST.get("whole_wall_seconds") != 1440
            or MANIFEST.get("production_authority") is not None
            or MANIFEST.get("production_input_admitted") is not False
            or MANIFEST.get("native_acceptance") is not None
            or MANIFEST.get("publication_from_job") is not False
            or SOURCE_MAP.get("production_DATA") is not None
            or SOURCE_MAP.get("production_authority") is not None
            or SOURCE_MAP.get("native_acceptance") is not False):
        raise ValueError("Exact four-profile source and map selection required")
    if [p["stage"] for p in SOURCE_MAP["profiles"]] != order:
        raise ValueError("Exact four original maps required")
    expected = []
    for profile in SOURCE_MAP["profiles"]:
        raw = profile["complete_utf8"].encode("utf-8")
        if pin(raw) != profile["identity"]:
            raise ValueError("Whole original test-only map required")
        mapping = json.loads(raw)
        if (mapping["schema"] != "p196.fixed-ledger-continuation.test-only-map.v1"
                or mapping["stage"] != profile["stage"] or mapping["case_count"] != 36
                or mapping["production_DATA"] is not None or mapping["authority"] is not None
                or mapping["original_requests"] != 0
                or mapping["command"] != ["python3","-I","-B","integration_controller.py",
                                          "--mode","cases","--suite","wrapper","--out","wrapper-cases.json"]
                or mapping["seconds"] != 300 or mapping["memory_bytes"] != 8589934592):
            raise ValueError("Literal selected wrapper-only invocation required")
        expected.extend({"path":"continuation144/"+profile["stage"]+"/"+name,
                         "mode":"100644","identity":identity}
                        for name,identity in mapping["files"].items())
    if (MANIFEST["files"] != expected or len({row["path"] for row in expected}) != 91
            or len({row["identity"]["git_blob"] for row in expected}) != 40):
        raise ValueError("Complete exact91-file map required")
    observed = set()
    base = ROOT / "continuation144"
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
    if observed != {row["path"] for row in expected}:
        raise ValueError("Complete fixed fixture namespace required")
    if {"runner":pin(Path(__file__).read_bytes()),"manifest":pin(MANIFEST_PATH.read_bytes()),
            "source_map":pin(SOURCE_MAP_PATH.read_bytes())} != CONTROL_BEFORE:
        raise ValueError("Runner, manifest or exact source map changed")
    checked = []
    total = 0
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
        if (not stat.S_ISREG(state.st_mode) or state.st_mode & 0o111 or state.st_nlink != 1
                or state.st_size != row["identity"]["bytes"]
                or not 0 <= state.st_size <= 16777216):
            raise ValueError("fixture is not an exact bounded nonexecutable ordinary file")
        identity = pin(path.read_bytes())
        if identity != row["identity"] or row["mode"] != "100644":
            raise ValueError("complete fixture identity mismatch: " + row["path"])
        total += identity["bytes"]
        if total > 16777216:
            raise ValueError("Complete fixture input byte cap exceeded")
        checked.append({"path":row["path"],"identity":identity})
    if len(checked) != 91 or len({r["path"] for r in checked}) != 91 or total != 4941483:
        raise ValueError("Exact91-file and whole-byte domain required")
    return checked

def child_limits(cpu_seconds, address_bytes):
    def apply():
        for kind, limit in ((resource.RLIMIT_AS, address_bytes),
                            (resource.RLIMIT_CPU, cpu_seconds),
                            (resource.RLIMIT_STACK, 64 * 1024 * 1024),
                            (resource.RLIMIT_NOFILE, 256),
                            (resource.RLIMIT_FSIZE, 201326592),
                            (resource.RLIMIT_CORE, 0)):
            soft, hard = resource.getrlimit(kind)
            if hard != resource.RLIM_INFINITY and hard < limit:
                raise ValueError("host resource limit is insufficient")
            resource.setrlimit(kind, (limit, limit))
    return apply

def read_report(name):
    path = REPORT / name
    if not path.is_file() or path.is_symlink() or path.stat().st_size > 1048576:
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
    mapping = next(p for p in SOURCE_MAP["profiles"] if p["stage"] == suite["stage"])
    original = json.loads(mapping["complete_utf8"])
    if (methods != suite["expected_methods"] or methods != original["required_case_names"]
            or len(methods) != suite["case_count"] or len(methods) != 36):
        raise ValueError("Exact current36 method domain required")
    result = read_report(suite["report"])
    if result.get("schema") != suite["report_schema"] or result.get("suite") != "wrapper":
        raise ValueError("Exact report schema and wrapper suite required")
    def integer(key, expected):
        return type(result.get(key)) is int and result[key] == expected
    if not (suite["kind"] == "fixed_continuation_wrapper" and integer("count",36)
            and integer("failures",0) and integer("errors",0) and integer("skips",0)
            and result.get("methods") == ["owned_wrapper_cases.ContinuationTests."+n for n in methods]
            and result.get("complete") is True and result.get("successful") is True
            and integer("native_commands",0)):
        raise ValueError("Exact complete36 owned wrapper report required")
    return 36

def run_stage(name, argv, cwd, seconds, cpu_seconds, address_bytes):
    log_path = REPORT / (name + ".log")
    started = time.monotonic()
    row = {"name": name, "argv": argv, "cwd": str(cwd.relative_to(ROOT)),
           "timeout_seconds": seconds, "cpu_seconds": cpu_seconds, "address_space_bytes": address_bytes,
           "status": "FAILED", "cases_passed": 0}
    temporary = REPORT / (name + "-temporary")
    temporary.mkdir(mode=0o700)
    environment = {key: os.environ[key] for key in
                   ("PATH", "HOME", "LANG", "LC_ALL", "GITHUB_REPOSITORY", "GITHUB_SHA",
                    "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")
                   if key in os.environ}
    environment.update(RUNNER_TEMP=str(RUNNER_TEMP), TMPDIR=str(temporary),
                       PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
    process = None
    try:
        if owned_children():
            raise ValueError("No prior owned children may enter a new suite")
        with log_path.open("xb") as output:
            process = subprocess.Popen(argv, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                    stdout=output, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=child_limits(cpu_seconds, address_bytes))
            while process.poll() is None:
                if time.monotonic() - started > seconds:
                    raise TimeoutError("fixture wall-time bound exceeded")
                if time.monotonic() - STARTED > 1440:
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

record = {"schema": "p196.continuation144.synthetic-fixture-result.v1",
          "scope": "Exactly36 new wrapper cases for each of four fixed profiles;144 isolated cases, no production input or execution.",
          "source": SOURCE_PIN, "source_map": SOURCE_MAP_PIN, "controls_before": CONTROL_BEFORE,
          "production_authority": None, "production_input_admitted": False,
          "native_acceptance": False, "original_endpoint_requests": 0,
          "publication_from_job": False, "status": "FAILED", "phases": [],
          "provider": {key: os.environ.get(key) for key in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}}
try:
    before = authenticate()
    write("input-authentication.json", {"files": before, "count": len(before)})
    python = str(Path(sys.executable).resolve())
    order = ["batch", "suffix", "normalized", "archive"]
    expected_suites = [
        ("wrapper-"+stage,"fixed_continuation_wrapper",stage,36,300,1200,8589934592,["-I","-B"],
         "continuation144/"+stage,"continuation144/"+stage+"/integration_controller.py",
         "continuation144/"+stage+"/test_integration_controller.py","ContinuationTests",
         "wrapper-"+stage+"-cases.json","p196.ledger-append.runtime.v1.owned-cases",
         ["--mode","cases","--suite","wrapper"],"--out") for stage in order]
    if (len(MANIFEST["suites"]) != 4 or MANIFEST["expected_total"] != 144
            or [(s["name"],s["kind"],s["stage"],s["case_count"],s["wall_seconds"],s["cpu_seconds"],
                 s["address_space_bytes"],s["python_flags"],s["cwd"],s["entry"],s["test_file"],
                 s["class_name"],s["report"],s["report_schema"],s["cli_fixed_arguments"],s["output_argument"])
                for s in MANIFEST["suites"]] != expected_suites):
        raise ValueError("Exact four-suite144-case selection required")
    stages = []
    for suite in MANIFEST["suites"]:
        argv = [python, *suite["python_flags"], str(ROOT / suite["entry"]),
                *suite["cli_fixed_arguments"], suite["output_argument"], str(REPORT / suite["report"])]
        stages.append((suite["name"], argv, ROOT / suite["cwd"],
                       suite["wall_seconds"], suite["cpu_seconds"], suite["address_space_bytes"]))
    for arguments in stages:
        record["phases"].append(run_stage(*arguments))
    after = authenticate()
    if after != before:
        raise ValueError("fixture source changed during execution")
    write("unchanged-inputs.json", {"files": after, "count": len(after), "unchanged": True})
    record["expected_cases"] = MANIFEST["expected_total"]
    record["passed_cases"] = sum(row["cases_passed"] for row in record["phases"])
    if (len(record["phases"]) == 4 and all(row["status"] == "PASSED" for row in record["phases"])
            and record["passed_cases"] == record["expected_cases"] == 144
            and time.monotonic() - STARTED <= 1440):
        record["status"] = "PASS_SYNTHETIC_ONLY"
except BaseException as exc:
    record["failure"] = {"type": type(exc).__name__, "message": str(exc), "traceback": traceback.format_exc()}
finally:
    record["elapsed_seconds"] = round(time.monotonic() - STARTED, 3)
    try:
        record["controls_after"] = {"runner":pin(Path(__file__).read_bytes()),
                                   "manifest":pin(MANIFEST_PATH.read_bytes()),
                                   "source_map":pin(SOURCE_MAP_PATH.read_bytes())}
    except BaseException as exc:
        record["status"] = "FAILED"
        record["controls_after_failure"] = {"type":type(exc).__name__,"message":str(exc)}

    write("result.json", record)
    print(json.dumps(record), flush=True)
sys.exit(0 if record["status"] == "PASS_SYNTHETIC_ONLY" else 1)
