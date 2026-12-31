#!/usr/bin/env python3
"""Run only fixed synthetic migration fixtures and retain complete diagnostics."""
from pathlib import Path
import ast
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
MANIFEST = json.loads((ROOT / "fixture_manifest.json").read_bytes())
REPORT = Path(sys.argv[1]).resolve()
REPORT.mkdir(mode=0o700, parents=True, exist_ok=False)
LOG_CAP = 16 * 1024 * 1024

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

def authenticate():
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
    if len(checked) != 104 or len({r["path"] for r in checked}) != 104:
        raise ValueError("exact 104-file domain required")
    return checked

def child_limits(seconds, address_bytes):
    def apply():
        for kind, limit in ((resource.RLIMIT_AS, address_bytes),
                            (resource.RLIMIT_CPU, seconds),
                            (resource.RLIMIT_STACK, 64 * 1024 * 1024),
                            (resource.RLIMIT_NOFILE, 256),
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
    if name in ("metadata-append", "metadata-wrapper"):
        result = read_report(name + ".json")
        suite = name.split("-")[1]
        spec = json.loads((ROOT / "metadata/runtime-spec.json").read_bytes())
        expected = spec[suite + "_cases"]
        if not (result["suite"] == suite and result["count"] == len(expected)
                and sorted(x.rsplit(".", 1)[-1] for x in result["methods"]) == sorted(expected)
                and result["failures"] == result["errors"] == result["skips"] == 0
                and result["successful"] is True and result["complete"] is True
                and result["native_commands"] == 0):
            raise ValueError("metadata fixture result failed")
        return result["count"]
    if name == "remaining-ledger":
        result = read_report("batch-cases.json")
        source = ast.parse((ROOT / "batch/test_batch_ledger.py").read_bytes())
        classes = [n for n in source.body if isinstance(n, ast.ClassDef) and n.name == "BatchTests"]
        expected = sorted(n.name for n in classes[0].body
                          if isinstance(n, ast.FunctionDef) and n.name.startswith("test"))
        if not (result["status"] == "PASS" and result["cases"] == result["ran"] == len(expected) == 43
                and result["failures"] == result["errors"] == result["skipped"] == 0
                and result["fixture_names"] == expected
                and result["synthetic_DATA_is_not_genuine_admission"] is True
                and result["current_production_input_admitted"] is False
                and result["original_requests"] == result["native_commands"] == 0):
            raise ValueError("remaining-ledger fixture result failed")
        return 43
    if name == "final-bridge":
        methods = re.findall(r"^(test_\w+)\s+\([^\n]+\)\s+\.\.\.\s+ok$", log, re.M)
        if sorted(methods) != sorted(MANIFEST["final_methods"]) or len(methods) != 32:
            raise ValueError("exact final-bridge method domain failed")
        if not re.search(r"\nRan 32 tests in [^\n]+\n\nOK\n?\Z", log):
            raise ValueError("complete final-bridge unittest summary failed")
        write("final-bridge.json", {"status": "PASS_SYNTHETIC_FIXTURES",
                                  "run": 32, "methods": methods,
                                  "production_authority": None, "native_acceptance": None})
        return 32
    if name == "upload-guard":
        result = read_report("upload-guard.json")
        expected = ["complete-file-identity-and-exact-snapshot", "single-file-overflow",
                    "combined-byte-overflow", "combined-file-count-overflow", "symlink-refusal",
                    "directory-bound", "wire-file-current-cap-and-overflow",
                    "wire:source-get-01.body", "wire:source-get-47.body",
                    "wire:source-get-00.body", "wire:source-get-48.body",
                    "wire:nested/source-get-41.body"]
        if result["cases"] != expected or result["count"] != 12:
            raise ValueError("exact upload-guard fixture domain failed")
        return 12
    raise ValueError("unknown fixture group")

def run_stage(name, argv, cwd, seconds, address_bytes):
    log_path = REPORT / (name + ".log")
    started = time.monotonic()
    row = {"name": name, "argv": argv, "cwd": str(cwd.relative_to(ROOT)),
           "timeout_seconds": seconds, "address_space_bytes": address_bytes,
           "status": "FAILED", "cases_passed": 0}
    temporary = REPORT / (name + "-temporary")
    temporary.mkdir(mode=0o700)
    environment = {key: os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL") if key in os.environ}
    environment.update(TMPDIR=str(temporary), PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
    process = None
    try:
        with log_path.open("xb") as output:
            process = subprocess.Popen(argv, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
                    stdout=output, stderr=subprocess.STDOUT, start_new_session=True,
                    preexec_fn=child_limits(seconds, address_bytes))
            while process.poll() is None:
                if time.monotonic() - started > seconds:
                    raise TimeoutError("fixture wall-time bound exceeded")
                if log_path.stat().st_size > LOG_CAP:
                    raise ValueError("fixture log bound exceeded")
                time.sleep(0.2)
            output.flush()
            os.fsync(output.fileno())
        row["exit_code"] = process.returncode
        if process.returncode != 0:
            raise ValueError("owned fixture process failed")
        if log_path.stat().st_size > LOG_CAP:
            raise ValueError("fixture log bound exceeded")
        log = log_path.read_text("utf-8")
        row["cases_passed"] = validate(name, log)
        row["status"] = "PASSED"
    except BaseException as exc:
        row["failure"] = {"type": type(exc).__name__, "message": str(exc),
                          "traceback": traceback.format_exc()}
    finally:
        if process is not None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            row.setdefault("exit_code", process.returncode)
        row["duration_seconds"] = round(time.monotonic() - started, 3)
        if log_path.exists():
            row["complete_log"] = pin(log_path.read_bytes())
        write(name + "-phase.json", row)
        print(json.dumps({"phase": name, "status": row["status"], "cases": row["cases_passed"]}), flush=True)
    return row

record = {"schema": "p196.organization.synthetic-ci-result.v1",
          "scope": "Owned synthetic fixtures only; no production same-job acceptance.",
          "production_authority": None, "production_input_admitted": False,
          "native_acceptance": None, "original_endpoint_requests": 0,
          "publication_from_job": False, "status": "FAILED", "phases": [],
          "provider": {key: os.environ.get(key) for key in
                       ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}}
try:
    before = authenticate()
    write("input-authentication.json", {"files": before, "count": len(before)})
    python = str(Path(sys.executable).resolve())
    stages = [
        ("metadata-append", [python, "-I", "-B", "integration_controller.py", "--mode", "cases",
                            "--suite", "append", "--out", str(REPORT / "metadata-append.json")],
                            ROOT / "metadata", 1200, 8 * 1024**3),
        ("metadata-wrapper", [python, "-I", "-B", "integration_controller.py", "--mode", "cases",
                             "--suite", "wrapper", "--out", str(REPORT / "metadata-wrapper.json")],
                             ROOT / "metadata", 1200, 8 * 1024**3),
        ("upload-guard", [python, "-I", "-B", "guard_fixture.py", str(REPORT / "upload-guard.json")],
                         ROOT, 120, 4 * 1024**3),
        ("remaining-ledger", [python, "-B", str(ROOT / "batch/test_batch_ledger.py"),
                             "--result", str(REPORT / "batch-cases.json")],
                             ROOT, 900, 4 * 1024**3),
        ("final-bridge", [python, "-B", "final/source-tests/test_final11_fresh_scope.py", "-v"],
                         ROOT, 120, 4 * 1024**3),
    ]
    for arguments in stages:
        record["phases"].append(run_stage(*arguments))
    after = authenticate()
    if after != before:
        raise ValueError("fixture source changed during execution")
    write("unchanged-inputs.json", {"files": after, "count": len(after), "unchanged": True})
    record["expected_cases"] = MANIFEST["expected_total"]
    record["passed_cases"] = sum(row["cases_passed"] for row in record["phases"])
    if (len(record["phases"]) == 5 and all(row["status"] == "PASSED" for row in record["phases"])
            and record["passed_cases"] == record["expected_cases"] == 169):
        record["status"] = "PASS_SYNTHETIC_ONLY"
except BaseException as exc:
    record["failure"] = {"type": type(exc).__name__, "message": str(exc), "traceback": traceback.format_exc()}
finally:
    write("result.json", record)
    print(json.dumps(record), flush=True)
sys.exit(0 if record["status"] == "PASS_SYNTHETIC_ONLY" else 1)
