#!/usr/bin/env python3
"""Capture complete Lake child streams without editing the pinned verifier.

This one-package recovery controller is operational instrumentation only. The
unchanged canonical archive runner remains the sole acceptance authority.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import resource
import time

PACKAGE = "K7C003"
CONTRACT_COMMIT = "f0226331937874c910faa84d6bf48c4f426e94a3"
FINGERPRINT = "5985c356565e26ad6e3b02c70bfeaed1e27127d3932de1d9ffe48e0678d99e32"
ARCHIVE_SHA256 = "2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50"
CACHE_KEY = "archive-v1-K7C003-" + FINGERPRINT + "-51531667591-1"
RUNNER_SHA256 = "194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3"
TOOL_SHA256 = {
    "verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
PREFIX = "P196_LAKE_OBSERVER_"
REAL_LAKE = PREFIX + "REAL_LAKE"
DIRECTORY = PREFIX + "DIRECTORY"
ORIGINAL_PATH = PREFIX + "ORIGINAL_PATH"
PATH_PRESENT = PREFIX + "PATH_PRESENT"
CONTROL_KEYS = {REAL_LAKE, DIRECTORY, ORIGINAL_PATH, PATH_PRESENT}


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def observer_environment(directory, original=None):
    """Return an instrumented environment; the real child receives original."""
    original = dict(os.environ if original is None else original)
    if any(key.startswith(PREFIX) for key in original):
        raise ValueError("reserved observer environment is already present")
    real_lake = shutil.which("lake", path=original.get("PATH", os.defpath))
    if not real_lake:
        raise ValueError("real Lake launcher is missing")
    # Keep the launcher pathname, not its resolved Elan symlink target.
    real_lake = os.path.abspath(real_lake)
    directory = Path(directory).resolve()
    bindir = directory / "bin"
    bindir.mkdir(parents=True, exist_ok=False)
    launcher = bindir / "lake"
    shutil.copyfile(__file__, launcher)
    launcher.chmod(0o755)
    env = dict(original)
    env.update({
        REAL_LAKE: real_lake,
        DIRECTORY: str(directory),
        ORIGINAL_PATH: original.get("PATH", ""),
        PATH_PRESENT: "1" if "PATH" in original else "0",
        "PATH": str(bindir) + os.pathsep + original.get("PATH", os.defpath),
    })
    return env


def resource_snapshot(pid):
    """Sample Linux descendants; resident and virtual bytes are distinct."""
    pending, seen, processes = [pid], set(), []
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        proc = Path("/proc") / str(current)
        try:
            values = {}
            for line in (proc / "status").read_text().splitlines():
                key, _, value = line.partition(":")
                if key in {"Name", "VmSize", "VmRSS", "VmPeak", "VmHWM", "Threads"}:
                    values[key] = value.strip()
            if values:
                processes.append({"pid": current, **values})
            for childlist in (proc / "task").glob("*/children"):
                try:
                    pending.extend(int(n) for n in childlist.read_text().split())
                except (OSError, ValueError):
                    pass
        except OSError:
            pass
    return {"sampled_at_utc": utc(), "processes": processes,
            "note": "Sampled process values, not guaranteed instantaneous peaks."}


def memory_environment():
    result = {"rlimit_as_soft_hard_bytes": list(resource.getrlimit(resource.RLIMIT_AS)),
              "physical_memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")}
    for name in ("/proc/meminfo", "/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.current",
                 "/sys/fs/cgroup/memory.peak", "/sys/fs/cgroup/memory.events"):
        try:
            result[name] = Path(name).read_text().strip()
        except OSError:
            pass
    return result


def sample_resources(pid, path, stopped):
    # Full child streams remain independent of this optional Linux observation.
    try:
        with path.open("x") as output:
            while not stopped.is_set():
                print(json.dumps(resource_snapshot(pid), sort_keys=True), file=output, flush=True)
                stopped.wait(0.2)
    except Exception as error:
        write_json(path.with_suffix(".error.json"), {"error": repr(error)})


def observe_lake(argv):
    """Save full independent streams, then forward identical bytes and status."""
    env = dict(os.environ)
    if not CONTROL_KEYS.issubset(env) or set(k for k in env if k.startswith(PREFIX)) != CONTROL_KEYS:
        raise ValueError("missing or unexpected Lake observer controls")
    executable, directory = env[REAL_LAKE], Path(env[DIRECTORY])
    old_path, path_present = env[ORIGINAL_PATH], env[PATH_PRESENT]
    for key in CONTROL_KEYS:
        del env[key]
    if path_present == "1":
        env["PATH"] = old_path
    elif path_present == "0":
        env.pop("PATH", None)
    else:
        raise ValueError("invalid original PATH presence")
    if not Path(executable).is_absolute() or Path(executable).samefile(__file__):
        raise ValueError("real Lake launcher is invalid or recursive")
    calls = directory / "calls"
    calls.mkdir(parents=True, exist_ok=True)
    call = Path(tempfile.mkdtemp(prefix=str(time.time_ns()) + "-" + str(os.getpid()) + "-", dir=calls))
    metadata = {"schema": 1, "status": "started", "started_at_utc": utc(),
                "observer_pid": os.getpid(), "argv": ["lake", *argv],
                "executable": executable, "cwd": os.getcwd(),
                "environment": "Observer controls removed; original PATH restored. Values are not logged.",
                "memory_before": memory_environment()}
    write_json(call / "invocation.json", metadata)
    stdout, stderr = call / "stdout.bin", call / "stderr.bin"
    try:
        # Direct child files retain bytes even if an outer process-group timeout
        # interrupts the observer. No decoding, truncation, or pipe merging.
        with stdout.open("xb", buffering=0) as out, stderr.open("xb", buffering=0) as err:
            child = subprocess.Popen(["lake", *argv], executable=executable, env=env,
                                     stdout=out, stderr=err)
            metadata["child_pid"] = child.pid
            write_json(call / "invocation.json", metadata)
            stopped = threading.Event()
            sampler = threading.Thread(target=sample_resources,
                args=(child.pid, call / "resource-samples.jsonl", stopped), daemon=True)
            sampler.start()
            try:
                code = child.wait()
            finally:
                stopped.set()
                sampler.join(timeout=2)
        metadata.update(status="captured", return_code=code, finished_at_utc=utc(),
                        stdout_bytes=stdout.stat().st_size, stderr_bytes=stderr.stat().st_size,
                        stdout_sha256=digest(stdout), stderr_sha256=digest(stderr),
                        memory_after=memory_environment())
        write_json(call / "invocation.json", metadata)
        with stdout.open("rb") as stream:
            shutil.copyfileobj(stream, sys.stdout.buffer)
        sys.stdout.buffer.flush()
        with stderr.open("rb") as stream:
            shutil.copyfileobj(stream, sys.stderr.buffer)
        sys.stderr.buffer.flush()
        metadata["status"] = "forwarded"
        write_json(call / "invocation.json", metadata)
    except Exception as error:
        metadata.update(status="observer-failed", error=repr(error), finished_at_utc=utc())
        write_json(call / "invocation.json", metadata)
        raise
    if code < 0:
        # Preserve subprocess signal semantics, not a translated positive code.
        signum = -code
        if signum not in {signal.SIGKILL, signal.SIGSTOP}:
            signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)
        raise RuntimeError("termination signal did not terminate observer")
    return code


def validate_contract(root):
    commit = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                            check=True, capture_output=True, text=True).stdout.strip()
    if commit != CONTRACT_COMMIT:
        raise ValueError("contract checkout is not the pinned original commit")
    for name, expected in {**TOOL_SHA256, "verify_archive.py": RUNNER_SHA256}.items():
        if digest(root / "tools" / name) != expected:
            raise ValueError("pinned canonical tool differs: " + name)
    if digest(root / "calculation/math_v7.zip") != ARCHIVE_SHA256:
        raise ValueError("immutable archive differs")


def validate_manifest(work):
    manifest = json.loads((work / "archive-preparation.json").read_text())
    expected = {
        "input_fingerprint": FINGERPRINT, "archive_sha256": ARCHIVE_SHA256,
        "selected_packages": [PACKAGE], "archive_lean_members": 649,
        "active_dependency_modules": 16, "archive_final_theorems": 2,
        "archive_runner_sha256": RUNNER_SHA256, "verification_tools_sha256": TOOL_SHA256,
        "toolchain": "leanprover/lean4:v4.19.0",
    }
    for name, value in expected.items():
        if manifest.get(name) != value:
            raise ValueError("original preparation contract differs: " + name)
    # Canonical --resume additionally checks every module/configuration byte.
    return manifest


def cache_diagnostics(work, diagnostics):
    found = []
    lake = work / "lean/.lake"
    for path in sorted(lake.rglob("*K7C003Branch*")):
        if not path.is_file() or path.is_symlink():
            continue
        rel = path.relative_to(lake)
        entry = {"path": rel.as_posix(), "bytes": path.stat().st_size, "sha256": digest(path)}
        if path.suffix in {".trace", ".log", ".json"}:
            target = diagnostics / "original-cache" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            entry["copied"] = target.relative_to(diagnostics).as_posix()
        found.append(entry)
    write_json(diagnostics / "original-cache-inspection.json", {
        "schema": 1, "cache_key": CACHE_KEY, "input_fingerprint": FINGERPRINT,
        "files": found, "note": "Cache evidence only; no compiler success inferred."})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contract-root", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--diagnostics-dir", type=Path, required=True)
    parser.add_argument("--phase", choices=("prepare", "resume"), required=True)
    parser.add_argument("--cache-hit")
    parser.add_argument("--cache-matched-key")
    args = parser.parse_args()
    root, work, diagnostics = (p.resolve() for p in
                               (args.contract_root, args.work_dir, args.diagnostics_dir))
    if work == root or work.is_relative_to(root) or diagnostics == work or diagnostics.is_relative_to(work):
        parser.error("staged inputs and diagnostic output require separate external directories")
    validate_contract(root)
    runner = [sys.executable, str(root / "tools/verify_archive.py"),
              "--package", PACKAGE, "--work-dir", str(work)]
    if args.phase == "prepare":
        subprocess.run([*runner, "--prepare-only"], cwd=root, check=True)
        manifest = validate_manifest(work)
        diagnostics.mkdir(parents=True, exist_ok=True)
        disk = shutil.disk_usage(work)
        resources = {"package": PACKAGE, "input_fingerprint": FINGERPRINT,
                     "runner_memory_bytes": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES"),
                     "runner_disk_total_bytes": disk.total, "runner_disk_free_bytes": disk.free,
                     "note": "Observed resources; address-space limits do not reserve physical RAM."}
        for name in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory.high",
                     "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
            try:
                resources[name] = Path(name).read_text().strip()
            except OSError:
                pass
        write_json(work / "runner-resources.json", resources)
        write_json(diagnostics / "recovery-contract.json", {
            "schema": 1, "package": PACKAGE, "contract_commit": CONTRACT_COMMIT,
            "input_fingerprint": FINGERPRINT, "original_cache_key": CACHE_KEY,
            "original_run_id": 51531667591, "original_job_id": 159259478440,
            "original_artifact_id": 17745739627, "controller_sha256": digest(__file__),
            "instrumentation_only": True, "prepared_at_utc": utc(),
            "counts": {key: manifest[key] for key in
                       ("archive_lean_members", "active_dependency_modules", "archive_final_theorems")}})
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as output:
                print("work-dir=" + str(work), file=output)
                print("diagnostics-dir=" + str(diagnostics), file=output)
                print("cache-key=" + CACHE_KEY, file=output)
                print("cache-prefix=archive-v1-" + PACKAGE + "-" + FINGERPRINT + "-", file=output)
        return 0
    if args.cache_hit != "true" or args.cache_matched_key != CACHE_KEY:
        parser.error("exact original saved Lake cache was not restored")
    if not (work / "lean/.lake").is_dir():
        parser.error("restored Lake directory is missing")
    validate_manifest(work)
    cache_diagnostics(work, diagnostics)
    original = dict(os.environ)
    original.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
                    KERNEL_REPLAY_BATCH_SIZE="1", KERNEL_REPLAY_BUDGET_MIN="270")
    env = observer_environment(diagnostics, original)
    command = [*runner, "--resume", "--memory-gib", "16", "--threads", "1",
               "--timeout-seconds", "19200", "--report-json", str(work / "verification.json"),
               "--receipt-json", str(work / "receipt.json")]
    outcome = {"schema": 1, "status": "running", "started_at_utc": utc(),
               "input_fingerprint": FINGERPRINT, "cache_key": CACHE_KEY,
               "command": command, "canonical_acceptance_unchanged": True}
    write_json(diagnostics / "recovery-outcome.json", outcome)
    completed = subprocess.run(command, cwd=root, env=env)
    outcome.update(status="canonical-run-completed", return_code=completed.returncode,
                   finished_at_utc=utc())
    write_json(diagnostics / "recovery-outcome.json", outcome)
    return completed.returncode


if __name__ == "__main__":
    try:
        code = observe_lake(sys.argv[1:]) if Path(sys.argv[0]).name == "lake" else main()
    except Exception as error:
        print("Lake diagnostic instrumentation failed: " + str(error), file=sys.stderr)
        code = 125
    sys.exit(code)
