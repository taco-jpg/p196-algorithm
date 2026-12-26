#!/usr/bin/env python3
"""Inactive durability component; reviewed host integration is required.

Eight selected pending modules write directly to owned raw logs. The existing
canonical verifier then runs unchanged. This wrapper creates no replay keys.
"""
import hashlib
import json
import os
import re
import resource
import signal
import subprocess
import sys
import time
from pathlib import Path

PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-post220-streamed"
RUNTIME = "serotine90-thirteen-post220-streamed"
STOP = False

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(path):
    require(path.is_file() and not path.is_symlink(), "Missing regular file: " + str(path))
    before = path.stat()
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    size = 0
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            size += len(chunk)
            sha.update(chunk)
            git.update(chunk)
    after = path.stat()
    require(size == before.st_size == after.st_size and
            (before.st_dev, before.st_ino, before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_mtime_ns, after.st_ctime_ns),
            "File changed during observation: " + str(path))
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}

def atomic_json(path, value):
    temp = path.with_name(path.name + ".tmp")
    with temp.open("w", encoding="utf-8") as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")
        out.flush()
        os.fsync(out.fileno())
    os.replace(temp, path)

def stop_requested(signum, frame):
    global STOP
    STOP = True

def product_paths(root, module):
    stem = module.replace(".", "/")
    lib = root / "lean/.lake/build/lib/lean" / stem
    ir = root / "lean/.lake/build/ir" / stem
    return [Path(str(lib) + suffix) for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
            Path(str(ir) + ".c"), Path(str(ir) + ".c.hash")]

def terminate(proc, grace):
    # start_new_session=True gives this child its own process group.
    # A reaped leader does not imply that its descendants have stopped.
    def group_exists():
        try:
            os.killpg(proc.pid, 0)
            return True
        except ProcessLookupError:
            return False

    group_present = group_exists()
    if group_present:
        try:
            os.killpg(proc.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        until = time.monotonic() + grace
        while group_exists() and time.monotonic() < until:
            proc.poll()
            time.sleep(min(0.05, max(0.0, until - time.monotonic())))
        if group_exists():
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    # Share the existing one-second post-KILL bound between reaping and
    # confirming that no process in the owned group can still write the log.
    reaped_by = time.monotonic() + 1.0
    proc.wait(timeout=max(0.0, reaped_by - time.monotonic()))
    while group_exists():
        remaining = reaped_by - time.monotonic()
        require(remaining > 0, "Owned process group did not quiesce after cleanup")
        time.sleep(min(0.01, remaining))
    return group_present

def main():
    started = time.monotonic()
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    spec = json.loads((root / PACKET / "streamed-build-spec.json").read_bytes())
    require(spec["runtime"] == RUNTIME and spec["packet"] == PACKET, "Wrong component route")
    require(isinstance(spec["base_commit"], str) and
            re.fullmatch("[0-9a-f]{40}", spec["base_commit"]), "Inactive null-base design")
    require(spec["controller_integration_complete"] is True, "Unreviewed host integration")
    require(spec["resources"] == {
        "overall_wall_seconds": 1800, "internal_work_seconds": 1790,
        "child_terminate_grace_seconds": 5, "virtual_memory_kib": 8388608,
        "lean_num_threads": 1}, "Resource scope changed")
    require(len(spec["sources"]) == 13 and len(spec["pending_modules"]) == 8 and
            len(spec["retained_product_sets"]) == 5, "Unexpected proof scope")
    require(identity(root / spec["canonical_verifier"]["path"])["computed_git_blob"] ==
            spec["canonical_verifier"]["git_blob"], "Canonical verifier changed")
    for row in spec["sources"]:
        require(identity(root / row["path"])["computed_git_blob"] == row["git_blob"],
                "Selected source changed: " + row["module"])
    source_map = {row["module"]: row for row in spec["sources"]}
    retained = {row["module"] for row in spec["retained_product_sets"]}
    require(len(source_map) == 13 and len(retained) == 5 and
            len(set(spec["pending_modules"])) == 8, "Repeated scope identifier")
    require(set(spec["pending_modules"]) == set(source_map) - retained,
            "Repeated or missing pending module")
    available = set(retained)
    for module in spec["pending_modules"]:
        require(all(dep not in source_map or dep in available
                    for dep in source_map[module]["imports"]), "Pending order is not topological")
        available.add(module)
        require(all(not p.exists() and not p.is_symlink() for p in product_paths(root, module)),
                "Unexpected preexisting pending output: " + module)
    protected = {name: pin for row in spec["retained_product_sets"]
                 for name, pin in row["products"].items()}
    require(len(protected) == 35, "Exactly35 retained pending products required")
    for name, pin in protected.items():
        require(identity(root / name) == pin, "Retained product differs: " + name)
    ledger = root / "lean/.lake/kernel-replay-ok.json"
    require(identity(ledger) == spec["original_ledger"], "Original replay ledger changed")
    os.environ["LEAN_NUM_THREADS"] = "1"
    out = temporary / RUNTIME
    require(not out.exists() and not out.is_symlink(), "Output route already exists")
    out.mkdir()
    receipt_path = out / "streamed-build-progress.json"
    receipt = {"schema": "p196-thirteen-streamed-build-progress-v1",
               "status": "STARTED", "source_commit": os.environ["GITHUB_SHA"],
               "base_commit": spec["base_commit"], "steps": [],
               "mathematical_acceptance_claim": False,
               "pending_keys_created_by_wrapper": 0}
    atomic_json(receipt_path, receipt)
    deadline = started + spec["resources"]["internal_work_seconds"]
    signal.signal(signal.SIGTERM, stop_requested)
    signal.signal(signal.SIGINT, stop_requested)
    memory_limit = spec["resources"]["virtual_memory_kib"] * 1024
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    require(soft != resource.RLIM_INFINITY and soft <= memory_limit,
            "The hosted parent must install the reviewed memory cap")

    def run_step(label, command, cwd, requested_module=None):
        require(not STOP and time.monotonic() < deadline, "Overall work budget exhausted")
        path = out / ("%02d.log" % len(receipt["steps"]))
        step = {"label": label, "command": command, "cwd": str(cwd),
                "requested_module": requested_module, "status": "STARTED",
                "log_path": path.name, "started_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
        receipt["steps"].append(step)
        receipt["active_step"] = len(receipt["steps"]) - 1
        atomic_json(receipt_path, receipt)
        code = None
        timed_out = False
        group_survived = False
        with path.open("xb", buffering=0) as output:
            proc = None
            try:
                proc = subprocess.Popen(command, cwd=cwd, stdout=output,
                                        stderr=subprocess.STDOUT, start_new_session=True)
                step["pid"] = proc.pid
                atomic_json(receipt_path, receipt)
                while code is None:
                    remaining = deadline - time.monotonic()
                    if STOP or remaining <= 0:
                        timed_out = True
                        code = 124
                        break
                    try:
                        code = proc.wait(timeout=min(1.0, remaining))
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if proc is not None:
                    group_survived = terminate(
                        proc, spec["resources"]["child_terminate_grace_seconds"])
        step["status"] = "TIMEOUT" if timed_out else (
            "PASSED" if code == 0 and not group_survived else "FAILED")
        step["returncode"] = code
        step["finished_utc"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        step["raw_log_identity"] = identity(path)
        with path.open("rb") as stream:
            stream.seek(max(0, path.stat().st_size - 8000))
            step["diagnostic_tail_utf8_replacement_view"] = stream.read().decode("utf-8", errors="replace")
        receipt["active_step"] = None
        atomic_json(receipt_path, receipt)
        print(json.dumps({"schema": "p196-owned-streamed-stage-v1", "step": step},
                         sort_keys=True), flush=True)
        require(code == 0 and not group_survived,
                "Observed stage failed: " + label +
                ("; owned descendants survived the stage leader" if code == 0 and group_survived else ""))

    try:
        run_step("source rules before provisional builds",
                 [sys.executable, "-B", "tools/verify.py", "--rules-only",
                  "--report-json", str(out / "prebuild-rules.json")], root)
        for module in spec["pending_modules"]:
            run_step("build " + module, ["lake", "build", module], root / "lean", module)
            outputs = product_paths(root, module)
            require(all(p.is_file() and not p.is_symlink() for p in outputs),
                    "Successful command left incomplete products: " + module)
            receipt["steps"][-1]["complete_products"] = {
                p.relative_to(root).as_posix(): identity(p) for p in outputs}
            atomic_json(receipt_path, receipt)
            require(identity(ledger) == spec["original_ledger"],
                    "Provisional build changed official replay ledger")
        for name, pin in protected.items():
            require(identity(root / name) == pin, "Retained product changed: " + name)
        receipt["status"] = "ALL8_PROVISIONAL_BUILDS_COMPLETE_CANONICAL_GATE_PENDING"
        atomic_json(receipt_path, receipt)
        run_step("unchanged canonical verification",
                 [sys.executable, "-B", "tools/verify.py", "--changed", spec["base_commit"],
                  "--report-json", str(out / "canonical-verification.json")], root)
        receipt["status"] = "CANONICAL_RETURNED0_FULL_IMPORTED_AUDITS_AND_HOST_ACCEPTANCE_PENDING"
        receipt["remaining_work_seconds"] = max(0.0, deadline - time.monotonic())
        atomic_json(receipt_path, receipt)
    except BaseException as error:
        receipt["status"] = "FAILED_OR_INTERRUPTED_NO_ACCEPTANCE"
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
        atomic_json(receipt_path, receipt)
        print(json.dumps({"schema": "p196-owned-streamed-failure-v1",
                          "receipt": receipt}, sort_keys=True), flush=True)
        raise
    print(json.dumps({"schema": "p196-owned-streamed-completion-v1",
                      "receipt": receipt}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
