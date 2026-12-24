#!/usr/bin/env python3
"""Python-only integrity preflight. No Lean, proof discovery, packaging or publication."""
from __future__ import annotations
import argparse
import ast
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
SUITES = (
    ("intake", "calculation/x07_finite_aggregate", "test_intake.py", 47),
    ("durability", "calculation/x07_finite_aggregate/durability", "test_durability.py", 24),
)

def now():
    return datetime.now(timezone.utc).isoformat()

def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")

def require(value, message):
    if not value:
        raise ValueError(message)

def source_paths():
    files = set()
    for directory in ("calculation/x07_finite_validation", "calculation/x07_finite_aggregate"):
        for path in (ROOT / directory).rglob("*"):
            if path.is_file() and "__pycache__" not in path.parts:
                require(not path.is_symlink(), "Symbolic preflight input")
                files.add(path.relative_to(ROOT).as_posix())
    files.update((
        "tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
        "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json",
        "lean/registry.d/X07AdaptiveZeros.json",
        ".github/workflows/research-x07-aggregate-preflight.yml",
    ))
    return sorted(files)

def snapshot():
    return {name: {"sha256": sha(ROOT / name), "bytes": (ROOT / name).stat().st_size}
            for name in source_paths()}

def compile_python_sources(files):
    checked = []
    for name in files:
        if not name.endswith(".py"):
            continue
        source = (ROOT / name).read_text()
        # Build syntax trees and code objects only: never execute imported code.
        tree = ast.parse(source, filename=name)
        compile(tree, name, "exec", dont_inherit=True)
        checked.append(name)
    return checked

def run_suite(name, directory, pattern, expected_count, destination):
    folder = destination / name
    folder.mkdir(parents=True, exist_ok=True)
    stdout, stderr = folder / "stdout.log", folder / "stderr.log"
    command = [sys.executable, "-B", "-m", "unittest", "discover",
               "-s", directory, "-p", pattern, "-v"]
    result = {"status": "incomplete", "command": command, "cwd": str(ROOT),
              "expected_tests": expected_count, "started_at_utc": now(),
              "wall_limit_seconds": 180, "network_requested": False,
              "lean_requested": False}
    started = time.monotonic()
    environment = dict(os.environ)
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.Popen(command, cwd=ROOT, env=environment,
                                   stdout=out, stderr=err, start_new_session=True)
        result["pid"] = process.pid
        try:
            code = process.wait(timeout=180)
            result["wall_timeout"] = False
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
            result["wall_timeout"] = True
    text = stdout.read_text(errors="replace") + stderr.read_text(errors="replace")
    counts = re.findall(r"(?m)^Ran (\d+) tests? in ", text)
    actual = int(counts[0]) if len(counts) == 1 else None
    passed = (code == 0 and not result["wall_timeout"] and actual == expected_count
              and re.search(r"(?m)^OK\s*$", text) is not None
              and re.search(r"(?m)^OK\s*\(", text) is None)
    result.update(status="passed" if passed else "failed", returncode=code,
                  observed_tests=actual, elapsed_seconds=round(time.monotonic() - started, 6),
                  completed_at_utc=now(), stdout_sha256=sha(stdout), stderr_sha256=sha(stderr))
    write_json(folder / "receipt.json", result)
    print(json.dumps({"suite": name, "status": result["status"],
                      "observed_tests": actual, "returncode": code}), flush=True)
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    report = {"schema": 1, "status": "incomplete", "started_at_utc": now(),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "requested_source_commit": args.source_commit,
              "python_version": sys.version, "suites": [], "scope": "software_integrity_preflight_only",
              "lean_or_checker_invocations_requested": 0,
              "artifact_discovery_requested": False, "package_execution_requested": False,
              "publication_requested": False, "ref_mutations_requested": False}
    before = None
    try:
        require(re.fullmatch(r"[0-9a-f]{40}", args.source_commit) is not None, "Exact source commit required")
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                              capture_output=True, text=True, check=True).stdout.strip()
        require(head == args.source_commit, "Checkout differs from the externally pinned source")
        status = subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"],
                                cwd=ROOT, capture_output=True, text=True, check=True).stdout
        require(not status.strip(), "Tracked checkout is already modified")
        report["source_commit"] = head
        policy = json.loads((ROOT / "calculation/x07_finite_aggregate/durability/policy.example.json").read_text())
        require(policy["publication"]["enabled"] is False
                and policy["publication"]["expected_parent"] is None,
                "Prototype publication policy is no longer inactive")
        before = snapshot()
        write_json(args.out / "input_snapshot_before.json", before)
        report["input_snapshot_before_sha256"] = sha(args.out / "input_snapshot_before.json")
        report["python_sources_syntax_checked"] = compile_python_sources(before)
        report["syntax_status"] = "passed"
        for row in SUITES:
            report["suites"].append(run_suite(*row, args.out))
            write_json(args.out / "receipt.json", report)
        after = snapshot()
        write_json(args.out / "input_snapshot_after.json", after)
        report["input_snapshot_after_sha256"] = sha(args.out / "input_snapshot_after.json")
        require(before == after, "Preflight inputs changed during execution")
        report["inputs_unchanged"] = True
        require(all(row["status"] == "passed" for row in report["suites"]), "At least one integrity suite failed")
        require(sum(row["observed_tests"] for row in report["suites"]) == 71, "Incomplete test count")
        report["passed_tests"] = 71
        report["status"] = "passed"
    except Exception as error:
        report["status"] = "failed"
        report["error"] = repr(error)
        if before is not None:
            try:
                after = snapshot()
                write_json(args.out / "input_snapshot_after.json", after)
                report["input_snapshot_after_sha256"] = sha(args.out / "input_snapshot_after.json")
                report["inputs_unchanged"] = before == after
            except Exception as snapshot_error:
                report["after_snapshot_error"] = repr(snapshot_error)
    report["completed_at_utc"] = now()
    write_json(args.out / "receipt.json", report)
    print(json.dumps({"status": report["status"], "source_commit": report.get("source_commit"),
                      "passed_tests": report.get("passed_tests"),
                      "receipt_sha256": sha(args.out / "receipt.json")}), flush=True)
    return 0 if report["status"] == "passed" else 1

if __name__ == "__main__":
    raise SystemExit(main())
