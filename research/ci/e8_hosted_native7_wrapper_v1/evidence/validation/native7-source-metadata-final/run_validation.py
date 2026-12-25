#!/usr/bin/env python3
"""Refresh the three metadata publication checks; reuse the original 104-test PASS."""
from pathlib import Path
import hashlib
import json
import os
import resource
import signal
import subprocess
import sys
import time
import traceback

ROOT = Path("/workspace/library-files/.scratch-e8e69f9d0f3e-native")
REPO = ROOT / "repo"
OUT = ROOT / "validation/native7-source-metadata-final"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
PINS = {
    REPO / "research/ci/e8_prefix_certificate_recovery/native7_source_pins.json": "213e10f52c29a9035778366bec8ca7cd2816ae711d5a77f8bfd1dd7697a66583",
    ROOT / "intakes/native249_host_recovered/source_pins.json": "809a90867c200bb72ef33b7e3a6b5bd1836ea8ef589514d8f121dab3ec17dff5",
    ROOT / "intakes/native249_host_recovered/intake_receipt.json": "ca8b1e483053af7c1e57e0ca724dd1bcd0a0305def4a884619bee6a57eb5a9f2",
    ROOT / "intakes/native249_host_recovered/modules.json": "f03ba865431c5e570c09431155302fa4aae191b24a0ea5ec47822531eead1224",
    REPO / "tools/research_catalog.py": "63345cbe30796d954ae0979377c41a3af5cbfb14e4b9f593b590b3092e8d6d5a",
    REPO / "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    ROOT / "validation/native7-source/maintenance-tests.receipt.json": "7fc31b9784bbb064f17d706a910f673851f4f6c1d8b19d21c4c8dc72a91cea2b",
    ROOT / "validation/native7-source/maintenance-tests.stderr.log": "bcbb38b8862d60d6c34a9cd4f14ff62b4f6073fe9d04e1be60bd5e5c213a81ad",
    ROOT / "tooling/native7_source_staging_v1/metadata_correction_v1/CORRECTION.json": "4878fce5479b92e61645374d7d6893e67f67087f18081cd687b3909d9f486c06",
}


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def save(path, value):
    temp = path.with_name(path.name + ".tmp")
    assert not temp.exists()
    temp.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temp, path)


def guard():
    for p, h in PINS.items():
        assert sha(p) == h, str(p)
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip() == "7ead1da10229488343804ec8431b1a69921286b9"


def main():
    if not __debug__:
        raise RuntimeError("Optimized Python is not permitted")
    receipt = OUT / "FINAL_RECEIPT.json"
    assert not receipt.exists()
    cpu = min(os.sched_getaffinity(0))
    env = dict(os.environ)
    env["MALLOC_ARENA_MAX"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["LEAN_NUM_THREADS"] = "1"
    env["PATH"] = str(ROOT / "runtime/lean-4.19.0-linux/bin") + os.pathsep + env.get("PATH", "")
    actions = [
        ("catalog-write", [sys.executable, "-B", "tools/research_catalog.py", "--write"], 512 * 1024**2),
        ("catalog-check", [sys.executable, "-B", "tools/research_catalog.py", "--check"], 512 * 1024**2),
        ("canonical-changed", [sys.executable, "-B", "tools/verify.py", "--changed", BASE, "--report-json", str(OUT / "canonical-changed.report.json")], 2 * 1024**3),
    ]
    record = {
        "schema": "native7-source-metadata-final-validation-v1",
        "status": "STARTING", "source_plan_sha256": PINS[REPO / "research/ci/e8_prefix_certificate_recovery/native7_source_pins.json"],
        "input_receipt_sha256": PINS[ROOT / "intakes/native249_host_recovered/intake_receipt.json"],
        "tool_and_input_pins": {str(p): h for p, h in PINS.items()},
        "cwd": str(REPO), "base": BASE, "helper_sha256": sha(Path(__file__)),
        "affinity_cpu": cpu, "MALLOC_ARENA_MAX": "1",
        "runtime_path_prefix": str(ROOT / "runtime/lean-4.19.0-linux/bin"),
        "actions": [], "proof_gate_invoked": False, "commit_or_context_created": False,
        "maintenance_tests_reused": {"tests": 104, "status": "PASSED_PREVIOUSLY_NOT_RERUN",
            "receipt": str(ROOT / "validation/native7-source/maintenance-tests.receipt.json"),
            "receipt_sha256": "7fc31b9784bbb064f17d706a910f673851f4f6c1d8b19d21c4c8dc72a91cea2b"},
        "git_index_mutated": False, "github_api_invoked": False,
    }
    save(receipt, record)
    try:
        guard()
        for name, argv, memory in actions:
            guard()
            item = {"name": name, "argv": argv, "cwd": str(REPO), "status": "STARTED",
                    "affinity_cpu": cpu, "address_space_bytes": memory,
                    "cpu_seconds_limit": 1200, "wall_seconds_limit": 1210,
                    "MALLOC_ARENA_MAX": "1"}
            item_path = OUT / (name + ".receipt.json")
            assert not item_path.exists()
            save(item_path, item)
            record["actions"].append(item)
            save(receipt, record)
            def limits():
                os.sched_setaffinity(0, {cpu})
                resource.setrlimit(resource.RLIMIT_AS, (memory, memory))
                resource.setrlimit(resource.RLIMIT_CPU, (1200, 1201))
            stdout = OUT / (name + ".stdout.log")
            stderr = OUT / (name + ".stderr.log")
            start = time.monotonic()
            timed_out = False
            with stdout.open("xb") as o, stderr.open("xb") as e:
                proc = subprocess.Popen(argv, cwd=REPO, env=env, stdout=o, stderr=e,
                                        preexec_fn=limits, start_new_session=True)
                try:
                    code = proc.wait(timeout=1210)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    os.killpg(proc.pid, signal.SIGKILL)
                    code = proc.wait()
            item.update(status="PASSED" if code == 0 else "FAILED", exit_code=code,
                        wall_seconds=time.monotonic() - start, wall_timeout=timed_out,
                        stdout_sha256=sha(stdout), stderr_sha256=sha(stderr))
            save(item_path, item)
            save(receipt, record)
            print(json.dumps(item, sort_keys=True), flush=True)
            guard()
            if code != 0:
                raise RuntimeError("Publication check failed: " + name)
        record["status"] = "ALL_THREE_COMMANDS_PASSED"
        report = OUT / "canonical-changed.report.json"
        assert report.is_file()
        record["canonical_report_sha256"] = sha(report)
        record["canonical_report_bytes"] = report.stat().st_size
        record["fixed_inputs_unchanged"] = True
    except BaseException as exc:
        record.update(status="FAILED_OR_INTERRUPTED_PRESERVED", error=repr(exc),
                      traceback=traceback.format_exc())
        raise
    finally:
        save(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt),
                          "receipt_sha256": sha(receipt)}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
