#!/usr/bin/env python3
"""Compile24 complete imported statements across22 files without writing Lean product objects."""
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
root = Path.cwd().resolve(strict=True)
tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/source35-corridor-twenty-two-source-native"
spec = importlib.util.spec_from_file_location("corridor22_full_imported_audits", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
manifest = t.parse_json(t.regular_bytes(packet, "candidate-inputs.json"), "corridor22 manifest")
core_blob = t.git_blob(t.regular_bytes(packet, "restore_inputs.py"))
assert manifest["restorer_source_git_blob"] == core_blob
assert manifest == t.expected_manifest(core_blob, manifest["base_commit"])
t.require_application_target_pins()
t.validate_packet_sources(root)
t.validate_checkout_sources(root)
assert t.git_blob(t.regular_bytes(packet, "run_imported_audits.py")) == manifest["helper_blobs"]["run_imported_audits.py"]
inputs = manifest["imported_audit_inputs"]
assert inputs == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert len(inputs) == 22 and [r["module"] for r in inputs] == t.APPLICATION_MODULES
assert [e for r in inputs for e in r["endpoints"]] == t.APPLICATION_AUDITS
arguments = [24,9,22,9,10,30,13,22,20,9,20,19,9,21,9,13,11,13,20,9,24,13,20,13]
assert [n for r in inputs for n in r["explicit_arguments"]] == arguments
assert len(t.APPLICATION_AUDITS) == 24 and sum(arguments) == 382
limits = manifest["resource_limits"]
assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60
assert limits["lean_num_threads"] == 1 and os.environ["LEAN_NUM_THREADS"] == "1"
audit_deadline = time.monotonic() + 900
modules = list(t.APPLICATION_ACCEPTED_MODULES) + list(t.APPLICATION_MODULES)
assert len(t.APPLICATION_ACCEPTED_MODULES) == 15 and len(modules) == len(set(modules)) == 37
products = [p for module in modules for p in t.build_paths(module)]
assert len(products) == len(set(products)) == 259
before = {p: t.installed_file_fingerprint(root, p) for p in products}
ledger_before = t.regular_bytes(root, t.LEDGER)
work = tmp / (t.APPLICATION_RUNTIME + "-full-imported-audits")
assert not work.exists() and not work.is_symlink()
work.mkdir()
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-full-imported-audits.json")
assert not receipt_path.exists() and not receipt_path.is_symlink()
receipt = {
    "schema": "p196-source35-corridor22-full-imported-audits-v1",
    "status": "STARTED", "source_commit": os.environ["GITHUB_SHA"],
    "inputs": inputs, "results": [], "all259_product_fingerprints_before": before,
    "ledger_before": t.record(ledger_before), "accepted_input_compilations": 0,
    "kernel_replay_invocations": 0,
}

def save_receipt():
    pending = receipt_path.with_name(receipt_path.name + ".pending")
    assert not pending.is_symlink() and not receipt_path.is_symlink()
    with pending.open("w", encoding="utf-8", newline="\n") as stream:
        stream.write(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        stream.flush()
        os.fsync(stream.fileno())
    pending.replace(receipt_path)

def group_exists(pid):
    try:
        os.killpg(pid, 0)
        return True
    except ProcessLookupError:
        return False

def stop_group(process):
    record = {"pid": process.pid, "pgid": process.pid, "term_sent": False, "kill_sent": False}
    if group_exists(process.pid):
        os.killpg(process.pid, signal.SIGTERM)
        record["term_sent"] = True
    try:
        output, _ = process.communicate(timeout=5)
    except subprocess.TimeoutExpired:
        if group_exists(process.pid):
            os.killpg(process.pid, signal.SIGKILL)
            record["kill_sent"] = True
        output, _ = process.communicate(timeout=5)
    if group_exists(process.pid):
        os.killpg(process.pid, signal.SIGKILL)
        record["kill_sent"] = True
    record["parent_reaped"] = process.poll() is not None
    record["group_absent"] = not group_exists(process.pid)
    record["output_pipe_complete"] = True
    return output, record

save_receipt()
try:
    for ordinal, row in enumerate(inputs):
        raw = t.regular_bytes(root, row["path"])
        assert len(raw) == row["bytes"] and t.git_blob(raw) == row["git_blob"]
        source = raw.decode("utf-8")
        assert len(re.findall(r"^example\b", source, re.MULTILINE)) == len(row["endpoints"])
        assert len(row["full_example_headers"]) == len(row["endpoints"])
        for endpoint, header, delimiter in zip(row["endpoints"], row["full_example_headers"],
                                               row["proof_delimiters"], strict=True):
            expected = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example", t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
            assert header == expected and delimiter == t.APPLICATION_AUDIT_DELIMITERS[endpoint]
            assert source.count(header + delimiter) == 1, endpoint
        local = work / ("Audit" + str(ordinal) + ".lean")
        local.write_bytes(raw)
        command = ["lake", "env", "lean", str(local)]
        start = time.monotonic()
        remaining = audit_deadline - start
        assert remaining > 0, "Imported audit900-second deadline expired"
        process = subprocess.Popen(command, cwd=root / "lean", stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        timed_out = False
        try:
            output, _ = process.communicate(timeout=min(60, remaining))
            cleanup = {"pid": process.pid, "pgid": process.pid,
                       "parent_reaped": process.poll() is not None,
                       "group_absent": not group_exists(process.pid),
                       "output_pipe_complete": True, "term_sent": False, "kill_sent": False}
            if not cleanup["group_absent"]:
                extra, cleanup = stop_group(process)
                output = extra
                cleanup["unexpected_residual_group"] = True
        except subprocess.TimeoutExpired:
            timed_out = True
            output, cleanup = stop_group(process)
        except BaseException:
            output, cleanup = stop_group(process)
            (work / ("Audit" + str(ordinal) + ".log")).write_bytes(output)
            receipt["interrupted_child"] = {"ordinal": ordinal, "command": command, "cleanup": cleanup}
            save_receipt()
            raise
        log_path = work / ("Audit" + str(ordinal) + ".log")
        log_path.write_bytes(output)
        result = {
            "module": row["module"], "source": t.record(raw), "source_git_blob": row["git_blob"],
            "endpoints": row["endpoints"], "explicit_arguments": row["explicit_arguments"],
            "command": command, "returncode": process.returncode,
            "elapsed_seconds": time.monotonic() - start, "log": t.record(output),
            "timeout": timed_out, "cleanup": cleanup,
        }
        receipt["results"].append(result)
        save_receipt()
        print(json.dumps(result, sort_keys=True), flush=True)
        assert not timed_out and process.returncode == 0, row["module"]
        assert cleanup["parent_reaped"] and cleanup["group_absent"] and cleanup["output_pipe_complete"]
        assert not cleanup.get("unexpected_residual_group", False)
    expected_files = {name for i in range(22)
                      for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
    assert {p.name for p in work.iterdir()} == expected_files
    assert all(p.is_file() and not p.is_symlink() for p in work.iterdir())
    after = {p: t.installed_file_fingerprint(root, p) for p in products}
    ledger_after = t.regular_bytes(root, t.LEDGER)
    assert after == before and ledger_after == ledger_before
    assert time.monotonic() <= audit_deadline, "Imported audit900-second deadline expired"
    receipt["all259_product_fingerprints_after"] = after
    receipt["ledger_after"] = t.record(ledger_after)
    receipt["full_example_count"] = sum(len(r["endpoints"]) for r in inputs)
    assert receipt["full_example_count"] == 24
    receipt["status"] = "ALL_TWENTYFOUR_FULL_IMPORTED_EXAMPLES_PASSED"
    save_receipt()
    print(json.dumps({"status": receipt["status"], "files": 22, "examples": 24,
                      "protected_products": 259, "explicit_arguments": arguments}, sort_keys=True))
except BaseException as error:
    receipt["status"] = "FAILED_CLOSED"
    receipt["error"] = {"type": type(error).__name__, "message": str(error)}
    try:
        receipt["all259_product_fingerprints_after"] = {
            p: t.installed_file_fingerprint(root, p) for p in products}
        receipt["ledger_after"] = t.record(t.regular_bytes(root, t.LEDGER))
    except BaseException as snapshot_error:
        receipt["failure_snapshot_error"] = {
            "type": type(snapshot_error).__name__, "message": str(snapshot_error)}
    save_receipt()
    raise
