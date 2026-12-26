#!/usr/bin/env python3
"""Compile twenty-nine complete imported examples across eighteen incoming-refinement modules."""
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import time

root = Path.cwd().resolve(strict=True)
tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement"
spec = importlib.util.spec_from_file_location("eighteen_source10599_full_imported_audits", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
manifest = t.parse_json(t.regular_bytes(packet, "candidate-inputs.json"), "candidate manifest")
t.require_application_target_pins()
assert manifest == t.expected_manifest(t.git_blob(t.regular_bytes(packet, "restore_inputs.py")), manifest["base_commit"])
inputs = manifest["imported_audit_inputs"]
assert inputs == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert len(inputs) == 18 and [row["module"] for row in inputs] == t.APPLICATION_MODULES
assert [e for row in inputs for e in row["endpoints"]] == t.APPLICATION_AUDITS
assert [n for row in inputs for n in row["explicit_arguments"]] == [13,10,10,12,9,9,23,10,10,6,11,23,10,10,8,23,10,10,5,5,8,23,10,10,23,0,0,10,10]
assert sum(n for row in inputs for n in row["explicit_arguments"]) == 321
limits = manifest["resource_limits"]
assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60
audit_deadline = time.monotonic() + limits["imported_audit_wall_seconds"]
products = [name for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES for name in t.build_paths(module)]
before = {name: t.installed_file_fingerprint(root, name) for name in products}
assert len(before) == 441
ledger_before = t.regular_bytes(root, t.LEDGER)
work = tmp / (t.APPLICATION_RUNTIME + "-full-imported-audits")
assert not work.exists() and not work.is_symlink()
work.mkdir()
receipt = {"schema":"p196-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits-v1", "status":"STARTED",
           "source_commit":os.environ["GITHUB_SHA"], "inputs":inputs, "results":[],
           "all441_product_fingerprints_before":before, "ledger_before":t.record(ledger_before),
           "accepted_input_compilations":0, "kernel_replay_invocations":0}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-full-imported-audits.json")
t.write_receipt(receipt_path, receipt)
try:
    for ordinal, row in enumerate(inputs):
        raw = t.regular_bytes(root, row["path"])
        assert t.git_blob(raw) == row["git_blob"]
        source = raw.decode("utf-8")
        assert len(re.findall(r"^example\b", source, re.MULTILINE)) == len(row["endpoints"])
        for endpoint in row["endpoints"]:
            public = t.APPLICATION_PUBLIC_TYPES[endpoint]
            header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example", public, count=1)
            assert source.count(header + " := by") == 1, endpoint
        local = work / ("Audit" + str(ordinal) + ".lean")
        local.write_bytes(raw)
        command = ["lake", "env", "lean", str(local)]
        start = time.monotonic()
        remaining = audit_deadline - start
        assert remaining > 0, "Imported audit total900-second deadline expired"
        completed = subprocess.run(command, cwd=root / "lean", stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT,
                                   timeout=min(limits["audit_file_wall_seconds"], remaining), check=False)
        log_path = work / ("Audit" + str(ordinal) + ".log")
        log_path.write_bytes(completed.stdout)
        result = {"module":row["module"], "source":t.record(raw), "source_git_blob":row["git_blob"],
                  "endpoints":row["endpoints"], "explicit_arguments":row["explicit_arguments"],
                  "command":command, "returncode":completed.returncode,
                  "elapsed_seconds":time.monotonic()-start, "log":t.record(completed.stdout)}
        receipt["results"].append(result)
        t.write_receipt(receipt_path, receipt)
        print(json.dumps(result, sort_keys=True))
        assert completed.returncode == 0, row["module"]
    expected_files = {name for ordinal in range(len(inputs))
                      for name in ("Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log")}
    assert {path.name for path in work.iterdir()} == expected_files
    assert all(path.is_file() and not path.is_symlink() for path in work.iterdir())
    after = {name:t.installed_file_fingerprint(root,name) for name in products}
    assert after == before
    assert t.regular_bytes(root,t.LEDGER) == ledger_before
    assert time.monotonic() <= audit_deadline, "Imported audit total900-second deadline expired"
    receipt["all441_product_fingerprints_after"] = after
    receipt["ledger_after"] = t.record(ledger_before)
    receipt["full_example_count"] = sum(len(row["endpoints"]) for row in inputs)
    receipt["status"] = "ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"
    t.write_receipt(receipt_path,receipt)
    print(json.dumps({"status":receipt["status"],"files":18,"examples":29,"protected_products":441,
                      "explicit_arguments":[13,10,10,12,9,9,23,10,10,6,11,23,10,10,8,23,10,10,5,5,8,23,10,10,23,0,0,10,10]},sort_keys=True))
except BaseException as error:
    receipt["status"]="FAILED_CLOSED"
    receipt["error"]={"type":type(error).__name__,"message":str(error)}
    t.write_receipt(receipt_path,receipt)
    raise
