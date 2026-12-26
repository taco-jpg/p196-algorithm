#!/usr/bin/env python3
"""Continue exactly Audit2..Audit6; preserve original202 Audit0/Audit1 without rerunning."""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import time

root = Path.cwd().resolve(strict=True)
tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions"
manifest_raw = (packet / "continuation-inputs.json").read_bytes()
manifest = json.loads(manifest_raw)
helper_raw = (packet / "continue_original202.py").read_bytes()
assert hashlib.sha1(b"blob " + str(len(helper_raw)).encode() + b"\0" + helper_raw).hexdigest() == manifest["continuation_source_git_blob"]
spec = importlib.util.spec_from_file_location("original202_continuation_authority", packet / "continue_original202.py")
assert spec is not None and spec.loader is not None
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
t, manifest = c.checked_context(root)
prepared = c.read_prepared(root, tmp, t, manifest)
directory = Path(prepared["original_directory"])
original = t.parse_json(t.regular_bytes(directory, c.SPEC["original_imported_receipt"]),
                        "Authenticated original202 partial imported receipt")
c.check_pin(t.regular_bytes(directory, c.SPEC["original_imported_receipt"]),
            c.SPEC["raw_receipt_pins"][c.SPEC["original_imported_receipt"]],
            "Original imported receipt before continuation")
inputs = c.current_audit_inputs(t)
assert len(inputs) == 7 and len(t.APPLICATION_AUDITS) == 20
assert sum(n for row in inputs for n in row["explicit_arguments"]) == 188
assert c.SPEC["original_completed_ordinals"] == [0, 1]
assert c.SPEC["continuation_ordinals"] == [2, 3, 4, 5, 6]
assert sum(len(inputs[i]["endpoints"]) for i in (0, 1)) == 5
assert sum(len(inputs[i]["endpoints"]) for i in (2, 3, 4, 5, 6)) == 15
limits = manifest["resource_limits"]
assert limits["imported_audit_wall_seconds"] == 900 and limits["audit_file_wall_seconds"] == 60
deadline = time.monotonic() + limits["imported_audit_wall_seconds"]
products = c.all_product_names(t)
before = {name: t.installed_file_fingerprint(root, name) for name in products}
assert before == prepared["installed315_fingerprints"]
ledger_before = t.regular_bytes(root, t.LEDGER)
c.check_pin(ledger_before, c.SPEC["raw_receipt_pins"][t.LEDGER], "Original202 genuine ledger")
work = tmp / (c.RUNTIME + "-full-imported-audits")
assert not work.exists() and not work.is_symlink()
work.mkdir()
retained = copy.deepcopy(original["results"][:2])
for ordinal in c.SPEC["original_completed_ordinals"]:
    row = retained[ordinal]
    assert row["returncode"] == 0
    for ext in (".lean", ".log"):
        name = "Audit" + str(ordinal) + ext
        (work / name).write_bytes(t.regular_bytes(directory / "full-imported-audits", name))
receipt = {
    "schema": "p196-original202-imported-continuation-v1", "status": "STARTED",
    "source_commit": os.environ["GITHUB_SHA"], "original_source_commit": c.SPEC["source_commit"],
    "original_run_id": c.SPEC["run_id"], "inputs": inputs,
    "original_partial_receipt": c.identity(t.regular_bytes(directory, c.SPEC["original_imported_receipt"])),
    "original_failed_audit2": c.SPEC["original_error"],
    "retained_original_ordinals": [0, 1], "current_ordinals": [2, 3, 4, 5, 6],
    "retained_original_results": retained, "new_results": [], "results": retained.copy(),
    "all315_product_fingerprints_before": before,
    "ledger_before": c.identity(ledger_before),
    "source_module_compilations": 0, "kernel_replay_invocations": 0,
    "retained_original_imported_examples": 5,
    "new_imported_example_file_invocations": 0,
}
receipt_path = tmp / (c.RUNTIME + "-full-imported-audits.json")
t.write_receipt(receipt_path, receipt)
try:
    for ordinal in c.SPEC["continuation_ordinals"]:
        row = inputs[ordinal]
        raw = t.regular_bytes(root, row["path"])
        c.validate_audit_source(t, row, raw)
        local = work / ("Audit" + str(ordinal) + ".lean")
        local.write_bytes(raw)
        command = ["lake", "env", "lean", str(local)]
        start = time.monotonic()
        remaining = deadline - start
        assert remaining > 0, "Imported continuation900-second deadline expired"
        receipt["new_imported_example_file_invocations"] += 1
        t.write_receipt(receipt_path, receipt)
        timed_out = False
        try:
            completed = subprocess.run(command, cwd=root / "lean", stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT,
                                       timeout=min(limits["audit_file_wall_seconds"], remaining), check=False)
            output, returncode = completed.stdout, completed.returncode
        except subprocess.TimeoutExpired as error:
            output, returncode, timed_out = error.stdout or b"", None, True
        log_path = work / ("Audit" + str(ordinal) + ".log")
        log_path.write_bytes(output)
        outcome = {"module": row["module"], "source": t.record(raw), "source_git_blob": row["git_blob"],
                   "endpoints": row["endpoints"], "explicit_arguments": row["explicit_arguments"],
                   "command": command, "returncode": returncode, "timed_out": timed_out,
                   "elapsed_seconds": time.monotonic() - start, "log": t.record(output)}
        receipt["new_results"].append({"ordinal": ordinal, "outcome": outcome})
        receipt["results"].append(outcome)
        t.write_receipt(receipt_path, receipt)
        print(json.dumps({"ordinal": ordinal, "origin": "CURRENT_IMPORTED_EXAMPLE_ONLY",
                          "outcome": outcome}, sort_keys=True))
        assert not timed_out and returncode == 0, row["module"]
    expected = {"Audit" + str(i) + ext for i in range(7) for ext in (".lean", ".log")}
    assert {p.name for p in work.iterdir()} == expected
    assert all(p.is_file() and not p.is_symlink() for p in work.iterdir())
    after = {name: t.installed_file_fingerprint(root, name) for name in products}
    assert after == before
    assert t.regular_bytes(root, t.LEDGER) == ledger_before
    assert time.monotonic() <= deadline, "Imported continuation900-second deadline expired"
    assert receipt["new_imported_example_file_invocations"] == 5 and len(receipt["new_results"]) == 5
    receipt["all315_product_fingerprints_after"] = after
    receipt["ledger_after"] = c.identity(ledger_before)
    receipt["current_full_example_count"] = 15
    receipt["full_example_count"] = 20
    receipt["status"] = "ALL_TWENTY_FULL_IMPORTED_EXAMPLES_COMPLETED_ACROSS_ORIGINAL202_AND_CONTINUATION"
    t.write_receipt(receipt_path, receipt)
    print(json.dumps({"status": receipt["status"], "retained_original_files": 2,
                      "retained_original_examples": 5, "current_files": 5, "current_examples": 15,
                      "source_module_compilations": 0, "kernel_replay_invocations": 0,
                      "protected_products": 315, "full_argument_total": 188}, sort_keys=True))
except BaseException as error:
    receipt["status"] = "FAILED_CLOSED"
    receipt["error"] = {"type": type(error).__name__, "message": str(error)}
    t.write_receipt(receipt_path, receipt)
    raise
