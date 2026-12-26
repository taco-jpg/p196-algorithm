#!/usr/bin/env python3
"""First directory-metadata transport only. The object phase has no binding or invocation here."""
from pathlib import Path
import hashlib, json, os, subprocess, sys
ROOT = Path(__file__).resolve().parent
EXPECTED_BRANCH = "research/d13-query12-successor-pilot-artifact-directory-ci"
PLAN_SHA = "fab63127cba514bef794c7d6d25a92912d55c574d036668d13d9e4cb9d623802"
READER_SHA = "d33d134286748cc5288a8a5d561637911b34600b1336dc01118ef6c6692a0694"
LIMIT = 8 * 1024 * 1024
def read(name, pin=None):
    path = ROOT / name
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert len(raw) <= LIMIT
    if pin is not None:
        assert hashlib.sha256(raw).hexdigest() == pin["sha256"] and len(raw) == pin["bytes"]
    return raw
assert os.environ["GITHUB_REF_NAME"] == os.environ["EXPECTED_BRANCH"] == EXPECTED_BRANCH
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"
raw = read("PLAN.json")
assert hashlib.sha256(raw).hexdigest() == PLAN_SHA
plan = json.loads(raw)
assert plan["phase"] == "directory" and plan["object_acquisition_budget"] == 0 and plan["directory_receipt"] is None
assert plan["fresh_guard"] == "query12_successor_pilot_artifact_directory01" and plan["root_activation_only"]
assert hashlib.sha256(read("selective_reader.py", plan["reader"])).hexdigest() == READER_SHA
master = json.loads(read("original/strict-object-verification.json", plan["original_master"]))
assert master["status"] == "passed" and master["source_commit"] == plan["original_head"]
assert master["manifest_sha256"] == plan["original_caller"]["sha256"]
assert plan["original_caller"]["bytes"] == 8588277
assert master["all_input_bytes_unchanged"] and master["strict_objects_and_replayed_objects_identical"]
names = [row["module"] for row in plan["objects"]]
assert len(names) == len(set(names)) == 9
assert master["target_order"] == master["completed_targets"] == names
audits = 0
for i, row in enumerate(plan["objects"]):
    target = json.loads(read("original/target-" + str(i) + ".json", row["original_target"]))
    assert target == master["targets"][row["module"]] and target["status"] == "passed" and target["stage"] == "complete"
    assert target["object_sha256"] == row["object_sha256"] and row["object_bytes"] is None and row["crc32"] is None
    assert row["member"] == "payload/" + master["target_source_bindings"][row["module"]]["object"]
    assert row["module"] not in master["modules"] and target["completed_predecessors"] == names[:i]
    for field in ("build", "replay", "endpoint_audit"):
        assert target[field]["exit_code"] == 0 and target[field]["status"] == "passed" and not target[field]["wall_timeout"]
    for flag in ("source_unchanged", "object_unchanged", "object_unchanged_after_replay", "strict_object_and_replayed_object_identical"):
        assert target[flag] is True
    assert target["endpoints"] == row["endpoints"] and set(target["axioms"]) == set(row["endpoints"])
    assert all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in target["axioms"].values())
    audits += len(row["endpoints"])
assert audits == 21 and plan["old_object_acquisition_budget"] == 0 and plan["whole_archive_hashed"] is False
tmp = Path(os.environ["RUNNER_TEMP"]) / "d13-query12-successor-pilot-artifact-directory-directory"
tmp.mkdir(parents=True, exist_ok=True)
with (tmp / "DIRECTORY_GUARD.json").open("x") as guard:
    json.dump({"guard": plan["fresh_guard"], "body_entered_once": True, "original_run": plan["original_run"],
               "artifact_id": plan["artifact_id"], "object_acquisition_budget": 0}, guard)
affinity = sorted(os.sched_getaffinity(0))
assert affinity
os.sched_setaffinity(0, {affinity[0]})
relative = "reports/research/Query12SuccessorPilotArtifactDirectory/" + os.environ["GITHUB_RUN_ID"] + "_1_directory"
out = Path(relative)
assert not out.exists()
try:
    with (tmp / "driver.log").open("xb") as log:
        result = subprocess.run([sys.executable, str(ROOT / "selective_reader.py"), "--phase", "directory",
                                 "--plan", str(ROOT / "PLAN.json"), "--output", str(out)],
                                stdout=log, stderr=subprocess.STDOUT, timeout=1210)
    code = result.returncode
except subprocess.TimeoutExpired:
    code = 124
out.mkdir(parents=True, exist_ok=True)
(out / "DRIVER_RESULT.json").write_text(json.dumps({"exit_code": code, "phase": "directory", "original_run": plan["original_run"],
    "artifact_id": plan["artifact_id"], "new_object_acquisitions": 0, "old_object_acquisitions": 0, "proof_execution": False}, indent=2) + "\n")
if (tmp / "driver.log").exists():
    (out / "driver.log").write_bytes((tmp / "driver.log").read_bytes())
print(json.dumps({"report": relative, "exit_code": code, "object_acquisitions": 0, "proof_execution": False}), flush=True)
raise SystemExit(code)
