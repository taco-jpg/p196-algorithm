#!/usr/bin/env python3
"""One guarded acquisition of nine exact original objects from the saved directory."""
from pathlib import Path
import hashlib, json, os, subprocess, sys
ROOT = Path(__file__).resolve().parent
EXPECTED_BRANCH = "research/d13-query12-successor-pilot-artifact-objects-ci"
PLAN_SHA = "87d8ec032e8b1d929cbec51b696e7fb6849547826e3e779cd28164207d706f74"
READER_SHA = "a95265d99dd5f96ad558332480930e8571e0b860133cc5768de1b3a1ad6bbe25"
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
assert plan["status"] == "PREPARED_SEPARATELY_GUARDED_OBJECTS_DIRECTORY_BOUND"
assert plan["phase"] == "objects" and plan["object_acquisition_budget"] == 9 and plan["range_request_budget"] == 27
directory = json.loads(read("directory/DIRECTORY_RECEIPT.json", plan["directory_receipt"]))
ledger = json.loads(read("directory/RANGE_LEDGER.json", plan["original_range_ledger"]))
assert directory["status"] == "DIRECTORY_ONLY_NO_OBJECT_ACQUISITION" and directory["whole_archive_hashed"] is False
assert directory["artifact_id"] == plan["artifact_id"] and directory["original_run"] == plan["original_run"]
assert directory["original_head"] == plan["original_head"] and directory["archive_bytes"] == plan["archive_bytes"]
assert directory["archive_digest_authenticated_metadata_only"] == plan["archive_digest_authenticated_metadata_only"]
assert directory["new_object_acquisitions"] == directory["old_object_acquisitions"] == directory["object_decodes"] == 0
assert directory["selected"] == [row["directory_entry"] for row in plan["objects"]]
assert len(ledger) == 2 and all(row["status"] == "RETURNED" for row in ledger)
assert ledger[1]["sha256"] == directory["central_directory_sha256"]
assert ledger[1]["bytes"] == directory["central_directory_bytes"]
assert ledger[1]["start"] == directory["central_directory_offset"]
assert plan["fresh_guard"] == "query12_successor_pilot_artifact_objects01" and plan["root_activation_only"]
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
    assert target["object_sha256"] == row["object_sha256"]
    entry = directory["selected"][i]
    assert row["object_bytes"] == entry["object_bytes"] and 0 < row["object_bytes"] <= 33554432
    assert row["crc32"] == entry["crc32"] and entry["expected_object_sha256"] == row["object_sha256"]
    assert entry["module"] == row["module"] and entry["name"] == row["member"]
    assert entry["method"] == 8 and entry["flags"] == 8
    assert row["length_status"] == "BOUND_TO_SAVED_ORIGINAL_DIRECTORY"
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
assert plan["original_limits"] == {"object_bytes": 33554432, "text_bytes": 8388608,
    "cpu_seconds": 1200, "wall_seconds": 1210, "address_space_bytes": 8589934592, "threads": 1}
assert plan["original_metadata_custody"]["repeated_original_directory_ranges"] == 0
assert plan["original_metadata_custody"]["new_small_metadata_transfers_in_this_phase"] == 0
tmp = Path(os.environ["RUNNER_TEMP"]) / "d13-query12-successor-pilot-artifact-objects-objects"
tmp.mkdir(parents=True, exist_ok=True)
with (tmp / "OBJECTS_GUARD.json").open("x") as guard:
    json.dump({"guard": plan["fresh_guard"], "body_entered_once": True, "original_run": plan["original_run"],
               "artifact_id": plan["artifact_id"], "object_acquisition_budget": 9}, guard)
affinity = sorted(os.sched_getaffinity(0))
assert affinity
os.sched_setaffinity(0, {affinity[0]})
relative = "reports/research/Query12SuccessorPilotArtifactObjects/" + os.environ["GITHUB_RUN_ID"] + "_1_objects"
out = Path(relative)
assert not out.exists()
try:
    with (tmp / "driver.log").open("xb") as log:
        result = subprocess.run([sys.executable, str(ROOT / "selective_reader.py"), "--phase", "objects",
                                 "--plan", str(ROOT / "PLAN.json"), "--directory", str(ROOT / "directory/DIRECTORY_RECEIPT.json"),
                                 "--output", str(out)],
                                stdout=log, stderr=subprocess.STDOUT, timeout=1210)
    code = result.returncode
except subprocess.TimeoutExpired:
    code = 124
out.mkdir(parents=True, exist_ok=True)
(out / "DRIVER_RESULT.json").write_text(json.dumps({"exit_code": code, "phase": "objects", "original_run": plan["original_run"],
    "artifact_id": plan["artifact_id"], "object_acquisition_budget": 9, "old_object_acquisitions": 0,
    "actual_counts_from": "TRANSPORT_RESULT.json_and_preserved_per_object_intents",
    "proof_execution": False, "automatic_retry": False}, indent=2) + "\n")
if (tmp / "driver.log").exists():
    (out / "driver.log").write_bytes((tmp / "driver.log").read_bytes())
print(json.dumps({"report": relative, "exit_code": code, "object_acquisition_budget": 9, "proof_execution": False}), flush=True)
raise SystemExit(code)
