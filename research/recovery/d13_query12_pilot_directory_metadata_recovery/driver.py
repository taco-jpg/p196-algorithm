#!/usr/bin/env python3
"""One new metadata-artifact transfer only; the original saved host download remains retained."""
from pathlib import Path
import hashlib, json, os, subprocess, sys

ROOT = Path(__file__).resolve().parent
EXPECTED_BRANCH = "research/d13-query12-pilot-directory-metadata-recovery-ci"
ORIGINAL_HEAD = "77f8667b1e90e7a4f93de7a4c6c4576fcf9b1e58"
PLAN_SHA = "4a4a33baf90e02482a2d574a8fc4e81095f37548c88762e1d0a1d33a27492316"
READER_SHA = "8df3651b54338c4a0349f7ecc7100c3dcaac6040197ee598c4299ecf7b70346c"
TEXT_LIMIT = 8 * 1024 * 1024

def need(test, message):
    if not test:
        raise RuntimeError(message)

def read(name, pin=None):
    path = ROOT / name
    need(path.is_file() and not path.is_symlink(), "Missing or linked frozen metadata input")
    raw = path.read_bytes()
    need(len(raw) <= TEXT_LIMIT, "Frozen text exceeds unchanged bound")
    if pin is not None:
        need(len(raw) == pin["bytes"] and hashlib.sha256(raw).hexdigest() == pin["sha256"], "Frozen input identity mismatch")
    return raw

need(os.environ["GITHUB_REF_NAME"] == os.environ["EXPECTED_BRANCH"] == EXPECTED_BRANCH, "Unexpected recovery branch")
need(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Recovery cannot be rerun")
need(subprocess.run(["git", "rev-parse", "HEAD"], check=True, text=True, stdout=subprocess.PIPE).stdout.strip() ==
     os.environ["GITHUB_SHA"], "Checked-out source mismatch")
need(subprocess.run(["git", "rev-parse", "HEAD^"], check=True, text=True, stdout=subprocess.PIPE).stdout.strip() ==
     ORIGINAL_HEAD, "Recovery must directly preserve the original directory candidate ancestry")
raw = read("PLAN.json")
need(hashlib.sha256(raw).hexdigest() == PLAN_SHA, "Frozen plan digest mismatch")
plan = json.loads(raw)
need(plan["guard"] == "query12_successor_pilot_directory_metadata_recovery01" and plan["root_activation_only"] is True,
     "Wrong recovery guard owner")
need(plan["recovery_metadata_transfer_budget"] == 1 and plan["total_metadata_transfer_ordinal"] == 2 and
     all(plan[k] == 0 for k in ("original_archive_download_budget", "original_range_request_budget",
                               "new_object_acquisition_budget", "old_object_acquisition_budget", "object_decode_budget")),
     "Recovery scope mismatch")
need(hashlib.sha256(read("recover_metadata.py", plan["reader"])).hexdigest() == READER_SHA, "Frozen recovery source mismatch")
read("publish_lane.py", plan["publisher"])
custody = json.loads(read("original/FIRST_CUSTODY.json", plan["first_host_custody"]))
need(custody["run_id"] == 51924721012 and custody["job_id"] == 160539955902 and custody["head"] == ORIGINAL_HEAD and
     custody["artifact"]["id"] == 17902872415 and custody["artifact"]["bytes"] == 66631 and
     custody["artifact"]["sha256"] == "51698dd237b313805bbde63f65ecfd112d50daa73dca94aac1752c692dee4ce1" and
     custody["download_invocations"] == 1 and custody["decode_invocations"] == 0 and
     custody["saved_file_reference_retained_privately"] is True, "First retained host custody mismatch")
read("original/DIRECTORY_HANDOFF.json", plan["original_directory_handoff"])
read("original/DIRECTORY_PLAN.json", plan["original_directory_plan"])
read("original/ORIGINAL_JOB.log", plan["original_directory_job_log"])
relative = "reports/research/Query12PilotDirectoryMetadataRecovery/" + os.environ["GITHUB_RUN_ID"] + "_1_metadata"
out = Path(relative)
tmp = Path(os.environ["RUNNER_TEMP"]) / "d13-query12-pilot-directory-metadata-recovery-metadata"
need(not out.exists() and not tmp.exists(), "Recovery outputs already exist before guard consumption")
tmp.mkdir(parents=True, exist_ok=False)
with (tmp / "METADATA_RECOVERY_GUARD.json").open("x") as guard:
    json.dump({"guard": plan["guard"], "body_entered_once": True, "artifact_id": 17902872415,
               "recovery_metadata_transfer_budget": 1, "total_metadata_transfer_ordinal": 2,
               "first_host_download_retained": True, "original_range_request_budget": 0,
               "original_object_acquisition_budget": 0, "proof_execution": False}, guard)
try:
    with (tmp / "driver.log").open("xb") as log:
        completed = subprocess.run([sys.executable, str(ROOT / "recover_metadata.py"), "--plan",
                                    str(ROOT / "PLAN.json"), "--output", str(out)],
                                   stdout=log, stderr=subprocess.STDOUT, timeout=1210)
    code = completed.returncode
except subprocess.TimeoutExpired:
    code = 124
except BaseException:
    code = 125
out.mkdir(parents=True, exist_ok=True)
result = {"exit_code": code, "metadata_artifact_id": 17902872415, "original_directory_run": 51924721012,
          "second_metadata_transfer_authorized": True, "original_range_requests": 0,
          "original_object_acquisitions": 0, "proof_execution": False, "automatic_retry": False}
with (out / "DRIVER_RESULT.json").open("x") as stream:
    json.dump(result, stream, indent=2)
    stream.write("\n")
log_path = tmp / "driver.log"
if log_path.exists():
    log_raw = log_path.read_bytes()
    need(len(log_raw) <= TEXT_LIMIT, "Driver log exceeds unchanged text bound")
    with (out / "driver.log").open("xb") as stream:
        stream.write(log_raw)
print(json.dumps({"report": relative, **result}), flush=True)
raise SystemExit(code)
