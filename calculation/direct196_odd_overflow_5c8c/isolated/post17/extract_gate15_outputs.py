#!/usr/bin/env python3
"""Copy exact original post17 Gate15 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "5a7da6ae49991fba9452815e6fb43f6c14210763"
RUN = 51855608530
JOB = 160318406742
ARTIFACT = 17875742224
NAME = "direct196-post17-36-isolated-51855608530-1"
SIZE = 318266126
ZIP_SHA = "b398916f2c080df2911fa124216dbd3f91caf65158efa32766fb7adef2ec5533"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post17-36-isolated/"
MEMBERS = (
    "targets/30_AZeroSevenRetainedContinuation/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/26_AZeroFourteenNineNext/execution.json",
    "targets/26_AZeroFourteenNineNext/target-0.json",
    "targets/26_AZeroFourteenNineNext/strict-build-0.log",
    "targets/26_AZeroFourteenNineNext/official-same-object-replay-0.log",
    "targets/26_AZeroFourteenNineNext/audit-imported-endpoints-0.log",
    "targets/26_AZeroFourteenNineNext/AuditTarget0.lean",
    "targets/26_AZeroFourteenNineNext/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroFourteenNineNext.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFourteenNineNext.lean",
    "targets/27_AZeroLowHUpperNineActual/execution.json",
    "targets/27_AZeroLowHUpperNineActual/target-0.json",
    "targets/27_AZeroLowHUpperNineActual/strict-build-0.log",
    "targets/27_AZeroLowHUpperNineActual/official-same-object-replay-0.log",
    "targets/27_AZeroLowHUpperNineActual/audit-imported-endpoints-0.log",
    "targets/27_AZeroLowHUpperNineActual/AuditTarget0.lean",
    "targets/27_AZeroLowHUpperNineActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHUpperNineActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHUpperNineActual.lean",
    "targets/28_AZeroLowHDoubleNineActual/execution.json",
    "targets/28_AZeroLowHDoubleNineActual/target-0.json",
    "targets/28_AZeroLowHDoubleNineActual/strict-build-0.log",
    "targets/28_AZeroLowHDoubleNineActual/official-same-object-replay-0.log",
    "targets/28_AZeroLowHDoubleNineActual/audit-imported-endpoints-0.log",
    "targets/28_AZeroLowHDoubleNineActual/AuditTarget0.lean",
    "targets/28_AZeroLowHDoubleNineActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHDoubleNineActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHDoubleNineActual.lean",
    "targets/29_AZeroLowHUpperFourActual/execution.json",
    "targets/29_AZeroLowHUpperFourActual/target-0.json",
    "targets/29_AZeroLowHUpperFourActual/strict-build-0.log",
    "targets/29_AZeroLowHUpperFourActual/official-same-object-replay-0.log",
    "targets/29_AZeroLowHUpperFourActual/audit-imported-endpoints-0.log",
    "targets/29_AZeroLowHUpperFourActual/AuditTarget0.lean",
    "targets/29_AZeroLowHUpperFourActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHUpperFourActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHUpperFourActual.lean",
    "targets/30_AZeroSevenRetainedContinuation/execution.json",
    "audits/AZeroSevenRetainedContinuation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedContinuation.lean",
    "complete_resume/receipt.json",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroFourteenNineNext.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHUpperNineActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHDoubleNineActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHUpperFourActual.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "83bdb9ddf3c58f71583e2ed7834a58c61e0f65714cb781a173978bb3221957b0"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-suffix-outputs5-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "post17-gate15-original-outputs"
    need(not out.exists(), "fresh bounded output")
    out.mkdir()
    api = "https://api.github.com/repos/" + REPO
    meta = {}
    for label, endpoint in (("artifact", "/actions/artifacts/" + str(ARTIFACT)),
                            ("run", "/actions/runs/" + str(RUN)),
                            ("job", "/actions/jobs/" + str(JOB))):
        raw = reader.get(api + endpoint)
        (out / (label + ".original.json")).write_bytes(raw)
        meta[label] = json.loads(raw)
    a, r, j = meta["artifact"], meta["run"], meta["job"]
    need(a["id"] == ARTIFACT and a["name"] == NAME and a["size_in_bytes"] == SIZE
         and a["digest"] == "sha256:" + ZIP_SHA and not a["expired"]
         and a["workflow_run"]["id"] == RUN and a["workflow_run"]["head_sha"] == SOURCE,
         "exact completed artifact")
    need(r["id"] == RUN and r["head_sha"] == SOURCE and r["run_attempt"] == 1
         and r["status"] == "completed" and r["conclusion"] == "failure",
         "exact completed run")
    need(j["id"] == JOB and j["run_id"] == RUN and j["status"] == "completed"
         and j["conclusion"] == "failure", "exact completed job")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "post17-gate15-original-failed.zip"
    need(not archive.exists(), "fresh original archive copy")
    archive.write_bytes(raw)
    del raw
    records = []
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) <= 10000 and len(names) == len(set(names)), "bounded unique ZIP paths")
        for member in MEMBERS:
            full = PREFIX + member
            need(z.getinfo(full).file_size <= 1048576, "bounded original diagnostic")
            data = z.read(full)
            if member == MEMBERS[0]:
                need(sha(data) == AUDIT_SHA, "original failed strict log identity")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            record = {"member": full, "bytes": len(data), "sha256": sha(data)}
            records.append(record)
            print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(record, sort_keys=True), flush=True)
            print(data.decode("utf-8"), end="", flush=True)
            if not data.endswith(b"\n"):
                print(flush=True)
            print("END_ORIGINAL_DIAGNOSTIC " + full, flush=True)
        for member in BINARY_MEMBERS:
            full = PREFIX + member
            info = z.getinfo(full)
            need(0 < info.file_size <= 16 * 1048576, "bounded exact original binary input")
            dest = out / member
            dest.parent.mkdir(parents=True, exist_ok=True)
            h = hashlib.sha256()
            total = 0
            with z.open(full) as source, dest.open("xb") as target:
                while True:
                    data = source.read(1048576)
                    if not data:
                        break
                    total += len(data)
                    need(total <= info.file_size, "declared input size")
                    h.update(data)
                    target.write(data)
            need(total == info.file_size, "complete original input")
            record = {"member": full, "bytes": total, "sha256": h.hexdigest()}
            records.append(record)
            print("ORIGINAL_BINARY_INPUT " + json.dumps(record, sort_keys=True), flush=True)
    receipt = {"status": "EXACT_FAILED_RUN_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
