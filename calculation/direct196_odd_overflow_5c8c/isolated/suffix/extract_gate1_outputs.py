#!/usr/bin/env python3
"""Copy exact original partial suffix outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "c3d10c594a1685fc89914440265ab8298936f19d"
RUN = 51728281200
JOB = 159911042609
ARTIFACT = 17825503065
NAME = "direct196-suffix19-isolated-51728281200-1"
SIZE = 89685377
ZIP_SHA = "200ef1a8baf9a3f9409cf83219941713c23f3df24d327211ae276b2f0c2b36b4"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "suffix19-isolated/"
MEMBERS = (
    "targets/07_AZeroHighGTrapEntryActual/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/00_AZeroHighGBinaryTail/target-0.json",
    "targets/00_AZeroHighGBinaryTail/execution.json",
    "targets/00_AZeroHighGBinaryTail/strict-build-0.log",
    "targets/00_AZeroHighGBinaryTail/official-same-object-replay-0.log",
    "targets/00_AZeroHighGBinaryTail/audit-imported-endpoints-0.log",
    "targets/00_AZeroHighGBinaryTail/AuditTarget0.lean",
    "targets/00_AZeroHighGBinaryTail/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighGBinaryTail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighGBinaryTail.lean",
    "targets/01_AZeroHighGBinaryTailActual/target-0.json",
    "targets/01_AZeroHighGBinaryTailActual/execution.json",
    "targets/01_AZeroHighGBinaryTailActual/strict-build-0.log",
    "targets/01_AZeroHighGBinaryTailActual/official-same-object-replay-0.log",
    "targets/01_AZeroHighGBinaryTailActual/audit-imported-endpoints-0.log",
    "targets/01_AZeroHighGBinaryTailActual/AuditTarget0.lean",
    "targets/01_AZeroHighGBinaryTailActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighGBinaryTailActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighGBinaryTailActual.lean",
    "targets/02_AZeroLowFBinaryTail/target-0.json",
    "targets/02_AZeroLowFBinaryTail/execution.json",
    "targets/02_AZeroLowFBinaryTail/strict-build-0.log",
    "targets/02_AZeroLowFBinaryTail/official-same-object-replay-0.log",
    "targets/02_AZeroLowFBinaryTail/audit-imported-endpoints-0.log",
    "targets/02_AZeroLowFBinaryTail/AuditTarget0.lean",
    "targets/02_AZeroLowFBinaryTail/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowFBinaryTail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowFBinaryTail.lean",
    "targets/03_AZeroLowFBinaryTailActual/target-0.json",
    "targets/03_AZeroLowFBinaryTailActual/execution.json",
    "targets/03_AZeroLowFBinaryTailActual/strict-build-0.log",
    "targets/03_AZeroLowFBinaryTailActual/official-same-object-replay-0.log",
    "targets/03_AZeroLowFBinaryTailActual/audit-imported-endpoints-0.log",
    "targets/03_AZeroLowFBinaryTailActual/AuditTarget0.lean",
    "targets/03_AZeroLowFBinaryTailActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowFBinaryTailActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowFBinaryTailActual.lean",
    "targets/04_AZeroBinaryThirteen/target-0.json",
    "targets/04_AZeroBinaryThirteen/execution.json",
    "targets/04_AZeroBinaryThirteen/strict-build-0.log",
    "targets/04_AZeroBinaryThirteen/official-same-object-replay-0.log",
    "targets/04_AZeroBinaryThirteen/audit-imported-endpoints-0.log",
    "targets/04_AZeroBinaryThirteen/AuditTarget0.lean",
    "targets/04_AZeroBinaryThirteen/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryThirteen.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryThirteen.lean",
    "targets/05_AZeroBinaryThirteenActual/target-0.json",
    "targets/05_AZeroBinaryThirteenActual/execution.json",
    "targets/05_AZeroBinaryThirteenActual/strict-build-0.log",
    "targets/05_AZeroBinaryThirteenActual/official-same-object-replay-0.log",
    "targets/05_AZeroBinaryThirteenActual/audit-imported-endpoints-0.log",
    "targets/05_AZeroBinaryThirteenActual/AuditTarget0.lean",
    "targets/05_AZeroBinaryThirteenActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryThirteenActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryThirteenActual.lean",
    "targets/06_AZeroHighGTrapEntry/target-0.json",
    "targets/06_AZeroHighGTrapEntry/execution.json",
    "targets/06_AZeroHighGTrapEntry/strict-build-0.log",
    "targets/06_AZeroHighGTrapEntry/official-same-object-replay-0.log",
    "targets/06_AZeroHighGTrapEntry/audit-imported-endpoints-0.log",
    "targets/06_AZeroHighGTrapEntry/AuditTarget0.lean",
    "targets/06_AZeroHighGTrapEntry/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighGTrapEntry.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighGTrapEntry.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroHighGBinaryTail.olean",
    "payload/lib/P196/Direct196Overflow/AZeroHighGBinaryTailActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowFBinaryTail.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowFBinaryTailActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryThirteen.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryThirteenActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroHighGTrapEntry.olean",
)
AUDIT_SHA = "bc132c01185f4f266d0616b2224133857c28216697da45cb231a5896f9cac3e4"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-suffix-outputs1-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "suffix19-isolated1-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "suffix19-isolated1-original-failed.zip"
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
    receipt = {"status": "EXACT_PARTIAL_RUN_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
