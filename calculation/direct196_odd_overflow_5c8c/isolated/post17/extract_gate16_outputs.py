#!/usr/bin/env python3
"""Copy exact original post17 Gate16 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "171e64fb75fe6163debbe4ab703edd04a916178d"
RUN = 51859919726
JOB = 160332258061
ARTIFACT = 17876608745
NAME = "direct196-post17-36-isolated-51859919726-1"
SIZE = 337958710
ZIP_SHA = "63af88dca69a17f67125ea66d0962623e98da5e1c39790e07c2a196c3d4e47eb"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post17-36-isolated/"
MEMBERS = (
    "targets/33_AZeroSevenRetainedLocalLoop/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/30_AZeroSevenRetainedContinuation/execution.json",
    "targets/30_AZeroSevenRetainedContinuation/target-0.json",
    "targets/30_AZeroSevenRetainedContinuation/strict-build-0.log",
    "targets/30_AZeroSevenRetainedContinuation/official-same-object-replay-0.log",
    "targets/30_AZeroSevenRetainedContinuation/audit-imported-endpoints-0.log",
    "targets/30_AZeroSevenRetainedContinuation/AuditTarget0.lean",
    "targets/30_AZeroSevenRetainedContinuation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSevenRetainedContinuation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedContinuation.lean",
    "targets/31_AZeroSevenRetainedZeroContinuation/execution.json",
    "targets/31_AZeroSevenRetainedZeroContinuation/target-0.json",
    "targets/31_AZeroSevenRetainedZeroContinuation/strict-build-0.log",
    "targets/31_AZeroSevenRetainedZeroContinuation/official-same-object-replay-0.log",
    "targets/31_AZeroSevenRetainedZeroContinuation/audit-imported-endpoints-0.log",
    "targets/31_AZeroSevenRetainedZeroContinuation/AuditTarget0.lean",
    "targets/31_AZeroSevenRetainedZeroContinuation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSevenRetainedZeroContinuation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedZeroContinuation.lean",
    "targets/32_AZeroSevenRetainedTwoTrap/execution.json",
    "targets/32_AZeroSevenRetainedTwoTrap/target-0.json",
    "targets/32_AZeroSevenRetainedTwoTrap/strict-build-0.log",
    "targets/32_AZeroSevenRetainedTwoTrap/official-same-object-replay-0.log",
    "targets/32_AZeroSevenRetainedTwoTrap/audit-imported-endpoints-0.log",
    "targets/32_AZeroSevenRetainedTwoTrap/AuditTarget0.lean",
    "targets/32_AZeroSevenRetainedTwoTrap/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSevenRetainedTwoTrap.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedTwoTrap.lean",
    "targets/33_AZeroSevenRetainedLocalLoop/execution.json",
    "audits/AZeroSevenRetainedLocalLoop.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedLocalLoop.lean",
    "complete_resume/receipt.json",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroSevenRetainedContinuation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroSevenRetainedZeroContinuation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroSevenRetainedTwoTrap.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "a0d427b7d26440468f5f46c685ec6cef62f47d2d363135e2ba99e1a92e6a09ac"

NESTED_MEMBER = "complete_resume/original-outputs.zip"
NESTED_BYTES = 16782031
NESTED_SHA = "975856002456a94d634c962361172be229ede65495b67682744ba50d5b91932c"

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
    out = Path(os.environ["RUNNER_TEMP"]) / "post17-gate16-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post17-gate16-original-failed.zip"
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
            if member == NESTED_MEMBER:
                need(info.file_size == NESTED_BYTES, "exact historical container size")
            else:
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
            if member == NESTED_MEMBER:
                need(total == NESTED_BYTES and h.hexdigest() == NESTED_SHA,
                     "exact immutable historical container bytes")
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
