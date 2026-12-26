#!/usr/bin/env python3
"""Copy exact original post36 stage1 Gate20 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "1ff7bcf418ea7f304a2b9f98cf7e96f64a0c1a03"
RUN = 51975516174
JOB = 160699889409
ARTIFACT = 17922612162
NAME = "direct196-post36-stage1-isolated-51975516174-1"
SIZE = 646848231
ZIP_SHA = "0b527a3c5f46e8bf71efef0035288c5ba26dfdb96038b3e80999298f036b1a04"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post36-stage1-isolated/"
MEMBERS = (
    "targets/21_AZeroElevenFourLowETail/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_post17/original_pins.json",
    "parsed_imports.json",
    "completed36/staging_receipt.json",
    "full_high_original/receipt.json",
    "nineteen_resume/receipt.json",
    "targets/19_AZeroForkBareHighCover/execution.json",
    "targets/19_AZeroForkBareHighCover/target-0.json",
    "targets/19_AZeroForkBareHighCover/strict-build-0.log",
    "targets/19_AZeroForkBareHighCover/official-same-object-replay-0.log",
    "targets/19_AZeroForkBareHighCover/audit-imported-endpoints-0.log",
    "targets/19_AZeroForkBareHighCover/AuditTarget0.lean",
    "targets/19_AZeroForkBareHighCover/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroForkBareHighCover.lean",
    "payload/sources/P196/Direct196Overflow/AZeroForkBareHighCover.lean",
    "targets/20_AZeroBalanceSevenZeroTail/execution.json",
    "targets/20_AZeroBalanceSevenZeroTail/target-0.json",
    "targets/20_AZeroBalanceSevenZeroTail/strict-build-0.log",
    "targets/20_AZeroBalanceSevenZeroTail/official-same-object-replay-0.log",
    "targets/20_AZeroBalanceSevenZeroTail/audit-imported-endpoints-0.log",
    "targets/20_AZeroBalanceSevenZeroTail/AuditTarget0.lean",
    "targets/20_AZeroBalanceSevenZeroTail/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBalanceSevenZeroTail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBalanceSevenZeroTail.lean",
    "targets/21_AZeroElevenFourLowETail/execution.json",
    "audits/AZeroElevenFourLowETail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroElevenFourLowETail.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroForkBareHighCover.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBalanceSevenZeroTail.olean",
    "nineteen_resume/original-outputs.zip",
)
AUDIT_SHA = "b8a28cf68a8321b91d035449209b1e8b2d0fc054f85c3642e846aeb24fa862a5"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "ci/direct196-gate20-1ff7bcf4-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate20-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate20-original-failed.zip"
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
