#!/usr/bin/env python3
"""Copy exact original post36 stage1 Gate3 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "1a9533cf18b641448d28797edd065011f3b46324"
RUN = 51875073175
JOB = 160381006243
ARTIFACT = 17882648332
NAME = "direct196-post36-stage1-isolated-51875073175-1"
SIZE = 458298407
ZIP_SHA = "53247d486c6ecad8419f56148856f8732e31e13d0c9b0864346db31499393c21"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post36-stage1-isolated/"
MEMBERS = (
    "targets/04_AZeroZeroOneNineRun/strict-build-0.log",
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
    "targets/00_AZeroZeroOneNineExit/execution.json",
    "targets/00_AZeroZeroOneNineExit/target-0.json",
    "targets/00_AZeroZeroOneNineExit/strict-build-0.log",
    "targets/00_AZeroZeroOneNineExit/official-same-object-replay-0.log",
    "targets/00_AZeroZeroOneNineExit/audit-imported-endpoints-0.log",
    "targets/00_AZeroZeroOneNineExit/AuditTarget0.lean",
    "targets/00_AZeroZeroOneNineExit/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroZeroOneNineExit.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineExit.lean",
    "targets/01_AZeroZeroOneNineBalance/execution.json",
    "targets/01_AZeroZeroOneNineBalance/target-0.json",
    "targets/01_AZeroZeroOneNineBalance/strict-build-0.log",
    "targets/01_AZeroZeroOneNineBalance/official-same-object-replay-0.log",
    "targets/01_AZeroZeroOneNineBalance/audit-imported-endpoints-0.log",
    "targets/01_AZeroZeroOneNineBalance/AuditTarget0.lean",
    "targets/01_AZeroZeroOneNineBalance/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroZeroOneNineBalance.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineBalance.lean",
    "targets/02_AZeroZeroOneNineTail/execution.json",
    "targets/02_AZeroZeroOneNineTail/target-0.json",
    "targets/02_AZeroZeroOneNineTail/strict-build-0.log",
    "targets/02_AZeroZeroOneNineTail/official-same-object-replay-0.log",
    "targets/02_AZeroZeroOneNineTail/audit-imported-endpoints-0.log",
    "targets/02_AZeroZeroOneNineTail/AuditTarget0.lean",
    "targets/02_AZeroZeroOneNineTail/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroZeroOneNineTail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineTail.lean",
    "targets/03_AZeroZeroOneFullExit/execution.json",
    "targets/03_AZeroZeroOneFullExit/target-0.json",
    "targets/03_AZeroZeroOneFullExit/strict-build-0.log",
    "targets/03_AZeroZeroOneFullExit/official-same-object-replay-0.log",
    "targets/03_AZeroZeroOneFullExit/audit-imported-endpoints-0.log",
    "targets/03_AZeroZeroOneFullExit/AuditTarget0.lean",
    "targets/03_AZeroZeroOneFullExit/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroZeroOneFullExit.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneFullExit.lean",
    "targets/04_AZeroZeroOneNineRun/execution.json",
    "audits/AZeroZeroOneNineRun.lean",
    "payload/sources/P196/Direct196Overflow/AZeroZeroOneNineRun.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneNineExit.olean",
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneNineBalance.olean",
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneNineTail.olean",
    "payload/lib/P196/Direct196Overflow/AZeroZeroOneFullExit.olean",
)
AUDIT_SHA = "bbbcc5b1061c69246c2226e1ff62017f9133d02737349c601073d1d2f4c61be7"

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
    out = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate3-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post36-stage1-gate3-original-failed.zip"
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
