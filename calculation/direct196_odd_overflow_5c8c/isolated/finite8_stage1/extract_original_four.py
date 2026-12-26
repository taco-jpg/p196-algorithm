#!/usr/bin/env python3
"""Copy only the four completed original finite8 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "dc2880adb7f49fa19465cca9f065972efcda562d"
RUN = 52012378792
JOB = 160817531430
ARTIFACT = 17937093546
NAME = "direct196-finite8-stage-isolated-52012378792-1"
SIZE = 457939498
ZIP_SHA = "2106e05d951ff8b67637b0eeceb17c347648206f946ede6b26e2c97a9e65906f"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "finite8-stage-isolated/"
MEMBERS = (
    "targets/04_AZeroProductChoiceCompleteness/strict-build-0.log",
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
    "targets/00_AZeroFoldedPredecessorExperiment/execution.json",
    "targets/00_AZeroFoldedPredecessorExperiment/target-0.json",
    "targets/00_AZeroFoldedPredecessorExperiment/strict-build-0.log",
    "targets/00_AZeroFoldedPredecessorExperiment/official-same-object-replay-0.log",
    "targets/00_AZeroFoldedPredecessorExperiment/audit-imported-endpoints-0.log",
    "targets/00_AZeroFoldedPredecessorExperiment/AuditTarget0.lean",
    "targets/00_AZeroFoldedPredecessorExperiment/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroFoldedPredecessorExperiment.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFoldedPredecessorExperiment.lean",
    "targets/01_AZeroMinimalWidthExperiment/execution.json",
    "targets/01_AZeroMinimalWidthExperiment/target-0.json",
    "targets/01_AZeroMinimalWidthExperiment/strict-build-0.log",
    "targets/01_AZeroMinimalWidthExperiment/official-same-object-replay-0.log",
    "targets/01_AZeroMinimalWidthExperiment/audit-imported-endpoints-0.log",
    "targets/01_AZeroMinimalWidthExperiment/AuditTarget0.lean",
    "targets/01_AZeroMinimalWidthExperiment/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroMinimalWidthExperiment.lean",
    "payload/sources/P196/Direct196Overflow/AZeroMinimalWidthExperiment.lean",
    "targets/02_AZeroMinimalPrefixCarryProduct/execution.json",
    "targets/02_AZeroMinimalPrefixCarryProduct/target-0.json",
    "targets/02_AZeroMinimalPrefixCarryProduct/strict-build-0.log",
    "targets/02_AZeroMinimalPrefixCarryProduct/official-same-object-replay-0.log",
    "targets/02_AZeroMinimalPrefixCarryProduct/audit-imported-endpoints-0.log",
    "targets/02_AZeroMinimalPrefixCarryProduct/AuditTarget0.lean",
    "targets/02_AZeroMinimalPrefixCarryProduct/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroMinimalPrefixCarryProduct.lean",
    "payload/sources/P196/Direct196Overflow/AZeroMinimalPrefixCarryProduct.lean",
    "targets/03_AZeroTenRowCentreCounterpath/execution.json",
    "targets/03_AZeroTenRowCentreCounterpath/target-0.json",
    "targets/03_AZeroTenRowCentreCounterpath/strict-build-0.log",
    "targets/03_AZeroTenRowCentreCounterpath/official-same-object-replay-0.log",
    "targets/03_AZeroTenRowCentreCounterpath/audit-imported-endpoints-0.log",
    "targets/03_AZeroTenRowCentreCounterpath/AuditTarget0.lean",
    "targets/03_AZeroTenRowCentreCounterpath/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenRowCentreCounterpath.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenRowCentreCounterpath.lean",
    "targets/04_AZeroProductChoiceCompleteness/execution.json",
    "targets/04_AZeroProductChoiceCompleteness/target-0.json",
    "audits/AZeroProductChoiceCompleteness.lean",
    "payload/sources/P196/Direct196Overflow/AZeroProductChoiceCompleteness.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroFoldedPredecessorExperiment.olean",
    "payload/lib/P196/Direct196Overflow/AZeroMinimalWidthExperiment.olean",
    "payload/lib/P196/Direct196Overflow/AZeroMinimalPrefixCarryProduct.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenRowCentreCounterpath.olean",
)
AUDIT_SHA = "756c3361771498436185e61ca65c86d3b39ba8ddb66cfd9b9543821a18fb7911"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "ci/direct196-finite8-original4-dc2880ad-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "finite8-original-four-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "finite8-original-four-failed.zip"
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
