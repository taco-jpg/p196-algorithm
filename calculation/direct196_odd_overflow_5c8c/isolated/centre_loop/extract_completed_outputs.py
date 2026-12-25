#!/usr/bin/env python3
"""Copy exact original completed centre-loop outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "cea6e57ea7a6f328e23b986a4615fc35d7e4a916"
RUN = 51725675199
JOB = 159902604371
ARTIFACT = 17825785145
NAME = "direct196-centreloop-isolated-51725675199-1"
SIZE = 92176134
ZIP_SHA = "68cb5ead44264e3e8776de4e778ba9d4c08c2a7d1c8a258187e50dfa2dfb131c"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "centreloop-isolated/"
MEMBERS = (
    "audits/AZeroBinaryTailFifteenActualCenter.lean",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "complete_resume/receipt.json",
    "targets/05_AZeroBinaryTailFifteenActualCenter/target-0.json",
    "targets/05_AZeroBinaryTailFifteenActualCenter/execution.json",
    "targets/05_AZeroBinaryTailFifteenActualCenter/strict-build-0.log",
    "targets/05_AZeroBinaryTailFifteenActualCenter/official-same-object-replay-0.log",
    "targets/05_AZeroBinaryTailFifteenActualCenter/audit-imported-endpoints-0.log",
    "targets/05_AZeroBinaryTailFifteenActualCenter/AuditTarget0.lean",
    "targets/05_AZeroBinaryTailFifteenActualCenter/explicit-full-type-and-axiom-audit.log",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTailFifteenActualCenter.lean",
    "targets/06_AZeroBinaryTailSevenCenter/target-0.json",
    "targets/06_AZeroBinaryTailSevenCenter/execution.json",
    "targets/06_AZeroBinaryTailSevenCenter/strict-build-0.log",
    "targets/06_AZeroBinaryTailSevenCenter/official-same-object-replay-0.log",
    "targets/06_AZeroBinaryTailSevenCenter/audit-imported-endpoints-0.log",
    "targets/06_AZeroBinaryTailSevenCenter/AuditTarget0.lean",
    "targets/06_AZeroBinaryTailSevenCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryTailSevenCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTailSevenCenter.lean",
    "targets/07_AZeroBinaryTailSevenActualCenter/target-0.json",
    "targets/07_AZeroBinaryTailSevenActualCenter/execution.json",
    "targets/07_AZeroBinaryTailSevenActualCenter/strict-build-0.log",
    "targets/07_AZeroBinaryTailSevenActualCenter/official-same-object-replay-0.log",
    "targets/07_AZeroBinaryTailSevenActualCenter/audit-imported-endpoints-0.log",
    "targets/07_AZeroBinaryTailSevenActualCenter/AuditTarget0.lean",
    "targets/07_AZeroBinaryTailSevenActualCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryTailSevenActualCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTailSevenActualCenter.lean",
    "targets/08_AZeroComplementaryCenter/target-0.json",
    "targets/08_AZeroComplementaryCenter/execution.json",
    "targets/08_AZeroComplementaryCenter/strict-build-0.log",
    "targets/08_AZeroComplementaryCenter/official-same-object-replay-0.log",
    "targets/08_AZeroComplementaryCenter/audit-imported-endpoints-0.log",
    "targets/08_AZeroComplementaryCenter/AuditTarget0.lean",
    "targets/08_AZeroComplementaryCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroComplementaryCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroComplementaryCenter.lean",
    "targets/09_AZeroComplementaryActualCenter/target-0.json",
    "targets/09_AZeroComplementaryActualCenter/execution.json",
    "targets/09_AZeroComplementaryActualCenter/strict-build-0.log",
    "targets/09_AZeroComplementaryActualCenter/official-same-object-replay-0.log",
    "targets/09_AZeroComplementaryActualCenter/audit-imported-endpoints-0.log",
    "targets/09_AZeroComplementaryActualCenter/AuditTarget0.lean",
    "targets/09_AZeroComplementaryActualCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroComplementaryActualCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroComplementaryActualCenter.lean",
    "targets/10_AZeroOuterElevenCenter/target-0.json",
    "targets/10_AZeroOuterElevenCenter/execution.json",
    "targets/10_AZeroOuterElevenCenter/strict-build-0.log",
    "targets/10_AZeroOuterElevenCenter/official-same-object-replay-0.log",
    "targets/10_AZeroOuterElevenCenter/audit-imported-endpoints-0.log",
    "targets/10_AZeroOuterElevenCenter/AuditTarget0.lean",
    "targets/10_AZeroOuterElevenCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroOuterElevenCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroOuterElevenCenter.lean",
    "targets/11_AZeroOuterElevenActualCenter/target-0.json",
    "targets/11_AZeroOuterElevenActualCenter/execution.json",
    "targets/11_AZeroOuterElevenActualCenter/strict-build-0.log",
    "targets/11_AZeroOuterElevenActualCenter/official-same-object-replay-0.log",
    "targets/11_AZeroOuterElevenActualCenter/audit-imported-endpoints-0.log",
    "targets/11_AZeroOuterElevenActualCenter/AuditTarget0.lean",
    "targets/11_AZeroOuterElevenActualCenter/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroOuterElevenActualCenter.lean",
    "payload/sources/P196/Direct196Overflow/AZeroOuterElevenActualCenter.lean",
    "targets/12_AZeroSavedLoop/target-0.json",
    "targets/12_AZeroSavedLoop/execution.json",
    "targets/12_AZeroSavedLoop/strict-build-0.log",
    "targets/12_AZeroSavedLoop/official-same-object-replay-0.log",
    "targets/12_AZeroSavedLoop/audit-imported-endpoints-0.log",
    "targets/12_AZeroSavedLoop/AuditTarget0.lean",
    "targets/12_AZeroSavedLoop/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSavedLoop.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSavedLoop.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroBinaryTailFifteenActualCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryTailSevenCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryTailSevenActualCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroComplementaryCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroComplementaryActualCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroOuterElevenCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroOuterElevenActualCenter.olean",
    "payload/lib/P196/Direct196Overflow/AZeroSavedLoop.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "4dfc2b2c61ad31f1452a20cb5a2b77735e61235fe75897741e3bb2c5121c3d6b"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-centre-loop-outputs4-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "centreloop-isolated5-original-outputs"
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
         and r["status"] == "completed" and r["conclusion"] == "success",
         "exact completed run")
    need(j["id"] == JOB and j["run_id"] == RUN and j["status"] == "completed"
         and j["conclusion"] == "success", "exact completed job")
    raw = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw) == SIZE and sha(raw) == ZIP_SHA, "complete original artifact bytes")
    archive = Path(os.environ["RUNNER_TEMP"]) / "centreloop-isolated5-original-completed.zip"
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
                need(sha(data) == AUDIT_SHA, "original complete full-type audit identity")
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
    receipt = {"status": "EXACT_COMPLETED_RUN_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
