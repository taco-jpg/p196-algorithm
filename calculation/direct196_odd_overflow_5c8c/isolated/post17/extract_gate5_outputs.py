#!/usr/bin/env python3
"""Copy exact original post17 Gate5 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "9f097e643f71a884a73cbd00bb1a23ca5a256497"
RUN = 51816611324
JOB = 160193691469
ARTIFACT = 17859973124
NAME = "direct196-post17-36-isolated-51816611324-1"
SIZE = 206818987
ZIP_SHA = "6e532dc7fd78014adadc56ce9c2744d2d51c1493b326fc26e54218a49aaa4b05"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post17-36-isolated/"
MEMBERS = (
    "targets/14_AZeroLowGUpperSixCorrelated/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/05_AZeroLowGUpperSix/execution.json",
    "targets/05_AZeroLowGUpperSix/target-0.json",
    "targets/05_AZeroLowGUpperSix/strict-build-0.log",
    "targets/05_AZeroLowGUpperSix/official-same-object-replay-0.log",
    "targets/05_AZeroLowGUpperSix/audit-imported-endpoints-0.log",
    "targets/05_AZeroLowGUpperSix/AuditTarget0.lean",
    "targets/05_AZeroLowGUpperSix/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSix.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSix.lean",
    "targets/06_AZeroLowGUpperSixActual/execution.json",
    "targets/06_AZeroLowGUpperSixActual/target-0.json",
    "targets/06_AZeroLowGUpperSixActual/strict-build-0.log",
    "targets/06_AZeroLowGUpperSixActual/official-same-object-replay-0.log",
    "targets/06_AZeroLowGUpperSixActual/audit-imported-endpoints-0.log",
    "targets/06_AZeroLowGUpperSixActual/AuditTarget0.lean",
    "targets/06_AZeroLowGUpperSixActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSixActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixActual.lean",
    "targets/07_AZeroLowGUpperSixNext/execution.json",
    "targets/07_AZeroLowGUpperSixNext/target-0.json",
    "targets/07_AZeroLowGUpperSixNext/strict-build-0.log",
    "targets/07_AZeroLowGUpperSixNext/official-same-object-replay-0.log",
    "targets/07_AZeroLowGUpperSixNext/audit-imported-endpoints-0.log",
    "targets/07_AZeroLowGUpperSixNext/AuditTarget0.lean",
    "targets/07_AZeroLowGUpperSixNext/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSixNext.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixNext.lean",
    "targets/08_AZeroLowGUpperSixNextActual/execution.json",
    "targets/08_AZeroLowGUpperSixNextActual/target-0.json",
    "targets/08_AZeroLowGUpperSixNextActual/strict-build-0.log",
    "targets/08_AZeroLowGUpperSixNextActual/official-same-object-replay-0.log",
    "targets/08_AZeroLowGUpperSixNextActual/audit-imported-endpoints-0.log",
    "targets/08_AZeroLowGUpperSixNextActual/AuditTarget0.lean",
    "targets/08_AZeroLowGUpperSixNextActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSixNextActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixNextActual.lean",
    "targets/09_AZeroLowMiddleDelay/execution.json",
    "targets/09_AZeroLowMiddleDelay/target-0.json",
    "targets/09_AZeroLowMiddleDelay/strict-build-0.log",
    "targets/09_AZeroLowMiddleDelay/official-same-object-replay-0.log",
    "targets/09_AZeroLowMiddleDelay/audit-imported-endpoints-0.log",
    "targets/09_AZeroLowMiddleDelay/AuditTarget0.lean",
    "targets/09_AZeroLowMiddleDelay/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowMiddleDelay.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowMiddleDelay.lean",
    "targets/10_AZeroLowGUpperSixFirstLow/execution.json",
    "targets/10_AZeroLowGUpperSixFirstLow/target-0.json",
    "targets/10_AZeroLowGUpperSixFirstLow/strict-build-0.log",
    "targets/10_AZeroLowGUpperSixFirstLow/official-same-object-replay-0.log",
    "targets/10_AZeroLowGUpperSixFirstLow/audit-imported-endpoints-0.log",
    "targets/10_AZeroLowGUpperSixFirstLow/AuditTarget0.lean",
    "targets/10_AZeroLowGUpperSixFirstLow/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSixFirstLow.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixFirstLow.lean",
    "targets/11_AZeroLowGUpperSixFirstLowActual/execution.json",
    "targets/11_AZeroLowGUpperSixFirstLowActual/target-0.json",
    "targets/11_AZeroLowGUpperSixFirstLowActual/strict-build-0.log",
    "targets/11_AZeroLowGUpperSixFirstLowActual/official-same-object-replay-0.log",
    "targets/11_AZeroLowGUpperSixFirstLowActual/audit-imported-endpoints-0.log",
    "targets/11_AZeroLowGUpperSixFirstLowActual/AuditTarget0.lean",
    "targets/11_AZeroLowGUpperSixFirstLowActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGUpperSixFirstLowActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixFirstLowActual.lean",
    "targets/12_AZeroElevenFourTail/execution.json",
    "targets/12_AZeroElevenFourTail/target-0.json",
    "targets/12_AZeroElevenFourTail/strict-build-0.log",
    "targets/12_AZeroElevenFourTail/official-same-object-replay-0.log",
    "targets/12_AZeroElevenFourTail/audit-imported-endpoints-0.log",
    "targets/12_AZeroElevenFourTail/AuditTarget0.lean",
    "targets/12_AZeroElevenFourTail/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroElevenFourTail.lean",
    "payload/sources/P196/Direct196Overflow/AZeroElevenFourTail.lean",
    "targets/13_AZeroElevenFourTailActual/execution.json",
    "targets/13_AZeroElevenFourTailActual/target-0.json",
    "targets/13_AZeroElevenFourTailActual/strict-build-0.log",
    "targets/13_AZeroElevenFourTailActual/official-same-object-replay-0.log",
    "targets/13_AZeroElevenFourTailActual/audit-imported-endpoints-0.log",
    "targets/13_AZeroElevenFourTailActual/AuditTarget0.lean",
    "targets/13_AZeroElevenFourTailActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroElevenFourTailActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroElevenFourTailActual.lean",
    "targets/14_AZeroLowGUpperSixCorrelated/execution.json",
    "audits/AZeroLowGUpperSixCorrelated.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGUpperSixCorrelated.lean",
    "complete_resume/receipt.json",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSix.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSixActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSixNext.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSixNextActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowMiddleDelay.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSixFirstLow.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGUpperSixFirstLowActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroElevenFourTail.olean",
    "payload/lib/P196/Direct196Overflow/AZeroElevenFourTailActual.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "ca2a6bd46c67ce07492c354d5404e1d48200bba8e0a1f984c1f2e1fd819c63a7"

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
    out = Path(os.environ["RUNNER_TEMP"]) / "post17-gate5-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post17-gate5-original-failed.zip"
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
