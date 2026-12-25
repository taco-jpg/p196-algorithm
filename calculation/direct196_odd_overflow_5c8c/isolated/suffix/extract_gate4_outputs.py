#!/usr/bin/env python3
"""Copy exact original partial suffix outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "de478a8c5397048cbe1ab784740bd85e09c2c6b3"
RUN = 51734883017
JOB = 159932118427
ARTIFACT = 17827809205
NAME = "direct196-suffix19-isolated-51734883017-1"
SIZE = 97059006
ZIP_SHA = "147a464c361cd9f6d5445d7d11e9383a91b95e529f140f9adcf3e8f6ae1bfd52"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "suffix19-isolated/"
MEMBERS = (
    "targets/16_AZeroLowGThirdHigh/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "complete_resume/receipt.json",
    "targets/09_AZeroHighHFourColumn/target-0.json",
    "targets/09_AZeroHighHFourColumn/execution.json",
    "targets/09_AZeroHighHFourColumn/strict-build-0.log",
    "targets/09_AZeroHighHFourColumn/official-same-object-replay-0.log",
    "targets/09_AZeroHighHFourColumn/audit-imported-endpoints-0.log",
    "targets/09_AZeroHighHFourColumn/AuditTarget0.lean",
    "targets/09_AZeroHighHFourColumn/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighHFourColumn.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighHFourColumn.lean",
    "targets/10_AZeroHighHFourColumnActual/target-0.json",
    "targets/10_AZeroHighHFourColumnActual/execution.json",
    "targets/10_AZeroHighHFourColumnActual/strict-build-0.log",
    "targets/10_AZeroHighHFourColumnActual/official-same-object-replay-0.log",
    "targets/10_AZeroHighHFourColumnActual/audit-imported-endpoints-0.log",
    "targets/10_AZeroHighHFourColumnActual/AuditTarget0.lean",
    "targets/10_AZeroHighHFourColumnActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighHFourColumnActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighHFourColumnActual.lean",
    "targets/11_AZeroLowGControlContinuation/target-0.json",
    "targets/11_AZeroLowGControlContinuation/execution.json",
    "targets/11_AZeroLowGControlContinuation/strict-build-0.log",
    "targets/11_AZeroLowGControlContinuation/official-same-object-replay-0.log",
    "targets/11_AZeroLowGControlContinuation/audit-imported-endpoints-0.log",
    "targets/11_AZeroLowGControlContinuation/AuditTarget0.lean",
    "targets/11_AZeroLowGControlContinuation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGControlContinuation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGControlContinuation.lean",
    "targets/12_AZeroLowGControlContinuationActual/target-0.json",
    "targets/12_AZeroLowGControlContinuationActual/execution.json",
    "targets/12_AZeroLowGControlContinuationActual/strict-build-0.log",
    "targets/12_AZeroLowGControlContinuationActual/official-same-object-replay-0.log",
    "targets/12_AZeroLowGControlContinuationActual/audit-imported-endpoints-0.log",
    "targets/12_AZeroLowGControlContinuationActual/AuditTarget0.lean",
    "targets/12_AZeroLowGControlContinuationActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowGControlContinuationActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowGControlContinuationActual.lean",
    "targets/13_AZeroLowHRepeatedNine/target-0.json",
    "targets/13_AZeroLowHRepeatedNine/execution.json",
    "targets/13_AZeroLowHRepeatedNine/strict-build-0.log",
    "targets/13_AZeroLowHRepeatedNine/official-same-object-replay-0.log",
    "targets/13_AZeroLowHRepeatedNine/audit-imported-endpoints-0.log",
    "targets/13_AZeroLowHRepeatedNine/AuditTarget0.lean",
    "targets/13_AZeroLowHRepeatedNine/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHRepeatedNine.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHRepeatedNine.lean",
    "targets/14_AZeroLowHRepeatedNineActual/target-0.json",
    "targets/14_AZeroLowHRepeatedNineActual/execution.json",
    "targets/14_AZeroLowHRepeatedNineActual/strict-build-0.log",
    "targets/14_AZeroLowHRepeatedNineActual/official-same-object-replay-0.log",
    "targets/14_AZeroLowHRepeatedNineActual/audit-imported-endpoints-0.log",
    "targets/14_AZeroLowHRepeatedNineActual/AuditTarget0.lean",
    "targets/14_AZeroLowHRepeatedNineActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHRepeatedNineActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHRepeatedNineActual.lean",
    "targets/15_AZeroLowHUpperStrip/target-0.json",
    "targets/15_AZeroLowHUpperStrip/execution.json",
    "targets/15_AZeroLowHUpperStrip/strict-build-0.log",
    "targets/15_AZeroLowHUpperStrip/official-same-object-replay-0.log",
    "targets/15_AZeroLowHUpperStrip/audit-imported-endpoints-0.log",
    "targets/15_AZeroLowHUpperStrip/AuditTarget0.lean",
    "targets/15_AZeroLowHUpperStrip/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowHUpperStrip.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowHUpperStrip.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroHighHFourColumn.olean",
    "payload/lib/P196/Direct196Overflow/AZeroHighHFourColumnActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGControlContinuation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowGControlContinuationActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHRepeatedNine.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHRepeatedNineActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowHUpperStrip.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "330c1e7d8f8c5288f30ee5bb0cd79fe02bcd496baaa4a91d679f01651134b0b4"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-suffix-outputs3-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "suffix19-isolated4-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "suffix19-isolated4-original-failed.zip"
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
