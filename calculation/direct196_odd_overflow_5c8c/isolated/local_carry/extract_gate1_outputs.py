#!/usr/bin/env python3
"""Copy exact original local-carry partial outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "e3fc3b08c372c98926d7905355fdea02be3e6d9b"
RUN = 51707416917
JOB = 159843120950
ARTIFACT = 17816404472
NAME = "direct196-localcarry-isolated-51707416917-1"
SIZE = 67565883
ZIP_SHA = "0e73d236efee0eb6fde6587f5d96a42676348ae4aa5a9ec07bad1576859689f7"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "localcarry-isolated/"
MEMBERS = (
    "targets/06_AZeroFourRowIntervals/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/00_AZeroAbsorbingHigh/target-0.json",
    "targets/00_AZeroAbsorbingHigh/execution.json",
    "targets/00_AZeroAbsorbingHigh/strict-build-0.log",
    "targets/00_AZeroAbsorbingHigh/official-same-object-replay-0.log",
    "targets/00_AZeroAbsorbingHigh/audit-imported-endpoints-0.log",
    "targets/00_AZeroAbsorbingHigh/AuditTarget0.lean",
    "targets/00_AZeroAbsorbingHigh/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroAbsorbingHigh.lean",
    "payload/sources/P196/Direct196Overflow/AZeroAbsorbingHigh.lean",
    "targets/01_AZeroThreeRowDelay/target-0.json",
    "targets/01_AZeroThreeRowDelay/execution.json",
    "targets/01_AZeroThreeRowDelay/strict-build-0.log",
    "targets/01_AZeroThreeRowDelay/official-same-object-replay-0.log",
    "targets/01_AZeroThreeRowDelay/audit-imported-endpoints-0.log",
    "targets/01_AZeroThreeRowDelay/AuditTarget0.lean",
    "targets/01_AZeroThreeRowDelay/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroThreeRowDelay.lean",
    "payload/sources/P196/Direct196Overflow/AZeroThreeRowDelay.lean",
    "targets/02_AZeroHighCarryStrip/target-0.json",
    "targets/02_AZeroHighCarryStrip/execution.json",
    "targets/02_AZeroHighCarryStrip/strict-build-0.log",
    "targets/02_AZeroHighCarryStrip/official-same-object-replay-0.log",
    "targets/02_AZeroHighCarryStrip/audit-imported-endpoints-0.log",
    "targets/02_AZeroHighCarryStrip/AuditTarget0.lean",
    "targets/02_AZeroHighCarryStrip/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighCarryStrip.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighCarryStrip.lean",
    "targets/03_AZeroLowCarryPropagation/target-0.json",
    "targets/03_AZeroLowCarryPropagation/execution.json",
    "targets/03_AZeroLowCarryPropagation/strict-build-0.log",
    "targets/03_AZeroLowCarryPropagation/official-same-object-replay-0.log",
    "targets/03_AZeroLowCarryPropagation/audit-imported-endpoints-0.log",
    "targets/03_AZeroLowCarryPropagation/AuditTarget0.lean",
    "targets/03_AZeroLowCarryPropagation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroLowCarryPropagation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroLowCarryPropagation.lean",
    "targets/04_AZeroTwoGrowthDelay/target-0.json",
    "targets/04_AZeroTwoGrowthDelay/execution.json",
    "targets/04_AZeroTwoGrowthDelay/strict-build-0.log",
    "targets/04_AZeroTwoGrowthDelay/official-same-object-replay-0.log",
    "targets/04_AZeroTwoGrowthDelay/audit-imported-endpoints-0.log",
    "targets/04_AZeroTwoGrowthDelay/AuditTarget0.lean",
    "targets/04_AZeroTwoGrowthDelay/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTwoGrowthDelay.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTwoGrowthDelay.lean",
    "targets/05_AZeroFourRowDelayGap/target-0.json",
    "targets/05_AZeroFourRowDelayGap/execution.json",
    "targets/05_AZeroFourRowDelayGap/strict-build-0.log",
    "targets/05_AZeroFourRowDelayGap/official-same-object-replay-0.log",
    "targets/05_AZeroFourRowDelayGap/audit-imported-endpoints-0.log",
    "targets/05_AZeroFourRowDelayGap/AuditTarget0.lean",
    "targets/05_AZeroFourRowDelayGap/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroFourRowDelayGap.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFourRowDelayGap.lean",
    "targets/06_AZeroFourRowIntervals/target-0.json",
    "targets/06_AZeroFourRowIntervals/execution.json",
    "audits/AZeroFourRowIntervals.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFourRowIntervals.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroAbsorbingHigh.olean",
    "payload/lib/P196/Direct196Overflow/AZeroThreeRowDelay.olean",
    "payload/lib/P196/Direct196Overflow/AZeroHighCarryStrip.olean",
    "payload/lib/P196/Direct196Overflow/AZeroLowCarryPropagation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTwoGrowthDelay.olean",
    "payload/lib/P196/Direct196Overflow/AZeroFourRowDelayGap.olean",
)

AUDIT_SHA = "35a5d529ff1012e6e15e19f448183a992c0124bcfbeca67503b0b5974c43fd94"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-local-carry-outputs1-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "localcarry-isolated1-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "localcarry-isolated1-original-failed.zip"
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
                need(sha(data) == AUDIT_SHA, "original failed action log identity")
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
