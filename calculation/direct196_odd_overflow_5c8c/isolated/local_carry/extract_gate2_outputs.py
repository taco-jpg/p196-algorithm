#!/usr/bin/env python3
"""Copy exact original local-carry partial outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "824f387d5d879b8332e5387a6b6695828a199801"
RUN = 51709795772
JOB = 159850973858
ARTIFACT = 17818538637
NAME = "direct196-localcarry-isolated-51709795772-1"
SIZE = 71933357
ZIP_SHA = "745e0c874497d1f76b23f568bc9a1600ad62091db1b476c3dbb4a5252b54ab2d"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "localcarry-isolated/"
MEMBERS = (
    "targets/17_AZeroBinaryTailTwoColumn/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "complete_resume/receipt.json",
    "targets/06_AZeroFourRowIntervals/target-0.json",
    "targets/06_AZeroFourRowIntervals/execution.json",
    "targets/06_AZeroFourRowIntervals/strict-build-0.log",
    "targets/06_AZeroFourRowIntervals/official-same-object-replay-0.log",
    "targets/06_AZeroFourRowIntervals/audit-imported-endpoints-0.log",
    "targets/06_AZeroFourRowIntervals/AuditTarget0.lean",
    "targets/06_AZeroFourRowIntervals/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroFourRowIntervals.lean",
    "payload/sources/P196/Direct196Overflow/AZeroFourRowIntervals.lean",
    "targets/07_AZeroPhysicalHalfCut/target-0.json",
    "targets/07_AZeroPhysicalHalfCut/execution.json",
    "targets/07_AZeroPhysicalHalfCut/strict-build-0.log",
    "targets/07_AZeroPhysicalHalfCut/official-same-object-replay-0.log",
    "targets/07_AZeroPhysicalHalfCut/audit-imported-endpoints-0.log",
    "targets/07_AZeroPhysicalHalfCut/AuditTarget0.lean",
    "targets/07_AZeroPhysicalHalfCut/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroPhysicalHalfCut.lean",
    "payload/sources/P196/Direct196Overflow/AZeroPhysicalHalfCut.lean",
    "targets/08_AZeroBinaryTailForcing/target-0.json",
    "targets/08_AZeroBinaryTailForcing/execution.json",
    "targets/08_AZeroBinaryTailForcing/strict-build-0.log",
    "targets/08_AZeroBinaryTailForcing/official-same-object-replay-0.log",
    "targets/08_AZeroBinaryTailForcing/audit-imported-endpoints-0.log",
    "targets/08_AZeroBinaryTailForcing/AuditTarget0.lean",
    "targets/08_AZeroBinaryTailForcing/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryTailForcing.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTailForcing.lean",
    "targets/09_AZeroAbsorbingLow/target-0.json",
    "targets/09_AZeroAbsorbingLow/execution.json",
    "targets/09_AZeroAbsorbingLow/strict-build-0.log",
    "targets/09_AZeroAbsorbingLow/official-same-object-replay-0.log",
    "targets/09_AZeroAbsorbingLow/audit-imported-endpoints-0.log",
    "targets/09_AZeroAbsorbingLow/AuditTarget0.lean",
    "targets/09_AZeroAbsorbingLow/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroAbsorbingLow.lean",
    "payload/sources/P196/Direct196Overflow/AZeroAbsorbingLow.lean",
    "targets/10_AZeroPhysicalCarryDelays/target-0.json",
    "targets/10_AZeroPhysicalCarryDelays/execution.json",
    "targets/10_AZeroPhysicalCarryDelays/strict-build-0.log",
    "targets/10_AZeroPhysicalCarryDelays/official-same-object-replay-0.log",
    "targets/10_AZeroPhysicalCarryDelays/audit-imported-endpoints-0.log",
    "targets/10_AZeroPhysicalCarryDelays/AuditTarget0.lean",
    "targets/10_AZeroPhysicalCarryDelays/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroPhysicalCarryDelays.lean",
    "payload/sources/P196/Direct196Overflow/AZeroPhysicalCarryDelays.lean",
    "targets/11_AZeroHighCarryPropagation/target-0.json",
    "targets/11_AZeroHighCarryPropagation/execution.json",
    "targets/11_AZeroHighCarryPropagation/strict-build-0.log",
    "targets/11_AZeroHighCarryPropagation/official-same-object-replay-0.log",
    "targets/11_AZeroHighCarryPropagation/audit-imported-endpoints-0.log",
    "targets/11_AZeroHighCarryPropagation/AuditTarget0.lean",
    "targets/11_AZeroHighCarryPropagation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroHighCarryPropagation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroHighCarryPropagation.lean",
    "targets/12_AZeroActualDualTrap/target-0.json",
    "targets/12_AZeroActualDualTrap/execution.json",
    "targets/12_AZeroActualDualTrap/strict-build-0.log",
    "targets/12_AZeroActualDualTrap/official-same-object-replay-0.log",
    "targets/12_AZeroActualDualTrap/audit-imported-endpoints-0.log",
    "targets/12_AZeroActualDualTrap/AuditTarget0.lean",
    "targets/12_AZeroActualDualTrap/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroActualDualTrap.lean",
    "payload/sources/P196/Direct196Overflow/AZeroActualDualTrap.lean",
    "targets/13_AZeroPhysicalCarryPropagation/target-0.json",
    "targets/13_AZeroPhysicalCarryPropagation/execution.json",
    "targets/13_AZeroPhysicalCarryPropagation/strict-build-0.log",
    "targets/13_AZeroPhysicalCarryPropagation/official-same-object-replay-0.log",
    "targets/13_AZeroPhysicalCarryPropagation/audit-imported-endpoints-0.log",
    "targets/13_AZeroPhysicalCarryPropagation/AuditTarget0.lean",
    "targets/13_AZeroPhysicalCarryPropagation/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroPhysicalCarryPropagation.lean",
    "payload/sources/P196/Direct196Overflow/AZeroPhysicalCarryPropagation.lean",
    "targets/14_AZeroBinaryOuterDelay/target-0.json",
    "targets/14_AZeroBinaryOuterDelay/execution.json",
    "targets/14_AZeroBinaryOuterDelay/strict-build-0.log",
    "targets/14_AZeroBinaryOuterDelay/official-same-object-replay-0.log",
    "targets/14_AZeroBinaryOuterDelay/audit-imported-endpoints-0.log",
    "targets/14_AZeroBinaryOuterDelay/AuditTarget0.lean",
    "targets/14_AZeroBinaryOuterDelay/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryOuterDelay.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryOuterDelay.lean",
    "targets/15_AZeroBinaryTwoColumn/target-0.json",
    "targets/15_AZeroBinaryTwoColumn/execution.json",
    "targets/15_AZeroBinaryTwoColumn/strict-build-0.log",
    "targets/15_AZeroBinaryTwoColumn/official-same-object-replay-0.log",
    "targets/15_AZeroBinaryTwoColumn/audit-imported-endpoints-0.log",
    "targets/15_AZeroBinaryTwoColumn/AuditTarget0.lean",
    "targets/15_AZeroBinaryTwoColumn/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroBinaryTwoColumn.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTwoColumn.lean",
    "targets/16_AZeroComplementaryTwoColumn/target-0.json",
    "targets/16_AZeroComplementaryTwoColumn/execution.json",
    "targets/16_AZeroComplementaryTwoColumn/strict-build-0.log",
    "targets/16_AZeroComplementaryTwoColumn/official-same-object-replay-0.log",
    "targets/16_AZeroComplementaryTwoColumn/audit-imported-endpoints-0.log",
    "targets/16_AZeroComplementaryTwoColumn/AuditTarget0.lean",
    "targets/16_AZeroComplementaryTwoColumn/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroComplementaryTwoColumn.lean",
    "payload/sources/P196/Direct196Overflow/AZeroComplementaryTwoColumn.lean",
    "targets/17_AZeroBinaryTailTwoColumn/target-0.json",
    "targets/17_AZeroBinaryTailTwoColumn/execution.json",
    "audits/AZeroBinaryTailTwoColumn.lean",
    "payload/sources/P196/Direct196Overflow/AZeroBinaryTailTwoColumn.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroFourRowIntervals.olean",
    "payload/lib/P196/Direct196Overflow/AZeroPhysicalHalfCut.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryTailForcing.olean",
    "payload/lib/P196/Direct196Overflow/AZeroAbsorbingLow.olean",
    "payload/lib/P196/Direct196Overflow/AZeroPhysicalCarryDelays.olean",
    "payload/lib/P196/Direct196Overflow/AZeroHighCarryPropagation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroActualDualTrap.olean",
    "payload/lib/P196/Direct196Overflow/AZeroPhysicalCarryPropagation.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryOuterDelay.olean",
    "payload/lib/P196/Direct196Overflow/AZeroBinaryTwoColumn.olean",
    "payload/lib/P196/Direct196Overflow/AZeroComplementaryTwoColumn.olean",
    "complete_resume/original-outputs.zip",
)
AUDIT_SHA = "4cc8a67d50d42c3325b53e1084b39ea24107a0dac2ef90d7111d35451c239251"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-local-carry-outputs2-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "localcarry-isolated2-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "localcarry-isolated2-original-failed.zip"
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
