#!/usr/bin/env python3
"""Copy exact original ten-layer completed outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "22e8620602746dc8a5ab560319333478d38e491f"
RUN = 51704649123
JOB = 159834051932
ARTIFACT = 17817091023
NAME = "direct196-tenlayer-isolated-51704649123-1"
SIZE = 160874525
ZIP_SHA = "d2821cc6454c09ffe5e897721b77b7c058bc2287460acd3d5c288d02bb1d2bab"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "tenlayer-isolated/"
MEMBERS = (
    "targets/05_AZeroTenLayerActual/execution.json",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "prior_acceptance_receipt.json",
    "runtime.json",
    "original_pins.json",
    "global_original_pins.json",
    "parsed_imports.json",
    "complete_resume/receipt.json",
    "complete_resume/api-original-artifact.json",
    "complete_resume/api-original-run.json",
    "complete_resume/api-original-job.json",
    "complete_resume/api-transport-artifact.json",
    "complete_resume/api-transport-run.json",
    "complete_resume/api-transport-job.json",
    "audits/AZeroTenLayerModel.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerModel.lean",
    "audits/AZeroTenLayerData.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerData.lean",
    "audits/AZeroTenLayerCertificate.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerCertificate.lean",
    "audits/AZeroTenLayerStrip.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerStrip.lean",
    "audits/FirstHitBoundedGap.lean",
    "payload/sources/P196/Direct196Overflow/FirstHitBoundedGap.lean",
    "targets/05_AZeroTenLayerActual/target-0.json",
    "targets/05_AZeroTenLayerActual/strict-build-0.log",
    "targets/05_AZeroTenLayerActual/official-same-object-replay-0.log",
    "targets/05_AZeroTenLayerActual/audit-imported-endpoints-0.log",
    "targets/05_AZeroTenLayerActual/AuditTarget0.lean",
    "targets/05_AZeroTenLayerActual/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenLayerActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerActual.lean",
    "targets/06_AZeroTwoCaseFrontier/target-0.json",
    "targets/06_AZeroTwoCaseFrontier/execution.json",
    "targets/06_AZeroTwoCaseFrontier/strict-build-0.log",
    "targets/06_AZeroTwoCaseFrontier/official-same-object-replay-0.log",
    "targets/06_AZeroTwoCaseFrontier/audit-imported-endpoints-0.log",
    "targets/06_AZeroTwoCaseFrontier/AuditTarget0.lean",
    "targets/06_AZeroTwoCaseFrontier/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTwoCaseFrontier.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTwoCaseFrontier.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerModel.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerData.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerCertificate.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerStrip.olean",
    "payload/lib/P196/Direct196Overflow/FirstHitBoundedGap.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerActual.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTwoCaseFrontier.olean",
    "complete_resume/original-outputs.zip",
)

AUDIT_SHA = "6e4a6e14877d941520c3e1fd2e063d1de89a340d89d548e0aa359bd5c87d06e2"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-ten-layer-outputs2-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "tenlayer-isolated2-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "tenlayer-isolated2-original-completed.zip"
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
                need(sha(data) == AUDIT_SHA, "original completed target receipt identity")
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
