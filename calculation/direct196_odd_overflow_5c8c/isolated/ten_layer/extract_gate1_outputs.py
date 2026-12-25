#!/usr/bin/env python3
"""Copy exact original ten-layer partial outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "63f41696006475cf7aad1ae77429bbda080fd681"
RUN = 51701579369
JOB = 159824001359
ARTIFACT = 17814489254
NAME = "direct196-tenlayer-isolated-51701579369-1"
SIZE = 158037774
ZIP_SHA = "6440a09d595a6020f617decb2e0a1e4337d462f74a83f499dcb05e7db01acb87"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "tenlayer-isolated/"
MEMBERS = (
    "targets/05_AZeroTenLayerActual/strict-build-0.log",
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "prior_acceptance_receipt.json",
    "runtime.json",
    "original_pins.json",
    "global_original_pins.json",
    "parsed_imports.json",
    "targets/00_AZeroTenLayerModel/target-0.json",
    "targets/00_AZeroTenLayerModel/execution.json",
    "targets/00_AZeroTenLayerModel/strict-build-0.log",
    "targets/00_AZeroTenLayerModel/official-same-object-replay-0.log",
    "targets/00_AZeroTenLayerModel/audit-imported-endpoints-0.log",
    "targets/00_AZeroTenLayerModel/AuditTarget0.lean",
    "targets/00_AZeroTenLayerModel/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenLayerModel.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerModel.lean",
    "targets/01_AZeroTenLayerData/target-0.json",
    "targets/01_AZeroTenLayerData/execution.json",
    "targets/01_AZeroTenLayerData/strict-build-0.log",
    "targets/01_AZeroTenLayerData/official-same-object-replay-0.log",
    "targets/01_AZeroTenLayerData/audit-imported-endpoints-0.log",
    "targets/01_AZeroTenLayerData/AuditTarget0.lean",
    "targets/01_AZeroTenLayerData/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenLayerData.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerData.lean",
    "targets/02_AZeroTenLayerCertificate/target-0.json",
    "targets/02_AZeroTenLayerCertificate/execution.json",
    "targets/02_AZeroTenLayerCertificate/strict-build-0.log",
    "targets/02_AZeroTenLayerCertificate/official-same-object-replay-0.log",
    "targets/02_AZeroTenLayerCertificate/audit-imported-endpoints-0.log",
    "targets/02_AZeroTenLayerCertificate/AuditTarget0.lean",
    "targets/02_AZeroTenLayerCertificate/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenLayerCertificate.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerCertificate.lean",
    "targets/03_AZeroTenLayerStrip/target-0.json",
    "targets/03_AZeroTenLayerStrip/execution.json",
    "targets/03_AZeroTenLayerStrip/strict-build-0.log",
    "targets/03_AZeroTenLayerStrip/official-same-object-replay-0.log",
    "targets/03_AZeroTenLayerStrip/audit-imported-endpoints-0.log",
    "targets/03_AZeroTenLayerStrip/AuditTarget0.lean",
    "targets/03_AZeroTenLayerStrip/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroTenLayerStrip.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerStrip.lean",
    "targets/04_FirstHitBoundedGap/target-0.json",
    "targets/04_FirstHitBoundedGap/execution.json",
    "targets/04_FirstHitBoundedGap/strict-build-0.log",
    "targets/04_FirstHitBoundedGap/official-same-object-replay-0.log",
    "targets/04_FirstHitBoundedGap/audit-imported-endpoints-0.log",
    "targets/04_FirstHitBoundedGap/AuditTarget0.lean",
    "targets/04_FirstHitBoundedGap/explicit-full-type-and-axiom-audit.log",
    "audits/FirstHitBoundedGap.lean",
    "payload/sources/P196/Direct196Overflow/FirstHitBoundedGap.lean",
    "targets/05_AZeroTenLayerActual/target-0.json",
    "targets/05_AZeroTenLayerActual/execution.json",
    "audits/AZeroTenLayerActual.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTenLayerActual.lean",
    "audits/AZeroTwoCaseFrontier.lean",
    "payload/sources/P196/Direct196Overflow/AZeroTwoCaseFrontier.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerModel.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerData.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerCertificate.olean",
    "payload/lib/P196/Direct196Overflow/AZeroTenLayerStrip.olean",
    "payload/lib/P196/Direct196Overflow/FirstHitBoundedGap.olean",
)

AUDIT_SHA = "d7c2035d3e005cc7da82bca58560088861e77309eb8a78fa5937b339f05c6737"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "research/direct196-a-ten-layer-outputs1-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "tenlayer-isolated1-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "tenlayer-isolated1-original-failed.zip"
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
