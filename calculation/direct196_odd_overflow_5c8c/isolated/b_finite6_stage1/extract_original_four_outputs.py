#!/usr/bin/env python3
"""Copy exact original four completed G contracts; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "dfb46641e52ecfbe3f65cea02e8706f614f1d66e"
RUN = 52075205974
JOB = 161018927794
ARTIFACT = 17962058520
NAME = "direct196-b-finite6-stage-isolated-52075205974-1"
SIZE = 467871850
ZIP_SHA = "b0705da6c8168091c2bab921f39ca6aa75dc0b793d398febb3c85ec82a4893c5"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "b-finite6-stage-isolated/"
MEMBERS = (
    "audits/BNinthGrowthRelation.lean",
    "targets/00_BNinthGrowthRelation/execution.json",
    "targets/00_BNinthGrowthRelation/target-0.json",
    "targets/00_BNinthGrowthRelation/AuditTarget0.lean",
    "targets/00_BNinthGrowthRelation/strict-build-0.log",
    "targets/00_BNinthGrowthRelation/official-same-object-replay-0.log",
    "targets/00_BNinthGrowthRelation/audit-imported-endpoints-0.log",
    "targets/00_BNinthGrowthRelation/explicit-full-type-and-axiom-audit.log",
    "payload/sources/P196/Direct196Overflow/BNinthGrowthRelation.lean",
    "audits/BTenthNoGrowthPrefix.lean",
    "targets/01_BTenthNoGrowthPrefix/execution.json",
    "targets/01_BTenthNoGrowthPrefix/target-0.json",
    "targets/01_BTenthNoGrowthPrefix/AuditTarget0.lean",
    "targets/01_BTenthNoGrowthPrefix/strict-build-0.log",
    "targets/01_BTenthNoGrowthPrefix/official-same-object-replay-0.log",
    "targets/01_BTenthNoGrowthPrefix/audit-imported-endpoints-0.log",
    "targets/01_BTenthNoGrowthPrefix/explicit-full-type-and-axiom-audit.log",
    "payload/sources/P196/Direct196Overflow/BTenthNoGrowthPrefix.lean",
    "audits/BEleventhGrowthRelation.lean",
    "targets/02_BEleventhGrowthRelation/execution.json",
    "targets/02_BEleventhGrowthRelation/target-0.json",
    "targets/02_BEleventhGrowthRelation/AuditTarget0.lean",
    "targets/02_BEleventhGrowthRelation/strict-build-0.log",
    "targets/02_BEleventhGrowthRelation/official-same-object-replay-0.log",
    "targets/02_BEleventhGrowthRelation/audit-imported-endpoints-0.log",
    "targets/02_BEleventhGrowthRelation/explicit-full-type-and-axiom-audit.log",
    "payload/sources/P196/Direct196Overflow/BEleventhGrowthRelation.lean",
    "audits/BGrowingYThirteenObstruction.lean",
    "targets/03_BGrowingYThirteenObstruction/execution.json",
    "targets/03_BGrowingYThirteenObstruction/target-0.json",
    "targets/03_BGrowingYThirteenObstruction/AuditTarget0.lean",
    "targets/03_BGrowingYThirteenObstruction/strict-build-0.log",
    "targets/03_BGrowingYThirteenObstruction/official-same-object-replay-0.log",
    "targets/03_BGrowingYThirteenObstruction/audit-imported-endpoints-0.log",
    "targets/03_BGrowingYThirteenObstruction/explicit-full-type-and-axiom-audit.log",
    "payload/sources/P196/Direct196Overflow/BGrowingYThirteenObstruction.lean",
    "policy.json",
    "runtime.json",
    "intake.json",
    "execution.json",
    "parsed_imports.json",
    "accepted_input_origin_receipt.json",
    "original_three/restoration.json",
    "original_three/artifact.current.json",
    "original_three/run.current.json",
    "original_three/job.current.json",
    "original_two/artifact.current.json",
    "original_two/run.current.json",
    "original_two/job.current.json",
    "original_one/artifact.current.json",
    "original_one/run.current.json",
    "original_one/job.current.json",
    "original_eight/artifact.current.json",
    "original_eight/run.current.json",
    "original_eight/job.current.json",
    "targets/04_BShortReturnObstructions/strict-build-0.log",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/BNinthGrowthRelation.olean",
    "payload/lib/P196/Direct196Overflow/BTenthNoGrowthPrefix.olean",
    "payload/lib/P196/Direct196Overflow/BEleventhGrowthRelation.olean",
    "payload/lib/P196/Direct196Overflow/BGrowingYThirteenObstruction.olean",
    "original_three/original.zip",
)
AUDIT_SHA = "e360173d1ff6ad97cef1b56d6b122a5194a2e4ccbc191e4b574d895cf4d84a90"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "ci/direct196-b-finite6-original4-dfb46641-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "b-finite6-original-four-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "b-finite6-original-four-original.zip"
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
                need(sha(data) == AUDIT_SHA, "original passed Ninth full3 audit identity")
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
