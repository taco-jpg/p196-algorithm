#!/usr/bin/env python3
"""Copy the completed finite8 original outputs and opaque prior-four carrier; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "782af1fa279ba440c4602e16261689fde9067378"
RUN = 52022688019
JOB = 160850461140
ARTIFACT = 17940859475
NAME = "direct196-finite8-stage-isolated-52022688019-1"
SIZE = 459120915
ZIP_SHA = "6cb794864cbf58161495f1446733b51faa2d2e0f1d1629dff6224058324f7d22"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "finite8-stage-isolated/"
MEMBERS = (
    "acceptance.json",
    "execution.json",
    "policy.json",
    "intake.json",
    "runtime.json",
    "parsed_imports.json",
    "original_four/restoration.json",
    "original_four/artifact.current.json",
    "original_four/run.current.json",
    "original_four/job.current.json",
    "targets/04_AZeroProductChoiceCompleteness/execution.json",
    "targets/04_AZeroProductChoiceCompleteness/target-0.json",
    "targets/04_AZeroProductChoiceCompleteness/strict-build-0.log",
    "targets/04_AZeroProductChoiceCompleteness/official-same-object-replay-0.log",
    "targets/04_AZeroProductChoiceCompleteness/audit-imported-endpoints-0.log",
    "targets/04_AZeroProductChoiceCompleteness/AuditTarget0.lean",
    "targets/04_AZeroProductChoiceCompleteness/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroProductChoiceCompleteness.lean",
    "payload/sources/P196/Direct196Overflow/AZeroProductChoiceCompleteness.lean",
    "targets/05_AZeroOlderRPrefixObstruction/execution.json",
    "targets/05_AZeroOlderRPrefixObstruction/target-0.json",
    "targets/05_AZeroOlderRPrefixObstruction/strict-build-0.log",
    "targets/05_AZeroOlderRPrefixObstruction/official-same-object-replay-0.log",
    "targets/05_AZeroOlderRPrefixObstruction/audit-imported-endpoints-0.log",
    "targets/05_AZeroOlderRPrefixObstruction/AuditTarget0.lean",
    "targets/05_AZeroOlderRPrefixObstruction/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroOlderRPrefixObstruction.lean",
    "payload/sources/P196/Direct196Overflow/AZeroOlderRPrefixObstruction.lean",
    "targets/06_AZeroOlderCentreCounterpath/execution.json",
    "targets/06_AZeroOlderCentreCounterpath/target-0.json",
    "targets/06_AZeroOlderCentreCounterpath/strict-build-0.log",
    "targets/06_AZeroOlderCentreCounterpath/official-same-object-replay-0.log",
    "targets/06_AZeroOlderCentreCounterpath/audit-imported-endpoints-0.log",
    "targets/06_AZeroOlderCentreCounterpath/AuditTarget0.lean",
    "targets/06_AZeroOlderCentreCounterpath/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroOlderCentreCounterpath.lean",
    "payload/sources/P196/Direct196Overflow/AZeroOlderCentreCounterpath.lean",
    "targets/07_AZeroOlderSPrefixStates/execution.json",
    "targets/07_AZeroOlderSPrefixStates/target-0.json",
    "targets/07_AZeroOlderSPrefixStates/strict-build-0.log",
    "targets/07_AZeroOlderSPrefixStates/official-same-object-replay-0.log",
    "targets/07_AZeroOlderSPrefixStates/audit-imported-endpoints-0.log",
    "targets/07_AZeroOlderSPrefixStates/AuditTarget0.lean",
    "targets/07_AZeroOlderSPrefixStates/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroOlderSPrefixStates.lean",
    "payload/sources/P196/Direct196Overflow/AZeroOlderSPrefixStates.lean",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroProductChoiceCompleteness.olean",
    "payload/lib/P196/Direct196Overflow/AZeroOlderRPrefixObstruction.olean",
    "payload/lib/P196/Direct196Overflow/AZeroOlderCentreCounterpath.olean",
    "payload/lib/P196/Direct196Overflow/AZeroOlderSPrefixStates.olean",
    "original_four/original.zip",
)
ACCEPTANCE_SHA = "2305d6472702658647996b626420a94f743a7edb1c8388da8da9462db051c83a"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == "ci/direct196-finite8-completed8-782af1fa-5c8c105226cc"
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact diagnostics workflow")
    path = Path(READER)
    need(path.is_file() and not path.is_symlink() and sha(path.read_bytes()) == READER_SHA,
         "unchanged original reader")
    spec = importlib.util.spec_from_file_location("unchanged_artifact_reader", path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "finite8-completed-eight-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "finite8-completed-eight-original.zip"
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
                need(sha(data) == ACCEPTANCE_SHA, "original successful acceptance identity")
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
    receipt = {"status": "EXACT_SUCCESSFUL_RUN_OUTPUTS_EXTRACTED", "source_commit": SOURCE,
        "run_id": RUN, "job_id": JOB, "artifact_id": ARTIFACT, "artifact_sha256": ZIP_SHA,
        "artifact_bytes": SIZE, "members": records, "Lean_invocations": 0,
        "ledger_writes": 0, "ref_updates": 0, "new_acceptance_claimed": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
