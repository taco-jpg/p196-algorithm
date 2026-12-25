#!/usr/bin/env python3
"""Copy exact original completed post17 isolated36 outputs; never run Lean or change a ref."""
import hashlib, importlib.util, json, os, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
SOURCE = "ca204d4cac376193c997bd62157d011c4328a52b"
RUN = 51863752161
JOB = 160344501579
ARTIFACT = 17878397781
NAME = "direct196-post17-36-isolated-51863752161-1"
SIZE = 359236783
ZIP_SHA = "47c7807d6e6eead8040c9dbd2cf9322b837cf7e2fde2fdc0244aad92989c4725"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PREFIX = "post17-36-isolated/"
MEMBERS = (
    "execution.json",
    "accepted_inputs.json",
    "policy.json",
    "intake.json",
    "accepted_input_origin_receipt.json",
    "runtime.json",
    "original_pins.json",
    "parsed_imports.json",
    "targets/33_AZeroSevenRetainedLocalLoop/execution.json",
    "targets/33_AZeroSevenRetainedLocalLoop/target-0.json",
    "targets/33_AZeroSevenRetainedLocalLoop/strict-build-0.log",
    "targets/33_AZeroSevenRetainedLocalLoop/official-same-object-replay-0.log",
    "targets/33_AZeroSevenRetainedLocalLoop/audit-imported-endpoints-0.log",
    "targets/33_AZeroSevenRetainedLocalLoop/AuditTarget0.lean",
    "targets/33_AZeroSevenRetainedLocalLoop/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSevenRetainedLocalLoop.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedLocalLoop.lean",
    "targets/34_AZeroAlternatingFiveFour/execution.json",
    "targets/34_AZeroAlternatingFiveFour/target-0.json",
    "targets/34_AZeroAlternatingFiveFour/strict-build-0.log",
    "targets/34_AZeroAlternatingFiveFour/official-same-object-replay-0.log",
    "targets/34_AZeroAlternatingFiveFour/audit-imported-endpoints-0.log",
    "targets/34_AZeroAlternatingFiveFour/AuditTarget0.lean",
    "targets/34_AZeroAlternatingFiveFour/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroAlternatingFiveFour.lean",
    "payload/sources/P196/Direct196Overflow/AZeroAlternatingFiveFour.lean",
    "targets/35_AZeroSevenRetainedLoopHistory/execution.json",
    "targets/35_AZeroSevenRetainedLoopHistory/target-0.json",
    "targets/35_AZeroSevenRetainedLoopHistory/strict-build-0.log",
    "targets/35_AZeroSevenRetainedLoopHistory/official-same-object-replay-0.log",
    "targets/35_AZeroSevenRetainedLoopHistory/audit-imported-endpoints-0.log",
    "targets/35_AZeroSevenRetainedLoopHistory/AuditTarget0.lean",
    "targets/35_AZeroSevenRetainedLoopHistory/explicit-full-type-and-axiom-audit.log",
    "audits/AZeroSevenRetainedLoopHistory.lean",
    "payload/sources/P196/Direct196Overflow/AZeroSevenRetainedLoopHistory.lean",
    "complete_resume/receipt.json",
)
BINARY_MEMBERS = (
    "payload/lib/P196/Direct196Overflow/AZeroSevenRetainedLocalLoop.olean",
    "payload/lib/P196/Direct196Overflow/AZeroAlternatingFiveFour.olean",
    "payload/lib/P196/Direct196Overflow/AZeroSevenRetainedLoopHistory.olean",
    "complete_resume/original-outputs.zip",
)
EXECUTION_SHA = "59076c690790994774c67468aba9303ef7b3908740f763e3f154be53427a97c2"

NESTED_MEMBER = "complete_resume/original-outputs.zip"
NESTED_BYTES = 18797714
NESTED_SHA = "5ba9ff56320e0b13dbc0b2eb0763333e511d7fb17df660d467217e07486e3693"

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
    out = Path(os.environ["RUNNER_TEMP"]) / "post17-completed-original-outputs"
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
    archive = Path(os.environ["RUNNER_TEMP"]) / "post17-completed-original-success.zip"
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
                need(sha(data) == EXECUTION_SHA, "original complete execution record identity")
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
            if member == NESTED_MEMBER:
                need(info.file_size == NESTED_BYTES, "exact historical container size")
            else:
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
            if member == NESTED_MEMBER:
                need(total == NESTED_BYTES and h.hexdigest() == NESTED_SHA,
                     "exact immutable historical container bytes")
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
