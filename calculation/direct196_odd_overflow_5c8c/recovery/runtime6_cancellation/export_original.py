#!/usr/bin/env python3
"""Preserve one exact completed cancellation archive; GET requests only."""
import base64, hashlib, importlib.util, io, json, os, re, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/direct196-a-runtime6-cancel-evidence-5c8c105226cc"
SOURCE = "32c987901dd6286a87fbdf0ad0047ae615885695"
RUN, JOB, ARTIFACT, SIZE = 51693059412, 159795955115, 17810724999, 6476
NAME = "direct196-runtime6-cancellation-51693059412-1"
ZIP_SHA = "d1ddb0673adf2e2cc386b9cf8857e0a38cdf9df3f8f09496121242c978a62c26"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
EXPECTED = {
  "cancel_http_status": 202,
  "cancel_requests": 1,
  "catalog_calls": 0,
  "force_cancel_requests": 0,
  "main_ref_updates": 0,
  "new_run": "51693059412",
  "new_source": "32c987901dd6286a87fbdf0ad0047ae615885695",
  "observed_conclusion": "cancelled",
  "observed_status": "completed",
  "observed_total_jobs": 0,
  "old_branch": "research/direct196-a-publish-runtime6-5c8c105226cc",
  "old_run": 51689808630,
  "old_source": "459db7afa313ae4810012b8710318c2fafaac423",
  "proof_calls": 0,
  "schema": 1,
  "status": "PASS_PREVIOUS_ATTEMPT_CANCELLED_WITH_ZERO_JOBS"
}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def old_origin(run, jobs):
    need(run["id"] == 51689808630
         and run["head_sha"] == "459db7afa313ae4810012b8710318c2fafaac423"
         and run["head_branch"] == "research/direct196-a-publish-runtime6-5c8c105226cc"
         and run["workflow_id"] == 467281354 and run["run_attempt"] == 1
         and run["event"] == "push", "exact old own run")
    need(jobs["total_count"] == 0 and jobs["jobs"] == [], "original zero-job observations")

def validate_members(data):
    need("receipt.json" in data and "before.run.original.json" in data
         and "before.jobs.original.json" in data and "cancel_response.original" in data,
         "original required members")
    need(json.loads(data["receipt.json"]) == EXPECTED, "exact completed cancellation receipt")
    before = json.loads(data["before.run.original.json"])
    old_origin(before, json.loads(data["before.jobs.original.json"]))
    need(before["status"] in ("pending", "queued") and before["conclusion"] is None,
         "original unstarted before state")
    indices = sorted(int(re.fullmatch(r"after_(\d)\.run\.original\.json", name)[1])
                     for name in data if re.fullmatch(r"after_(\d)\.run\.original\.json", name))
    need(indices and indices == list(range(len(indices))), "contiguous bounded original after states")
    expected_names = {"receipt.json", "before.run.original.json",
                      "before.jobs.original.json", "cancel_response.original"}
    for i in indices:
        label = "after_" + str(i)
        expected_names.update((label + ".run.original.json", label + ".jobs.original.json"))
        run = json.loads(data[label + ".run.original.json"])
        old_origin(run, json.loads(data[label + ".jobs.original.json"]))
        if i == indices[-1]:
            need(run["status"] == "completed" and run["conclusion"] == "cancelled",
                 "actual final ordinary cancellation")
        else:
            need(run["status"] in ("pending", "queued") and run["conclusion"] is None,
                 "original intermediate unstarted state")
    need(set(data) == expected_names, "only complete original cancellation members")

def emit_text(name, raw):
    text = raw.decode("utf-8")
    record = {"member": name, "bytes": len(raw), "sha256": sha(raw)}
    print("BEGIN_ORIGINAL_DIAGNOSTIC " + json.dumps(record, sort_keys=True), flush=True)
    print(text, end="", flush=True)
    if not raw.endswith(b"\n"):
        print(flush=True)
    print("END_ORIGINAL_DIAGNOSTIC " + name, flush=True)
    return record

def main():
    need(os.environ["GITHUB_REPOSITORY"] == REPO
         and os.environ["GITHUB_REF_NAME"] == BRANCH
         and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact evidence-only workflow")
    reader_path = Path(READER)
    need(reader_path.is_file() and not reader_path.is_symlink()
         and sha(reader_path.read_bytes()) == READER_SHA, "unchanged original GET reader")
    spec = importlib.util.spec_from_file_location("original_get_reader", reader_path)
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out = Path(os.environ["RUNNER_TEMP"]) / "runtime6-cancellation-original"
    need(not out.exists(), "fresh external output")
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
         "exact original artifact identity")
    need(r["id"] == RUN and r["head_sha"] == SOURCE and r["run_attempt"] == 1
         and r["head_branch"] == "research/direct196-a-cancel-obsolete-runtime6-5c8c105226cc"
         and r["event"] == "push" and r["status"] == "completed"
         and r["conclusion"] == "success", "exact original successful controller")
    need(j["id"] == JOB and j["run_id"] == RUN and j["status"] == "completed"
         and j["conclusion"] == "success", "exact original completed job")
    raw_zip = reader.get(api + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    need(len(raw_zip) == SIZE and sha(raw_zip) == ZIP_SHA, "complete pinned original ZIP")
    (out / "original_artifact.zip").write_bytes(raw_zip)
    with zipfile.ZipFile(io.BytesIO(raw_zip)) as z:
        names = z.namelist()
        need(len(names) <= 24 and len(names) == len(set(names)), "bounded unique archive")
        need(all("/" not in n and "\\" not in n and
                 (n in ("receipt.json", "cancel_response.original") or
                  re.fullmatch(r"(before|after_\d)\.(run|jobs)\.original\.json", n))
                 for n in names), "only fixed root evidence names")
        need(sum(x.file_size for x in z.infolist()) <= 1048576
             and all(x.file_size <= 262144 and not x.is_dir() for x in z.infolist()),
             "bounded original uncompressed evidence")
        data = {name: z.read(name) for name in names}
    validate_members(data)
    records = []
    members_dir = out / "members"
    members_dir.mkdir()
    for name in sorted(data):
        (members_dir / name).write_bytes(data[name])
        records.append(emit_text(name, data[name]))
    archive_record = {"name": "original_artifact.zip", "bytes": SIZE, "sha256": ZIP_SHA,
                      "git_blob": hashlib.sha1(b"blob " + str(SIZE).encode() + b"\0" + raw_zip).hexdigest(),
                      "encoding": "base64", "chunks": 1}
    print("BEGIN_ORIGINAL_ARCHIVE " + json.dumps(archive_record, sort_keys=True), flush=True)
    print(base64.b64encode(raw_zip).decode("ascii"), flush=True)
    print("END_ORIGINAL_ARCHIVE original_artifact.zip", flush=True)
    receipt = {"status": "EXACT_ORIGINAL_CANCELLATION_ARCHIVE_EXPORTED",
               "source_commit": SOURCE, "run_id": RUN, "job_id": JOB,
               "artifact_id": ARTIFACT, "artifact": archive_record, "members": records,
               "Lean_invocations": 0, "catalog_calls": 0, "cancellation_requests": 0,
               "ledger_writes": 0, "ref_updates": 0, "main_installation_claimed": False}
    (out / "export_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
