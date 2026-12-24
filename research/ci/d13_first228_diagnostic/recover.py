#!/usr/bin/env python3
"""Recover one exact historical artifact log. No proof process is started."""
from pathlib import Path
import datetime, hashlib, json, os, resource, urllib.error, urllib.request, zipfile

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/d13-first228-diagnostic"
ARTIFACT_ID = 17761294829
ARCHIVE_SIZE = 20204570
ARCHIVE_SHA = "ec646a446636cee23205cfb5ff90782c35aca97d3851879b0b7e4ae3a5be5378"
LOG_SHA = "7da44ca9b81a84777eaedd0cf852905531163630fe49ab34f0f44766c085f791"
SOURCE_SHA = "ef70c44aec85032a53fa34af40a4fc2e4c3c6452539344d8e2f624cf4121d4be"
SOURCE_MEMBER = "payload/sources/P196/UniformSixRelaxationProbe/First228Fields.lean"
OUT = Path("reports/research/OriginalFirst228FieldsDiagnostics/51572413722_1")
WORK = Path(os.environ["RUNNER_TEMP"]) / "d13-first228-diagnostic"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    assert not path.exists(), "Never overwrite earlier diagnostic evidence"
    path.write_bytes(data)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

assert os.environ["GITHUB_REPOSITORY"] == REPO
assert os.environ["GITHUB_REF_NAME"] == BRANCH
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
assert not OUT.exists()
WORK.mkdir(parents=True, exist_ok=True)
archive_path = WORK / "historical.zip"
assert not archive_path.exists()
api_url = f"https://api.github.com/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}/zip"
request = urllib.request.Request(api_url, headers={
    "Authorization": "Bearer " + os.environ["GH_TOKEN"],
    "Accept": "application/vnd.github+json",
    "X-GitHub-Api-Version": "2022-11-28",
    "User-Agent": "p196-exact-log-recovery"
})
try:
    response = urllib.request.build_opener(NoRedirect).open(request, timeout=60)
except urllib.error.HTTPError as error:
    assert error.code in (301, 302, 303, 307, 308)
    location = error.headers["Location"]
    assert location.startswith("https://")
    # The token is intentionally omitted from the cross-host request.
    response = urllib.request.urlopen(location, timeout=60)
with response, archive_path.open("wb") as stream:
    digest = hashlib.sha256()
    count = 0
    while True:
        chunk = response.read(1024 * 1024)
        if not chunk:
            break
        count += len(chunk)
        assert count <= ARCHIVE_SIZE
        digest.update(chunk)
        stream.write(chunk)
assert count == ARCHIVE_SIZE and digest.hexdigest() == ARCHIVE_SHA
with zipfile.ZipFile(archive_path) as archive:
    names = archive.namelist()
    assert len(names) == len(set(names))
    def member(expected):
        hits = [name for name in names if name == expected or name.endswith("/" + expected)]
        assert len(hits) == 1, (expected, hits)
        return hits[0], archive.read(hits[0])
    log_member, log = member("strict-build-0.log")
    source_member, source = member(SOURCE_MEMBER)
    assert sha(log) == LOG_SHA and sha(source) == SOURCE_SHA
    receipt_member, target_receipt = member("target-0.json")
    target = json.loads(target_receipt)
    assert target["status"] == "failed" and target["stage"] == "strict_compile"
    assert target["source_sha256"] == SOURCE_SHA
    assert target["build"]["exit_code"] == 1 and target["build"]["log_sha256"] == LOG_SHA
    assert "replay" not in target and "endpoint_audit" not in target
put(OUT / "strict-build-0.log", log)
put(OUT / "target-0.json", target_receipt)
put(OUT / "First228Fields.failed-source.lean", source)
record = {
    "status": "EXACT_HISTORICAL_COMPILER_DIAGNOSTIC_RECOVERED_NO_PROOF_RERUN",
    "artifact_id": ARTIFACT_ID, "archive_sha256": ARCHIVE_SHA,
    "archive_bytes": count, "archive_member_count": len(names),
    "log_member": log_member, "log_sha256": sha(log), "log_bytes": len(log),
    "source_member": source_member, "source_sha256": sha(source),
    "target_receipt_member": receipt_member, "target_receipt_sha256": sha(target_receipt),
    "original_run_id": 51572413722, "original_job_id": 159394084218,
    "original_source_commit": "69f3be9762acb3820c577ae2652300ab5e6908fb",
    "original_receipt_commit": "42f0309f5b04a842a013a015621d197294431cbd",
    "recovery_source_commit": os.environ["GITHUB_SHA"],
    "recovery_run_id": os.environ["GITHUB_RUN_ID"],
    "recovery_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "compiler_invoked": False, "checker_invoked": False,
    "original_build_exit_code": 1, "original_replay_started": False,
    "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat()
}
put(OUT / "recovery.json", (json.dumps(record, indent=2) + "\n").encode())
print("BEGIN_EXACT_HISTORICAL_LEAN_DIAGNOSTIC", flush=True)
print(log.decode("utf-8"), end="", flush=True)
print("END_EXACT_HISTORICAL_LEAN_DIAGNOSTIC", flush=True)
print(json.dumps(record), flush=True)
