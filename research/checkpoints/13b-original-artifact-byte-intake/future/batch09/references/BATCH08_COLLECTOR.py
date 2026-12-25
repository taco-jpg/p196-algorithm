"""Preserve bytes from one pinned completed Actions artifact. Never execute its contents."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import stat
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
C = json.loads((HERE / "INTENT.json").read_bytes())
REPO = os.environ["GITHUB_REPOSITORY"]
assert REPO == C["repository"] == "taco-jpg/p196-algorithm"
assert os.environ["GITHUB_REF"] == "refs/heads/" + C["branch"]
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1", "No unchanged automatic retry"
event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
assert event.get("created") is True, "Only the first branch-creation push may transfer this artifact"
API = "https://api.github.com/repos/" + REPO
TOKEN = os.environ["GH_TOKEN"]
OUT_ROOT = Path(os.environ["RUNNER_TEMP"]) / "13b-original-byte-intake"
OUT_ROOT.mkdir(exist_ok=True)
assert C["output_tag"] in ("converse_rootcheck_hosted01",)
OUT = OUT_ROOT / C["output_tag"]
OUT.mkdir(exist_ok=False)
ALLOWED = {
    "/actions/runs/" + str(C["run_id"]),
    "/actions/jobs/" + str(C["job_id"]),
    "/actions/artifacts/" + str(C["artifact_id"]),
}
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
def dump(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
def api(path, data=None):
    assert (data is None and path in ALLOWED) or (data is not None and path == "/git/blobs")
    req = urllib.request.Request(API + path,
        data=None if data is None else json.dumps(data).encode(),
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(req, timeout=120) as response:
        return json.load(response)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None
def download_original_once():
    endpoint = "/actions/artifacts/" + str(C["artifact_id"]) + "/zip"
    request = urllib.request.Request(API + endpoint,
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.build_opener(NoRedirect).open(request, timeout=120) as response:
            raw = response.read(C["max_zip_bytes"] + 1)
    except urllib.error.HTTPError as error:
        assert error.code in (301, 302, 303, 307, 308)
        target = error.headers["Location"]
        parsed = urllib.parse.urlparse(target)
        assert parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password
        # Never forward the GitHub token to the signed artifact-storage URL.
        with urllib.request.urlopen(target, timeout=180) as response:
            raw = response.read(C["max_zip_bytes"] + 1)
    assert len(raw) <= C["max_zip_bytes"]
    return raw
progress = {"schema": "p196-original-artifact-byte-intake-progress-v1",
            "status": "STARTED", "intent": C, "records": []}
def preserve_progress():
    (OUT / "PROGRESS.json").write_bytes(dump(progress))
def put(name, raw):
    value = api("/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
    assert value["sha"] == blob_id(raw), "Exact original bytes in Git blob"
    record = {"name": name, "git_blob_sha1": value["sha"], "sha256": sha(raw), "bytes": len(raw)}
    progress["records"].append(record)
    preserve_progress()
    print("P196_ORIGINAL_BYTE_BLOB " + json.dumps(record, sort_keys=True), flush=True)
    return record
preserve_progress()
run = api("/actions/runs/" + str(C["run_id"]))
job = api("/actions/jobs/" + str(C["job_id"]))
artifact = api("/actions/artifacts/" + str(C["artifact_id"]))
assert run["id"] == C["run_id"] and run["head_sha"] == C["head_sha"]
assert run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "success"
assert job["id"] == C["job_id"] and job["run_id"] == C["run_id"]
assert job["status"] == "completed" and job["conclusion"] == "success"
steps = {s["name"]: s for s in job["steps"]}
assert steps[C["official_step"]]["conclusion"] == C["expected_step_conclusions"]["official"]
assert steps[C["tooling_step"]]["conclusion"] == C["expected_step_conclusions"]["tooling"]
assert steps[C["maintenance_step"]]["conclusion"] == C["expected_step_conclusions"]["maintenance"]
assert [s["name"] for s in job["steps"] if s["conclusion"] == "failure"] == C["expected_failed_steps"]
assert artifact["id"] == C["artifact_id"] and artifact["name"] == C["artifact_name"]
assert artifact["workflow_run"]["id"] == C["run_id"]
assert artifact["workflow_run"]["head_sha"] == C["head_sha"]
assert artifact["digest"] == "sha256:" + C["artifact_sha256"]
assert artifact["size_in_bytes"] == C["artifact_bytes"] and not artifact["expired"]
metadata = put("ORIGINAL_API_METADATA.json", dump({"run": run, "job": job, "artifact": artifact}))
# This is the first original ZIP transfer; no prior connector download occurred.
raw = download_original_once()
assert len(raw) == C["artifact_bytes"] and sha(raw) == C["artifact_sha256"]
(OUT / "ORIGINAL_ARTIFACT.zip").write_bytes(raw)
archive_record = put("ORIGINAL_ARTIFACT.zip", raw)
progress["status"] = "PINNED_ORIGINAL_ZIP_SAVED_BEFORE_MEMBER_INTAKE"
preserve_progress()
members = []
with zipfile.ZipFile(io.BytesIO(raw)) as archive:
    infos = archive.infolist()
    assert 0 < len(infos) <= C["max_members"]
    assert len({info.filename for info in infos}) == len(infos), "Duplicate archive members"
    assert sum(info.file_size for info in infos) <= C["max_total_member_bytes"]
    for info in sorted(infos, key=lambda x: x.filename):
        name = info.filename
        parts = PurePosixPath(name).parts
        assert name and not name.startswith("/") and "\\" not in name and ".." not in parts
        assert not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16)
        assert not (info.flag_bits & 1) and 0 <= info.file_size <= C["max_member_bytes"]
        data = archive.read(info)
        assert len(data) == info.file_size
        members.append(put(name, data))
matches = {}
assert C["expected_members"], "Exact source and report pins required"
for label, expected in C["expected_members"].items():
    matches[label] = [m for m in members if m["sha256"] == expected["sha256"]]
    assert matches[label], "Original expected " + label + " bytes missing"
    if "bytes" in expected:
        assert all(m["bytes"] == expected["bytes"] for m in matches[label])
manifest = {
    "schema": "p196-original-artifact-hosted-byte-intake-v1",
    "status": "EXACT_ORIGINAL_BYTES_PRESERVED_PROOF_INTAKE_PENDING",
    "collector_commit": os.environ["GITHUB_SHA"],
    "collector_run_id": int(os.environ["GITHUB_RUN_ID"]),
    "collector_run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
    "intent": C,
    "original_metadata": metadata,
    "archive": archive_record,
    "members": members,
    "member_count": len(members),
    "expected_pinned_member_matches": matches,
    "transport_accounting": {"previous_connector_transfers": 0, "this_hosted_transfer": 1,
                             "total_known_original_zip_transfers": 1,
                             "same_immutable_artifact_id_and_sha256": True},
    "execution": {"lean_compilations": 0, "kernel_replays": 0, "mathematical_queries": 0,
                  "production_controls": 0, "artifact_contents_executed": 0},
    "proof_acceptance": False,
    "remaining_byte_binding": "Independent consumer verifies original report, source closure, actual object/replay presence or absence, and reached axiom inventories. This collector never accepts a proof."
}
manifest_bytes = dump(manifest)
(OUT / "MANIFEST.json").write_bytes(manifest_bytes)
record = put("MANIFEST.json", manifest_bytes)
progress["status"] = "COMPLETED_ORIGINAL_BYTE_EXTRACTION_ONLY"
progress["manifest"] = record
preserve_progress()
print("P196_ORIGINAL_BYTE_INTAKE_MANIFEST " + json.dumps(record, sort_keys=True), flush=True)
