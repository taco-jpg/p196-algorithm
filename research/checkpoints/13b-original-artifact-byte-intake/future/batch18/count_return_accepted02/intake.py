"""Preserve bytes from one pinned completed Actions artifact. Never execute its contents."""
import base64
import hashlib
import io
import json
import os
import re
import time
from pathlib import Path, PurePosixPath
import stat
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
intent_raw = (HERE / "INTENT.json").read_bytes()
assert hashlib.sha256(intent_raw).hexdigest() == os.environ["EXPECTED_INTENT_SHA256"]
C = json.loads(intent_raw)
assert hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == C["source_sha256"]
access_pin = C["authorized_new_write_receipt"]
assert isinstance(access_pin, dict), "Actual same-profile new-write evidence and final owner disposition required"
assert access_pin["path"] == "AUTHORIZED_ACCESS.json"
access_raw = (HERE / access_pin["path"]).read_bytes()
assert len(access_raw) == access_pin["bytes"] and hashlib.sha256(access_raw).hexdigest() == access_pin["sha256"]
access = json.loads(access_raw)
assert access["schema"] == "p196-paced-first-artifact-owner-disposition-v1"
assert access["same_profile_confirmed_new_write"] is True
assert access["transport_or_credentials_changed"] is False
assert access["repository"] == C["repository"]
assert access["branch"] == C["branch"]
assert access["source_sha256"] == C["source_sha256"]
assert access["artifact_id"] == C["artifact_id"]
assert access["artifact_sha256"] == C["artifact_sha256"]
assert access["first_original_transfer_only"] is True
assert access["owner"] == "/root/publication_audit"
assert C["previous_connector_transfers"] == 0 and C["member_intake_before_this_job"] == 0
assert C["additional_hosted_transfers_authorized"] == 1
assert C["automatic_retry_allowed"] is False
assert all(C[key] is False for key in ("compile", "kernel_replay", "query", "production_control", "proof_acceptance"))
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
assert C["output_tag"] in ("count_return_accepted02",)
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
last_mutation_dispatch = [None]
def safe_headers(headers):
    names = ("date", "x-ratelimit-limit", "x-ratelimit-remaining", "x-ratelimit-reset",
             "x-ratelimit-used", "x-ratelimit-resource", "retry-after", "x-github-request-id")
    return {name: headers[name] for name in names if headers.get(name) is not None}
def api(path, data=None, missing_ok=False):
    assert ((data is None and (path in ALLOWED or re.fullmatch(r"/git/blobs/[0-9a-f]{40}", path)))
            or (data is not None and path == "/git/blobs" and not missing_ok))
    row = {"method": "GET" if data is None else "POST", "path": path, "state": "DISPATCH_INTENT_SAVED"}
    progress["requests"].append(row)
    preserve_progress()
    req = urllib.request.Request(API + path,
        data=None if data is None else json.dumps(data).encode(),
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    if data is not None:
        if last_mutation_dispatch[0] is not None:
            time.sleep(max(0.0, 1.05 - (time.monotonic() - last_mutation_dispatch[0])))
        last_mutation_dispatch[0] = time.monotonic()
    try:
        with urllib.request.build_opener(NoRedirect).open(req, timeout=120) as response:
            raw_response = response.read(C["max_api_response_bytes"] + 1)
            assert len(raw_response) <= C["max_api_response_bytes"]
            value = json.loads(raw_response)
            row["http_status"] = response.status
            row["response_headers"] = safe_headers(response.headers)
    except urllib.error.HTTPError as error:
        row["state"] = "HTTP_ERROR_STOP_NO_RETRY"
        row["http_status"] = error.code
        row["response_headers"] = safe_headers(error.headers)
        preserve_progress()
        if data is None and missing_ok and error.code == 404:
            return None
        raise
    except BaseException:
        row["state"] = "OUTCOME_UNKNOWN_STOP_NO_RETRY"
        preserve_progress()
        raise
    row["state"] = "RESPONSE_RECEIVED"
    row["response_sha256"] = sha(raw_response)
    preserve_progress()
    return value
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None
def download_original_once():
    assert progress["original_artifact_download_dispatches"] == 0
    progress["original_artifact_download_dispatches"] = 1
    preserve_progress()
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
(OUT / "blob_bytes").mkdir()
def atomic_write(path, raw):
    pending = path.with_name(path.name + ".pending")
    with open(pending, "xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(pending, path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
progress = {"schema": "p196-original-artifact-byte-intake-progress-v2",
            "status": "VALIDATED_BEFORE_ANY_API_REQUEST", "intent": C, "records": [],
            "requests": [], "pending": None, "attempted_post_ids": [],
            "confirmed_blob_ids": {}, "original_artifact_download_dispatches": 0,
            "existing_blobs_reused": 0, "same_job_identities_reused": 0,
            "new_blob_posts_confirmed": 0, "member_read_intents": []}
def preserve_progress():
    atomic_write(OUT / "PROGRESS.json", dump(progress))
def put(name, raw):
    oid = blob_id(raw)
    record = {"name": name, "git_blob_sha1": oid, "sha256": sha(raw), "bytes": len(raw)}
    local = OUT / "blob_bytes" / oid
    if local.exists():
        assert local.read_bytes() == raw
    else:
        atomic_write(local, raw)
    progress["pending"] = {"record": record, "state": "LOCAL_BYTES_FSYNCED_BEFORE_IDENTITY_LOOKUP"}
    preserve_progress()
    if oid in progress["confirmed_blob_ids"]:
        known = progress["confirmed_blob_ids"][oid]
        assert known["sha256"] == record["sha256"] and known["bytes"] == record["bytes"]
        disposition = "SAME_JOB_CONFIRMED_IDENTITY_REUSED"
        progress["same_job_identities_reused"] += 1
    else:
        found = api("/git/blobs/" + oid, missing_ok=True)
        if found is not None:
            assert found["sha"] == oid and found["encoding"] == "base64"
            existing = base64.b64decode("".join(found["content"].split()), validate=True)
            assert found["size"] == len(existing) == len(raw)
            assert blob_id(existing) == oid and sha(existing) == record["sha256"] and existing == raw
            disposition = "EXACT_EXISTING_BLOB_REUSED"
            progress["existing_blobs_reused"] += 1
        else:
            assert oid not in ('4fe300d499801f4154146c8e0cccf7ec20e57ec5', '2fe22bc651962989a8061f919841aeea8764714f', '804ecdfeacf1b7e637a1374f886d679ba4ec557f', '44d6757cea4e5d99cae0bf18ff8d6d3619b16704', '2b4fdfb7a0d6437f8db24b16021dcafcfb93d525', 'cf05868e84198f8665bb18a5f516973aa2121cd1', '7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1'), "Never re-POST a preserved unresolved original blob OID"
            assert oid not in progress["attempted_post_ids"], "Never repeat an uncertain or prior POST for this OID"
            progress["attempted_post_ids"].append(oid)
            progress["pending"]["state"] = "ONE_FIRST_POST_INTENT_SAVED"
            preserve_progress()
            value = api("/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
            assert value["sha"] == oid, "Exact original bytes in Git blob"
            disposition = "ONE_FIRST_POST_CONFIRMED"
            progress["new_blob_posts_confirmed"] += 1
        progress["confirmed_blob_ids"][oid] = {"sha256": record["sha256"], "bytes": record["bytes"]}
    progress["records"].append(record)
    progress["pending"] = None
    preserve_progress()
    print("P196_ORIGINAL_BYTE_BLOB " + json.dumps(record, sort_keys=True), flush=True)
    print("P196_ORIGINAL_BYTE_DISPOSITION " + json.dumps({"name": name, "git_blob_sha1": oid, "disposition": disposition}, sort_keys=True), flush=True)
    return record
preserve_progress()
try:
    run = api("/actions/runs/" + str(C["run_id"]))
    job = api("/actions/jobs/" + str(C["job_id"]))
    artifact = api("/actions/artifacts/" + str(C["artifact_id"]))
    assert run["id"] == C["run_id"] and run["head_sha"] == C["head_sha"]
    assert run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "failure"
    assert job["id"] == C["job_id"] and job["run_id"] == C["run_id"]
    assert job["status"] == "completed" and job["conclusion"] == "failure"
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
    atomic_write(OUT / "ORIGINAL_ARTIFACT.zip", raw)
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
            progress["member_read_intents"].append({"name": name, "bytes": info.file_size})
            preserve_progress()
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
                                 "same_immutable_artifact_id_and_sha256": True,
                                 "existing_blobs_reused": progress["existing_blobs_reused"],
                                 "same_job_identities_reused": progress["same_job_identities_reused"],
                                 "new_blob_posts_confirmed": progress["new_blob_posts_confirmed"],
                                 "first_POST_minimum_seconds": 1.05,
                                 "original_artifact_download_dispatches": progress["original_artifact_download_dispatches"]},
        "execution": {"lean_compilations": 0, "kernel_replays": 0, "mathematical_queries": 0,
                      "production_controls": 0, "artifact_contents_executed": 0},
        "proof_acceptance": False,
        "remaining_byte_binding": "Independent consumer verifies original report, source closure, actual object/replay presence or absence, and reached axiom inventories. This collector never accepts a proof."
    }
    manifest_bytes = dump(manifest)
    atomic_write(OUT / "MANIFEST.json", manifest_bytes)
    record = put("MANIFEST.json", manifest_bytes)
    progress["status"] = "COMPLETED_ORIGINAL_BYTE_EXTRACTION_ONLY"
    progress["manifest"] = record
    preserve_progress()
    print("P196_ORIGINAL_BYTE_INTAKE_MANIFEST " + json.dumps(record, sort_keys=True), flush=True)

except BaseException as error:
    progress["status"] = "FAILED_STOPPED_NO_RETRY"
    progress["error"] = {"type": type(error).__name__, "message": str(error).replace(TOKEN, "[REDACTED]")}
    preserve_progress()
    raise
