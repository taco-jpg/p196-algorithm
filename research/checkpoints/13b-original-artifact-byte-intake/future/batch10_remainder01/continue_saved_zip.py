"""Continue one interrupted original-byte intake from its already saved Git ZIP.
No Actions artifact endpoint, source execution, compiler, or automatic retry.
"""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import time
import urllib.error
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
def dump(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
def read_exact(path, pin):
    raw = path.read_bytes()
    assert len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], str(path)
    return raw
intent_raw = (HERE / "INTENT.json").read_bytes()
assert sha(intent_raw) == os.environ["EXPECTED_INTENT_SHA256"]
C = json.loads(intent_raw)
assert C["schema"] == "p196-saved-git-zip-remainder-intent-v1"
assert C["repository"] == os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm"
assert os.environ["GITHUB_REF"] == "refs/heads/" + C["branch"]
assert os.environ["GITHUB_EVENT_NAME"] == "push"
assert os.environ["GITHUB_RUN_ATTEMPT"] == "1", "No unchanged retry"
event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
assert event.get("created") is True, "Only the first branch creation"
assert C["original_artifact_transfers_before"] == 1
assert C["original_artifact_transfers_planned"] == 0
assert C["partial_member_passes_before"] == 1 and C["complete_member_passes_before"] == 0
assert C["completed_member_count"] == 178
assert C["pending_post_outcome"] == "UNKNOWN"
assert C["additional_original_download_authorized"] is False
assert C["compile"] is False and C["kernel_replay"] is False and C["query"] is False
assert C["production_control"] is False and C["proof_acceptance"] is False
assert C["source_sha256"] == sha(Path(__file__).read_bytes())
# An independent access receipt is a final binding prerequisite, not a fallback.
access_pin = C["authorized_access_receipt"]
assert isinstance(access_pin, dict), "Observed authorized access must be bound before activation"
assert access_pin["path"] == "AUTHORIZED_ACCESS.json"
access = json.loads(read_exact(HERE / access_pin["path"], access_pin))
assert access["schema"] == "p196-observed-authorized-repository-access-v1"
assert access["repository"] == C["repository"]
assert access["authorized_access_observed"] is True
assert access["transport_or_credentials_changed"] is False
assert access["saved_zip_git_blob_sha1"] == C["saved_zip"]["git_blob_sha1"]
assert access["continuation_branch"] == C["branch"]
assert access["source_sha256"] == C["source_sha256"]
assert access["original_artifact_redownload_authorized"] is False
assert access["observed_operation"] == "HOSTED_GET_ONLY_ACCESS_OBSERVATION"
assert access["observation_outcome"] == "SUCCESS"
assert access["same_github_token_transport"] is True
assert access["observed_http403"] is False
assert isinstance(access["hosted_observation_run_id"], int) and access["hosted_observation_run_id"] > 0
assert isinstance(access["hosted_observation_job_id"], int) and access["hosted_observation_job_id"] > 0
assert re.fullmatch(r"[0-9a-f]{40}", access["hosted_observation_source"])
assert access["owner"] in ("/root", "/root/publication_audit")
partial_raw = read_exact(HERE / "PARTIAL_MANIFEST.json", C["partial_manifest"])
partial = json.loads(partial_raw)
failure_raw = read_exact(HERE / "FAILURE_MANIFEST.json", C["failure_manifest"])
failure = json.loads(failure_raw)
assert partial["original"]["git_blob_sha1"] == C["saved_zip"]["git_blob_sha1"]
assert partial["original"]["sha256"] == C["saved_zip"]["sha256"]
assert partial["original"]["bytes"] == C["saved_zip"]["bytes"]
assert partial["transfer_accounting"]["successfully_published_original_members"] == 178
assert partial["transfer_accounting"]["original_artifact_transfers"] == 1
assert partial["transfer_accounting"]["partial_member_passes"] == 1
assert partial["transfer_accounting"]["complete_member_passes"] == 0
assert partial["failure"]["next_member_identity_unobserved"] is True
records = partial["records"]
assert len(records) == 180 and len({r["name"] for r in records}) == 180
assert records[0]["name"] == "ORIGINAL_API_METADATA.json"
assert records[1]["name"] == "ORIGINAL_ARTIFACT.zip"
assert records[1]["git_blob_sha1"] == C["saved_zip"]["git_blob_sha1"]
completed = records[2:]
assert len(completed) == 178
assert completed[-1]["name"] == partial["failure"]["last_completed_member"]
assert completed[-1]["git_blob_sha1"] == partial["failure"]["last_completed_member_blob"]
assert failure["partial_blob_manifest_sha256"] == sha(partial_raw)
assert C["output_tag"] == "fixedcarry_head_saved_zip_remainder01"
OUT_ROOT = Path(os.environ["RUNNER_TEMP"]) / "13b-original-byte-remainder"
OUT_ROOT.mkdir(exist_ok=True)
OUT = OUT_ROOT / C["output_tag"]
OUT.mkdir(exist_ok=False)
(OUT / "member_bytes").mkdir()
def atomic_write(path, raw):
    temporary = path.with_name(path.name + ".pending")
    with open(temporary, "xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(temporary, path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
progress = {
    "schema": "p196-saved-git-zip-remainder-progress-v1",
    "status": "VALIDATED_BEFORE_ANY_API_REQUEST",
    "collector_commit": os.environ["GITHUB_SHA"],
    "collector_run_id": int(os.environ["GITHUB_RUN_ID"]),
    "intent_sha256": sha(intent_raw),
    "prior_records": records,
    "new_records": [],
    "requests": [],
    "pending": None,
    "forbidden_repost_git_blob_ids": [],
    "accounting": {
        "original_artifact_transfers_before": 1, "original_artifact_transfers_this_job": 0,
        "partial_member_passes_before": 1, "complete_member_passes_before": 0,
        "completed_original_members_skipped_without_reading": 0,
        "remaining_original_members_read": 0, "existing_remaining_blobs_reused": 0,
        "new_original_member_blobs_posted": 0,
        "unknown_prior_post_members_kept_zip_backed": 0,
        "original_zip_git_reads": 0, "known_pending_post_outcome_before": "UNKNOWN"
    },
    "proof_acceptance": False,
    "execution": {"lean": 0, "kernel_replay": 0, "query": 0,
                  "production_control": 0, "artifact_contents_executed": 0}
}
def preserve_progress():
    atomic_write(OUT / "PROGRESS.json", dump(progress))
preserve_progress()
API = "https://api.github.com/repos/" + C["repository"]
TOKEN = os.environ["GH_TOKEN"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None
opener = urllib.request.build_opener(NoRedirect)
last_mutation_dispatch = [None]
def api(path, data=None, missing_ok=False):
    if data is None:
        assert re.fullmatch(r"/git/blobs/[0-9a-f]{40}", path)
    else:
        assert path == "/git/blobs" and missing_ok is False
    row = {"method": "GET" if data is None else "POST", "path": path,
           "state": "DISPATCH_INTENT_SAVED"}
    progress["requests"].append(row)
    preserve_progress()
    request = urllib.request.Request(API + path,
        data=None if data is None else json.dumps(data).encode(),
        headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    if data is not None:
        if last_mutation_dispatch[0] is not None:
            time.sleep(max(0.0, 1.05 - (time.monotonic() - last_mutation_dispatch[0])))
        last_mutation_dispatch[0] = time.monotonic()
    try:
        with opener.open(request, timeout=120) as response:
            raw = response.read(C["max_api_response_bytes"] + 1)
            assert len(raw) <= C["max_api_response_bytes"]
            value = json.loads(raw)
    except urllib.error.HTTPError as error:
        row["state"] = "HTTP_ERROR"
        row["http_status"] = error.code
        preserve_progress()
        if data is None and missing_ok and error.code == 404:
            return None
        raise
    except BaseException:
        row["state"] = "OUTCOME_UNKNOWN_NO_RETRY"
        preserve_progress()
        raise
    row["state"] = "RESPONSE_RECEIVED"
    row["response_sha256"] = sha(raw)
    preserve_progress()
    return value
def decode_blob(value, expected_sha1, expected_sha256=None, expected_bytes=None):
    assert value["sha"] == expected_sha1 and value["encoding"] == "base64"
    raw = base64.b64decode("".join(value["content"].split()), validate=True)
    assert len(raw) == value["size"] and blob_id(raw) == expected_sha1
    if expected_bytes is not None:
        assert len(raw) == expected_bytes
    if expected_sha256 is not None:
        assert sha(raw) == expected_sha256
    return raw
def preserve_unpublished(name, raw, kind, prior_post_unknown=False):
    expected = {"name": name, "git_blob_sha1": blob_id(raw), "sha256": sha(raw), "bytes": len(raw)}
    if prior_post_unknown and expected["git_blob_sha1"] not in progress["forbidden_repost_git_blob_ids"]:
        progress["forbidden_repost_git_blob_ids"].append(expected["git_blob_sha1"])
        preserve_progress()
    local = OUT / "member_bytes" / expected["git_blob_sha1"]
    if not local.exists():
        atomic_write(local, raw)
    else:
        assert local.read_bytes() == raw
    progress["pending"] = {"record": expected, "kind": kind,
                           "state": "LOCAL_BYTES_AND_IDENTITY_SAVED_BEFORE_LOOKUP"}
    preserve_progress()
    found = api("/git/blobs/" + expected["git_blob_sha1"], missing_ok=True)
    if found is not None:
        assert decode_blob(found, expected["git_blob_sha1"], expected["sha256"], expected["bytes"]) == raw
        disposition = "EXACT_EXISTING_BLOB_REUSED_AFTER_IDENTITY_LOOKUP"
        if kind == "original_member":
            progress["accounting"]["existing_remaining_blobs_reused"] += 1
    elif expected["git_blob_sha1"] in progress["forbidden_repost_git_blob_ids"]:
        progress["pending"]["state"] = "CURRENT_LOOKUP404_PRIOR_POST_OUTCOME_REMAINS_UNKNOWN_NO_REPOST"
        preserve_progress()
        disposition = "SAVED_ZIP_AND_LOCAL_BYTES_ONLY_PRIOR_POST_OUTCOME_UNKNOWN"
        expected["git_blob_existence"] = "UNRESOLVED_CURRENT_GET404"
        expected["byte_storage"] = {"saved_zip_git_blob_sha1": C["saved_zip"]["git_blob_sha1"],
                                    "member_name": name, "local_failure_artifact_member": str(local.relative_to(OUT))}
        progress["accounting"]["unknown_prior_post_members_kept_zip_backed"] += 1
    else:
        progress["pending"]["state"] = "CONFIRMED_ABSENT_ONE_POST_ALLOWED"
        preserve_progress()
        value = api("/git/blobs", {"encoding": "base64", "content": base64.b64encode(raw).decode()})
        assert value["sha"] == expected["git_blob_sha1"]
        disposition = "ONE_NEW_BLOB_POST_CONFIRMED"
        if kind == "original_member":
            progress["accounting"]["new_original_member_blobs_posted"] += 1
    progress["new_records"].append(dict(expected, disposition=disposition, kind=kind))
    progress["pending"] = None
    preserve_progress()
    print("P196_REMAINDER_BYTE_BLOB " + json.dumps(expected, sort_keys=True), flush=True)
    return expected
try:
    zip_pin = C["saved_zip"]
    value = api("/git/blobs/" + zip_pin["git_blob_sha1"])
    raw = decode_blob(value, zip_pin["git_blob_sha1"], zip_pin["sha256"], zip_pin["bytes"])
    assert len(raw) <= C["max_zip_bytes"]
    progress["accounting"]["original_zip_git_reads"] = 1
    atomic_write(OUT / "ORIGINAL_ARTIFACT.zip", raw)
    progress["status"] = "EXACT_SAVED_ZIP_RECOVERED_NO_ORIGINAL_TRANSFER"
    preserve_progress()
    members = [dict(r) for r in completed]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = sorted(archive.infolist(), key=lambda item: item.filename)
        assert 178 < len(infos) <= C["max_members"]
        assert len({info.filename for info in infos}) == len(infos)
        assert sum(info.file_size for info in infos) <= C["max_total_member_bytes"]
        for info in infos:
            name = info.filename
            parts = PurePosixPath(name).parts
            assert name and not name.startswith("/") and "\\" not in name and ".." not in parts
            assert not info.is_dir() and not stat.S_ISLNK(info.external_attr >> 16)
            assert not (info.flag_bits & 1) and 0 <= info.file_size <= C["max_member_bytes"]
        assert [info.filename for info in infos[:178]] == [r["name"] for r in completed]
        for info, record in zip(infos[:178], completed):
            assert info.file_size == record["bytes"]
        progress["accounting"]["completed_original_members_skipped_without_reading"] = 178
        progress["first_unfinished_member_name"] = infos[178].filename
        progress["first_unfinished_member_prior_post_outcome"] = "UNKNOWN_UNTIL_EXACT_BLOB_LOOKUP"
        progress["status"] = "COMPLETED_PREFIX_SKIPPED_STARTING_REMAINDER_ONLY"
        preserve_progress()
        for index, info in enumerate(infos[178:], start=178):
            progress["pending"] = {"name": info.filename, "index": index, "state": "ONE_REMAINDER_READ_INTENT"}
            preserve_progress()
            data = archive.read(info)
            assert len(data) == info.file_size
            progress["accounting"]["remaining_original_members_read"] += 1
            members.append(preserve_unpublished(info.filename, data, "original_member", prior_post_unknown=(index == 178)))
    matches = {}
    for label, pin in C["expected_members"].items():
        matches[label] = [record for record in members if record["sha256"] == pin["sha256"]]
        assert matches[label], "Expected pinned original member absent: " + label
        if "bytes" in pin:
            assert all(record["bytes"] == pin["bytes"] for record in matches[label])
    manifest = {
        "schema": "p196-original-artifact-remainder-byte-intake-v1",
        "status": ("COMPLETE_ORIGINAL_IDENTITY_MAP_WITH_ZIP_BACKED_UNKNOWN_MEMBER_REVIEW_REQUIRED"
                   if progress["accounting"]["unknown_prior_post_members_kept_zip_backed"]
                   else "COMPLETE_ORIGINAL_IDENTITY_MAP_RECONCILED_FINAL_PROOF_INTAKE_PENDING"),
        "collector_commit": os.environ["GITHUB_SHA"],
        "collector_run_id": int(os.environ["GITHUB_RUN_ID"]),
        "original": partial["original"],
        "original_metadata": records[0], "archive": records[1],
        "prior_failure_manifest": C["failure_manifest"],
        "prior_partial_manifest": C["partial_manifest"],
        "forbidden_repost_git_blob_ids": list(progress["forbidden_repost_git_blob_ids"]),
        "members": members, "member_count": len(members),
        "expected_pinned_member_matches": matches,
        "transport_accounting": dict(progress["accounting"],
            total_known_original_artifact_transfers=1,
            full_original_archive_reextractions=0,
            this_job_remainder_only_passes=1,
            complete_identity_map_after_continuation=True),
        "execution": progress["execution"], "proof_acceptance": False,
        "qualification": "The 178 completed member bytes are reused from the pinned original partial manifest; only the unfinished remainder is read. The interrupted member is looked up by deterministic Git identity and is NEVER posted again: a404 preserves its exact saved-ZIP/local bytes and unresolved prior mutation. Every later first POST is separated by at least1 second. Original evidence is never executed."
    }
    manifest_raw = dump(manifest)
    atomic_write(OUT / "MANIFEST.json", manifest_raw)
    manifest_record = preserve_unpublished("MANIFEST.json", manifest_raw, "new_remainder_manifest")
    progress["status"] = "COMPLETED_REMAINDER_ONLY_ORIGINAL_BYTE_PRESERVATION"
    progress["manifest"] = manifest_record
    preserve_progress()
    print("P196_REMAINDER_INTAKE_MANIFEST " + json.dumps(manifest_record, sort_keys=True), flush=True)
except BaseException as error:
    progress["status"] = "FAILED_STOPPED_NO_AUTOMATIC_RETRY"
    progress["error"] = {"type": type(error).__name__, "message": str(error)}
    preserve_progress()
    raise
