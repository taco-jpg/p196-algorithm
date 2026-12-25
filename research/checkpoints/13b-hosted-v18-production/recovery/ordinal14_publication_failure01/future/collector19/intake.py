"""Data-only preservation of the pinned ordinal14 artifact; never execute archive contents."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
C = json.loads((HERE / "INTENT.json").read_bytes())
REPO = os.environ["GITHUB_REPOSITORY"]
assert REPO == C["repository"] == "taco-jpg/p196-algorithm"
assert C["schema"] == "p196-ordinal14-zip-indexed-intake-intent-v1"
assert os.environ["GITHUB_REF"] == "refs/heads/" + C["branch"]
assert os.environ["GITHUB_EVENT_NAME"] == "push" and os.environ["GITHUB_RUN_ATTEMPT"] == "1"
assert json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()).get("created") is True
assert C["output_tag"] == "production_ordinal14_failed_publication"
assert C["artifact_id"] == 17871660520 and C["artifact_bytes"] == 153814082
assert C["artifact_sha256"] == "b1f3bcbeeffe2499a460ef53c70f30dc01ac661081776431af9040a15af2371a"
assert C["expected_member_count"] is None
assert C["reported_upload_file_count"] == C["expected_non_directory_member_count"] == 5112
assert C["max_members"] == 8192
assert C["chunk_bytes"] == 8 * 1024 * 1024
assert C["expected_zip_part_count"] == (C["artifact_bytes"] + C["chunk_bytes"] - 1) // C["chunk_bytes"] == 19
assert C["max_member_bytes"] == 128 * 1024 * 1024
assert C["max_total_member_bytes"] == 1024 * 1024 * 1024
assert C["previous_original_transfers"] == C["previous_member_passes"] == 0
assert C["authorized_original_transfers"] == C["authorized_member_passes"] == 1
assert C["artifact_contents_executed"] is False and C["automatic_post_retry"] is False
assert C["minimum_post_start_spacing_seconds"] >= 1.0

API = "https://api.github.com/repos/" + REPO
TOKEN = os.environ["GH_TOKEN"]
OUT_ROOT = Path(os.environ["RUNNER_TEMP"]) / "13b-production14-byte-intake"
OUT_ROOT.mkdir(exist_ok=True)
OUT = OUT_ROOT / C["output_tag"]
OUT.mkdir(exist_ok=False)
SHA40 = re.compile(r"^[a-f0-9]{40}$")
SHA64 = re.compile(r"^[a-f0-9]{64}$")
METADATA_GETS = {"/actions/runs/" + str(C["run_id"]),
                 "/actions/jobs/" + str(C["job_id"]),
                 "/actions/artifacts/" + str(C["artifact_id"])}
last_post_started = None
network_stopped = False
verified_blobs = {}
post_attempts = set()
original_forbidden_blob_ids = set(C["never_post_original_blob_ids"])
assert original_forbidden_blob_ids == {
    "4fe300d499801f4154146c8e0cccf7ec20e57ec5",
    "2fe22bc651962989a8061f919841aeea8764714f",
    "804ecdfeacf1b7e637a1374f886d679ba4ec557f",
    "44d6757cea4e5d99cae0bf18ff8d6d3619b16704",
    "2b4fdfb7a0d6437f8db24b16021dcafcfb93d525",
    "cf05868e84198f8665bb18a5f516973aa2121cd1",
    "7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1"}
assert set(C["never_post_original_tree_ids"]) == {
    "6a45f12e6cea4490fafa691a6858ff6cd6bb6ca6",
    "baf78fce225fccf7f45282897f5bacd32c206ac7",
    "d7142320ef401366e76effcbac87e31590afe615",
    "f6a131569798cb31d5c233c9de85fff491a19889"}
assert C["original_ordinal14_must_not_be_repeated"] is True
assert C["original_ordinal14_execution_claimed"] is True
assert C["original_ordinal13_must_not_be_repeated"] is True
assert C["sole_original_intake_owner"] == "/root/publication_audit"
assert isinstance(C["expected_job_steps"], list) and C["expected_job_steps"]
progress = {"schema":"p196-ordinal14-zip-intake-progress-v1",
            "status":"CREATED_NO_TRANSFER", "intent":C, "operations":[],
            "verified_blobs":[], "file_publications":[], "original_transfer_started":False,
            "member_pass_started":False, "runtime_invocations":0}
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
def dump(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")
def sync_dir(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
def save(file, raw, replace=False):
    file.parent.mkdir(parents=True, exist_ok=True)
    if not replace:
        with open(file, "xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    else:
        temporary = file.with_name(file.name + ".next")
        with open(temporary, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, file)
    sync_dir(file.parent)
def save_progress():
    save(OUT / "PROGRESS.json", dump(progress), replace=True)
def operation(status, **fields):
    record = {"sequence":len(progress["operations"]) + 1, "status":status, **fields}
    progress["operations"].append(record)
    save_progress()
    return record
def file_sha(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for raw in iter(lambda:stream.read(C["chunk_bytes"]), b""):
            digest.update(raw)
    return digest.hexdigest()
def api_get(path, allow_missing=False):
    global network_stopped
    assert path in METADATA_GETS or (
        path.startswith("/git/blobs/") and SHA40.fullmatch(path.rsplit("/",1)[1]))
    for attempt in range(1,4):
        assert not network_stopped, "Observed403/429 is terminal for this job"
        request = urllib.request.Request(API + path, headers={
            "Authorization":"Bearer " + TOKEN, "Accept":"application/vnd.github+json",
            "X-GitHub-Api-Version":"2022-11-28"})
        try:
            with urllib.request.urlopen(request, timeout=120) as response:
                return json.load(response)
        except urllib.error.HTTPError as error:
            if error.code in (403,429):
                network_stopped = True
            operation("GET_HTTP_FAILURE", endpoint=path, attempt=attempt,
                      http_status=error.code, terminal_limit=network_stopped)
            retryable = error.code in (408,500,502,503,504) or (allow_missing and error.code == 404)
            if allow_missing and error.code == 404 and attempt == 3:
                return None
            if not retryable or attempt == 3 or network_stopped:
                raise
        except (ConnectionError, TimeoutError, urllib.error.URLError) as error:
            reason = error.reason if isinstance(error, urllib.error.URLError) else error
            operation("GET_TRANSPORT_FAILURE", endpoint=path, attempt=attempt,
                      error_type=type(reason).__name__)
            if not isinstance(reason,(ConnectionError,TimeoutError)) or attempt == 3:
                raise
        time.sleep(attempt)
    raise RuntimeError("Unreachable GET state")
def post_blob_once(raw, oid, digest):
    global last_post_started, network_stopped
    assert not network_stopped and oid not in post_attempts
    assert oid not in original_forbidden_blob_ids, "Unresolved original POST is never repeated"
    if last_post_started is not None:
        delay = C["minimum_post_start_spacing_seconds"] - (time.monotonic()-last_post_started)
        if delay > 0:
            time.sleep(delay)
    assert not network_stopped
    post_attempts.add(oid)
    operation("BLOB_POST_RESERVED_NEVER_RETRY", git_blob_sha1=oid,
              sha256=digest, bytes=len(raw))
    request = urllib.request.Request(API + "/git/blobs", method="POST",
        data=json.dumps({"encoding":"base64","content":base64.b64encode(raw).decode("ascii")}).encode(),
        headers={"Authorization":"Bearer " + TOKEN,"Accept":"application/vnd.github+json",
                 "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
    last_post_started = time.monotonic()
    try:
        with urllib.request.urlopen(request, timeout=120) as response:
            result = json.load(response)
        assert result.get("sha") == oid, "Exact immutable blob creation"
        operation("BLOB_POST_RESPONSE_MATCHED_READBACK_PENDING", git_blob_sha1=oid,
                  sha256=digest, bytes=len(raw))
        return result
    except BaseException as error:
        if isinstance(error,urllib.error.HTTPError) and error.code in (403,429):
            network_stopped = True
        operation("BLOB_POST_FAILED_OR_UNKNOWN_NO_RETRY", git_blob_sha1=oid,
                  sha256=digest, bytes=len(raw), error_type=type(error).__name__,
                  http_status=getattr(error,"code",None))
        raise
def verify_blob(value, raw, oid):
    assert value and value.get("sha") == oid and value.get("encoding") == "base64"
    assert base64.b64decode(value["content"]) == raw, "Exact immutable byte readback"
def put_blob(raw):
    assert len(raw) <= C["chunk_bytes"]
    digest, oid = sha(raw), blob_id(raw)
    identity = {"git_blob_sha1":oid,"sha256":digest,"bytes":len(raw)}
    old = verified_blobs.get(digest)
    if old is not None:
        assert old == identity, "Exact local immutable deduplication"
        return identity
    existing = api_get("/git/blobs/" + oid, allow_missing=True)
    if existing is not None:
        verify_blob(existing,raw,oid)
        disposition = "EXISTING_EXACT_BLOB_RECONCILED"
    else:
        post_blob_once(raw,oid,digest)
        verify_blob(api_get("/git/blobs/" + oid,allow_missing=True),raw,oid)
        disposition = "NEW_BLOB_EXACTLY_READ_BACK"
    verified_blobs[digest] = identity
    progress["verified_blobs"].append({"disposition":disposition,**identity})
    save_progress()
    print("P196_ORDINAL14_BLOB " + json.dumps({"disposition":disposition,**identity},sort_keys=True),flush=True)
    return identity
def publish_file(path, logical_name):
    length, digest, parts = 0, hashlib.sha256(), []
    publication = {"name":logical_name,"status":"IN_PROGRESS_PARTS_ONLY",
                   "expected_bytes":path.stat().st_size,"parts":parts}
    progress["file_publications"].append(publication)
    save_progress()
    with open(path,"rb") as stream:
        while True:
            raw = stream.read(C["chunk_bytes"])
            if not raw:
                break
            part = put_blob(raw)
            parts.append({"index":len(parts),"offset":length,**part})
            length += len(raw)
            digest.update(raw)
            publication["verified_prefix_bytes"] = length
            save_progress()
    if not parts:
        parts.append({"index":0,"offset":0,**put_blob(b"")})
    assert length == path.stat().st_size
    result = {"name":logical_name,"bytes":length,"sha256":digest.hexdigest(),"parts":parts}
    publication.update({"status":"COMPLETE_EXACT_PARTS",**result})
    save_progress()
    return result
def publish_selected_original(path, member, zip_record, index_record):
    # An unavailable forbidden object remains fully preserved by the original ZIP.
    # Its original status is not changed, and no selected-part POST is attempted.
    unavailable, offset = [], 0
    with open(path,"rb") as stream:
        while True:
            raw = stream.read(C["chunk_bytes"])
            if not raw:
                break
            oid, digest = blob_id(raw), sha(raw)
            if oid in original_forbidden_blob_ids:
                existing = api_get("/git/blobs/" + oid, allow_missing=True)
                if existing is None:
                    unavailable.append({"offset":offset,"bytes":len(raw),
                                        "sha256":digest,"git_blob_sha1":oid})
                else:
                    verify_blob(existing,raw,oid)
                    identity = {"git_blob_sha1":oid,"sha256":digest,"bytes":len(raw)}
                    cached = verified_blobs.get(digest)
                    assert cached is None or cached == identity
                    verified_blobs[digest] = identity
                    operation("FORBIDDEN_ORIGINAL_BLOB_EXACT_GET_REUSE",**identity)
            offset += len(raw)
    assert offset == member["bytes"] and file_sha(path) == member["sha256"]
    if unavailable:
        result = {"name":member["name"],"bytes":member["bytes"],"sha256":member["sha256"],
                  "storage":"EXACT_ORIGINAL_ZIP_MEMBER_ONLY_NO_REPOST",
                  "original_zip_sha256":zip_record["sha256"],
                  "complete_member_index_sha256":index_record["sha256"],
                  "unavailable_forbidden_original_parts":unavailable,
                  "original_status_labels_unchanged":True,"selected_original_post_attempted":False}
        progress["file_publications"].append(result)
        save_progress()
        return result
    return publish_file(path,member["name"])
def checked_mutation_records(records):
    assert isinstance(records,list) and records, "Explicit original mutation-failure records"
    seen, forbidden = set(), set()
    for record in records:
        assert isinstance(record,dict)
        assert record.get("schema") == "p196-fresh11-unverified-mutation-stop-v1"
        assert record.get("status") == "FURTHER_POST_FORBIDDEN_ORIGINAL_AND_NEW_EVIDENCE_RETAINED"
        assert record.get("automatic_retry") is False
        sequence = record.get("sequence")
        assert type(sequence) is int and sequence > 0 and sequence not in seen
        seen.add(sequence)
        detail = record.get("detail")
        assert isinstance(detail,dict) and isinstance(detail.get("error"),str)
        assert isinstance(detail.get("error_type"),str)
        if record.get("kind") == "POST_FAILED_OR_UNCONFIRMED":
            assert detail.get("method") == "POST"
            assert isinstance(detail.get("endpoint"),str) and detail["endpoint"].startswith("/git/")
        elif record.get("kind") == "TREE_POST_UNVERIFIED":
            assert SHA40.fullmatch(detail.get("tree_sha",""))
            assert detail["tree_sha"] in C["never_post_original_tree_ids"]
            assert SHA64.fullmatch(detail.get("request_sha256",""))
            receipt = detail.get("post_response_receipt")
            assert isinstance(receipt,dict) and receipt.get("root") == "CONTROL_ROOT"
            assert isinstance(receipt.get("path"),str) and receipt["path"].startswith("tree_publication/")
            assert SHA64.fullmatch(receipt.get("sha256",""))
            assert type(receipt.get("bytes")) is int and 0 < receipt["bytes"] <= C["max_member_bytes"]
        else:
            assert record.get("kind") == "IMMUTABLE_BLOB_UNVERIFIED"
            assert SHA40.fullmatch(detail.get("blob_sha",""))
            assert SHA64.fullmatch(detail.get("sha256",""))
            assert type(detail.get("bytes")) is int and 0 <= detail["bytes"] <= C["max_member_bytes"]
            forbidden.add(detail["blob_sha"])
    return forbidden
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,newurl):
        return None
def download_original_once():
    global network_stopped
    assert not progress["original_transfer_started"] and not network_stopped
    operation("ORIGINAL_TRANSFER_RESERVED_ONCE",artifact_id=C["artifact_id"])
    progress["original_transfer_started"] = True
    save_progress()
    endpoint = API + "/actions/artifacts/" + str(C["artifact_id"]) + "/zip"
    request = urllib.request.Request(endpoint,headers={
        "Authorization":"Bearer " + TOKEN,"Accept":"application/vnd.github+json",
        "X-GitHub-Api-Version":"2022-11-28"})
    try:
        response = urllib.request.build_opener(NoRedirect).open(request,timeout=120)
    except urllib.error.HTTPError as error:
        if error.code in (403,429):
            network_stopped = True
            operation("ORIGINAL_TRANSFER_TERMINAL_HTTP_LIMIT",http_status=error.code)
        assert error.code in (301,302,303,307,308), "No artifact transfer retry"
        parsed = urllib.parse.urlparse(error.headers["Location"])
        assert parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password
        # The signed storage request never receives the GitHub token.
        response = urllib.request.urlopen(error.headers["Location"],timeout=180)
    total,digest = 0,hashlib.sha256()
    with response,open(OUT / "ORIGINAL_ARTIFACT.zip","xb") as stream:
        while True:
            raw = response.read(min(C["chunk_bytes"],C["artifact_bytes"]-total+1))
            if not raw:
                break
            total += len(raw)
            assert total <= C["artifact_bytes"], "Pinned original ZIP length"
            digest.update(raw)
            stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    sync_dir(OUT)
    assert total == C["artifact_bytes"] and digest.hexdigest() == C["artifact_sha256"]
    operation("ORIGINAL_ZIP_PINNED_LOCALLY",bytes=total,sha256=digest.hexdigest())
def safe_member(info):
    name = info.filename
    normalized = name[:-1] if info.is_dir() else name
    assert normalized and "\0" not in name and "\\" not in name and not name.startswith("/")
    assert all(part not in ("",".","..") for part in normalized.split("/"))
    assert str(PurePosixPath(normalized)) == normalized
    mode = info.external_attr >> 16
    assert not stat.S_ISLNK(mode)
    if info.is_dir():
        assert name == normalized + "/" and info.file_size == 0
        assert stat.S_IFMT(mode) in (0,stat.S_IFDIR), "Only ordinary empty directory entries"
    else:
        assert stat.S_IFMT(mode) in (0,stat.S_IFREG), "Only regular archive files"
    assert not (info.flag_bits & 1) and 0 <= info.file_size <= C["max_member_bytes"]
    return name
def main():
    save(OUT / "INTENT.json",(HERE / "INTENT.json").read_bytes())
    boundary_raw = (HERE / "references" / "ROOT_FAILURE_MANIFEST.json").read_bytes()
    assert len(boundary_raw) == C["root_failure_boundary"]["bytes"]
    assert sha(boundary_raw) == C["root_failure_boundary"]["sha256"]
    boundary = json.loads(boundary_raw)
    assert boundary["schema"] == "p196-native14-first-completed-metadata-failure-packet-v1"
    assert boundary["status"] == "ONE_NATIVE14_COMMAND_STARTED_AND_EXITED_ORIGINAL_RESULT_PENDING_BYTES"
    assert boundary["head_sha"] == C["head_sha"] and boundary["run_id"] == C["run_id"] and boundary["job_id"] == C["job_id"]
    assert boundary["run_attempt"] == 1
    assert boundary["artifact_zip_transfers"] == boundary["artifact_member_passes"] == 0
    assert all(boundary[key] is None for key in (
        "native14_exit_code", "native14_solver_result", "native14_new_decision_count"))
    assert boundary["last_accepted_native_ordinal"] == 13
    assert boundary["native14_replay_forbidden"] is True and boundary["native13_replay"] is False
    original_calls = boundary["original_calls"]
    assert all(original_calls[key] == 1 for key in ("job_log", "run_metadata", "artifact_list"))
    assert original_calls["job_metadata"] == 0
    failure = boundary["exact_failure_event"]["event"]
    preservation = boundary["exact_preservation_event"]["event"]
    assert failure["schema"] == "p196-hosted-v18-zip-successor-failure-v1"
    assert preservation["schema"] == "p196-hosted-v18-zip-successor-preservation-failure-v1"
    for event in (failure, preservation):
        assert event["current_ordinal"] == 14
        assert event["run_commands_started"] == event["run_commands_exited"] == 1
        assert event["automatic_retry"] is False
        assert all(event[key] is False for key in (
            "original10_replayed", "original11_replayed", "original12_replayed", "original13_replayed"))
    assert boundary["new_tree_never_rePOST"] == "f6a131569798cb31d5c233c9de85fff491a19889"
    assert boundary["new_tree_never_rePOST"] in C["never_post_original_tree_ids"]
    assert boundary["reported_guarded_blob_never_rePOST"] == "7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1"
    assert boundary["reported_guarded_blob_never_rePOST"] in original_forbidden_blob_ids
    assert boundary["guarded_blob_qualification"] == C["new_guarded_blob_qualification"]
    assert boundary["whole_original_reported_upload_members"] == C["reported_upload_file_count"]
    original_artifact = boundary["whole_original_artifact"]
    assert original_artifact["id"] == C["artifact_id"]
    assert original_artifact["size_in_bytes"] == C["artifact_bytes"]
    assert original_artifact["digest"] == "sha256:" + C["artifact_sha256"]
    assert original_artifact["name"] == C["artifact_name"]
    assert boundary["separate_transport_artifact"] == C["untransferred_transport_artifact"]
    original_mutations = preservation["mutation_failure_records"]
    assert original_mutations == C["original_mutation_failure_records"]
    assert original_mutations[:len(failure["mutation_failure_records"])] == failure["mutation_failure_records"]
    assert checked_mutation_records(original_mutations) <= original_forbidden_blob_ids
    save(OUT / "ROOT_FAILURE_MANIFEST.json",boundary_raw)
    for name,pin in C["preserved_failure_files"].items():
        assert name == PurePosixPath(name).name and name not in (".","..")
        raw = (HERE / "references" / name).read_bytes()
        assert len(raw) == pin["bytes"] and sha(raw) == pin["sha256"]
        save(OUT / "prior_failure" / name,raw)
    run = api_get("/actions/runs/" + str(C["run_id"]))
    job = api_get("/actions/jobs/" + str(C["job_id"]))
    artifact = api_get("/actions/artifacts/" + str(C["artifact_id"]))
    assert run["id"] == C["run_id"] and run["head_sha"] == C["head_sha"]
    assert run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "failure"
    assert job["id"] == C["job_id"] and job["run_id"] == C["run_id"]
    assert job["status"] == "completed" and job["conclusion"] == "failure"
    projection = [{"name":s["name"],"status":s["status"],"conclusion":s["conclusion"],"number":s["number"]} for s in job["steps"]]
    assert projection == C["expected_job_steps"], "Exact original failed job and preservation step"
    assert artifact["id"] == C["artifact_id"] and artifact["name"] == C["artifact_name"]
    assert artifact["workflow_run"]["id"] == C["run_id"] and artifact["workflow_run"]["head_sha"] == C["head_sha"]
    assert artifact["digest"] == "sha256:" + C["artifact_sha256"]
    assert artifact["size_in_bytes"] == C["artifact_bytes"] and not artifact["expired"]
    save(OUT / "ORIGINAL_API_METADATA.json",dump({"run":run,"job":job,"artifact":artifact}))
    download_original_once()
    zip_path = OUT / "ORIGINAL_ARTIFACT.zip"
    selected,inventory = [],[]
    key_paths = {"native_journal/values/" + sha(key.encode("utf-8")) + ".json":key for key in C["native_value_keys"]}
    assert len(key_paths) == 7
    requested = set(C["requested_members"]) | set(key_paths)
    mandatory = set(C["mandatory_preservation_members"])
    assert mandatory <= requested
    prefix = "hosted_serial/" + str(C["run_id"]) + "/"
    assert prefix == C["selected_hosted_prefix"]
    observed_names = set()
    progress["member_pass_started"] = True
    save_progress()
    with zipfile.ZipFile(zip_path) as archive:
        infos = archive.infolist()
        assert 1 <= len(infos) <= C["max_members"]
        assert len([info for info in infos if not info.is_dir()]) == C["expected_non_directory_member_count"]
        assert len({info.filename for info in infos}) == len(infos)
        total = sum(info.file_size for info in infos)
        assert total <= C["max_total_member_bytes"]
        for info in infos:
            safe_member(info)
        for info in sorted(infos,key=lambda x:x.filename):
            name = info.filename
            observed_names.add(name)
            chosen = not info.is_dir() and (
                name.startswith(prefix) or name in requested or
                "immutable_blob_failures" in PurePosixPath(name).parts or
                "mutation_failures" in PurePosixPath(name).parts)
            target = OUT / "selected_original" / name if chosen else None
            if target:
                target.parent.mkdir(parents=True,exist_ok=True)
            writer = open(target,"xb") if target else None
            digest,length = hashlib.sha256(),0
            try:
                with archive.open(info,"r") as stream:
                    while True:
                        raw = stream.read(C["chunk_bytes"])
                        if not raw:
                            break
                        length += len(raw)
                        assert length <= info.file_size
                        digest.update(raw)
                        if writer:
                            writer.write(raw)
                assert length == info.file_size
                if writer:
                    writer.flush()
                    os.fsync(writer.fileno())
            finally:
                if writer:
                    writer.close()
            record = {"name":name,"bytes":length,"sha256":digest.hexdigest(),
                      "entry_type":"directory" if info.is_dir() else "regular_file",
                      "zip_crc32":info.CRC,"compression_method":info.compress_type,
                      "compressed_bytes":info.compress_size,"header_offset":info.header_offset,
                      "selected_for_immediate_intake":chosen}
            inventory.append(record)
            if chosen:
                selected.append(record)
            if len(inventory)%128 == 0:
                progress["members_hashed"] = len(inventory)
                save_progress()
    # Byte preservation is independent of the unknown actual process outcome.
    # Missing or malformed requested evidence remains explicit; no successful outcome is inferred.
    missing_requested = sorted(requested - observed_names)
    missing_mandatory = sorted(mandatory - observed_names)
    failures = [m for m in selected if "immutable_blob_failures" in PurePosixPath(m["name"]).parts]
    evidence_checks = {"schema":"p196-ordinal14-original-evidence-observations-v1",
                       "status":"RAW_BYTES_PRESERVED_SEMANTIC_BINDING_NOT_PERFORMED",
                       "missing_requested_members":missing_requested,
                       "missing_mandatory_preservation_members":missing_mandatory,
                       "immutable_failure_records":[], "native_value_headers":[]}
    for member in failures:
        observation = {"name":member["name"],"sha256":member["sha256"],"bytes":member["bytes"]}
        try:
            value = json.loads((OUT/"selected_original"/member["name"]).read_bytes())
            assert isinstance(value,dict), "Original failure record object"
            assert value.get("schema") == "p196-hosted-v18-immutable-blob-io-failure-v1"
            assert value.get("status") == "ALL_SUBMITTED_WORK_JOINED_PARTIAL_EVIDENCE_RETAINED"
            assert value.get("operation") in ("GET_EXISTING_BLOB","CREATE_IMMUTABLE_BLOB")
            failure_values = value.get("failures")
            assert isinstance(failure_values,list) and failure_values, "Explicit nonempty original failure list"
            for failed in failure_values:
                assert isinstance(failed,dict), "Original failure entry object"
                assert SHA40.fullmatch(failed.get("blob_sha",""))
                assert SHA64.fullmatch(failed.get("sha256",""))
                assert type(failed.get("bytes")) is int and 0 <= failed["bytes"] <= C["max_member_bytes"]
                assert failed.get("status") in (
                    "SUBMISSION_FAILED_NO_AUTOMATIC_RETRY",
                    "NOT_SUBMITTED_AFTER_FAILURE",
                    "FAILED_OR_UNKNOWN_NO_AUTOMATIC_RETRY")
            observation.update({"parsed":True,"original_status":value["status"],
                                "original_operation":value["operation"],
                                "original_failure_count":len(failure_values)})
            if value["operation"] == "CREATE_IMMUTABLE_BLOB":
                for failed in failure_values:
                    if failed["status"] != "NOT_SUBMITTED_AFTER_FAILURE":
                        original_forbidden_blob_ids.add(failed["blob_sha"])
        except (AssertionError,ValueError,TypeError,AttributeError) as error:
            observation.update({"parsed":False,"qualification":type(error).__name__ + ": " + str(error)})
        evidence_checks["immutable_failure_records"].append(observation)
    evidence_checks["current_run_immutable_failure_record_present"] = any(
        m["name"].startswith(prefix+"immutable_blob_failures/") for m in failures)
    mutation_members = [m for m in selected if "mutation_failures" in PurePosixPath(m["name"]).parts or
                        m["name"] in (prefix+"ZIP_SUCCESSOR_FAILURE.json",prefix+"PRESERVATION_FAILURE.json")]
    evidence_checks["mutation_failure_records"] = []
    for member in mutation_members:
        observation = {"name":member["name"],"sha256":member["sha256"],"bytes":member["bytes"]}
        try:
            value = json.loads((OUT/"selected_original"/member["name"]).read_bytes())
            assert isinstance(value,dict)
            if "mutation_failures" in PurePosixPath(member["name"]).parts:
                records = [value]
            else:
                assert value.get("schema") in (
                    "p196-hosted-v18-zip-successor-failure-v1",
                    "p196-hosted-v18-zip-successor-preservation-failure-v1")
                assert value.get("automatic_retry") is False and value.get("current_ordinal") == 14
                assert value.get("run_commands_started") == value.get("run_commands_exited") == 1
                records = value.get("mutation_failure_records")
            blocked_ids = checked_mutation_records(records)
            original_forbidden_blob_ids.update(blocked_ids)
            observation.update({"parsed":True,"original_records":records,
                                "forbidden_blob_ids":sorted(blocked_ids)})
        except (AssertionError,ValueError,TypeError,AttributeError) as error:
            observation.update({"parsed":False,"qualification":type(error).__name__ + ": " + str(error)})
        evidence_checks["mutation_failure_records"].append(observation)
    evidence_checks["current_run_mutation_evidence_present"] = any(
        m["name"] == prefix+"PRESERVATION_FAILURE.json" for m in mutation_members)
    evidence_checks["root_preserved_mutation_records_unchanged"] = original_mutations
    for name,key in key_paths.items():
        observation = {"name":name,"expected_key":key,"present":name in observed_names}
        if name in observed_names:
            try:
                value = json.loads((OUT/"selected_original"/name).read_bytes())
                assert value.get("schema") == "p196-native-value-v1" and value.get("key") == key
                assert SHA64.fullmatch(value.get("payload_sha256",""))
                observation.update({"header_matches":True,"declared_payload_sha256":value["payload_sha256"]})
            except (AssertionError,ValueError,TypeError,AttributeError) as error:
                observation.update({"header_matches":False,"qualification":type(error).__name__ + ": " + str(error)})
        evidence_checks["native_value_headers"].append(observation)
        # Preserve exact native payload bytes; never recanonicalize or execute them here.
    member_index = {"schema":"p196-complete-original-zip-member-index-v1",
                    "status":"ALL_ORIGINAL_MEMBERS_HASHED_ONCE_NO_EXECUTION",
                    "original_zip_sha256":C["artifact_sha256"],"member_count":len(inventory),
                    "reported_upload_file_count":C["reported_upload_file_count"],
                    "non_directory_member_count":sum(x["entry_type"] == "regular_file" for x in inventory),
                    "directory_member_count":sum(x["entry_type"] == "directory" for x in inventory),
                    "total_uncompressed_bytes":sum(x["bytes"] for x in inventory),
                    "largest_member_bytes":max(x["bytes"] for x in inventory),
                    "members":inventory}
    save(OUT/"MEMBER_INDEX.json",dump(member_index))
    selected_index = {"schema":"p196-ordinal14-selected-original-member-index-v1",
                      "selected_prefix":prefix,"requested_members":sorted(requested),
                      "missing_requested_members":missing_requested,
                      "native_key_paths":key_paths,"selected_count":len(selected),"members":selected,
                      "original_forbidden_blob_ids":sorted(original_forbidden_blob_ids),
                      "original_status_labels_unchanged":True}
    save(OUT/"SELECTED_INDEX.json",dump(selected_index))
    save(OUT/"EVIDENCE_OBSERVATIONS.json",dump(evidence_checks))
    progress["status"] = "COMPLETE_LOCAL_BYTE_INTAKE_PUBLICATION_PENDING"
    progress["members_hashed"] = len(inventory)
    save_progress()
    zip_record = publish_file(zip_path,"ORIGINAL_ARTIFACT.zip")
    assert zip_record["sha256"] == C["artifact_sha256"] and zip_record["bytes"] == C["artifact_bytes"]
    assert len(zip_record["parts"]) == C["expected_zip_part_count"] == 19
    index_record = publish_file(OUT/"MEMBER_INDEX.json","MEMBER_INDEX.json")
    evidence_record = publish_file(OUT/"EVIDENCE_OBSERVATIONS.json","EVIDENCE_OBSERVATIONS.json")
    progress["complete_original_archive_and_index"] = {
        "original_zip":zip_record,"member_index":index_record,"observations":evidence_record}
    save_progress()
    assert evidence_checks["current_run_immutable_failure_record_present"], (
        "Original ZIP/index preserved; current-run immutable failure evidence is missing")
    assert all(record.get("parsed") is True for record in evidence_checks["immutable_failure_records"]), (
        "Original ZIP/index preserved; malformed immutable failure evidence forbids selected-original blob publication")
    assert evidence_checks["current_run_mutation_evidence_present"], (
        "Original ZIP/index preserved; current-run mutation-failure evidence is missing")
    assert all(record.get("parsed") is True for record in evidence_checks["mutation_failure_records"]), (
        "Original ZIP/index preserved; malformed mutation evidence forbids selected-original blob publication")
    selected_records = []
    for member in selected:
        record = publish_selected_original(OUT/"selected_original"/member["name"],member,zip_record,index_record)
        assert record["sha256"] == member["sha256"] and record["bytes"] == member["bytes"]
        selected_records.append(record)
    manifest = {"schema":"p196-original-production14-zip-indexed-capture-v1",
                "status":"COMPLETE_ORIGINAL_BYTES_PRESERVED_ACTUAL_OUTCOME_BINDING_PENDING",
                "collector_head":os.environ["GITHUB_SHA"],"collector_run_id":int(os.environ["GITHUB_RUN_ID"]),
                "collector_attempt":1,"intent":C,"original_zip":zip_record,
                "complete_member_index":index_record,"original_member_count":len(inventory),
                "original_total_uncompressed_bytes":member_index["total_uncompressed_bytes"],
                "selected_original_members":selected_records,
                "selected_index":publish_file(OUT/"SELECTED_INDEX.json","SELECTED_INDEX.json"),
                "evidence_observations":evidence_record,
                "missing_requested_members":missing_requested,
                "missing_mandatory_preservation_members":missing_mandatory,
                "original_api_metadata":publish_file(OUT/"ORIGINAL_API_METADATA.json","ORIGINAL_API_METADATA.json"),
                "original_failure_manifest":publish_file(OUT/"ROOT_FAILURE_MANIFEST.json","ROOT_FAILURE_MANIFEST.json"),
                "preserved_prior_failure_files":[publish_file(OUT/"prior_failure"/name,"prior_failure/"+name)
                                                 for name in C["preserved_failure_files"]],
                "untransferred_transport_artifact":C["untransferred_transport_artifact"],
                "reported_upload_file_count":C["reported_upload_file_count"],
                "original_forbidden_blob_ids":sorted(original_forbidden_blob_ids),
                "original_production_status":"FAILED_IMMUTABLE_PUBLICATION_AFTER_RECORDED_ORDINAL14_START_AND_EXIT",
                "actual_ordinal14_outcome":"PENDING_INDEPENDENT_ORIGINAL_RECORD_BINDING",
                "normal_runtime_capture_schema_claimed":False,"root_checkpoint_promoted":False,
                "transfer_accounting":{"previous_original_transfers":0,"this_original_transfer":1,
                                       "total_original_transfers":1,"member_passes":1},
                "execution":{"archive_contents":0,"models":0,"production":0,"controls":0,"queries":0,"compilers":0},
                "later_restore":"Separately authorized data-only restoration from exact archive chunks; never replay ordinal14",
                "automatic_post_retry":False,"ref_or_claim_mutations":0}
    raw = dump(manifest)
    save(OUT/"MANIFEST.json",raw)
    manifest_reference = publish_file(OUT/"MANIFEST.json","MANIFEST.json")
    save(OUT/"MANIFEST_REFERENCE.json",dump(manifest_reference))
    progress["status"] = "COMPLETED_DATA_ONLY_ZIP_INDEXED_PRESERVATION"
    progress["manifest"] = manifest_reference
    save_progress()
    print("P196_ORDINAL14_ZIP_INDEXED_MANIFEST " + json.dumps(manifest_reference,sort_keys=True),flush=True)
    assert not missing_mandatory, "Complete original bytes preserved, but mandatory native claim is absent"

save_progress()
try:
    main()
except BaseException as error:
    progress["status"] = "STOPPED_NO_AUTOMATIC_RETRY_COMPLETE_LOCAL_EVIDENCE_RETAINED"
    progress["error"] = {"type":type(error).__name__,"message":str(error),
                         "http_status":getattr(error,"code",None)}
    progress["network_stopped"] = network_stopped
    try:
        save_progress()
    except BaseException as local_error:
        print("LOCAL_RECEIPT_FAILURE " + type(local_error).__name__,flush=True)
    raise
