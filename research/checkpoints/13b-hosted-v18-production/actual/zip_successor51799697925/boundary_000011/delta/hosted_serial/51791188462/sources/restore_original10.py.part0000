#!/usr/bin/env python3
"""GET-only data restoration of the exact original ordinal10 ZIP."""
import base64, hashlib, json, os, pathlib, re, shutil, stat, sys, time, urllib.error, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
ROOT = pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
TRANSPORT_ROOT = pathlib.Path("/home/runner/work/_temp/p196_original10_zip_restore01")
RUN_ID = os.environ.get("GITHUB_RUN_ID", "")
CHUNK_BYTES = 8 * 1024 * 1024
STREAM_BYTES = 65536
MAX_SINGLE_FILE = 128 * 1024 * 1024
EXPECTED_FILES = 3178
EXPECTED_EXPANDED_BYTES = 383571779
EXPECTED_ZIP_BYTES = 91897748
EXPECTED_ZIP_SHA = "f11ea599dea159c9b6061f806ccb50af9662842e2bb47a60bbef3e2e22f55431"
EXPECTED_CAPTURE_SHA = "55cfa07ef00dbc9c13407c9f88365aa81e8ea46f923c1b658865d8b9189135a3"
EXPECTED_INDEX_SHA = "249660931c186ce00683223747a39bef02824ce870c6ff3e265fd5436717e2f0"
EXPECTED_ACCEPTANCE_SHA = "9c0e67256116ffe1614f9f0a98491a49e7c09ec42d410a8f85eb3e7497fff06a"
UNKNOWN_OID = "4fe300d499801f4154146c8e0cccf7ec20e57ec5"
UNKNOWN_PATH = "native_journal/runs/v18_production_batch_10.progress/00000023.store.json"
UNKNOWN_SHA = "06b24060033d85703a0db9c92f8a94db082b74b456165d46863a168336291671"
SHA40 = re.compile(r"^[0-9a-f]{40}$")
SHA64 = re.compile(r"^[0-9a-f]{64}$")
owned_transport = False
owned_capture = False
network_stopped = False
requests_started = 0
members_restored = 0
bytes_restored = 0
progress_fd = None

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")

def file_sha(file):
    h = hashlib.sha256()
    with open(file, "rb") as stream:
        while True:
            part = stream.read(65536)
            if not part:
                break
            h.update(part)
    return h.hexdigest()

def sync_dir(directory):
    fd = os.open(directory, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def save_new(file, data):
    p = pathlib.Path(file)
    p.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    fd = os.open(p, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(data)
            stream.flush()
        os.fsync(fd)
    finally:
        os.close(fd)
    sync_dir(p.parent)


def json_unique(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def record(status, **fields):
    raw = canonical({"schema":"p196-original10-data-restore-event-v1","status":status,**fields})
    require(progress_fd is not None, "Opened restore progress ledger")
    offset = 0
    while offset < len(raw):
        written = os.write(progress_fd, raw[offset:])
        require(written > 0, "Progress write")
        offset += written
    os.fsync(progress_fd)

def bounded_get_blob(oid, size):
    global requests_started, network_stopped
    require(SHA40.fullmatch(oid) and type(size) is int and 0 <= size <= CHUNK_BYTES,
            "Bounded immutable Git blob")
    require(oid != UNKNOWN_OID, "Unknown POST member is restored from ZIP without requesting or reposting it")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(token, "Scoped repository token")
    endpoint = API + "/git/blobs/" + oid
    maximum = ((size + 2) // 3) * 4 + 2 * 1024 * 1024
    for attempt in range(1, 4):
        require(not network_stopped, "Observed HTTP403/429 is terminal")
        requests_started += 1
        request = urllib.request.Request(endpoint, method="GET", headers={
            "Authorization":"Bearer " + token,"Accept":"application/vnd.github+json",
            "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-original10-data-restore"})
        try:
            with urllib.request.urlopen(request, timeout=120) as response:
                require(response.geturl() == endpoint, "Exact immutable blob endpoint")
                encoded = response.read(maximum + 1)
            require(len(encoded) <= maximum, "Bounded API response")
            value = json_unique(encoded)
            require(value.get("sha") == oid and value.get("size") == size and
                    value.get("encoding") == "base64" and isinstance(value.get("content"), str),
                    "Exact Git blob metadata")
            raw = base64.b64decode("".join(value["content"].split()), validate=True)
            require(len(raw) == size and
                    hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0" + raw).hexdigest() == oid,
                    "Exact Git object and byte count")
            return raw
        except urllib.error.HTTPError as error:
            if error.code in (403,429):
                network_stopped = True
            record("BLOB_GET_HTTP_FAILURE", blob_sha=oid, attempt=attempt,
                   http_status=error.code, terminal_limit=network_stopped)
            if network_stopped or error.code not in (408,500,502,503,504) or attempt == 3:
                raise RuntimeError("Immutable GET HTTP" + str(error.code)) from None
        except (ConnectionError, TimeoutError, urllib.error.URLError) as error:
            reason = error.reason if isinstance(error, urllib.error.URLError) else error
            record("BLOB_GET_TRANSPORT_FAILURE", blob_sha=oid, attempt=attempt,
                   error_type=type(reason).__name__)
            if not isinstance(reason,(ConnectionError,TimeoutError)) or attempt == 3:
                raise
        time.sleep(attempt)
    raise RuntimeError("Unreachable GET state")

def exact_blob(ref):
    require(isinstance(ref,dict) and ref.get("repository") == REPO and ref.get("kind") == "git_blob" and
            SHA40.fullmatch(ref.get("blob_sha","")) and SHA64.fullmatch(ref.get("sha256","")) and
            type(ref.get("bytes")) is int and 0 <= ref["bytes"] <= CHUNK_BYTES, "Exact bounded blob reference")
    path = TRANSPORT_ROOT / "blob_cache" / (ref["blob_sha"] + ".bin")
    if path.exists():
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == ref["bytes"] and
                file_sha(path) == ref["sha256"], "Exact existing transport cache")
        return path
    raw = bounded_get_blob(ref["blob_sha"],ref["bytes"])
    require(sha(raw) == ref["sha256"], "Exact immutable SHA256")
    save_new(path,raw)
    record("IMMUTABLE_BLOB_VERIFIED",blob_sha=ref["blob_sha"],sha256=ref["sha256"],bytes=len(raw))
    return path

def metadata_ref(item,name):
    require(item.get("name") == name and type(item.get("bytes")) is int and
            0 <= item["bytes"] <= CHUNK_BYTES and SHA64.fullmatch(item.get("sha256","")) and
            len(item.get("parts",[])) == 1, "Bounded original metadata record")
    p = item["parts"][0]
    require(p.get("index") == 0 and p.get("offset") == 0 and p.get("bytes") == item["bytes"] and
            p.get("sha256") == item["sha256"], "Exact metadata part")
    return {"repository":REPO,"kind":"git_blob","blob_sha":p["git_blob_sha1"],
            "sha256":item["sha256"],"bytes":item["bytes"]}

def safe_name(name):
    require(isinstance(name,str) and name and "\0" not in name and "\\" not in name and
            not name.startswith("/") and all(x not in ("",".","..") for x in name.split("/")) and
            pathlib.PurePosixPath(name).as_posix() == name, "Safe original member name")
    return name

def safe_member(info):
    name = safe_name(info.filename)
    mode = info.external_attr >> 16
    require(not info.is_dir() and not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in (0,stat.S_IFREG),
            "Regular original member")
    require(not (info.flag_bits & 1) and 0 <= info.file_size <= MAX_SINGLE_FILE and
            info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED), "Bounded unencrypted member")
    return name

def parent_directories(relative):
    current = ROOT
    for part in pathlib.PurePosixPath(relative).parts[:-1]:
        current = current / part
        if not current.exists():
            current.mkdir(mode=0o700)
            sync_dir(current.parent)
        require(current.is_dir() and not current.is_symlink(), "No parent collision or symlink")
    return ROOT / relative


def reconstruct_zip(capture):
    item = capture["original_zip"]
    require(item.get("name") == "ORIGINAL_ARTIFACT.zip" and item.get("bytes") == EXPECTED_ZIP_BYTES and
            item.get("sha256") == EXPECTED_ZIP_SHA, "Exact original ZIP")
    parts = item.get("parts")
    require(isinstance(parts,list) and len(parts) == 11 and
            [p.get("index") for p in parts] == list(range(11)), "Eleven ordered original ZIP chunks")
    target = TRANSPORT_ROOT / "ORIGINAL_ARTIFACT.zip"
    offset,digest = 0,hashlib.sha256()
    fd = os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    try:
        with os.fdopen(fd,"wb",closefd=False) as output:
            for part in parts:
                require(part.get("offset") == offset and type(part.get("bytes")) is int and
                        part["bytes"] == min(CHUNK_BYTES,EXPECTED_ZIP_BYTES-offset), "Contiguous ZIP part")
                source = exact_blob({"repository":REPO,"kind":"git_blob","blob_sha":part["git_blob_sha1"],
                                     "sha256":part["sha256"],"bytes":part["bytes"]})
                with open(source,"rb") as stream:
                    for raw in iter(lambda:stream.read(STREAM_BYTES),b""):
                        output.write(raw)
                        digest.update(raw)
                        offset += len(raw)
                output.flush()
                os.fsync(fd)
                record("ZIP_PART_APPENDED",index=part["index"],total_bytes=offset,
                       git_blob_sha1=part["git_blob_sha1"],sha256=part["sha256"])
        os.fsync(fd)
    finally:
        os.close(fd)
    sync_dir(TRANSPORT_ROOT)
    require(offset == EXPECTED_ZIP_BYTES and digest.hexdigest() == EXPECTED_ZIP_SHA,
            "Exact complete reconstructed ZIP")
    return target

def restore_all(zip_path,index):
    global members_restored,bytes_restored
    require(index.get("schema") == "p196-complete-original-zip-member-index-v1" and
            index.get("original_zip_sha256") == EXPECTED_ZIP_SHA and
            index.get("member_count") == EXPECTED_FILES and
            index.get("total_uncompressed_bytes") == EXPECTED_EXPANDED_BYTES, "Exact complete member index")
    rows = index.get("members")
    require(isinstance(rows,list) and len(rows) == EXPECTED_FILES, "All original members indexed")
    names = [safe_name(row.get("name")) for row in rows]
    require(len(set(names)) == EXPECTED_FILES and names == sorted(names), "Unique sorted original names")
    by_name = dict(zip(names,rows))
    for row in rows:
        require(type(row.get("bytes")) is int and 0 <= row["bytes"] <= MAX_SINGLE_FILE and
                SHA64.fullmatch(row.get("sha256","")), "Bounded original member digest")
    require(sum(row["bytes"] for row in rows) == EXPECTED_EXPANDED_BYTES <= 1024**3,
            "Exact complete expanded byte count")
    unknown = by_name.get(UNKNOWN_PATH)
    require(unknown is not None and unknown["bytes"] == 269351 and unknown["sha256"] == UNKNOWN_SHA,
            "Unresolved POST member is mandatory original ZIP evidence")
    with zipfile.ZipFile(zip_path) as archive:
        infos = archive.infolist()
        require(len(infos) == EXPECTED_FILES and len({x.filename for x in infos}) == EXPECTED_FILES and
                set(x.filename for x in infos) == set(names), "ZIP and index contain exactly the same files")
        for info in infos:
            safe_member(info)
            row = by_name[info.filename]
            require(info.file_size == row["bytes"] and info.compress_size == row["compressed_bytes"] and
                    info.compress_type == row["compression_method"] and info.header_offset == row["header_offset"] and
                    info.CRC == row["zip_crc32"], "Exact original central directory")
            for ancestor in pathlib.PurePosixPath(info.filename).parents:
                require(str(ancestor) == "." or ancestor.as_posix() not in by_name,
                        "No regular-file/directory collision")
        for row in rows:
            target = parent_directories(row["name"])
            fd = os.open(target,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
            digest,length = hashlib.sha256(),0
            original_oid = hashlib.sha1(b"blob " + str(row["bytes"]).encode("ascii") + b"\0") if row["name"] == UNKNOWN_PATH else None
            try:
                with os.fdopen(fd,"wb",closefd=False) as output:
                    with archive.open(row["name"],"r") as source:
                        for raw in iter(lambda:source.read(STREAM_BYTES),b""):
                            length += len(raw)
                            require(length <= row["bytes"], "Bounded streamed original member")
                            output.write(raw)
                            digest.update(raw)
                            if original_oid is not None:
                                original_oid.update(raw)
                    output.flush()
                os.fsync(fd)
            finally:
                os.close(fd)
            sync_dir(target.parent)
            require(length == row["bytes"] and digest.hexdigest() == row["sha256"], "Exact restored member bytes")
            if original_oid is not None:
                require(original_oid.hexdigest() == UNKNOWN_OID, "Original unknown object identity from ZIP bytes")
            members_restored += 1
            bytes_restored += length
            record("ORIGINAL_MEMBER_RESTORED",name=row["name"],bytes=length,sha256=row["sha256"],
                   members_restored=members_restored,total_bytes=bytes_restored)
    actual_names = []
    for path in ROOT.rglob("*"):
        require(not path.is_symlink(), "No restored symlink")
        if path.is_file():
            actual_names.append(path.relative_to(ROOT).as_posix())
    require(sorted(actual_names) == names and members_restored == EXPECTED_FILES and
            bytes_restored == EXPECTED_EXPANDED_BYTES, "All originals restored without filtering or extra files")
    for directory in sorted((p for p in ROOT.rglob("*") if p.is_dir()),key=lambda p:len(p.parts),reverse=True):
        sync_dir(directory)
    sync_dir(ROOT)
    return by_name

def verify_completed10_bytes(acceptance,by_name):
    require(acceptance.get("schema") == "p196-root-original-production-zip-intake-acceptance-v1" and
            acceptance.get("status") == "ORIGINAL_NATIVE10_COMPLETED_AND_SAVED_FRONTIER_ACCEPTED_ORIGINAL_JOB_PUBLICATION_FAILURE_PRESERVED" and
            acceptance.get("original_run_id") == 51778758832 and
            acceptance.get("original_head") == "49b3e2d54acefebd19c04eba6111de70c22686cd" and
            acceptance.get("original_job_conclusion") == "failure" and acceptance.get("actual_exit_code") == 0 and
            acceptance.get("checks_passed") == 55 and acceptance.get("last_completed_ordinal") == 10 and
            acceptance.get("next_global_ordinal") == 11 and acceptance.get("physical_totals") == [129055,128223] and
            acceptance.get("original_ordinal10_replayed") is False and acceptance.get("original_ordinal11_started") is False and
            acceptance.get("automatic_successor_authorized") is False and
            acceptance.get("original_unknown_blob_ids") == [UNKNOWN_OID], "Exact root-accepted native10 boundary")
    require(acceptance["capture"]["sha256"] == EXPECTED_CAPTURE_SHA and
            acceptance["original_zip"]["sha256"] == EXPECTED_ZIP_SHA and
            acceptance["complete_member_index"]["sha256"] == EXPECTED_INDEX_SHA, "Acceptance binds this ZIP-backed capture")
    require(set(acceptance["final_native_values"]) == {"checkpoint","full","cursor","result","receipt","attempt","intent"},
            "Seven exact original native value records")
    for row in acceptance["final_native_values"].values():
        path = safe_name(row["path"])
        require(by_name[path]["sha256"] == row["raw_sha256"] and
                file_sha(ROOT/path) == row["raw_sha256"], "Original native value envelope bytes")
    claim = ROOT/"native_journal/runs/v18_production_batch_10.claim.json"
    outcome = ROOT/"native_journal/runs/v18_production_batch_10.outcome.json"
    require(file_sha(claim) == acceptance["original_native_claim_sha256"] and
            file_sha(outcome) == acceptance["original_native_outcome_sha256"], "Exact native10 claim and outcome")
    raw_exit = acceptance["actual_collected_exit"]["original_collected_exit"]
    require(file_sha(ROOT/safe_name(raw_exit["path"])) == raw_exit["sha256"], "Original collected process exit")
    for event in acceptance["original_controller_events"]:
        require(file_sha(ROOT/safe_name(event["path"])) == event["sha256"], "All original controller events retained")
    require(file_sha(ROOT/"bootstrap_store.json") == "70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163" and
            file_sha(ROOT/"native_adapter_sequential_keys.cjs") == "a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030" and
            file_sha(ROOT/"v18_production_batch_once.cjs") == "aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea",
            "Original bootstrap, adapter and historical executor unchanged")
    require(not any("v18_production_batch_11." in name or "batch_000011_run." in name for name in by_name),
            "No physical11 evidence invented")
    return {"claim_sha256":file_sha(claim),"outcome_sha256":file_sha(outcome),
            "collected_exit_sha256":raw_exit["sha256"],"physical_totals":[129055,128223]}


def main(plan_file,plan_sha):
    global owned_transport,owned_capture,progress_fd
    require(SHA64.fullmatch(plan_sha), "Reviewed plan SHA256")
    plan_path = pathlib.Path(plan_file)
    require(plan_path.is_file() and not plan_path.is_symlink() and plan_path.stat().st_size <= CHUNK_BYTES,
            "Bounded local plan")
    raw_plan = plan_path.read_bytes()
    require(sha(raw_plan) == plan_sha, "Exact plan bytes")
    plan = json_unique(raw_plan)
    require(plan.get("schema") == "p196-original10-zip-data-restore-plan-v1" and
            plan.get("status") == "FROZEN_REVIEWED_DATA_ONLY_RESTORATION" and
            plan.get("mode") == "RESTORE_DATA_ONLY" and plan.get("repository") == REPO and
            plan.get("last_completed_ordinal") == 10 and plan.get("next_global_ordinal") == 11 and
            plan.get("physical_execution_authorized") is False and plan.get("future_ordinal11_authority") is None and
            plan.get("restore_root") == str(ROOT) and plan.get("transport_root") == str(TRANSPORT_ROOT),
            "Reviewed isolated data-only restoration; no production authority")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and re.fullmatch(r"[0-9]+",RUN_ID) and
            os.environ.get("GITHUB_REF") == "refs/heads/" + plan["branch"], "Exact hosted first-creation branch")
    event = json_unique(pathlib.Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event.get("created") is True and event.get("deleted") is False and
            event.get("after") == os.environ.get("GITHUB_SHA"), "First branch-creation event")
    require(file_sha(pathlib.Path(__file__).resolve()) == plan.get("source_sha256"), "Exact reviewed source")
    handoff = plan.get("root_metadata_handoff")
    require(isinstance(handoff,dict) and handoff.get("repository") == REPO and
            SHA40.fullmatch(handoff.get("commit","")) and SHA64.fullmatch(handoff.get("sha256","")) and
            handoff.get("path","").startswith("research/checkpoints/13b-native-v18-production/math_progress") and
            type(handoff.get("bytes")) is int and 0 < handoff["bytes"] <= CHUNK_BYTES,
            "Separate pinned complete external checkpoint metadata")
    require(not ROOT.exists() and not ROOT.is_symlink() and not TRANSPORT_ROOT.exists() and
            not TRANSPORT_ROOT.is_symlink() and ROOT.parent.resolve() == TRANSPORT_ROOT.parent.resolve(),
            "Fresh isolated capture root and separate sibling transport root")
    require(shutil.disk_usage(ROOT.parent).free >= EXPECTED_EXPANDED_BYTES+2*EXPECTED_ZIP_BYTES+128*1024*1024,
            "Bounded data-restoration disk capacity")
    TRANSPORT_ROOT.mkdir(mode=0o700)
    owned_transport = True
    sync_dir(TRANSPORT_ROOT.parent)
    progress_fd = os.open(TRANSPORT_ROOT/"RESTORE_PROGRESS.jsonl",
                          os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    sync_dir(TRANSPORT_ROOT)
    save_new(TRANSPORT_ROOT/"PLAN.json",raw_plan)
    record("DATA_ONLY_RESTORE_RESERVED",plan_sha256=plan_sha,run_id=int(RUN_ID),
           capture_root=str(ROOT),transport_root=str(TRANSPORT_ROOT))
    review = json_unique(exact_blob(plan["root_review"]).read_bytes())
    require(review.get("schema") == "p196-root-original10-restoration-source-review-v1" and
            review.get("status") == "PASS_DATA_ONLY_RESTORATION_SOURCE" and
            review.get("source_sha256") == plan["source_sha256"] and
            review.get("physical_execution_authorized") is False, "Independent root source review")
    capture_ref,acceptance_ref = plan["capture"],plan["root_acceptance"]
    require(capture_ref.get("sha256") == EXPECTED_CAPTURE_SHA and capture_ref.get("bytes") == 43503 and
            acceptance_ref.get("sha256") == EXPECTED_ACCEPTANCE_SHA and acceptance_ref.get("bytes") == 66840,
            "Exact anchored capture and acceptance")
    capture = json_unique(exact_blob(capture_ref).read_bytes())
    acceptance = json_unique(exact_blob(acceptance_ref).read_bytes())
    require(capture.get("schema") == "p196-original-production-zip-indexed-capture-v1" and
            capture.get("status") == "COMPLETE_ORIGINAL_BYTES_PRESERVED_ACTUAL_OUTCOME_BINDING_PENDING" and
            capture.get("collector_run_id") == 51783469064 and capture.get("original_member_count") == EXPECTED_FILES and
            capture.get("original_total_uncompressed_bytes") == EXPECTED_EXPANDED_BYTES and
            capture.get("original_unknown_blob_ids") == [UNKNOWN_OID] and
            capture.get("normal_runtime_capture_schema_claimed") is False and
            capture.get("transfer_accounting",{}).get("total_original_transfers") == 1,
            "Original ZIP-backed capture and unchanged historical collector labels")
    index_ref = metadata_ref(capture["complete_member_index"],"MEMBER_INDEX.json")
    require(index_ref["sha256"] == EXPECTED_INDEX_SHA and index_ref["bytes"] == 1214807,
            "Original member-index pin")
    index = json_unique(exact_blob(index_ref).read_bytes())
    zip_path = reconstruct_zip(capture)
    ROOT.mkdir(mode=0o700)
    owned_capture = True
    sync_dir(ROOT.parent)
    by_name = restore_all(zip_path,index)
    actual10 = verify_completed10_bytes(acceptance,by_name)
    receipt = {
        "schema":"p196-original10-zip-backed-data-restore-receipt-v1",
        "status":"COMPLETE_EXACT_ORIGINAL_CAPTURE_RESTORED_DATA_ONLY",
        "plan_sha256":plan_sha,"root_review":plan["root_review"],
        "capture":capture_ref,"root_acceptance":acceptance_ref,"root_metadata_handoff":handoff,
        "original_schema":capture["schema"],"original_zip":capture["original_zip"],
        "complete_member_index":capture["complete_member_index"],
        "original_job_status":"PUBLICATION_FAILED_ACTUAL_NATIVE10_COMPLETED",
        "restored_files":members_restored,"restored_bytes":bytes_restored,
        "capture_root":str(ROOT),"transport_root":str(TRANSPORT_ROOT),
        "transport_cache_inside_capture":False,"all_original_paths_restored":True,
        "original_files_filtered":False,"original_native_bytes_recanonicalized":False,
        "last_completed_ordinal":10,"next_global_ordinal":11,"actual10":actual10,
        "unknown_original_blob":{"git_blob_sha1":UNKNOWN_OID,"path":UNKNOWN_PATH,"sha256":UNKNOWN_SHA,
                                 "bytes":269351,"status":"ORIGINAL_POST_OUTCOME_UNRESOLVED_ZIP_BYTES_RETAINED",
                                 "reposted":False},
        "future_publication_contract":"ZIP_BACKED_ANCESTOR_PLUS_EXACT_CHANGED_OR_NEW_FILES; unchanged originals must never be reposted",
        "get_requests_started":requests_started,"post_requests":0,"artifact_endpoint_requests":0,
        "original_artifact_transfers":0,"git_zip_reconstructions":1,"data_restore_member_passes":1,
        "source_evaluations":0,"compilers":0,"models":0,"controls":0,"queries":0,"production":0,
        "ordinal10_replayed":False,"ordinal11_authorized":False,"checkpoint_promoted":False,
        "normal_runtime_capture_schema_claimed":False}
    record("COMPLETE_DATA_ONLY_RESTORATION",files=members_restored,bytes=bytes_restored,
           ordinal10_replayed=False,ordinal11_authorized=False)
    receipt["progress_sha256"] = file_sha(TRANSPORT_ROOT/"RESTORE_PROGRESS.jsonl")
    save_new(TRANSPORT_ROOT/"RESTORE_RECEIPT.json",canonical(receipt))
    print(canonical(receipt).decode("utf-8"),end="",flush=True)

if __name__ == "__main__":
    try:
        require(len(sys.argv) == 3, "Usage: restore_original10.py PLAN.json SHA256")
        main(sys.argv[1],sys.argv[2])
    except BaseException as error:
        failure = {"schema":"p196-original10-data-restore-failure-v1",
                   "status":"DATA_ONLY_RESTORE_INCOMPLETE_NO_AUTOMATIC_RETRY",
                   "error_type":type(error).__name__,"error":str(error),
                   "owned_capture":owned_capture,"owned_transport":owned_transport,
                   "members_verified":members_restored,"bytes_verified":bytes_restored,
                   "get_requests_started":requests_started,"post_requests":0,"artifact_endpoint_requests":0,
                   "production":0,"models":0,"controls":0,"queries":0,"source_evaluations":0,
                   "ordinal10_replayed":False,"ordinal11_authorized":False}
        if owned_transport:
            save_new(TRANSPORT_ROOT/"RESTORE_FAILURE.json",canonical(failure))
        print(canonical(failure).decode("utf-8"),end="",file=sys.stderr,flush=True)
        raise
    finally:
        if progress_fd is not None:
            os.close(progress_fd)
