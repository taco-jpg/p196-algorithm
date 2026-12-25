#!/usr/bin/env python3
"""GET-only data restoration of the exact original ordinal13 ZIP."""
import base64, hashlib, json, os, pathlib, re, shutil, stat, sys, time, urllib.error, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
ROOT = pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
TRANSPORT_ROOT = pathlib.Path("/home/runner/work/_temp/p196_original13_zip_restore01")
RUN_ID = os.environ.get("GITHUB_RUN_ID", "")
CHUNK_BYTES = 8 * 1024 * 1024
STREAM_BYTES = 65536
MAX_SINGLE_FILE = 128 * 1024 * 1024
EXPECTED_FILES = 4620
EXPECTED_EXPANDED_BYTES = 566271689
EXPECTED_ZIP_BYTES = 137859058
EXPECTED_ZIP_SHA = "3251c20c6fc28e4e631d1e09ad93d4fdd09f04858dc487dd401e4b63b9efb5c8"
EXPECTED_CAPTURE_SHA = "d5857a2f1e548e19f41b2b8497531a6df634d8c9f99e01d45b9038a0bb9b7130"
EXPECTED_INDEX_SHA = "34d229bb37b7981948b371be3be0aa9a23c3bec77df96d9a82ca0f8d33fca541"
EXPECTED_ACCEPTANCE_SHA = "d23096bd9fd8bd7f6de722ee45a0ccb232e89748112b4507afa28fe9ec2c6751"
EXPECTED_METADATA_SHA = "b988007da24b43b3015613a2ad5b0c0483f7b3921cfffe80eacaf296f2db55f9"
FORBIDDEN_ORIGINAL_MEMBERS = {
    "native_journal/runs/v18_production_batch_10.progress/00000023.store.json": {
        "oid":"4fe300d499801f4154146c8e0cccf7ec20e57ec5",
        "bytes":269351,"sha256":"06b24060033d85703a0db9c92f8a94db082b74b456165d46863a168336291671",
        "status":"ORIGINAL_POST_OUTCOME_UNRESOLVED_ZIP_BYTES_RETAINED"},
    "hosted_serial/51799697925/ZIP_SUCCESSOR_FAILURE.json": {
        "oid":"2fe22bc651962989a8061f919841aeea8764714f",
        "bytes":2840,"sha256":"8825a7fdbb4bd545e45a16ad3963323faa9a399ed51c58a64550ced2e2dfef67",
        "status":"ORIGINAL_POST_BLOCKED_UNVERIFIED_ZIP_BYTES_RETAINED"},
    "hosted_serial/51826589810/ZIP_SUCCESSOR_FAILURE.json": {
        "oid":"cf05868e84198f8665bb18a5f516973aa2121cd1",
        "bytes":3358,"sha256":"72d4e2fe393c1bac40b58ff00de2389f971806fb9249ae6cbe4534cb98ea7435",
        "status":"ORIGINAL_POST_BLOCKED_UNVERIFIED_ZIP_BYTES_RETAINED"}
}
FORBIDDEN_ORIGINAL_OIDS = {"2b4fdfb7a0d6437f8db24b16021dcafcfb93d525","2fe22bc651962989a8061f919841aeea8764714f","44d6757cea4e5d99cae0bf18ff8d6d3619b16704","4fe300d499801f4154146c8e0cccf7ec20e57ec5","804ecdfeacf1b7e637a1374f886d679ba4ec557f","cf05868e84198f8665bb18a5f516973aa2121cd1"}
FORBIDDEN_ORIGINAL_TREE_OIDS = {"6a45f12e6cea4490fafa691a6858ff6cd6bb6ca6","baf78fce225fccf7f45282897f5bacd32c206ac7","d7142320ef401366e76effcbac87e31590afe615"}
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
    raw = canonical({"schema":"p196-original12-data-restore-event-v1","status":status,**fields})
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
    require(oid not in FORBIDDEN_ORIGINAL_OIDS, "All forbidden original objects are restored from ZIP without requesting or reposting them")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(token, "Scoped repository token")
    endpoint = API + "/git/blobs/" + oid
    maximum = ((size + 2) // 3) * 4 + 2 * 1024 * 1024
    for attempt in range(1, 4):
        require(not network_stopped, "Observed HTTP403/429 is terminal")
        requests_started += 1
        request = urllib.request.Request(endpoint, method="GET", headers={
            "Authorization":"Bearer " + token,"Accept":"application/vnd.github+json",
            "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-original13-data-restore"})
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
    require(isinstance(parts,list) and len(parts) == 17 and
            [p.get("index") for p in parts] == list(range(17)), "Seventeen ordered original ZIP chunks")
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
    for name, expected in FORBIDDEN_ORIGINAL_MEMBERS.items():
        row = by_name.get(name)
        require(row is not None and row["bytes"] == expected["bytes"] and
                row["sha256"] == expected["sha256"],
                "All original no-POST members are mandatory unchanged ZIP evidence")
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
            original_oid = hashlib.sha1(b"blob " + str(row["bytes"]).encode("ascii") + b"\0") if row["name"] in FORBIDDEN_ORIGINAL_MEMBERS else None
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
                require(original_oid.hexdigest() == FORBIDDEN_ORIGINAL_MEMBERS[row["name"]]["oid"], "Original forbidden object identity from exact ZIP bytes")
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

def verify_completed13_bytes(acceptance,by_name):
    require(acceptance.get("schema") == "p196-original13-complete-byte-and-outcome-root-acceptance-v1" and
            acceptance.get("status") == "ACCEPTED_EXACT_ORIGINAL13_SEARCH_STATE_UNKNOWN_NOT_MATHEMATICAL_PROOF" and
            acceptance.get("original_run_id") == 51826589810 and
            acceptance.get("original_job_id") == 160225485623 and
            acceptance.get("original_head") == "d7c659e7b26da38b7c2961c6115bc35e0d0b4b22" and
            acceptance.get("original_workflow_conclusion") == "failure_after_successful_native_exit_during_data_publication" and
            acceptance.get("original_workflow_attempt") == 1 and
            acceptance.get("actual_exit_code") == 0 and acceptance.get("actual_process_id") == 3052 and
            acceptance.get("checks_passed") == 30 and acceptance.get("last_completed_ordinal") == 13 and
            acceptance.get("next_global_ordinal") == 14 and
            acceptance.get("physical_totals") == {"0":129654,"2":128223} and
            acceptance.get("new_decisions_this_original_batch") == 168 and
            acceptance.get("original_native_replayed") is False and
            acceptance.get("original_claims_recreated") == 0 and
            acceptance.get("original_unknown_blob_reposts") == 0 and
            acceptance.get("automatic_retry") is False and
            acceptance.get("original_unknown_blob_ids") == sorted(FORBIDDEN_ORIGINAL_OIDS) and
            acceptance.get("original_unknown_tree_ids") == sorted(FORBIDDEN_ORIGINAL_TREE_OIDS),
            "Exact root-accepted native13 completion; original later publication failure remains failed")
    require(acceptance["capture"]["sha256"] == EXPECTED_CAPTURE_SHA and
            acceptance["original_zip"]["sha256"] == EXPECTED_ZIP_SHA and
            acceptance["complete_member_index"]["sha256"] == EXPECTED_INDEX_SHA and
            acceptance.get("original_member_count") == EXPECTED_FILES and
            acceptance.get("total_uncompressed_bytes") == EXPECTED_EXPANDED_BYTES,
            "Acceptance binds this complete ZIP-backed capture")
    checks = acceptance.get("all_checks")
    require(isinstance(checks,list) and len(checks) == 30 and
            len({row.get("id") for row in checks}) == 30 and
            all(row.get("pass") is True for row in checks),
            "All thirty exact independent original13 continuity checks passed")
    values = acceptance.get("final_native_values")
    expected_keys = {
        "p196_neutral_fixed_carry_checkpoint",
        "p196_original_compatible17413_v18_state0",
        "p196_original_compatible17413_v18_compact0",
        "p196_original_compatible17413_v18_result0",
        "p196_native_v18_production_batch_receipt_13",
        "p196_native_v18_production_batch_attempt_13",
        "p196_original_compatible17413_v18_native_batch_intent_13"}
    require(isinstance(values,list) and len(values) == 7 and
            {row.get("key") for row in values} == expected_keys,
            "Seven exact original native value envelopes")
    for row in values:
        ref = row["original_reference"]
        path = safe_name(ref["name"])
        require(ref["sha256"] == row["raw_sha256"] and ref["bytes"] == row["raw_bytes"] and
                by_name[path]["sha256"] == row["raw_sha256"] and
                by_name[path]["bytes"] == row["raw_bytes"] and
                file_sha(ROOT/path) == row["raw_sha256"] and
                (ROOT/path).stat().st_size == row["raw_bytes"] and
                SHA64.fullmatch(row.get("lossless_sha256","")) and
                SHA64.fullmatch(row.get("json_newline_sha256","")),
                "Original root-accepted lossless envelope bytes remain unchanged")
    claim = ROOT/"native_journal/runs/v18_production_batch_13.claim.json"
    outcome = ROOT/"native_journal/runs/v18_production_batch_13.outcome.json"
    require(file_sha(claim) == acceptance["original_native_claim_sha256"] and
            file_sha(outcome) == acceptance["original_native_outcome_sha256"],
            "Exact permanent native13 claim and completed outcome")
    raw_exit = acceptance["actual_collected_exit"]["original_collected_exit"]
    require(raw_exit["path"] == "hosted_serial/51826589810/batch_000013_run.exit.json" and
            file_sha(ROOT/safe_name(raw_exit["path"])) == raw_exit["sha256"],
            "Original actual wait-collected process exit")
    actual_exit = json_unique((ROOT/raw_exit["path"]).read_bytes())
    require(actual_exit.get("exit_code") == 0 and actual_exit.get("timed_out") is False and
            actual_exit.get("physical_run_command") is True and
            actual_exit.get("process_id") == actual_exit.get("session_id") == 3052 and
            actual_exit.get("stdout_sha256") == acceptance["original_native_outcome_sha256"],
            "One collected original native13 exit without a timeout")
    prefix = "hosted_serial/51826589810/"
    boundary_path = ROOT/(prefix+"boundary_000013.stdout")
    require(file_sha(boundary_path) == "daba58a580f53123706165c28797df2c5551787437f9e9962f1e0ff9f0b1f592",
            "Original saved data-only boundary text")
    boundary = json_unique(boundary_path.read_bytes())
    require(boundary.get("native_collected_exit") == acceptance["actual_collected_exit"] and
            boundary.get("actual_output_bindings") == acceptance["actual_output_bindings"] and
            boundary.get("ordinal") == 13 and boundary.get("offset") == 0 and
            boundary.get("total_decisions") == 129654 and boundary.get("new_decisions") == 168 and
            boundary.get("stop_reasons") == [], "Exact accepted saved boundary without replay")
    events = acceptance.get("original_controller_events")
    require(isinstance(events,list) and len(events) == 16 and
            [event.get("sequence") for event in events] == list(range(1,17)),
            "All sixteen original controller events retained")
    for event in events:
        file = ROOT/(prefix+"events/%04d.json" % event["sequence"])
        require(json_unique(file.read_bytes()) == event, "Exact original controller-event data")
    require(file_sha(ROOT/"bootstrap_store.json") == "70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163" and
            file_sha(ROOT/"native_adapter_sequential_keys.cjs") == "a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030" and
            file_sha(ROOT/"v18_production_batch_once.cjs") == "aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea",
            "Original bootstrap, adapter and historical executor unchanged")
    require(not any("v18_production_batch_14." in name or "batch_000014_" in name for name in by_name),
            "No successor14 process or permanent claim is present in the accepted predecessor")
    require(acceptance.get("current_solver_status") == "UNKNOWN" and
            acceptance.get("candidate_present") is False and
            acceptance.get("guard_only_budget") == {"milliseconds":300000,"max_decisions":10000},
            "Completed original execution does not assert a mathematical witness")
    return {"claim_sha256":file_sha(claim),"outcome_sha256":file_sha(outcome),
            "collected_exit_sha256":raw_exit["sha256"],"physical_totals":{"0":129654,"2":128223},
            "last_completed_ordinal":13,"next_global_ordinal":14}


def main(plan_file,plan_sha):
    global owned_transport,owned_capture,progress_fd
    require(SHA64.fullmatch(plan_sha), "Reviewed plan SHA256")
    plan_path = pathlib.Path(plan_file)
    require(plan_path.is_file() and not plan_path.is_symlink() and plan_path.stat().st_size <= CHUNK_BYTES,
            "Bounded local plan")
    raw_plan = plan_path.read_bytes()
    require(sha(raw_plan) == plan_sha, "Exact plan bytes")
    plan = json_unique(raw_plan)
    require(plan.get("schema") == "p196-original13-zip-data-restore-plan-v1" and
            plan.get("status") == "FROZEN_REVIEWED_DATA_ONLY_RESTORATION" and
            plan.get("mode") == "RESTORE_DATA_ONLY" and plan.get("repository") == REPO and
            plan.get("last_completed_ordinal") == 13 and plan.get("next_global_ordinal") == 14 and
            plan.get("physical_execution_authorized") is False and plan.get("future_ordinal14_authority") is None and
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
            handoff.get("path","").startswith("research/checkpoints/13b-native-v18-production/math_progress14/") and
            handoff.get("sha256") == EXPECTED_METADATA_SHA and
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
    require(review.get("schema") == "p196-root-original13-restoration-source-review-v1" and
            review.get("status") == "PASS_DATA_ONLY_RESTORATION_SOURCE" and
            review.get("source_sha256") == plan["source_sha256"] and
            review.get("physical_execution_authorized") is False, "Independent root source review")
    capture_ref,acceptance_ref = plan["capture"],plan["root_acceptance"]
    require(capture_ref.get("sha256") == EXPECTED_CAPTURE_SHA and capture_ref.get("bytes") == 63596 and
            acceptance_ref.get("sha256") == EXPECTED_ACCEPTANCE_SHA and acceptance_ref.get("bytes") == 255240,
            "Exact anchored capture and acceptance")
    capture = json_unique(exact_blob(capture_ref).read_bytes())
    acceptance = json_unique(exact_blob(acceptance_ref).read_bytes())
    require(capture.get("schema") == "p196-original-production13-zip-indexed-capture-v1" and
            capture.get("status") == "COMPLETE_ORIGINAL_BYTES_PRESERVED_ACTUAL_OUTCOME_BINDING_PENDING" and
            capture.get("collector_run_id") == 51831793304 and capture.get("original_member_count") == EXPECTED_FILES and
            capture.get("original_total_uncompressed_bytes") == EXPECTED_EXPANDED_BYTES and
            capture.get("original_forbidden_blob_ids") == sorted(FORBIDDEN_ORIGINAL_OIDS) and
            capture.get("normal_runtime_capture_schema_claimed") is False and
            capture.get("transfer_accounting",{}).get("total_original_transfers") == 1,
            "Original ZIP-backed capture and unchanged historical collector labels")
    index_ref = metadata_ref(capture["complete_member_index"],"MEMBER_INDEX.json")
    require(index_ref["sha256"] == EXPECTED_INDEX_SHA and index_ref["bytes"] == 1928400,
            "Original member-index pin")
    index = json_unique(exact_blob(index_ref).read_bytes())
    zip_path = reconstruct_zip(capture)
    ROOT.mkdir(mode=0o700)
    owned_capture = True
    sync_dir(ROOT.parent)
    by_name = restore_all(zip_path,index)
    actual13 = verify_completed13_bytes(acceptance,by_name)
    receipt = {
        "schema":"p196-original13-zip-backed-data-restore-receipt-v1",
        "status":"COMPLETE_EXACT_ORIGINAL_CAPTURE_RESTORED_DATA_ONLY",
        "plan_sha256":plan_sha,"root_review":plan["root_review"],
        "capture":capture_ref,"root_acceptance":acceptance_ref,"root_metadata_handoff":handoff,
        "original_schema":capture["schema"],"original_zip":capture["original_zip"],
        "complete_member_index":capture["complete_member_index"],
        "original_job_status":"PUBLICATION_FAILED_ACTUAL_NATIVE13_COMPLETED",
        "restored_files":members_restored,"restored_bytes":bytes_restored,
        "capture_root":str(ROOT),"transport_root":str(TRANSPORT_ROOT),
        "transport_cache_inside_capture":False,"all_original_paths_restored":True,
        "original_files_filtered":False,"original_native_bytes_recanonicalized":False,
        "last_completed_ordinal":13,"next_global_ordinal":14,"actual13":actual13,
        "forbidden_original_members":[{"path":name,**row,"reposted":False}
                                      for name,row in sorted(FORBIDDEN_ORIGINAL_MEMBERS.items())],
        "future_publication_contract":"ZIP_BACKED_ANCESTOR_PLUS_EXACT_CHANGED_OR_NEW_FILES; unchanged originals must never be reposted",
        "get_requests_started":requests_started,"post_requests":0,"artifact_endpoint_requests":0,
        "original_artifact_transfers":0,"git_zip_reconstructions":1,"data_restore_member_passes":1,
        "source_evaluations":0,"compilers":0,"models":0,"controls":0,"queries":0,"production":0,
        "ordinal13_replayed":False,"ordinal14_authorized":False,"checkpoint_promoted":False,
        "normal_runtime_capture_schema_claimed":False}
    record("COMPLETE_DATA_ONLY_RESTORATION",files=members_restored,bytes=bytes_restored,
           ordinal13_replayed=False,ordinal14_authorized=False)
    receipt["progress_sha256"] = file_sha(TRANSPORT_ROOT/"RESTORE_PROGRESS.jsonl")
    save_new(TRANSPORT_ROOT/"RESTORE_RECEIPT.json",canonical(receipt))
    print(canonical(receipt).decode("utf-8"),end="",flush=True)

if __name__ == "__main__":
    try:
        require(len(sys.argv) == 3, "Usage: restore_original13.py PLAN.json SHA256")
        main(sys.argv[1],sys.argv[2])
    except BaseException as error:
        failure = {"schema":"p196-original13-data-restore-failure-v1",
                   "status":"DATA_ONLY_RESTORE_INCOMPLETE_NO_AUTOMATIC_RETRY",
                   "error_type":type(error).__name__,"error":str(error),
                   "owned_capture":owned_capture,"owned_transport":owned_transport,
                   "members_verified":members_restored,"bytes_verified":bytes_restored,
                   "get_requests_started":requests_started,"post_requests":0,"artifact_endpoint_requests":0,
                   "production":0,"models":0,"controls":0,"queries":0,"source_evaluations":0,
                   "ordinal13_replayed":False,"ordinal14_authorized":False}
        if owned_transport:
            save_new(TRANSPORT_ROOT/"RESTORE_FAILURE.json",canonical(failure))
        print(canonical(failure).decode("utf-8"),end="",file=sys.stderr,flush=True)
        raise
    finally:
        if progress_fd is not None:
            os.close(progress_fd)
