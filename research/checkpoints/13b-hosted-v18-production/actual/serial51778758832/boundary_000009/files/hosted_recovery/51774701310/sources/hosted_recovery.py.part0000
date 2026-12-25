#!/usr/bin/env python3
"""Source-only first physical ordinal9 recovery; exact original executor and saved intent."""
import base64, hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
from concurrent.futures import ThreadPoolExecutor
import threading
ROOT = pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
SOURCE_DIR = pathlib.Path(__file__).resolve().parent
RUN_ID = os.environ.get("GITHUB_RUN_ID", "")
H = ROOT / "hosted_recovery" / RUN_ID
MAX_COMPONENT = 8 * 1024 * 1024
CHUNK = 512 * 1024
MAX_CAPTURE_FILES = 8192
MAX_CAPTURE_BYTES = 512 * 1024 * 1024
MAX_SINGLE_FILE = 128 * 1024 * 1024
MAX_ADDITIONAL_BATCHES = 10
WORK_SECONDS = 3600
HARD_SECONDS = 4200
PHYSICAL_TIMEOUT = 900
MIN_BOUNDARY_RESERVE = 180
STARTED = time.monotonic()
NODE_VERSION = "v24.24.0"
BOOTSTRAP_SHA = "70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163"
ADAPTER_SHA = "a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030"
EXECUTOR_SHA = "aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea"
FACTORY_SHA = "3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95"
RUNNER_SHA = "b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d"
HELPER_SHA = "8587dfc8f2e6a7078e56cc2b93fca6e56580060495db03dc74d224316488ae58"
PREFIX = "p196_original_compatible17413_v18_"
CHECKPOINT = "p196_neutral_fixed_carry_checkpoint"
SHA64 = re.compile(r"^[a-f0-9]{64}$")
SHA40 = re.compile(r"^[a-f0-9]{40}$")
stage_events = []
run_commands_started = 0
run_commands_exited = 0
remote_claims = []
remote_claim_attempted = False
owned_root = False
capture_restored = False
part_cache = {}
IMMUTABLE_BLOB_WORKERS = 4
MUTATION_START_INTERVAL_SECONDS = 1.0
mutation_gate = threading.Lock()
last_mutation_started = None
network_limit_failure = threading.Event()
network_limit_evidence = {}
immutable_blob_write_attempts = {}
immutable_blob_failures = []
boundaries = []
current_ordinal = None
latest_boundary = None
original_reconciled = False
reused_external_claims = []
recovery_reservation = None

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

def read_bounded(file, maximum=MAX_COMPONENT):
    p = pathlib.Path(file)
    require(p.is_file() and not p.is_symlink() and p.stat().st_size <= maximum, "Bounded regular file required")
    return p.read_bytes()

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

def api(method, endpoint, body=None, allow404=False):
    require(endpoint.startswith("/") and ".." not in endpoint.split("/"), "Repository-relative API endpoint")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(token, "Scoped Actions repository token required")
    data = None if body is None else canonical(body)
    request = urllib.request.Request(API + endpoint, data=data, method=method,
        headers={"Authorization":"Bearer " + token, "Accept":"application/vnd.github+json",
                 "X-GitHub-Api-Version":"2022-11-28", "Content-Type":"application/json",
                 "User-Agent":"p196-hosted-v18-data-transport"})
    for attempt in range(3):
        require(not network_limit_failure.is_set(), "Observed HTTP403/429 forbids a further request or GET retry")
        try:
            with urllib.request.urlopen(request, timeout=90) as response:
                return json.loads(response.read())
        except urllib.error.HTTPError as error:
            if error.code in (403, 429):
                network_limit_evidence.update({"status":"HTTP403_OR_429_STOP_NO_RECOVERY",
                                               "method":method, "endpoint":endpoint, "http_status":error.code})
                network_limit_failure.set()
            if allow404 and error.code == 404:
                return None
            if method != "GET" or error.code not in (408, 500, 502, 503, 504) or attempt == 2:
                raise RuntimeError("GitHub API %s %s returned %s; no mutation retry" % (method, endpoint, error.code)) from None
            print(json.dumps({"status":"TRANSIENT_IDEMPOTENT_GET_RETRY", "endpoint":endpoint, "failed_attempt":attempt + 1, "http_status":error.code}, separators=(",", ":")), flush=True)
        except (ConnectionError, TimeoutError, urllib.error.URLError) as error:
            reason = error.reason if isinstance(error, urllib.error.URLError) else error
            if method != "GET" or not isinstance(reason, (ConnectionError, TimeoutError)) or attempt == 2:
                raise
            print(json.dumps({"status":"TRANSIENT_IDEMPOTENT_GET_RETRY", "endpoint":endpoint, "failed_attempt":attempt + 1, "error_type":type(reason).__name__}, separators=(",", ":")), flush=True)
        time.sleep(attempt + 1)
    raise RuntimeError("Unreachable bounded GET retry state")

def validate_reference(r):
    require(isinstance(r, dict) and r.get("repository") == REPO and
            SHA64.fullmatch(r.get("sha256", "")), "Exact immutable repository digest")
    if r.get("kind") == "git_blob":
        require(SHA40.fullmatch(r.get("blob_sha", "")), "Exact immutable Git blob")
    else:
        p = r.get("path", "")
        require(SHA40.fullmatch(r.get("commit", "")) and isinstance(p, str) and
                p.startswith("research/checkpoints/") and all(x not in ("", ".", "..") for x in p.split("/")),
                "Safe immutable project path")
    require(isinstance(r.get("bytes"), int) and 0 <= r["bytes"] <= MAX_COMPONENT, "Bounded declared component bytes")

def component(r):
    validate_reference(r)
    target = ROOT / "component_cache" / (r["sha256"] + ".bin")
    if target.exists():
        require(target.stat().st_size == r["bytes"] and file_sha(target) == r["sha256"], "Cached exact component")
        return target
    if r.get("kind") == "git_blob":
        metadata = api("GET", "/git/blobs/" + r["blob_sha"])
        require(metadata.get("sha") == r["blob_sha"] and metadata.get("size") == r["bytes"] and
                metadata.get("encoding") == "base64", "Exact immutable blob metadata")
        encoded = metadata["content"]
    else:
        endpoint = "/contents/" + urllib.parse.quote(r["path"], safe="/") + "?ref=" + r["commit"]
        metadata = api("GET", endpoint)
        require(metadata.get("type") == "file" and metadata.get("size") == r["bytes"] and
                SHA40.fullmatch(metadata.get("sha", "")), "Exact repository file identity")
        if r.get("blob_sha") is not None:
            require(metadata["sha"] == r["blob_sha"], "Pinned original Git blob")
        if metadata.get("encoding") == "base64":
            encoded = metadata["content"]
        else:
            blob = api("GET", "/git/blobs/" + metadata["sha"])
            require(blob.get("encoding") == "base64" and blob.get("size") == r["bytes"], "Bounded blob encoding")
            encoded = blob["content"]
    raw = base64.b64decode(encoded, validate=False)
    require(len(raw) == r["bytes"] and sha(raw) == r["sha256"], "Actual immutable component bytes")
    require(hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == metadata["sha"], "Original Git blob identity")
    save_new(target, raw)
    return target

def references(value):
    if isinstance(value, dict):
        if all(k in value for k in ("repository", "sha256", "bytes")) and (
                value.get("kind") == "git_blob" or all(k in value for k in ("commit", "path"))):
            yield value
        for child in value.values():
            yield from references(child)
    elif isinstance(value, list):
        for child in value:
            yield from references(child)

def resources():
    with open("/proc/meminfo", "r", encoding="ascii") as stream:
        memory = dict((line.split(":")[0], line.split(":")[1].strip()) for line in stream)
    available = int(memory["MemAvailable"].split()[0])
    disk = shutil.disk_usage(ROOT.parent).free
    require(available >= 6 * 1024 * 1024 and disk >= 3 * 1024**3, "Preclaim resource gate: at least 6 GiB available memory and 3 GiB free disk")
    return {"available_memory_kib":available, "free_disk_bytes":disk}

def create_blob(raw):
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    result = api("POST", "/git/blobs", {"encoding":"base64", "content":base64.b64encode(raw).decode("ascii")})
    require(result.get("sha") == digest, "Created exact immutable blob")
    back = api("GET", "/git/blobs/" + digest)
    require(back.get("encoding") == "base64" and base64.b64decode(back["content"]) == raw, "Exact external blob readback")
    return digest

def confirm_created_ref(ref, expected_commit):
    require(ref.startswith("refs/heads/p196-hosted-v18-") and SHA40.fullmatch(expected_commit),
            "Only exact just-created project refs may receive bounded readiness reads")
    endpoint = "/git/ref/" + ref[len("refs/"):]
    for attempt in range(3):
        back = api("GET", endpoint, allow404=True)
        if back is not None:
            require(back.get("object", {}).get("sha") == expected_commit,
                    "A visible different reference is an immediate failure")
            return back
        if attempt == 2:
            raise RuntimeError("Just-created reference remained404 after three GET-only readiness attempts; no POST retry")
        print(json.dumps({"status":"JUST_CREATED_REF_GET404_READINESS_RETRY",
                          "ref":ref, "expected_commit":expected_commit,
                          "failed_attempt":attempt + 1}, separators=(",", ":")), flush=True)
        time.sleep(attempt + 1)
    raise RuntimeError("Unreachable bounded reference-readiness state")

def create_ref_record(ref, file_path, record, parent):
    require(ref.startswith("refs/heads/p196-hosted-v18-") and SHA40.fullmatch(parent), "Dedicated create-only reference")
    relative = ref[len("refs/"):]
    require(api("GET", "/git/ref/" + relative, allow404=True) is None, "Existing permanent reference forbids repetition")
    head = api("GET", "/git/commits/" + parent)
    raw = canonical(record)
    blob = create_blob(raw)
    tree = api("POST", "/git/trees", {"base_tree":head["tree"]["sha"], "tree":[{"path":file_path, "mode":"100644", "type":"blob", "sha":blob}]})
    commit = api("POST", "/git/commits", {"message":"P196 hosted V18 immutable data record", "tree":tree["sha"], "parents":[parent]})
    response = api("POST", "/git/refs", {"ref":ref, "sha":commit["sha"]})
    require(response.get("object", {}).get("sha") == commit["sha"], "One create-only reference operation")
    back = confirm_created_ref(ref, commit["sha"])
    require(back.get("object", {}).get("sha") == commit["sha"], "Exact permanent reference readback")
    return {"ref":ref, "commit":commit["sha"], "path":file_path, "sha256":sha(raw), "blob_sha":blob}


def event(status, **fields):
    record = {"schema":"p196-hosted-v18-first-physical9-recovery-event-v1", "sequence":len(stage_events)+1,
              "status":status, "utc":time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), **fields}
    save_new(H / "events" / ("%04d.json" % record["sequence"]), canonical(record))
    stage_events.append(record)
    return record

reviewed_api = api
def api(method, endpoint, body=None, allow404=False):
    global last_mutation_started
    require(not network_limit_failure.is_set(), "Observed HTTP403/429 forbids further network work in this job")
    reserve = 275 if method == "GET" else 95
    require(time.monotonic() - STARTED + reserve < HARD_SECONDS,
            "Outer deadline: preserve remaining local evidence; no further network mutation or invocation")
    if method == "POST":
        with mutation_gate:
            require(not network_limit_failure.is_set(), "Observed HTTP403/429 blocks queued mutations")
            if last_mutation_started is not None:
                delay = MUTATION_START_INTERVAL_SECONDS - (time.monotonic() - last_mutation_started)
                if delay > 0:
                    time.sleep(delay)
            require(not network_limit_failure.is_set() and
                    time.monotonic() - STARTED + reserve < HARD_SECONDS,
                    "Mutation still needs exact deadline and no observed access/rate failure")
            last_mutation_started = time.monotonic()
            return reviewed_api(method, endpoint, body=body, allow404=allow404)
    return reviewed_api(method, endpoint, body=body, allow404=allow404)

def relative_path(value):
    require(isinstance(value, str) and value and len(value) <= 1024 and
            "\\" not in value and "\x00" not in value and not value.startswith("/") and
            all(part not in ("", ".", "..") for part in value.split("/")), "Safe exact capture-relative path")
    return ROOT.joinpath(*value.split("/"))

def local_pin(file):
    p = pathlib.Path(file)
    return {"path":p.relative_to(ROOT).as_posix(), "sha256":file_sha(p)}

def json_data(file):
    return json.loads(read_bounded(file))

def canonical_data(file):
    raw = read_bounded(file)
    value = json.loads(raw)
    require(canonical(value) == raw, "Exact canonical transport JSON")
    return value

def reference_from(receipt, raw):
    return {"repository":REPO, "commit":receipt["commit"], "path":receipt["path"],
            "sha256":sha(raw), "bytes":len(raw), "blob_sha":receipt["blob_sha"]}

def immutable_blob_group(operation, jobs):
    require(operation in ("GET_EXISTING_BLOB", "CREATE_IMMUTABLE_BLOB") and
            1 <= len(jobs) <= IMMUTABLE_BLOB_WORKERS and
            len({job["sha256"] for job in jobs}) == len(jobs),
            "At most four independent unique-digest immutable blob operations")
    def task(job):
        if operation == "GET_EXISTING_BLOB":
            file = component(job["reference"])
            raw = read_bounded(file, CHUNK)
            git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
            require(len(raw) == job["bytes"] and sha(raw) == job["sha256"] and git_blob == job["blob_sha"],
                    "Exact immutable prefetch bytes, SHA256 and Git blob identity")
            return {"sha256":job["sha256"], "bytes":job["bytes"], "blob_sha":job["blob_sha"],
                    "cache_path":file.relative_to(ROOT).as_posix()}
        blob = create_blob(job["raw"])
        require(blob == job["blob_sha"], "Exact immutable creation and readback")
        return {"sha256":job["sha256"], "bytes":job["bytes"], "blob_sha":blob}
    results, failures, pending = [], [], []
    with ThreadPoolExecutor(max_workers=IMMUTABLE_BLOB_WORKERS, thread_name_prefix="immutable_blob") as pool:
        for index, job in enumerate(jobs):
            try:
                pending.append((job, pool.submit(task, job)))
            except BaseException as error:
                failures.append({"sha256":job["sha256"], "bytes":job["bytes"], "blob_sha":job["blob_sha"],
                                 "status":"SUBMISSION_FAILED_NO_AUTOMATIC_RETRY",
                                 "error_type":type(error).__name__, "error":str(error)})
                for remaining in jobs[index + 1:]:
                    failures.append({"sha256":remaining["sha256"], "bytes":remaining["bytes"],
                                     "blob_sha":remaining["blob_sha"], "status":"NOT_SUBMITTED_AFTER_FAILURE"})
                break
        for job, future in pending:
            try:
                result = future.result()
                require(result["sha256"] == job["sha256"] and result["bytes"] == job["bytes"] and
                        result["blob_sha"] == job["blob_sha"], "Exact joined immutable worker result")
                part_cache[job["sha256"]] = (job["blob_sha"], job["bytes"])
                results.append({"status":"VERIFIED", **result})
                if operation == "CREATE_IMMUTABLE_BLOB":
                    immutable_blob_write_attempts[job["sha256"]]["status"] = "VERIFIED"
            except BaseException as error:
                failures.append({"sha256":job["sha256"], "bytes":job["bytes"], "blob_sha":job["blob_sha"],
                                 "status":"FAILED_OR_UNKNOWN_NO_AUTOMATIC_RETRY",
                                 "error_type":type(error).__name__, "error":str(error)})
                if operation == "CREATE_IMMUTABLE_BLOB":
                    immutable_blob_write_attempts[job["sha256"]]["status"] = "FAILED_OR_UNKNOWN_NO_RETRY"
    if failures:
        if operation == "CREATE_IMMUTABLE_BLOB":
            for failed in failures:
                immutable_blob_write_attempts[failed["sha256"]]["status"] = failed["status"]
        record = {"schema":"p196-hosted-v18-immutable-blob-io-failure-v1",
                  "status":"ALL_SUBMITTED_WORK_JOINED_PARTIAL_EVIDENCE_RETAINED",
                  "operation":operation, "maximum_workers":IMMUTABLE_BLOB_WORKERS,
                  "verified":results, "failures":failures, "automatic_post_retry":False,
                  "physical_or_claim_operations_in_pool":0,
                  "network_limit_evidence":network_limit_evidence,
                  "mutative_requests_serialized":True, "minimum_mutation_start_spacing_seconds":MUTATION_START_INTERVAL_SECONDS}
        immutable_blob_failures.append(record)
        save_new(H / "immutable_blob_failures" / ("%04d.json" % len(immutable_blob_failures)), canonical(record))
        raise RuntimeError("Immutable blob group failed after all submitted tasks were joined; no automatic POST retry")
    require(len(results) == len(jobs), "Every immutable operation joined and verified")
    return results


def prefetch_capture_blobs(entries):
    unique = {}
    for entry in entries:
        size, parts = entry.get("bytes"), entry.get("parts")
        require(type(size) is int and 0 <= size <= MAX_SINGLE_FILE and
                SHA64.fullmatch(entry.get("sha256", "")), "Exact bounded original file")
        require(isinstance(parts, list) and 1 <= len(parts) <= MAX_SINGLE_FILE // CHUNK + 1 and
                [part.get("index") for part in parts] == list(range(len(parts))) and
                sum(part.get("bytes", -1) for part in parts) == size,
                "Complete contiguous original immutable chunks before prefetch")
        for part in parts:
            require(type(part.get("bytes")) is int and 0 <= part["bytes"] <= CHUNK and
                    (part["bytes"] > 0 or size == 0 and len(parts) == 1),
                    "Bounded original immutable chunk")
            reference = {"kind":"git_blob", "repository":REPO, "blob_sha":part["blob_sha"],
                         "sha256":part["sha256"], "bytes":part["bytes"]}
            validate_reference(reference)
            job = {"sha256":part["sha256"], "bytes":part["bytes"],
                   "blob_sha":part["blob_sha"], "reference":reference}
            old = unique.get(job["sha256"])
            require(old is None or old == job, "Unique digest has one exact original blob identity")
            unique[job["sha256"]] = job
    jobs = list(unique.values())
    for start in range(0, len(jobs), IMMUTABLE_BLOB_WORKERS):
        immutable_blob_group("GET_EXISTING_BLOB", jobs[start:start + IMMUTABLE_BLOB_WORKERS])
    require(all(part_cache.get(job["sha256"]) == (job["blob_sha"], job["bytes"]) for job in jobs),
            "All original immutable chunks are joined and verified before restoring any capture file")


def put_parts(raw_parts):
    require(1 <= len(raw_parts) <= IMMUTABLE_BLOB_WORKERS, "At most four bounded immutable chunk buffers")
    requested, jobs = [], {}
    for raw in raw_parts:
        digest = sha(raw)
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        identity = (git_blob, len(raw))
        requested.append((digest, identity))
        old = part_cache.get(digest)
        if old is not None:
            require(old == identity, "Previously authenticated part identity")
            continue
        prior = jobs.get(digest)
        if prior is not None:
            require((prior["blob_sha"], prior["bytes"]) == identity and prior["raw"] == raw,
                    "Exact duplicate immutable content inside a bounded group")
            continue
        require(digest not in immutable_blob_write_attempts,
                "An unverified immutable POST attempt is never retried in this job")
        jobs[digest] = {"sha256":digest, "bytes":len(raw), "blob_sha":git_blob, "raw":raw}
    if jobs:
        for digest, job in jobs.items():
            immutable_blob_write_attempts[digest] = {
                "status":"RESERVED_ONCE", "bytes":job["bytes"], "blob_sha":job["blob_sha"]}
        immutable_blob_group("CREATE_IMMUTABLE_BLOB", list(jobs.values()))
    for digest, identity in requested:
        require(part_cache.get(digest) == identity, "Every requested immutable content is fully verified")
    return [identity[0] for digest, identity in requested]


def put_part(raw):
    return put_parts([raw])[0]


def child(name, argv, timeout=300, physical=False):
    global run_commands_started, run_commands_exited
    require(re.fullmatch(r"[A-Za-z0-9_]+", name) is not None, "Unique safe per-child name")
    require(1 <= timeout <= PHYSICAL_TIMEOUT and
            time.monotonic() - STARTED + timeout + MIN_BOUNDARY_RESERVE < HARD_SECONDS,
            "Collected-exit and preservation time must remain before process creation")
    event("CHILD_STARTING", name=name, physical_run_command=physical, argv=argv)
    environment = {key:os.environ[key] for key in ("PATH", "HOME", "LANG", "LC_ALL", "TZ") if key in os.environ}
    environment["TZ"] = "UTC"
    out_file, err_file = H / (name + ".stdout"), H / (name + ".stderr")
    timed_out = False
    with open(out_file, "xb", buffering=0) as out, open(err_file, "xb", buffering=0) as err:
        process = subprocess.Popen(argv, cwd=ROOT, stdout=out, stderr=err,
                                   env=environment, start_new_session=True)
        session_id = os.getsid(process.pid)
        if physical:
            run_commands_started += 1
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                code = process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                code = process.wait()
        os.fsync(out.fileno())
        os.fsync(err.fileno())
    if physical:
        run_commands_exited += 1
    record = {"schema":"p196-hosted-v18-collected-child-exit-v1",
              "status":"PROCESS_EXIT_COLLECTED", "name":name,
              "physical_run_command":physical, "process_id":process.pid,
              "session_id":session_id, "exit_code":code, "timed_out":timed_out,
              "stdout_sha256":file_sha(out_file), "stderr_sha256":file_sha(err_file)}
    save_new(H / (name + ".exit.json"), canonical(record))
    event("CHILD_EXIT_COLLECTED", exit_record=record)
    require(code == 0 and not timed_out, "Actual child failure or timeout %s exit %s; no retry" % (name, code))
    return out_file

def data_helper(name, command, config):
    file = H / (name + ".config.json")
    raw = canonical(config)
    save_new(file, raw)
    return child(name, ["node", "--max-old-space-size=6144", str(H / "sources" / "serial_boundary.cjs"),
                        command, str(file), sha(raw)])

def recovery_seed_scope(invocation, manifest):
    require(invocation["seed_capture"]["commit"] == "ab886eb2cc92165ae8bec5bbeb6bcbbcfaf60456" and
            invocation["seed_capture"]["sha256"] == "b2e4eebb3c9f2ef92c1483271b1180c4cd0aeddbe8bcdf4bca1068c56998c14f" and
            invocation["seed_capture"]["bytes"] == 633974,
            "Only the exact failed serial02 capture may supply this first ordinal9 recovery")
    require(manifest.get("schema") == "p196-hosted-v18-serial-result-preservation-v1" and
            manifest.get("status") == "STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY" and
            manifest.get("stage") == "final" and manifest.get("boundary") is None and
            manifest.get("github_run_id") == 51770047004 and manifest.get("github_run_attempt") == 1 and
            manifest.get("source_head") == "820dab15a8b4ae036528d0a9721f6b2b8343d740" and
            manifest.get("node_version") == NODE_VERSION and
            manifest.get("capture_restored") is True and manifest.get("journal_checkpoint_rewritten") is False and
            manifest.get("controls_rerun") == manifest.get("raw_queries") == 0 and
            manifest.get("automatic_retry") is False and
            manifest.get("publication_or_checkpoint_promotion_performed") is False and
            manifest.get("run_commands_started") == manifest.get("run_commands_exited") == 1 and
            manifest.get("current_ordinal") == 9 and manifest.get("remote_claim_attempted") is True,
            "Retain the original failed status and exact one completed physical ordinal8")
    old = manifest.get("invocation", {})
    require(old.get("schema") == "p196-hosted-v18-serial-invocation-v2" and
            old.get("status") == "FROZEN_REVIEWED_FOR_ONE_SERIAL_JOB" and
            old.get("offset") == 0 and old.get("first_completed_ordinal") == 7 and
            old.get("maximum_additional_batches") == 10 and
            old.get("budget") == invocation["budget"] == {"milliseconds":55000, "max_decisions":10000} and
            old.get("authority") == invocation["authority"] and
            old.get("serial_authority") == invocation["seed_serial_authority"] and
            old.get("transport_source_hashes") == invocation["seed_transport_source_hashes"] and
            old.get("executor_sha256") == EXECUTOR_SHA and old.get("adapter_sha256") == ADAPTER_SHA and
            old.get("runner_sha256") == RUNNER_SHA and old.get("factory_sha256") == FACTORY_SHA and
            old.get("helper_sha256") == HELPER_SHA,
            "Exact original unchanged55k sources and authority, without a new intent")
    require(invocation["seed_transport_source_hashes"] == {
        "hosted_serial.py":"d6a986687446f06f4864ee06b1659f26c988f7f666c3031d6f5e5a32965408d0",
        "serial_boundary.cjs":HELPER_SHA, "v18_production_batch_once.cjs":EXECUTOR_SHA,
        "native_adapter_sequential_keys.cjs":ADAPTER_SHA}, "Exact failed job transport")
    publications = manifest.get("prior_published_boundaries", [])
    require(len(publications) == 2 and
            all(p.get("status") == "COMPLETED_BOUNDARY_PENDING_ROOT_PROMOTION" and
                p.get("ordinal") == 7 + index and
                p.get("run_commands_started") == p.get("run_commands_exited") == index and
                p.get("automatic_retry") is False for index, p in enumerate(publications)),
            "Only original completed boundaries7 and8")
    require(publications[-1]["manifest"]["sha256"] ==
            "a2c96d5df3f89b8b4e0d55ea9b34699cd8407e423af9fa3e86a2fe84fc009d9f" and
            publications[-1]["collected_exit"]["sha256"] ==
            "cac93aad58955c8f5df26d0eadd34430040458f2aa30591f5530951e376fb604",
            "Exact already-published actual ordinal8 boundary and collected exit")
    claims = manifest.get("remote_claims", [])
    require(len(claims) == 3 and [(c.get("ordinal"), c.get("kind")) for c in claims] ==
            [(8, "frontier"), (8, "ordinal"), (9, "frontier")],
            "Retain the original incomplete outer readback record without inventing a fourth receipt")
    require(claims[-1] == invocation["existing_claims"][0],
            "Original captured frontier9 receipt remains exact")
    ordinal_ref = invocation["existing_claims"][1]["ref"]
    failure = manifest.get("failure", {})
    require(failure.get("schema") == "p196-hosted-v18-serial-failure-v1" and
            failure.get("status") == "STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY" and
            failure.get("error_type") == "RuntimeError" and failure.get("error") ==
            "GitHub API GET /git/ref/" + ordinal_ref[len("refs/"):] + " returned 404; no mutation retry" and
            failure.get("current_ordinal") == 9 and
            failure.get("run_commands_started") == failure.get("run_commands_exited") == 1 and
            failure.get("remote_claims") == claims and failure.get("latest_complete_boundary") == publications[-1],
            "Only the documented post-claim GET404 boundary is recoverable by this source")
    entries = manifest.get("complete_files", [])
    require(len(entries) == 1192, "Every original captured file remains selected")
    paths = [entry.get("path") for entry in entries]
    require(len(paths) == len(set(paths)), "Unique original inventory")
    require(not any(p.startswith("native_journal/runs/v18_production_batch_9.") or
                    p.startswith("native_journal/runs/v18_production_batch_9/") or
                    p.startswith("hosted_serial/51770047004/batch_000009_run.") for p in paths),
            "No original native9 claim/outcome/progress or physical child file exists")
    for key in ("p196_native_v18_production_batch_attempt_9", "p196_native_v18_production_batch_receipt_9"):
        require("native_journal/values/" + sha(key.encode("utf-8")) + ".json" not in paths,
                "No original physical9 attempt or receipt")
    return manifest["prior_published_boundaries"][-1]


def json_payload(value):
    if not isinstance(value, list):
        require(value is None or type(value) in (str, bool, int, float), "JSON-only saved intent leaf")
        return value
    require(value, "Tagged JSON-only saved intent")
    if value[0] == "object":
        require(len(value) == 3 and value[1] == 1 and isinstance(value[2], list),
                "Ordinary JSON object in original saved intent")
        result = {}
        for pair in value[2]:
            require(isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], str) and
                    pair[0] not in result, "Unique original intent property")
            result[pair[0]] = json_payload(pair[1])
        return result
    require(value[0] == "array" and len(value) == 2 and isinstance(value[1], list),
            "No unsupported lossless value in the original JSON intent")
    return [json_payload(item) for item in value[1]]


def verify_failed_seed_records(invocation, manifest, reconciliation, intent_file):
    global original_reconciled
    last = recovery_seed_scope(invocation, manifest)
    old = ROOT / "hosted_serial" / "51770047004"
    require(json_data(old / "INVOCATION.json") == manifest["invocation"] and
            file_sha(old / "SERIAL_AUTHORITY.json") == invocation["seed_serial_authority"]["sha256"],
            "Original invocation and serial authority are retained without rewrite")
    for name, pin in invocation["seed_transport_source_hashes"].items():
        require(file_sha(old / "sources" / name) == pin, "Exact restored original source")
    require(canonical_data(old / "SERIAL_FAILURE.json") == manifest["failure"] and
            not (old / "SERIAL_STOP.json").exists(), "The original failed record is not relabelled as a clean stop")
    event_files = sorted((old / "events").glob("*.json"))
    require([p.name for p in event_files] == ["%04d.json" % n for n in range(1, 26)],
            "All25 original events, without a missing or extra event")
    events = [canonical_data(p) for p in event_files]
    require(all(e.get("schema") == "p196-hosted-v18-serial-event-v1" and
                e.get("sequence") == index + 1 for index, e in enumerate(events)),
            "Contiguous original event sequence")
    starts = [e for e in events if e.get("status") == "CHILD_STARTING" and e.get("physical_run_command") is True]
    exits = [e for e in events if e.get("status") == "CHILD_EXIT_COLLECTED" and
             e.get("exit_record", {}).get("physical_run_command") is True]
    require(len(starts) == len(exits) == 1 and starts[0] == events[13] and exits[0] == events[14] and
            starts[0].get("name") == "batch_000008_run" and
            exits[0]["exit_record"].get("name") == "batch_000008_run" and
            not any(e.get("name") == "batch_000009_run" or
                    e.get("exit_record", {}).get("name") == "batch_000009_run" for e in events) and
            events[-1].get("status") == "REMOTE_CLAIM_SEQUENCE_STARTING_NO_RUNNER" and
            events[-1].get("ordinal") == 9, "Only original8 physically ran; the last event is prephysical9")
    require(events[-1]["frontier"] == invocation["existing_claims"][0]["ref"] and
            events[-1]["ordinal_ref"] == invocation["existing_claims"][1]["ref"],
            "Original last event selects the same two existing external claims")

    def collected(name, physical):
        raw = canonical_data(old / (name + ".exit.json"))
        require(raw.get("schema") == "p196-hosted-v18-collected-child-exit-v1" and
                raw.get("status") == "PROCESS_EXIT_COLLECTED" and raw.get("name") == name and
                raw.get("physical_run_command") is physical and raw.get("exit_code") == 0 and
                raw.get("timed_out") is False and type(raw.get("process_id")) is int and raw["process_id"] > 0 and
                type(raw.get("session_id")) is int and raw["session_id"] > 0 and
                file_sha(old / (name + ".stdout")) == raw.get("stdout_sha256") and
                file_sha(old / (name + ".stderr")) == raw.get("stderr_sha256"),
                "Exact original wait-collected child exit " + name)
        matches = [e["exit_record"] for e in events if e.get("status") == "CHILD_EXIT_COLLECTED" and
                   e.get("exit_record", {}).get("name") == name]
        require(matches == [raw], "One matching original collected-exit event " + name)
        return raw

    exit8 = collected("batch_000008_run", True)
    collected("batch_000009_inspect", False)
    collected("intent_000009", False)
    collected("batch_000009_save_intent", False)
    outcome_file = ROOT / "native_journal/runs/v18_production_batch_8.outcome.json"
    claim_file = ROOT / "native_journal/runs/v18_production_batch_8.claim.json"
    outcome = canonical_data(outcome_file)
    claim = canonical_data(claim_file)
    require(exit8["stdout_sha256"] == file_sha(outcome_file) ==
            "15e4d10d5c38616ce5fd36420c728489ca7c9a7f83acad8cc3d1f0da00089621" and
            file_sha(claim_file) == "6d09b9fc78bd4e10b84425577e420bd2e9e5253a81db3b553644d68915005dec" and
            outcome.get("status") == "COMPLETED" and outcome.get("ordinal") == claim.get("ordinal") == 8 and
            outcome.get("offset") == claim.get("offset") == 0 and
            outcome.get("claim_sha256") == file_sha(claim_file),
            "The completed8 stdout and native outcome are the same original bytes")
    boundary = canonical_data(old / "boundary_000008.stdout")
    require(boundary.get("schema") == "p196-hosted-v18-serial-boundary-inspection-v1" and
            boundary.get("status") == "COMPLETED_PREDECESSOR_DATA_BOUND" and
            boundary.get("ordinal") == 8 and boundary.get("offset") == 0 and
            boundary.get("total_decisions") == 128808 and boundary.get("new_decisions") == 39 and
            boundary.get("stop_reasons") == [] and
            boundary.get("source_evaluations") == boundary.get("models_created") == boundary.get("store_writes") == 0,
            "Original boundary8 only; do not rerun its helper after saved intent9")
    intent = canonical_data(intent_file)
    require(read_bounded(intent_file) == read_bounded(old / "intent_000009.stdout") and
            canonical_data(old / "batch_000009_EXTERNAL_INTENT.json") == invocation["original_intent"],
            "The external original intent is byte-exact with the captured canonical intent")
    require(intent.get("ordinal") == 9 and intent.get("offset") == 0 and
            intent.get("budget") == invocation["budget"] and intent.get("executor_sha256") == EXECUTOR_SHA and
            intent.get("runner_sha256") == RUNNER_SHA and intent.get("factory_sha256") == FACTORY_SHA and
            intent.get("serial_authority") == invocation["seed_serial_authority"] and
            intent.get("runner_source_key") == invocation["runner_source_key"] and
            intent.get("publisher_source_key") == invocation["publisher_source_key"],
            "Original first physical9 intent scope and unchanged55k runtime")
    prior = intent["previous_batch"]
    require(prior.get("ordinal") == 8 and prior["claim_sha256"] == file_sha(claim_file) and
            prior["outcome_sha256"] == file_sha(outcome_file) and
            prior["receipt_sha256"] == outcome["receipt_sha256"] == boundary["receipt_sha256"] and
            prior["collected_exit"]["record"] == boundary["native_collected_exit"] and
            prior["collected_exit"]["reference"] == last["collected_exit"] and
            intent["input_bindings"] == boundary["actual_output_bindings"] and
            intent["other_offset_bindings"] == boundary["other_offset_bindings"] and
            intent["source_hashes"] == boundary["source_hashes"] and
            intent["control_bindings"] == boundary["control_bindings"],
            "The original9 intent consumes exactly completed8 and its authentic collected exit")
    prior_exit = component(last["collected_exit"])
    require(read_bounded(prior_exit) == canonical(prior["collected_exit"]["record"]),
            "Existing external predecessor exit still binds exact original bytes")
    inspection = canonical_data(old / "batch_000009_inspect.stdout")
    require(file_sha(old / "batch_000009_inspect.stdout") ==
            "8da99b316e6722738198bcabb232c7aa773079968aa7cfd014d68fca2d51487b" and
            inspection.get("ordinal") == 9 and inspection.get("offset") == 0 and
            inspection.get("status") == "DATA_ONLY_READY_INPUT_SNAPSHOT_NO_INTENT_OR_CLAIM" and
            inspection.get("total_including_inherited") == 128808 and
            inspection.get("source_evaluations") == inspection.get("model_instances") == inspection.get("store_writes") == 0 and
            intent["actual_preparation"]["snapshot_sha256"] == file_sha(old / "batch_000009_inspect.stdout") and
            intent["actual_preparation"]["inspection_exit_sha256"] == file_sha(old / "batch_000009_inspect.exit.json"),
            "The original data-only inspection is still the saved-intent validation snapshot")
    for name in ("input_bindings", "other_offset_bindings", "source_hashes", "control_bindings",
                 "protected_store_sha256", "protected_value_count"):
        require(inspection[name] == intent[name], "Original inspection-to-intent field " + name)
    key = PREFIX + "native_batch_intent_9"
    saved = canonical_data(ROOT / "native_journal/values" / (sha(key.encode("utf-8")) + ".json"))
    require(saved.get("schema") == "p196-native-value-v1" and saved.get("key") == key and
            sha(canonical(saved["payload"])) == saved.get("payload_sha256") ==
            "669d0770e3bbd889299e6fe98ececedb867ff128f38be58304a7fc064a67ced6",
            "Exact original lossless saved-intent envelope")
    stored = json_payload(saved["payload"])
    require(sha(canonical(stored)) == "299b45d319ad44f1ec99964d776337cd3adae5c27a94be706da1d0e00db55bc7",
            "Exact original canonical stored intent")
    external = stored.pop("external_record")
    require(canonical(stored) == read_bounded(intent_file) and
            external == {k:invocation["original_intent"][k] for k in ("repository", "commit", "path", "sha256")},
            "Saved bare intent and external record remain exact; never save intent again")
    saved_stdout = canonical_data(old / "batch_000009_save_intent.stdout")
    require(saved_stdout == {"status":"INTENT_DURABLY_SAVED_NO_SOURCE_EVALUATION", "offset":0, "ordinal":9,
                            "intent_sha256":invocation["original_intent"]["sha256"],
                            "stored_intent_sha256":"299b45d319ad44f1ec99964d776337cd3adae5c27a94be706da1d0e00db55bc7"},
            "Original successful save-intent receipt remains historical")
    require(reconciliation.get("schema") == "p196-root-actual8-prephysical9-reconciliation-v1" and
            reconciliation.get("status") ==
            "ACTUAL_ORDINAL8_ACCEPTED_ORIGINAL_ORDINAL9_RESERVED_BUT_NEVER_PHYSICALLY_STARTED" and
            reconciliation.get("capture") == invocation["seed_capture"] and
            reconciliation.get("original_manifest_status") == manifest["status"] and
            reconciliation.get("complete_capture_file_count") == 1192 and
            reconciliation.get("completed_production_batches") == 8 and
            reconciliation.get("physical_totals") == [128808, 128223] and
            reconciliation.get("controls_rerun") == reconciliation.get("raw_queries") == 0 and
            reconciliation.get("larger_budget_allowed_for_original9") is False and
            reconciliation["original_job"].get("run_id") == 51770047004 and
            reconciliation["original_job"].get("job_id") == 160044960798 and
            reconciliation["original_job"].get("source_head") == manifest["source_head"] and
            reconciliation["original_job"].get("conclusion") == "failure",
            "Exact root acceptance of actual8 and prephysical9, not acceptance of the failed job")
    root9 = reconciliation["ordinal9"]
    require(root9.get("physical_runs") == 0 and root9.get("external_intent") == invocation["original_intent"] and
            root9.get("budget") == intent["budget"] and root9.get("input_bindings") == intent["input_bindings"] and
            root9.get("previous_batch") == intent["previous_batch"] and
            root9.get("no_physical_run_or_progress_files") is True and
            root9.get("existing_claims_must_not_be_recreated") is True and
            root9.get("save_intent_must_not_be_repeated") is True and
            root9.get("completed_ordinals1_through8_must_not_be_replayed") is True,
            "Explicit first physical invocation only")
    for item, kind in zip(invocation["existing_claims"], ("frontier", "ordinal")):
        require(item["kind"] == kind and item["ordinal"] == 9 and
                root9[kind + "_ref"]["ref"] == item["ref"] and
                root9[kind + "_ref"]["object"]["sha"] == item["commit"],
                "Exact root-reconciled existing claim identity")
    save_new(H / "ORIGINAL_BOUNDARY_RECONCILIATION.json", canonical({
        "schema":"p196-hosted-v18-prephysical9-validation-v1",
        "status":"ORIGINAL8_COMPLETE_ORIGINAL9_NEVER_STARTED",
        "seed_capture":invocation["seed_capture"], "root_reconciliation":invocation["root_reconciliation"],
        "original_events":25, "original_job_physical_starts":1, "original_job_physical_exits":1,
        "original_completed_ordinal":8, "original9_physical_starts":0,
        "saved_intent_sha256":"299b45d319ad44f1ec99964d776337cd3adae5c27a94be706da1d0e00db55bc7",
        "original_inspection_sha256":file_sha(old / "batch_000009_inspect.stdout"),
        "original_failure_status_preserved":True, "boundary8_helper_repeated":False,
        "saved_intent_repeated":False, "journal_values_filtered":False}))
    original_reconciled = True
    event("EXACT_ORIGINAL_PREPHYSICAL9_BOUNDARY_VALIDATED", original_events=25,
          original_job_physical_starts=1, original_job_physical_exits=1,
          original9_physical_starts=0, completed_ordinal=8)
    return intent, inspection

def restore_capture(invocation, manifest):
    global capture_restored
    recovery_seed_scope(invocation, manifest)
    entries = manifest.get("complete_files")
    require(isinstance(entries, list) and 1 <= len(entries) <= MAX_CAPTURE_FILES,
            "Bounded complete captured file inventory")
    paths = [entry.get("path") for entry in entries]
    require(len(paths) == len(set(paths)), "No duplicated captured path")
    total = sum(entry.get("bytes", -1) for entry in entries)
    require(0 <= total <= MAX_CAPTURE_BYTES, "Bounded streamed capture total")
    prefetch_capture_blobs(entries)
    receipt = []
    for entry in entries:
        relative = entry["path"]
        target = relative_path(relative)
        require("component_cache" not in relative.split("/") and
                not relative.startswith(H.relative_to(ROOT).as_posix() + "/"),
                "Original capture cannot overwrite the new cache or controller evidence")
        size = entry.get("bytes")
        require(type(size) is int and 0 <= size <= MAX_SINGLE_FILE and
                SHA64.fullmatch(entry.get("sha256", "")), "Exact bounded original file")
        parts = entry.get("parts")
        require(isinstance(parts, list) and 1 <= len(parts) <= MAX_SINGLE_FILE // CHUNK + 1 and
                [p.get("index") for p in parts] == list(range(len(parts))), "Contiguous original chunks")
        require(sum(p.get("bytes", -1) for p in parts) == size, "Original chunk total")
        target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        fd = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        digest, written = hashlib.sha256(), 0
        try:
            with os.fdopen(fd, "wb", closefd=False) as output:
                for part in parts:
                    require(type(part.get("bytes")) is int and 0 <= part["bytes"] <= CHUNK and
                            (part["bytes"] > 0 or size == 0 and len(parts) == 1), "Bounded original chunk")
                    reference = {"kind":"git_blob", "repository":REPO, "blob_sha":part["blob_sha"],
                                 "sha256":part["sha256"], "bytes":part["bytes"]}
                    source = component(reference)
                    raw = read_bounded(source, CHUNK)
                    output.write(raw)
                    digest.update(raw)
                    written += len(raw)
                    part_cache[part["sha256"]] = (part["blob_sha"], len(raw))
                output.flush()
            os.fsync(fd)
        finally:
            os.close(fd)
        sync_dir(target.parent)
        require(written == size and digest.hexdigest() == entry["sha256"],
                "Exact restored original file bytes")
        receipt.append({"path":relative, "bytes":written, "sha256":digest.hexdigest()})
    for directory in sorted((p for p in ROOT.rglob("*") if p.is_dir()), key=lambda p:len(p.parts), reverse=True):
        require(not directory.is_symlink(), "No restored symlink directory")
        sync_dir(directory)
    sync_dir(ROOT)
    require(file_sha(ROOT / "bootstrap_store.json") == BOOTSTRAP_SHA and
            file_sha(ROOT / "native_adapter_sequential_keys.cjs") == ADAPTER_SHA and
            file_sha(ROOT / "v18_production_batch_once.cjs") == EXECUTOR_SHA,
            "Original bootstrap and unchanged runtime files")
    capture_restored = True
    save_new(H / "RESTORE_RECEIPT.json", canonical({
        "schema":"p196-hosted-v18-exact-capture-restore-v1", "status":"EXACT_CAPTURE_RESTORED_DATA_ONLY",
        "seed_capture":invocation["seed_capture"], "files":receipt,
        "total_bytes":total, "models_created":0, "stored_source_evaluations":0,
        "controls_repeated":0, "original_native_directory_capture_claimed":False,
        "journal_checkpoint_rewritten":False}))
    event("EXACT_ORIGINAL_CAPTURE_RESTORED_NO_NEW_RUNNER", files=len(receipt), bytes=total)

def publish_capture(stage, invocation, failure, boundary=None):
    require(re.fullmatch(r"[A-Za-z0-9_]+", stage) is not None and RUN_ID.isdigit(), "Exact publication stage")
    prefix = "research/checkpoints/13b-hosted-v18-production/actual/recovery" + RUN_ID + "/" + stage + "/"
    candidates = []
    for file in sorted(ROOT.rglob("*")):
        relative = file.relative_to(ROOT)
        if "component_cache" in relative.parts:
            continue
        require(not file.is_symlink(), "No symlink in preserved isolated journal")
        if file.is_file():
            candidates.append(file)
    require(len(candidates) <= MAX_CAPTURE_FILES and sum(f.stat().st_size for f in candidates) <= MAX_CAPTURE_BYTES,
            "Bounded full local capture")
    tree_entries, files, pending_parts = [], [], []
    def flush_parts():
        if not pending_parts:
            return
        blobs = put_parts([item["raw"] for item in pending_parts])
        for item, blob in zip(pending_parts, blobs):
            item["part"]["blob_sha"] = blob
            item["tree_entry"]["sha"] = blob
        pending_parts.clear()
    def queue_part(raw, part_path, parts, index):
        part = {"index":index, "path":part_path, "blob_sha":None, "bytes":len(raw), "sha256":sha(raw)}
        tree_entry = {"path":part_path, "mode":"100644", "type":"blob", "sha":None}
        parts.append(part)
        tree_entries.append(tree_entry)
        pending_parts.append({"raw":raw, "part":part, "tree_entry":tree_entry})
        if len(pending_parts) == IMMUTABLE_BLOB_WORKERS:
            flush_parts()
    for file in candidates:
        relative = file.relative_to(ROOT).as_posix()
        require(file.stat().st_size <= MAX_SINGLE_FILE, "Bounded preserved file")
        parts = []
        with open(file, "rb") as stream:
            index = 0
            while True:
                raw = stream.read(CHUNK)
                if not raw:
                    break
                part_path = prefix + "files/" + relative + ".part" + str(index).zfill(4)
                queue_part(raw, part_path, parts, index)
                index += 1
        if index == 0:
            queue_part(b"", prefix + "files/" + relative + ".part0000", parts, 0)
        files.append({"path":relative, "bytes":file.stat().st_size, "sha256":file_sha(file), "parts":parts})
    flush_parts()
    require(not pending_parts and all(SHA40.fullmatch(entry["sha"] or "") for entry in tree_entries) and
            all(SHA40.fullmatch(part["blob_sha"] or "") for file in files for part in file["parts"]),
            "All immutable creation/readback work is joined and verified before any boundary publication")
    native_exit = None
    if boundary is not None:
        require(boundary["status"] == "COMPLETED_PREDECESSOR_DATA_BOUND", "Only a validated complete boundary")
        raw_exit = canonical(boundary["native_collected_exit"])
        exit_blob = put_part(raw_exit)
        exit_path = prefix + "COLLECTED_EXIT.json"
        tree_entries.append({"path":exit_path, "mode":"100644", "type":"blob", "sha":exit_blob})
        native_exit = {"path":exit_path, "sha256":sha(raw_exit), "bytes":len(raw_exit), "blob_sha":exit_blob}
    status = "COMPLETED_BOUNDARY_PENDING_ROOT_PROMOTION" if boundary is not None and failure is None else (
        "STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY" if failure is not None else
        "FIRST_PHYSICAL9_RECOVERY_COMPLETE_PENDING_ROOT_PROMOTION")
    manifest = {
        "schema":"p196-hosted-v18-first-physical9-recovery-preservation-v1", "status":status,
        "github_run_id":int(RUN_ID), "github_run_attempt":1, "source_head":os.environ["GITHUB_SHA"],
        "node_version":NODE_VERSION, "invocation":invocation,
        "seed_capture":invocation.get("seed_capture") if invocation else None,
        "root_metadata_handoff":invocation.get("root_metadata_handoff") if invocation else None,
        "journal_checkpoint_rewritten":False, "capture_restored":capture_restored,
        "stage":stage, "current_ordinal":current_ordinal, "boundary":boundary,
        "prior_published_boundaries":boundaries, "remote_claims":remote_claims,
        "original_evidence_verified":original_reconciled,
        "original_job_events":25 if original_reconciled else None,
        "original_job_physical_starts":1 if original_reconciled else None,
        "original_job_physical_exits":1 if original_reconciled else None,
        "original9_physical_starts":0 if original_reconciled else None,
        "reused_external_claims":reused_external_claims,
        "recovery_reservation":recovery_reservation,
        "existing_claims_recreated":False, "save_intent_repeated":False,
        "journal_values_filtered":False, "serial_successor_automatically_authorized":False,
        "remote_claim_attempted":remote_claim_attempted, "failure":failure,
        "run_commands_started":run_commands_started, "run_commands_exited":run_commands_exited,
        "physical_model_count":"UNOBSERVED_UNCHANGED_RUNNER", "controls_rerun":0, "raw_queries":0,
        "automatic_retry":False, "publication_or_checkpoint_promotion_performed":False,
        "complete_files":files,
        "scope":"Full exact isolated journal and all original exits, intents, claims and write-ahead progress. Previously authenticated immutable part blobs may be reused; no decision or control is replayed."
    }
    raw = canonical(manifest)
    manifest_blob = put_part(raw)
    tree_entries.append({"path":prefix+"MANIFEST.json", "mode":"100644", "type":"blob", "sha":manifest_blob})
    parent_sha = latest_boundary["manifest"]["commit"] if latest_boundary else os.environ["GITHUB_SHA"]
    parent = api("GET", "/git/commits/" + parent_sha)
    tree = api("POST", "/git/trees", {"base_tree":parent["tree"]["sha"], "tree":tree_entries})
    commit = api("POST", "/git/commits", {
        "message":"Preserve exact bounded V18 serial journal and collected boundary",
        "tree":tree["sha"], "parents":[parent_sha]})
    ref = "refs/heads/p196-hosted-v18-recovery-result-" + RUN_ID + "-" + stage
    require(api("GET", "/git/ref/" + ref[len("refs/"):], allow404=True) is None, "Create-only serial result ref")
    result = api("POST", "/git/refs", {"ref":ref, "sha":commit["sha"]})
    require(result.get("object", {}).get("sha") == commit["sha"] and
            confirm_created_ref(ref, commit["sha"])["object"]["sha"] == commit["sha"],
            "Exact serial result reference readback")
    checked = api("GET", "/git/blobs/" + manifest_blob)
    require(base64.b64decode(checked["content"]) == raw, "Exact complete manifest readback")
    manifest_ref = {"repository":REPO, "commit":commit["sha"], "path":prefix+"MANIFEST.json",
                    "sha256":sha(raw), "bytes":len(raw), "blob_sha":manifest_blob}
    exit_ref = None
    if native_exit is not None:
        checked_exit = api("GET", "/git/blobs/" + native_exit["blob_sha"])
        require(base64.b64decode(checked_exit["content"]) == canonical(boundary["native_collected_exit"]),
                "Exact collected-exit record readback before next intent")
        exit_ref = {"repository":REPO, "commit":commit["sha"], **native_exit}
    receipt = {"status":status, "manifest":manifest_ref, "collected_exit":exit_ref,
               "ref":ref, "files":len(files), "ordinal":boundary["ordinal"] if boundary else current_ordinal,
               "run_commands_started":run_commands_started, "run_commands_exited":run_commands_exited,
               "automatic_retry":False}
    save_new(H / (stage + ".publication.json"), canonical(receipt))
    print(json.dumps(receipt, separators=(",", ":")), flush=True)
    return receipt

def collect_boundary(invocation, ordinal, child_name, provenance, original_paths=None):
    if original_paths is None:
        original_paths = {"child_exit":(H / (child_name + ".exit.json")).relative_to(ROOT).as_posix(),
                          "stdout":(H / (child_name + ".stdout")).relative_to(ROOT).as_posix(),
                          "stderr":(H / (child_name + ".stderr")).relative_to(ROOT).as_posix()}
    cfg = {"schema":"p196-hosted-v18-serial-boundary-config-v1", "ordinal":ordinal,
           "first_completed_ordinal":invocation["first_completed_ordinal"],
           "maximum_additional_batches":invocation["maximum_additional_batches"],
           "child_exit":local_pin(relative_path(original_paths["child_exit"])),
           "stdout_path":original_paths["stdout"], "stderr_path":original_paths["stderr"],
           "exit_provenance":provenance}
    output = data_helper("boundary_%06d" % ordinal, "boundary", cfg)
    boundary = canonical_data(output)
    require(boundary.get("status") == "COMPLETED_PREDECESSOR_DATA_BOUND" and
            boundary.get("ordinal") == ordinal and boundary.get("offset") == invocation["offset"] and
            boundary.get("source_evaluations") == boundary.get("models_created") == boundary.get("store_writes") == 0,
            "Actual complete data-only boundary binding")
    save_new(H / ("boundary_%06d.collected_exit.json" % ordinal), canonical(boundary["native_collected_exit"]))
    return boundary, output

def verify_existing_claims(invocation, intent, reconciliation):
    global reused_external_claims
    full = intent["input_bindings"]["full"]["json_sha256"]
    expected_refs = (
        "refs/heads/p196-hosted-v18-frontier-0-" + full,
        "refs/heads/p196-hosted-v18-ordinal-" + invocation["authority"]["sha256"] + "-9")
    commits = ("cd88bc5f82f2adefa4a9e7c973903b957dff6493",
               "8a60d09d4fbe62e9034d9f24de09d8d95cc91f8c")
    old_record = reconciliation["ordinal9"]["original_claim"]
    require(sha(canonical(old_record)) == "97bcc0fe7e480ad6ca8d839927544cdc72b7e6454ed4b82434178d223c971b56" and
            old_record.get("schema") == "p196-hosted-v18-permanent-invocation-claim-v1" and
            old_record.get("status") == "CLAIMED_NEVER_AUTO_RETRY" and
            old_record.get("ordinal") == 9 and old_record.get("offset") == 0 and
            old_record.get("physical_full_sha256") == full and
            old_record.get("external_intent") == invocation["original_intent"] and
            old_record.get("authority") == invocation["authority"] and
            old_record.get("serial_authority") == invocation["seed_serial_authority"] and
            old_record.get("github_run_id") == 51770047004 and old_record.get("github_run_attempt") == 1 and
            old_record.get("source_head") == "820dab15a8b4ae036528d0a9721f6b2b8343d740" and
            old_record.get("runner_sha256") == RUNNER_SHA and old_record.get("factory_sha256") == FACTORY_SHA and
            old_record.get("executor_sha256") == EXECUTOR_SHA and old_record.get("automatic_retry") is False,
            "Original claims remain bound to the original unmodified9 intent")
    verified = []
    for index, item in enumerate(invocation["existing_claims"]):
        require(item["ref"] == expected_refs[index] and item["commit"] == commits[index] and
                item["sha256"] == sha(canonical(old_record)) and
                item["blob_sha"] == "47bd2171431d43cf3a764d789f1c2175dfbb1536",
                "Exact already-existing immutable claim; never recreate it")
        back = api("GET", "/git/ref/" + item["ref"][len("refs/"):])
        require(back.get("ref") == item["ref"] and back.get("object", {}).get("sha") == item["commit"],
                "Fresh existing claim reference exactly matches the root reconciliation")
        ref = {"repository":REPO, "commit":item["commit"], "path":item["path"],
               "sha256":item["sha256"], "bytes":1953, "blob_sha":item["blob_sha"]}
        claim_file = component(ref)
        require(read_bounded(claim_file) == canonical(old_record),
                "Exact existing claim body read without any claim mutation")
        save_new(H / ("REUSED_%s_CLAIM_BODY.json" % item["kind"].upper()), read_bounded(claim_file))
        verified.append(item)
    reused_external_claims = verified
    save_new(H / "REUSED_EXTERNAL_CLAIMS.json", canonical({
        "status":"BOTH_ORIGINAL_CLAIMS_VERIFIED_READ_ONLY",
        "claims":verified, "original_claim_posts":0, "original_intent_posts":0,
        "original9_physical_runs":0, "automatic_retry":False}))
    event("BOTH_EXISTING_ORDINAL9_CLAIMS_REUSED_NO_MUTATION", claims=verified)


def verify_original_files_unchanged(manifest):
    for entry in manifest["complete_files"]:
        target = relative_path(entry["path"])
        require(target.is_file() and not target.is_symlink() and
                target.stat().st_size == entry["bytes"] and file_sha(target) == entry["sha256"],
                "Every restored original file remains exact before the first physical9 invocation")
    require(not any(p.name.startswith("v18_production_batch_9.") for p in
                    (ROOT / "native_journal/runs").iterdir()),
            "No native9 claim/progress/outcome appeared during data-only validation")


def reserve_recovery(invocation, inspection_file):
    global remote_claim_attempted, recovery_reservation
    require(original_reconciled and len(reused_external_claims) == 2 and
            run_commands_started == run_commands_exited == 0 and recovery_reservation is None,
            "Only the root-reviewed first physical9 recovery may reserve once")
    ref = "refs/heads/p196-hosted-v18-recovery-" + invocation["authority"]["sha256"] + "-9-" + invocation["original_intent"]["sha256"]
    record = {
        "schema":"p196-hosted-v18-first-physical-recovery-reservation-v1",
        "status":"RESERVED_ONCE_NEVER_AUTO_RETRY", "ordinal":9, "offset":0,
        "external_original_intent":invocation["original_intent"],
        "existing_original_claims":reused_external_claims,
        "seed_failed_capture":invocation["seed_capture"],
        "root_reconciliation":invocation["root_reconciliation"],
        "authority":invocation["authority"], "recovery_authority":invocation["recovery_authority"],
        "root_metadata_handoff":invocation["root_metadata_handoff"],
        "budget":invocation["budget"], "executor_sha256":EXECUTOR_SHA,
        "runner_sha256":RUNNER_SHA, "factory_sha256":FACTORY_SHA,
        "fresh_inspection_sha256":file_sha(inspection_file),
        "fresh_inspection_exit":canonical_data(H / "batch_000009_inspect.exit.json"),
        "github_run_id":int(RUN_ID), "github_run_attempt":1,
        "source_head":os.environ["GITHUB_SHA"], "node_version":NODE_VERSION,
        "original9_physical_starts":0, "existing_claims_recreated":False,
        "save_intent_repeated":False, "journal_filtered":False,
        "native_and_cloud_execution_forbidden":True, "automatic_retry":False}
    remote_claim_attempted = True
    event("RECOVERY_RESERVATION_STARTING_BEFORE_FIRST_PHYSICAL9", ref=ref)
    path = "research/checkpoints/13b-hosted-v18-production/recovery-reservations/ordinal9-" + invocation["original_intent"]["sha256"] + ".json"
    receipt = create_ref_record(ref, path, record, os.environ["GITHUB_SHA"])
    recovery_reservation = {"ordinal":9, "kind":"first_physical_recovery", **receipt}
    remote_claims.append(recovery_reservation)
    save_new(H / "RECOVERY_RESERVATION.json", canonical(recovery_reservation))
    event("RECOVERY_RESERVATION_BOUND_BEFORE_FIRST_PHYSICAL9", reservation=recovery_reservation)


def main(invocation_file, invocation_pin):
    global owned_root, current_ordinal, latest_boundary
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and RUN_ID.isdigit() and
            int(RUN_ID) != 51770047004 and SHA40.fullmatch(os.environ.get("GITHUB_SHA", "")),
            "One distinct first-attempt hosted recovery source head")
    require(not ROOT.exists(), "Fresh isolated root; never replace a surviving journal")
    ROOT.mkdir(parents=True, mode=0o700)
    H.mkdir(parents=True, mode=0o700)
    owned_root = True
    raw = read_bounded(invocation_file, 2 * 1024 * 1024)
    require(sha(raw) == invocation_pin, "Exact independently reviewed first-physical9 invocation")
    invocation = json.loads(raw)
    require(invocation.get("schema") == "p196-hosted-v18-first-physical9-recovery-invocation-v1" and
            invocation.get("status") == "FROZEN_REVIEWED_FOR_ONE_FIRST_PHYSICAL9_RECOVERY",
            "Unbound reconciliation or source-review holds cannot run")
    require(invocation.get("offset") == 0 and invocation.get("ordinal") == 9 and
            invocation.get("first_completed_ordinal") == 8 and invocation.get("maximum_additional_batches") == 1 and
            invocation.get("budget") == {"milliseconds":55000, "max_decisions":10000},
            "Exactly the original first physical9 invocation; no later ordinal or enlarged budget")
    require(invocation.get("limits") == {
        "work_seconds":WORK_SECONDS, "hard_seconds":HARD_SECONDS,
        "physical_child_timeout_seconds":PHYSICAL_TIMEOUT,
        "minimum_boundary_reserve_seconds":MIN_BOUNDARY_RESERVE},
        "Unchanged bounded controller and preservation limits")
    require(invocation.get("runner_sha256") == RUNNER_SHA and invocation.get("factory_sha256") == FACTORY_SHA and
            invocation.get("executor_sha256") == EXECUTOR_SHA and invocation.get("adapter_sha256") == ADAPTER_SHA and
            invocation.get("helper_sha256") == HELPER_SHA, "Exact unchanged runtime and boundary helper")
    require(invocation["original_intent"]["sha256"] ==
            "02dabe7766c292b7ae4e96051623babf19177fcf19d251848eb3be1e968e14bc" and
            invocation["original_intent"]["bytes"] == 25498 and
            invocation["original_intent"]["commit"] == "1cd4684e701041c1877c2f09d6974524d6119cc4" and
            invocation["root_reconciliation"]["sha256"] ==
            "ee38c145543d71b5e20edcf1a574f4cb0d018348831f9284e1947547201e7f9f",
            "Only the already-saved original9 intent and exact root reconciliation")
    save_new(H / "INVOCATION.json", raw)
    require(subprocess.check_output(["node", "--version"], text=True).strip() == NODE_VERSION,
            "Same qualified pinned Node runtime")
    resources()
    expected = invocation.get("transport_source_hashes", {})
    require(set(expected) == {"hosted_recovery.py", "serial_boundary.cjs",
                             "v18_production_batch_once.cjs", "native_adapter_sequential_keys.cjs"},
            "Complete exact first-physical recovery transport sources")
    for name, pin in expected.items():
        require(SHA64.fullmatch(pin) and file_sha(SOURCE_DIR / name) == pin, "Exact checked-out source")
        save_new(H / "sources" / name, read_bounded(SOURCE_DIR / name))
    require(expected["serial_boundary.cjs"] == HELPER_SHA and
            expected["v18_production_batch_once.cjs"] == EXECUTOR_SHA and
            expected["native_adapter_sequential_keys.cjs"] == ADAPTER_SHA, "Unchanged three supporting sources")
    authority_file = component(invocation["authority"])
    authority = json_data(authority_file)
    require(authority.get("schema") == "p196-hosted-v18-exclusive-authority-v1" and
            authority.get("status") == "HOSTED_ONLY_NATIVE_AND_CLOUD_BLOCKED" and
            authority.get("native_and_cloud_execution_forbidden") is True and
            authority.get("root_serializes_all_invocations") is True and
            authority.get("native_last_metadata_save_outcome") == "UNKNOWN_PRESERVED",
            "Original exclusive authority and native uncertainty retained")
    recovery_file = component(invocation["recovery_authority"])
    recovery = json_data(recovery_file)
    require(recovery.get("schema") == "p196-hosted-v18-first-physical9-recovery-authority-v1" and
            recovery.get("status") == "ROOT_ACCEPTED_PREPHYSICAL9_EVIDENCE_AND_REVIEWED_FIRST_INVOCATION" and
            recovery.get("original_job_completed") is True and
            recovery.get("original_ordinal9_never_physically_started") is True and
            recovery.get("root_serializes_all_invocations") is True and
            recovery.get("native_and_cloud_execution_forbidden") is True and
            recovery.get("automatic_retry") is False and
            recovery.get("new_create_only_recovery_reservation_required") is True and
            recovery.get("existing_claims_recreated") is False and
            recovery.get("save_intent_repeated") is False and
            recovery.get("journal_values_filtered") is False and
            recovery.get("journal_checkpoint_rewrite") is False and
            recovery.get("metadata_handoff_mode") == "PRESERVE_EXTERNAL_FOR_ROOT_PROMOTION",
            "Explicit first physical9 handoff with no old mutation or completed work repeated")
    for field in ("authority", "seed_capture", "original_intent", "root_metadata_handoff",
                  "root_reconciliation", "seed_serial_authority", "seed_transport_source_hashes",
                  "existing_claims", "offset", "ordinal", "first_completed_ordinal",
                  "maximum_additional_batches", "budget", "limits", "transport_source_hashes"):
        require(recovery.get(field) == invocation.get(field), "Exact reviewed recovery authority field " + field)
    validate_reference(recovery["source_review"])
    review_file = component(recovery["source_review"])
    reconciliation_file = component(invocation["root_reconciliation"])
    reconciliation = json_data(reconciliation_file)
    handoff_file = component(invocation["root_metadata_handoff"])
    seed_file = component(invocation["seed_capture"])
    seed = json_data(seed_file)
    seed_authority_file = component(invocation["seed_serial_authority"])
    intent_file = component(invocation["original_intent"])
    canonical_data(intent_file)
    for name, file in (
        ("ORIGINAL_AUTHORITY.json", authority_file), ("RECOVERY_AUTHORITY.json", recovery_file),
        ("INDEPENDENT_SOURCE_REVIEW.json", review_file), ("ROOT_PREPHYSICAL9_RECONCILIATION.json", reconciliation_file),
        ("ROOT_PROMOTION_METADATA.json", handoff_file), ("SEED_FAILED_CAPTURE_MANIFEST.json", seed_file),
        ("ORIGINAL_SERIAL_AUTHORITY.json", seed_authority_file), ("ORIGINAL_INTENT9.json", intent_file)):
        save_new(H / name, read_bounded(file))
    event("DATA_ONLY_EXACT_FAILED_CAPTURE_RESTORE_STARTED", seed=invocation["seed_capture"])
    restore_capture(invocation, seed)
    require(file_sha(ROOT / "v18_production_batch_once.cjs") == EXECUTOR_SHA and
            file_sha(ROOT / "native_adapter_sequential_keys.cjs") == ADAPTER_SHA,
            "Restored runtime remains exact")
    intent, original_inspection = verify_failed_seed_records(invocation, seed, reconciliation, intent_file)
    current_ordinal = 9
    node = ["node", "--max-old-space-size=6144"]
    options = ["--offset", "0", "--ordinal", "9", "--executor-sha256", EXECUTOR_SHA,
               "--runner-key", invocation["runner_source_key"],
               "--publisher-key", invocation["publisher_source_key"]]
    inspection_file = child("batch_000009_inspect",
        node + [str(ROOT / "v18_production_batch_once.cjs"), "inspect"] + options)
    require(read_bounded(inspection_file) ==
            read_bounded(ROOT / "hosted_serial/51770047004/batch_000009_inspect.stdout") and
            canonical_data(inspection_file) == original_inspection and
            file_sha(inspection_file) == "8da99b316e6722738198bcabb232c7aa773079968aa7cfd014d68fca2d51487b",
            "Fresh unchanged original inspect9 is byte-identical; no boundary8 or save-intent rerun")
    event("FRESH_INSPECT9_MATCHES_ORIGINAL_SAVED_INTENT", snapshot_sha256=file_sha(inspection_file),
          source_evaluations=0, models_created=0, store_writes=0)
    verify_existing_claims(invocation, intent, reconciliation)
    verify_original_files_unchanged(seed)
    event("RECOVERY_PRECLAIM_RESOURCE_CHECK", resources=resources())
    require(time.monotonic() - STARTED + PHYSICAL_TIMEOUT + MIN_BOUNDARY_RESERVE + 275 < WORK_SECONDS,
            "Enough bounded work and preservation time remains before the new recovery reservation")
    reserve_recovery(invocation, inspection_file)
    require(recovery_reservation is not None and len(remote_claims) == 1 and
            run_commands_started == run_commands_exited == 0,
            "One fresh recovery reservation and zero physical processes precede the original9 run")
    full_options = options + ["--intent-file", str(intent_file),
        "--intent-sha256", invocation["original_intent"]["sha256"],
        "--intent-commit", invocation["original_intent"]["commit"],
        "--intent-path", invocation["original_intent"]["path"]]
    child("batch_000009_run", node + [str(ROOT / "v18_production_batch_once.cjs"), "run"] + full_options,
          timeout=PHYSICAL_TIMEOUT, physical=True)
    boundary, boundary_file = collect_boundary(invocation, 9, "batch_000009_run", {
        "kind":"ACTUAL_WAIT_COLLECTED_FIRST_PHYSICAL9_RECOVERY", "github_run_id":int(RUN_ID),
        "source_head":os.environ["GITHUB_SHA"], "child_name":"batch_000009_run",
        "original_failed_capture":invocation["seed_capture"],
        "root_reconciliation":invocation["root_reconciliation"],
        "original_intent":invocation["original_intent"],
        "reused_external_claims":reused_external_claims, "recovery_reservation":recovery_reservation})
    require(run_commands_started == run_commands_exited == 1,
            "Exactly one actual first physical9 process was started and its exit collected")
    latest_boundary = publish_capture("boundary_000009", invocation, None, boundary)
    boundaries.append(latest_boundary)
    save_new(H / "RECOVERY_STOP.json", canonical({
        "schema":"p196-hosted-v18-first-physical9-recovery-stop-v1",
        "status":"ORIGINAL_ORDINAL9_COMPLETED_STOP_FOR_ROOT_REVIEW",
        "last_completed_ordinal":9, "new_physical_starts":1, "new_physical_exits":1,
        "original_job_physical_starts":1, "original_job_physical_exits":1,
        "original_completed_ordinal":8, "existing_external_claims_reused":2,
        "new_recovery_reservations":1, "native_first_claim9_created_by_original_executor":True,
        "last_complete_capture":latest_boundary, "boundary_stop_reasons":boundary["stop_reasons"],
        "root_metadata_handoff":invocation["root_metadata_handoff"],
        "journal_checkpoint_rewritten":False, "completed_work_replayed":False,
        "serial_successor_automatically_authorized":False, "automatic_retry":False}))
    event("FIRST_PHYSICAL9_RECOVERY_STOPPED_AT_COMPLETE_BOUNDARY", ordinal=9,
          stop_reasons=boundary["stop_reasons"])
    return invocation

if __name__ == "__main__":
    invocation, failure = None, None
    try:
        require(len(sys.argv) == 3 and SHA64.fullmatch(sys.argv[2]), "Exact invocation file and pinned digest")
        invocation = main(sys.argv[1], sys.argv[2])
    except BaseException as error:
        failure = {"schema":"p196-hosted-v18-first-physical9-recovery-failure-v1",
                   "status":"STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY",
                   "error_type":type(error).__name__, "error":str(error),
                   "current_ordinal":current_ordinal,
                   "run_commands_started":run_commands_started, "run_commands_exited":run_commands_exited,
                   "remote_claim_attempted":remote_claim_attempted, "remote_claims":remote_claims,
                   "latest_complete_boundary":latest_boundary, "automatic_retry":False}
        if owned_root:
            save_new(H / "RECOVERY_FAILURE.json", canonical(failure))
        print(json.dumps(failure, separators=(",", ":")), file=sys.stderr, flush=True)
    finally:
        if owned_root:
            try:
                if invocation is None and (H / "INVOCATION.json").is_file():
                    invocation = json_data(H / "INVOCATION.json")
                publish_capture("final", invocation, failure)
            except BaseException as error:
                preservation = {"schema":"p196-hosted-v18-first-physical9-recovery-preservation-failure-v1",
                                "status":"LOCAL_JOURNAL_RETAINED_REQUIRE_ORIGINAL_ARTIFACT_INTAKE",
                                "error_type":type(error).__name__, "error":str(error),
                                "current_ordinal":current_ordinal,
                                "run_commands_started":run_commands_started,
                                "run_commands_exited":run_commands_exited,
                                "automatic_retry":False}
                try:
                    save_new(H / "PRESERVATION_FAILURE.json", canonical(preservation))
                except BaseException as local_error:
                    preservation["local_record_error"] = type(local_error).__name__ + ": " + str(local_error)
                print(json.dumps(preservation, separators=(",", ":")), file=sys.stderr, flush=True)
                if failure is None:
                    failure = preservation
    sys.exit(1 if failure is not None else 0)
