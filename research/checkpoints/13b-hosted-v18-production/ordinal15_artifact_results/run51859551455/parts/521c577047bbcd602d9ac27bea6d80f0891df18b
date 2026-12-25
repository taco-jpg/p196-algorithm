#!/usr/bin/env python3
"""Source-only fresh15 revision02 from accepted original14; artifact-first result preservation."""
import base64, hashlib, json, os, pathlib, re, shutil, signal, subprocess, sys, time, urllib.error, urllib.parse, urllib.request
from concurrent.futures import ThreadPoolExecutor
import threading
ROOT = pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
REPO = "taco-jpg/p196-algorithm"
API = "https://api.github.com/repos/" + REPO
SOURCE_DIR = pathlib.Path(__file__).resolve().parent
RUN_ID = os.environ.get("GITHUB_RUN_ID", "")
H = ROOT / "hosted_serial" / RUN_ID
CONTROL_ROOT = pathlib.Path("/home/runner/work/_temp/p196_fresh15_zip_successor01")
RESTORE_TRANSPORT = pathlib.Path("/home/runner/work/_temp/p196_original14_zip_restore01")
RESTORER_SHA = 'cfcdeba1304f2aa8690dae3d21e9a6e9f4ca875ef50c759fabcfc3e3d3f55d65'
ORIGINAL_CAPTURE_SHA = '9222f0774279642878ab04ed42629f08a8fd2dd5e169a15d6b10b2ff37a5d7fd'
ORIGINAL_ACCEPTANCE_SHA = 'aef119fc1ec8683f8a90167e3db56dd9d8ec871c02efca7cfcfee1f70dd08a5b'
ORIGINAL_INDEX_SHA = 'e24fe0356b56c12ed095fe1025f03244144c654128b9cc7bfcee9133bbfadf36'
ROOT_METADATA_SHA = 'd8478ae417274c808f2fa44f82540d5f1e0452d4877245686bc65089f0a5c3d2'
FIRST_INTENT_SHA = "b2150f5f08ada3a6c0acbf3d42b3c6c6bec684604556b84cd4f4119562efb111"
PREDECESSOR_CAPTURE_SHA = "fa0e53a5f2c3e32a5359c73e9c7a712b30bba903297beaad0d59e8708436ee5e"
PREDECESSOR_ACCEPTANCE_SHA = "b726dc27cf872e2e99fc048ba7bde0db3975e72726e3dc7bb741636da83f89c9"
CURRENT_METADATA_SHA = "4c4e056cf8a572b670db8f5a16dc64aab8b5fe9b0635a07756e48a76fedd379b"
PREDECESSOR_SOURCE_HASHES = {"hosted_fresh11.py":"62e988b769519d9e37972251cf710493ff10a973ef93256cac5622b6e2953e61","restore_original10.py":"f7e50bfd5b4523fc847fa5aabe5e1c7045bf16101b0074755db3cf7aaff0882f","serial_boundary.cjs":"3809cb64e20e357e7dec12dd5fb8f19fac3bce29284752f3782570a830a946c4","v18_production_batch_once.cjs":"f63561facbce23b998cd4fae90f6e03ecbfba79aa1d230f7921c9ddf8c8727e1","native_adapter_sequential_keys.cjs":"a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030"}

FORBIDDEN_ORIGINAL_BLOB_OIDS = {'2b4fdfb7a0d6437f8db24b16021dcafcfb93d525','2fe22bc651962989a8061f919841aeea8764714f','44d6757cea4e5d99cae0bf18ff8d6d3619b16704','4fe300d499801f4154146c8e0cccf7ec20e57ec5','7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1','804ecdfeacf1b7e637a1374f886d679ba4ec557f','cf05868e84198f8665bb18a5f516973aa2121cd1'}
FORBIDDEN_PRIOR_PREFLIGHT_BLOB_OIDS = {"804ecdfeacf1b7e637a1374f886d679ba4ec557f","44d6757cea4e5d99cae0bf18ff8d6d3619b16704"}
RETAINED_RETURNED_TREE_OIDS = {'6a45f12e6cea4490fafa691a6858ff6cd6bb6ca6','baf78fce225fccf7f45282897f5bacd32c206ac7','d7142320ef401366e76effcbac87e31590afe615','f6a131569798cb31d5c233c9de85fff491a19889'}
PRIOR_ZERO_CHILD_FAILURE = {"repository":"taco-jpg/p196-algorithm",
    "commit":"99d1d667e4f1bf587eabc38641f993dbe36af41a",
    "path":"research/checkpoints/13b-hosted-v18-production/recovery/ordinal13_preflight_failure01/FAILURE_MANIFEST.json",
    "sha256":"5587b48718946d3d0dab907fd0c0a528780767d4ebf8421c68e05b1d74948485","bytes":1784}
PRIOR_ZERO_CHILD_FAILURE02 = {"repository":"taco-jpg/p196-algorithm",
    "commit":"3a65ab3c5f44f5f78595dd56d73841a12b2aa8c9",
    "path":"research/checkpoints/13b-hosted-v18-production/recovery/ordinal13_preflight_failure02/FAILURE_PACKET.json",
    "sha256":"1ce32fd0948417589ad51e437436bdf18e06bf1e3b10833b8163cc1502d2ddde","bytes":48581}
PRIOR_NATIVE13_PUBLICATION_FAILURE = {"repository":"taco-jpg/p196-algorithm",
    "commit":"6dbaf4000a22a40a97c6724eb1153b19356881b4",
    "path":"research/checkpoints/13b-hosted-v18-production/recovery/ordinal13_publication_failure04/FAILURE_PACKET.json",
    "sha256":"749cd326acb74f72ba0088a78cac3852a13336b3f945754f264f0bfa7749a22e","bytes":74649}
EXTERNAL_UNKNOWN_TREE_LINEAGE = {"repository":"taco-jpg/p196-algorithm",
    "commit":"37eba742a594784700e5017a69215b72fe36317d",
    "path":"research/checkpoints/13b-publication-queue/runtime_boundary02/RUNTIME_INTERRUPTION.record",
    "sha256":"c245d92a3db674ce6c35ddbc05bc76b858ceecdd065e8d7f4efee6fd6bd036e1","bytes":1842,
    "returned_oid":None,"request_repeat_forbidden":True,"scope":"Separate publisher mutation; identity unavailable and never invented"}
FORBIDDEN_ORIGINAL_MEMBERS = {'native_journal/runs/v18_production_batch_10.progress/00000023.store.json': {'oid': '4fe300d499801f4154146c8e0cccf7ec20e57ec5', 'bytes': 269351, 'sha256': '06b24060033d85703a0db9c92f8a94db082b74b456165d46863a168336291671'}, 'hosted_serial/51799697925/ZIP_SUCCESSOR_FAILURE.json': {'oid': '2fe22bc651962989a8061f919841aeea8764714f', 'bytes': 2840, 'sha256': '8825a7fdbb4bd545e45a16ad3963323faa9a399ed51c58a64550ced2e2dfef67'}, 'hosted_serial/51826589810/ZIP_SUCCESSOR_FAILURE.json': {'oid': 'cf05868e84198f8665bb18a5f516973aa2121cd1', 'bytes': 3358, 'sha256': '72d4e2fe393c1bac40b58ff00de2389f971806fb9249ae6cbe4534cb98ea7435'}, 'hosted_serial/51841389127/ZIP_SUCCESSOR_FAILURE.json': {'oid': '7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1', 'bytes': 3386, 'sha256': '61a753effd0cfeef90ec3a5f547cda8387239c8739bf1cb209015cfcc14acc05'}}
ORIGINAL_VALUE_RECORDS = [{'key': 'p196_neutral_fixed_carry_checkpoint', 'name': 'native_journal/values/81de927159f48ba965838424cf871a6eb2cd843118c4e3ffdf46fbbd503e0435.json', 'bytes': 988959, 'sha256': '86d4577249ef48658bdc9a9db4e5d2cb9000285f211c979ed5d698ed305c80ef'}, {'key': 'p196_original_compatible17413_v18_state0', 'name': 'native_journal/values/5ebe0e2dd2546828cbd3153f80cfb37c6a01a26d70d79807476951f6a4adb8b6.json', 'bytes': 1029567, 'sha256': '60145f0765324536414940970b2752df50614b3598b1d6933600931c14b1b52d'}, {'key': 'p196_original_compatible17413_v18_compact0', 'name': 'native_journal/values/5f9e6e783b0426e569d34be5616cdef227b8e89d576511df65108886a7ae6778.json', 'bytes': 269111, 'sha256': '9989084e5ebe55052a302f36cd94528e3a1b7c2f1dc0b627125de896e27bfb9d'}, {'key': 'p196_original_compatible17413_v18_result0', 'name': 'native_journal/values/76009e8d8e67602e3954afdbf14f0c7893d3e03471434474f56d2a8f6dccfb9d.json', 'bytes': 44960, 'sha256': 'e59bcdf000ebdcd5452b17162b3e752106ce244b1e5e62f59c5298ce5a13223d'}, {'key': 'p196_native_v18_production_batch_receipt_14', 'name': 'native_journal/values/41f0f64c6fd6d8393f1c63ca607ffb54b947a2fc14d440114315aa6f70ba8ff4.json', 'bytes': 130662, 'sha256': 'a954d99a5ad17e11f5349de7a682d2f10337be846228f009b849f67fdd7bf9cb'}, {'key': 'p196_native_v18_production_batch_attempt_14', 'name': 'native_journal/values/88c5a00fe5ea6f1f7207c607e33c084664ccc1ac0e762250c3f213bff8a5d5a6.json', 'bytes': 8823, 'sha256': 'b51fcbb0dbcdf517929338b8bd6f7bb5effb37599386edd33150bc691c9f4f63'}, {'key': 'p196_original_compatible17413_v18_native_batch_intent_14', 'name': 'native_journal/values/00179a100687041a462a6d806b2a387411beea4c4a2384c3fd80a03094a53c37.json', 'bytes': 27920, 'sha256': '0509566abd8c01f9a62a063f8afc6152d4138ca6e6e0eed15909bf574464a021'}]
EXPECTED_CAPTURE_SHA = ORIGINAL_CAPTURE_SHA
EXPECTED_ZIP_SHA = "b1f3bcbeeffe2499a460ef53c70f30dc01ac661081776431af9040a15af2371a"
ARTIFACT_PUBLICATION_PROFILE = {'kind': 'ACTIONS_ARTIFACT_FIRST_LOCAL_GIT_BUNDLE_ONE_TEMP_REF', 'capture_snapshot_schema': 'p196-fresh15-local-artifact-capture-v2', 'result_blob_tree_commit_rest_posts': 0, 'capture_artifact_before_bundle': True, 'control_artifact_before_bundle': True, 'bundle_artifact_before_push': True, 'temporary_ref_prefix': 'refs/heads/p196-hosted-v18-artifact-result15-', 'ordinary_nonforce_push_attempts': 1, 'main_mutations': 0, 'automatic_push_retry': False, 'unknown_push_outcome_stops': True, 'original_artifact_endpoint_requests': 0, 'new_run_artifact_metadata_get_only': True, 'original_zip_members_reposted': False, 'controller_success_before_result_checkout': True, 'controller_dynamic_hold_blocks_all_result_network': True, 'controller_dynamic_stop_schema': 'p196-fresh15-controller-publication-stop-v1', 'dynamic_mutation_identity_evidence_preserved': True, 'local_artifact_preservation_unconditional': True}
PRIOR_NATIVE14_PUBLICATION_FAILURE = {'repository': 'taco-jpg/p196-algorithm', 'kind': 'git_blob', 'blob_sha': '3e50b9cc93375410985ca2137a3f92a52cbd2a4e', 'sha256': 'e0c77426fd14b5091e733257fe7dbc8bd33c7f334bfc2127a2bf7f54c58ef68f', 'bytes': 9682}
TREE_BATCH_ENTRIES = 128
TREE_REQUEST_BYTES = 128 * 1024
immutable_tree_attempts = {oid:"RETAINED_RETURNED_EXPECTED_ID" for oid in RETAINED_RETURNED_TREE_OIDS}
tree_publication_records = []
UNKNOWN_ORIGINAL_PATH = "native_journal/runs/v18_production_batch_10.progress/00000023.store.json"
UNKNOWN_ORIGINAL_SHA = "06b24060033d85703a0db9c92f8a94db082b74b456165d46863a168336291671"
MAX_COMPONENT = 8 * 1024 * 1024
CHUNK = 512 * 1024
MAX_CAPTURE_FILES = 8192
MAX_CAPTURE_BYTES = 768 * 1024 * 1024
MAX_SINGLE_FILE = 128 * 1024 * 1024
MIN_CAPTURE_BYTE_RESERVE = 128 * 1024 * 1024
MIN_CAPTURE_FILE_RESERVE = 1024
MAX_ADDITIONAL_BATCHES = 10
WORK_SECONDS = 3600
HARD_SECONDS = 4200
PHYSICAL_TIMEOUT = 900
MIN_BOUNDARY_RESERVE = 180
STARTED = time.monotonic()
NODE_VERSION = "v24.24.0"
BOOTSTRAP_SHA = "70f51283c76363c6fefc07f8106d5e88494e7b63ff72613604ab671b738a8163"
ADAPTER_SHA = "a327c388790d8dd07dd18001043b958b30ec58af15b76f0590b4e633abdf2030"
RETAINED_EXECUTOR_SHA = "aaeb7aba7696bf4b7a24ceea18ae4d34e3fa7eef7fe0591348d596fbd4f7bbea"
EXECUTOR_SHA = "f63561facbce23b998cd4fae90f6e03ecbfba79aa1d230f7921c9ddf8c8727e1"
RUNNER_BUDGET_PROFILE = {"schema":"p196-v18-runner-budget-guard-only-v1","stored_runner_sha256":"b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d","executed_runner_sha256":"801e5370afb1cabe0e2aab6439a08800e99da76c8019fad7e31b1b3a5595ea6a","replaced_token_from":"millis>55000","replaced_token_to":"millis>300000","original_maximum_milliseconds":55000,"maximum_milliseconds":300000,"maximum_decisions":10000,"stored_source_keys_unchanged":True,"computational_body_unchanged":True}
FACTORY_SHA = "3d697e2c7bf957cc02cd3fec68c6dbee78f65c18671bc7792aaca5a50e228e95"
RUNNER_SHA = "b3f5a37e07d59d4f03e3665b10457a51eb27b20862e51b9b20856f623646873d"
HELPER_SHA = "3809cb64e20e357e7dec12dd5fb8f19fac3bce29284752f3782570a830a946c4"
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
owned_control = False
original_index = {}
original_mutable_paths = set()
predecessor_index = {}
predecessor_overlay_restored = False
mutation_blocked = threading.Event()
mutation_failure_gate = threading.Lock()
mutation_failure_records = []
post_attempt_records = []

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
    target = CONTROL_ROOT / "component_cache" / (r["sha256"] + ".bin")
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

def note_mutation_failure(kind, detail):
    mutation_blocked.set()
    with mutation_failure_gate:
        record = {"schema":"p196-fresh11-unverified-mutation-stop-v1",
                  "status":"FURTHER_POST_FORBIDDEN_ORIGINAL_AND_NEW_EVIDENCE_RETAINED",
                  "kind":kind, "detail":detail, "automatic_retry":False,
                  "sequence":len(mutation_failure_records)+1}
        mutation_failure_records.append(record)
        if owned_control:
            save_new(CONTROL_ROOT/"mutation_failures"/("%04d.json" % record["sequence"]),canonical(record))

def observed_oid_values(value):
    """Retain only literal observed identities; never infer an unavailable OID."""
    found = set()
    if isinstance(value, str):
        if SHA40.fullmatch(value):
            found.add(value)
    elif isinstance(value, dict):
        for item in value.values():
            found.update(observed_oid_values(item))
    elif isinstance(value, list):
        for item in value:
            found.update(observed_oid_values(item))
    return found

def begin_post_evidence(endpoint, body):
    record = {"schema":"p196-fresh15-controller-post-evidence-v1",
              "sequence":len(post_attempt_records)+1,"endpoint":endpoint,
              "status":"DISPATCH_PENDING_OUTCOME_UNKNOWN_NEVER_RETRY",
              "request_sha256":sha(canonical(body)),
              "request_oid_references":sorted(observed_oid_values(body)),
              "response_oid_references":[],"parsed_response":None,
              "automatic_retry":False,"unobserved_oid_inferred":False}
    post_attempt_records.append(record)
    if owned_control:
        save_new(CONTROL_ROOT/"post_evidence"/("%04d.pending.json" % record["sequence"]),canonical(record))
    return record

def returned_post_evidence(record, result):
    record.update({"status":"RETURNED_PARSED_RESPONSE_NOT_INDEPENDENTLY_VERIFIED",
                   "response_oid_references":sorted(observed_oid_values(result)),
                   "parsed_response":result,"parsed_response_sha256":sha(canonical(result)),
                   "response_representation":"PARSED_JSON_NOT_HTTP_WIRE_BYTES"})
    if owned_control:
        save_new(CONTROL_ROOT/"post_evidence"/("%04d.returned.json" % record["sequence"]),canonical(record))

def failed_post_evidence(record, error):
    record.update({"status":"FAILED_OR_UNCONFIRMED_NEVER_RETRY",
                   "error_type":type(error).__name__,"error":str(error)})
    if owned_control:
        save_new(CONTROL_ROOT/"post_evidence"/("%04d.failed.json" % record["sequence"]),canonical(record))

def controller_publication_state(failure):
    """Local handoff of the job-wide stop; artifact preservation remains required."""
    records = json.loads(canonical(post_attempt_records))
    incomplete = [row for row in records if row.get("status") !=
                  "RETURNED_PARSED_RESPONSE_NOT_INDEPENDENTLY_VERIFIED"]
    held = bool(failure is not None or network_limit_failure.is_set() or
                mutation_blocked.is_set() or mutation_failure_records or
                immutable_blob_failures or incomplete)
    observed = sorted({oid for row in records for oid in row["response_oid_references"]})
    retained = {"post_attempt_records":records,
                "mutation_failure_records":mutation_failure_records,
                "immutable_blob_write_attempts":immutable_blob_write_attempts,
                "immutable_blob_failures":immutable_blob_failures,
                "immutable_tree_attempts":immutable_tree_attempts,
                "tree_publication_records":tree_publication_records}
    return {"schema":"p196-fresh15-controller-publication-stop-v1",
            "hold_active":held,"network_publication_allowed":not held,
            "controller_failure_present":failure is not None,
            "network_limit_stop":network_limit_failure.is_set(),
            "network_limit_evidence":dict(network_limit_evidence),
            "mutation_stop":mutation_blocked.is_set(),
            "observed_post_response_oids":observed,
            "dynamic_do_not_publish_oid_candidates":sorted(observed_oid_values(retained)) if held else [],
            "identity_qualification":"Conservative observed identity references only; raw records distinguish verified, returned and unknown outcomes. No unavailable identity is inferred.",
            "unobserved_oid_inferred":False,
            "artifact_preservation_required":True,
            **json.loads(canonical(retained))}


def create_blob(raw):
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    require(digest not in FORBIDDEN_ORIGINAL_BLOB_OIDS,
            "The unresolved original immutable blob is ZIP-backed and must never be reposted")
    require(digest not in FORBIDDEN_PRIOR_PREFLIGHT_BLOB_OIDS,
            "The separately retained failed preflight blob must never be posted")
    try:
        result = api("POST", "/git/blobs", {"encoding":"base64", "content":base64.b64encode(raw).decode("ascii")})
        require(result.get("sha") == digest, "Created exact immutable blob")
        back = api("GET", "/git/blobs/" + digest)
        require(back.get("encoding") == "base64" and base64.b64decode(back["content"]) == raw,
                "Exact external blob readback")
    except BaseException as error:
        note_mutation_failure("IMMUTABLE_BLOB_UNVERIFIED",
            {"blob_sha":digest,"sha256":sha(raw),"bytes":len(raw),
             "error_type":type(error).__name__,"error":str(error)})
        raise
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
    record = {"schema":"p196-hosted-v18-serial-event-v1", "sequence":len(stage_events)+1,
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
        require(not mutation_blocked.is_set(), "An unresolved mutation forbids all further POSTs in this job")
        with mutation_gate:
            require(not mutation_blocked.is_set(), "An unresolved mutation blocks queued POSTs")
            require(not network_limit_failure.is_set(), "Observed HTTP403/429 blocks queued mutations")
            if last_mutation_started is not None:
                delay = MUTATION_START_INTERVAL_SECONDS - (time.monotonic() - last_mutation_started)
                if delay > 0:
                    time.sleep(delay)
            require(not network_limit_failure.is_set() and
                    time.monotonic() - STARTED + reserve < HARD_SECONDS,
                    "Mutation still needs exact deadline and no observed access/rate failure")
            last_mutation_started = time.monotonic()
            post_evidence = begin_post_evidence(endpoint, body)
            try:
                result = reviewed_api(method, endpoint, body=body, allow404=allow404)
                returned_post_evidence(post_evidence, result)
                return result
            except BaseException as error:
                try:
                    failed_post_evidence(post_evidence, error)
                except BaseException as local_error:
                    post_evidence["local_record_error"] = type(local_error).__name__ + ": " + str(local_error)
                note_mutation_failure("POST_FAILED_OR_UNCONFIRMED",
                    {"method":method,"endpoint":endpoint,
                     "error_type":type(error).__name__,"error":str(error)})
                raise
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
                    "cache_path":file.relative_to(CONTROL_ROOT).as_posix()}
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

def completed_recovery_seed_scope(invocation, manifest):
    require(invocation.get("seed_kind") == "COMPLETED_FIRST_PHYSICAL9_RECOVERY" and
            invocation.get("first_completed_ordinal") == 9 and invocation.get("offset") == 0 and
            invocation.get("seed_serial_authority") is None,
            "Distinct completed recovery9 predecessor; never relabel the failed serial capture")
    require(manifest.get("schema") == "p196-hosted-v18-first-physical9-recovery-preservation-v1" and
            manifest.get("status") == "FIRST_PHYSICAL9_RECOVERY_COMPLETE_PENDING_ROOT_PROMOTION" and
            manifest.get("stage") == "final" and manifest.get("boundary") is None and
            manifest.get("failure") is None and manifest.get("github_run_attempt") == 1 and
            manifest.get("node_version") == NODE_VERSION and
            manifest.get("capture_restored") is True and manifest.get("current_ordinal") == 9 and
            manifest.get("run_commands_started") == manifest.get("run_commands_exited") == 1 and
            manifest.get("original_evidence_verified") is True and manifest.get("original_job_events") == 25 and
            manifest.get("original_job_physical_starts") == manifest.get("original_job_physical_exits") == 1 and
            manifest.get("original9_physical_starts") == 0 and
            manifest.get("remote_claim_attempted") is True and
            manifest.get("journal_checkpoint_rewritten") is False and
            manifest.get("existing_claims_recreated") is False and manifest.get("save_intent_repeated") is False and
            manifest.get("journal_values_filtered") is False and
            manifest.get("serial_successor_automatically_authorized") is False and
            manifest.get("controls_rerun") == manifest.get("raw_queries") == 0 and
            manifest.get("automatic_retry") is False and
            manifest.get("publication_or_checkpoint_promotion_performed") is False,
            "One complete actual first-physical9 recovery, with its failed predecessor retained")
    require(type(manifest.get("github_run_id")) is int and manifest["github_run_id"] > 0 and
            manifest["github_run_id"] not in (int(RUN_ID), 51770047004) and
            manifest.get("source_head") == "4c8f85f202bcaaab286a8c0d0c6fb39f0ae93c2c",
            "Exact independently reviewed recovery source and distinct completed hosted job")
    seed = manifest.get("invocation", {})
    pins = {
        "hosted_recovery.py":"41342f8d8e03d03a2574808b36f3be3e3b5244a7afcb12c3c78a174801d886ca",
        "serial_boundary.cjs":"8587dfc8f2e6a7078e56cc2b93fca6e56580060495db03dc74d224316488ae58",
        "v18_production_batch_once.cjs":RETAINED_EXECUTOR_SHA,
        "native_adapter_sequential_keys.cjs":ADAPTER_SHA}
    require(seed.get("schema") == "p196-hosted-v18-first-physical9-recovery-invocation-v1" and
            seed.get("status") == "FROZEN_REVIEWED_FOR_ONE_FIRST_PHYSICAL9_RECOVERY" and
            seed.get("ordinal") == 9 and seed.get("offset") == 0 and
            seed.get("first_completed_ordinal") == 8 and seed.get("maximum_additional_batches") == 1 and
            seed.get("budget") == {"milliseconds":55000, "max_decisions":10000} and
            "runner_budget_profile" not in seed and
            seed.get("authority") == invocation["authority"] and
            seed.get("recovery_authority") == invocation["seed_recovery_authority"] and
            seed.get("transport_source_hashes") == pins == invocation["seed_transport_source_hashes"] and
            seed.get("executor_sha256") == RETAINED_EXECUTOR_SHA and
            seed.get("helper_sha256") == pins["serial_boundary.cjs"] and
            seed.get("adapter_sha256") == ADAPTER_SHA and seed.get("runner_sha256") == RUNNER_SHA and
            seed.get("factory_sha256") == FACTORY_SHA and
            manifest.get("seed_capture") == seed.get("seed_capture") and
            manifest.get("root_metadata_handoff") == seed.get("root_metadata_handoff"),
            "Exact historical recovery invocation and original 55000ms computational source chain")
    require(seed["original_intent"]["sha256"] ==
            "02dabe7766c292b7ae4e96051623babf19177fcf19d251848eb3be1e968e14bc" and
            seed["seed_capture"]["sha256"] ==
            "b2e4eebb3c9f2ef92c1483271b1180c4cd0aeddbe8bcdf4bca1068c56998c14f" and
            seed["root_reconciliation"]["sha256"] ==
            "ee38c145543d71b5e20edcf1a574f4cb0d018348831f9284e1947547201e7f9f" and
            invocation["seed_recovery_authority"]["sha256"] ==
            "e8a3a0fec05a0add1507e03f48acc15a69c6e50466e1fcd0ebd2060724307933",
            "Original intent, failed capture, reconciliation and recovery authority remain exact")
    publications = manifest.get("prior_published_boundaries", [])
    require(isinstance(publications, list) and len(publications) == 1 and
            publications[0].get("status") == "COMPLETED_BOUNDARY_PENDING_ROOT_PROMOTION" and
            publications[0].get("ordinal") == 9 and
            publications[0].get("run_commands_started") == publications[0].get("run_commands_exited") == 1 and
            publications[0].get("automatic_retry") is False,
            "Only the actual completed recovery9 boundary was published")
    validate_reference(publications[0]["manifest"])
    validate_reference(publications[0]["collected_exit"])
    require(manifest.get("reused_external_claims") == seed.get("existing_claims") and
            isinstance(seed.get("existing_claims"), list) and len(seed["existing_claims"]) == 2 and
            manifest.get("remote_claims") == [manifest.get("recovery_reservation")] and
            isinstance(manifest.get("recovery_reservation"), dict) and
            manifest["recovery_reservation"].get("ordinal") == 9 and
            manifest["recovery_reservation"].get("kind") == "first_physical_recovery",
            "Two old external claims plus exactly one distinct recovery reservation")
    return 8, 1


def predecessor_seed_scope(invocation, manifest):
    if invocation.get("seed_kind") == "COMPLETED_FIRST_PHYSICAL9_RECOVERY":
        return completed_recovery_seed_scope(invocation, manifest)
    require(invocation.get("seed_kind") == "COMPLETED_SERIAL_CAPTURE" and
            invocation.get("seed_recovery_authority") is None,
            "Only an explicitly selected complete serial or completed recovery predecessor")
    return serial_seed_scope(invocation, manifest)


def verify_completed_recovery_seed_records(invocation, manifest):
    completed_recovery_seed_scope(invocation, manifest)
    seed, run_id = manifest["invocation"], manifest["github_run_id"]
    old = ROOT / "hosted_recovery" / str(run_id)
    require(file_sha(old / "INVOCATION.json") ==
            "47fb316b000709b3fdedb154eef0e8e7394d06556810991e8eca45e4572c3169" and
            json_data(old / "INVOCATION.json") == seed and
            file_sha(old / "RECOVERY_AUTHORITY.json") == invocation["seed_recovery_authority"]["sha256"],
            "Exact original recovery invocation and authority bytes")
    for name, pin in invocation["seed_transport_source_hashes"].items():
        require(file_sha(old / "sources" / name) == pin, "All four original recovery source files remain exact")
    require(not (old / "RECOVERY_FAILURE.json").exists() and
            not (old / "PRESERVATION_FAILURE.json").exists(), "No failed or incomplete recovery may seed continuation")
    failed_path = old / "SEED_FAILED_CAPTURE_MANIFEST.json"
    require(file_sha(failed_path) == seed["seed_capture"]["sha256"], "Original failed serial manifest remains exact")
    failed = json_data(failed_path)
    require(failed.get("status") == "STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY" and
            failed.get("github_run_id") == 51770047004 and failed.get("current_ordinal") == 9 and
            failed.get("run_commands_started") == failed.get("run_commands_exited") == 1 and
            failed.get("failure") is not None, "Failed predecessor is retained as failed")
    for entry in failed["complete_files"]:
        p = entry["path"]
        if p.startswith(("hosted/", "hosted_serial/", "native_journal/runs/", "native_journal/progress/")):
            file = relative_path(p)
            require(file.stat().st_size == entry["bytes"] and file_sha(file) == entry["sha256"],
                    "All immutable original exits, controls, claims, progress and failure evidence remain exact")
    stop = canonical_data(old / "RECOVERY_STOP.json")
    require(stop.get("schema") == "p196-hosted-v18-first-physical9-recovery-stop-v1" and
            stop.get("status") == "ORIGINAL_ORDINAL9_COMPLETED_STOP_FOR_ROOT_REVIEW" and
            stop.get("last_completed_ordinal") == 9 and
            stop.get("new_physical_starts") == stop.get("new_physical_exits") == 1 and
            stop.get("original_job_physical_starts") == stop.get("original_job_physical_exits") == 1 and
            stop.get("original_completed_ordinal") == 8 and
            stop.get("existing_external_claims_reused") == 2 and stop.get("new_recovery_reservations") == 1 and
            stop.get("native_first_claim9_created_by_original_executor") is True and
            stop.get("last_complete_capture") == manifest["prior_published_boundaries"][0] and
            stop.get("boundary_stop_reasons") == [] and
            stop.get("root_metadata_handoff") == seed["root_metadata_handoff"] and
            stop.get("journal_checkpoint_rewritten") is False and stop.get("completed_work_replayed") is False and
            stop.get("serial_successor_automatically_authorized") is False and stop.get("automatic_retry") is False,
            "Clean one-invocation recovery stop and a separately root-accepted new continuation")
    tag = "batch_000009_run"
    exit_record = canonical_data(old / (tag + ".exit.json"))
    stdout, stderr = old / (tag + ".stdout"), old / (tag + ".stderr")
    outcome_file = ROOT / "native_journal/runs/v18_production_batch_9.outcome.json"
    claim_file = ROOT / "native_journal/runs/v18_production_batch_9.claim.json"
    outcome, claim = json_data(outcome_file), canonical_data(claim_file)
    require(exit_record.get("schema") == "p196-hosted-v18-collected-child-exit-v1" and
            exit_record.get("status") == "PROCESS_EXIT_COLLECTED" and exit_record.get("name") == tag and
            exit_record.get("physical_run_command") is True and exit_record.get("exit_code") == 0 and
            exit_record.get("timed_out") is False and
            type(exit_record.get("process_id")) is int and exit_record["process_id"] > 0 and
            type(exit_record.get("session_id")) is int and exit_record["session_id"] > 0 and
            file_sha(stdout) == exit_record.get("stdout_sha256") == file_sha(outcome_file) and
            file_sha(stderr) == exit_record.get("stderr_sha256") and
            outcome.get("status") == "COMPLETED" and outcome.get("ordinal") == 9 and outcome.get("offset") == 0 and
            outcome.get("claim_sha256") == file_sha(claim_file),
            "Actual original9 wait-collected zero exit and complete native outcome")
    intent_file = old / "ORIGINAL_INTENT9.json"
    require(file_sha(intent_file) == seed["original_intent"]["sha256"] and
            claim.get("schema") == "p196-native-v18-production-claim-v1" and
            claim.get("status") == "CLAIMED_NEVER_AUTO_RETRY" and claim.get("ordinal") == 9 and
            claim.get("offset") == 0 and claim.get("executor_sha256") == RETAINED_EXECUTOR_SHA and
            claim.get("runner_sha256") == RUNNER_SHA and claim.get("factory_sha256") == FACTORY_SHA and
            claim.get("budget") == seed["budget"] and "runner_budget_profile" not in claim and
            claim.get("stored_intent_sha256") ==
            "299b45d319ad44f1ec99964d776337cd3adae5c27a94be706da1d0e00db55bc7" and
            claim.get("external_intent") == {k:seed["original_intent"][k]
                                           for k in ("repository", "commit", "path", "sha256")},
            "Native claim9 binds the original saved intent and unchanged 55000ms executor")
    reused = canonical_data(old / "REUSED_EXTERNAL_CLAIMS.json")
    require(reused.get("status") == "BOTH_ORIGINAL_CLAIMS_VERIFIED_READ_ONLY" and
            reused.get("claims") == seed["existing_claims"] == manifest["reused_external_claims"] and
            reused.get("original_claim_posts") == reused.get("original_intent_posts") ==
            reused.get("original9_physical_runs") == 0 and reused.get("automatic_retry") is False,
            "Original external claims were reused without a repeated intent or claim mutation")
    for item, kind in zip(seed["existing_claims"], ("frontier", "ordinal")):
        require(item.get("kind") == kind and item.get("ordinal") == 9 and
                item.get("sha256") == "97bcc0fe7e480ad6ca8d839927544cdc72b7e6454ed4b82434178d223c971b56" and
                file_sha(old / ("REUSED_%s_CLAIM_BODY.json" % kind.upper())) == item["sha256"],
                "Both exact original claim bodies remain bound")
        back = api("GET", "/git/ref/" + item["ref"][len("refs/"):])
        require(back.get("ref") == item["ref"] and back.get("object", {}).get("sha") == item["commit"],
                "Existing permanent predecessor claim remains exact; no mutation")
    reservation = canonical_data(old / "RECOVERY_RESERVATION.json")
    require(reservation == manifest["recovery_reservation"] and manifest["remote_claims"] == [reservation] and
            reservation["ref"] == "refs/heads/p196-hosted-v18-recovery-" + seed["authority"]["sha256"] +
            "-9-" + seed["original_intent"]["sha256"],
            "One exact deterministic recovery reservation remains distinct from both original claims")
    inspection_file = old / "batch_000009_inspect.stdout"
    inspection_exit = canonical_data(old / "batch_000009_inspect.exit.json")
    require(file_sha(inspection_file) ==
            "8da99b316e6722738198bcabb232c7aa773079968aa7cfd014d68fca2d51487b" and
            inspection_exit.get("status") == "PROCESS_EXIT_COLLECTED" and
            inspection_exit.get("physical_run_command") is False and inspection_exit.get("exit_code") == 0 and
            inspection_exit.get("timed_out") is False and
            inspection_exit.get("stdout_sha256") == file_sha(inspection_file),
            "Recovery's fresh data-only inspection retained the original saved input snapshot")
    record = {
        "schema":"p196-hosted-v18-first-physical-recovery-reservation-v1",
        "status":"RESERVED_ONCE_NEVER_AUTO_RETRY", "ordinal":9, "offset":0,
        "external_original_intent":seed["original_intent"],
        "existing_original_claims":manifest["reused_external_claims"],
        "seed_failed_capture":seed["seed_capture"], "root_reconciliation":seed["root_reconciliation"],
        "authority":seed["authority"], "recovery_authority":seed["recovery_authority"],
        "root_metadata_handoff":seed["root_metadata_handoff"],
        "budget":seed["budget"], "executor_sha256":RETAINED_EXECUTOR_SHA,
        "runner_sha256":RUNNER_SHA, "factory_sha256":FACTORY_SHA,
        "fresh_inspection_sha256":file_sha(inspection_file), "fresh_inspection_exit":inspection_exit,
        "github_run_id":run_id, "github_run_attempt":1, "source_head":manifest["source_head"],
        "node_version":NODE_VERSION, "original9_physical_starts":0,
        "existing_claims_recreated":False, "save_intent_repeated":False,
        "journal_filtered":False, "native_and_cloud_execution_forbidden":True, "automatic_retry":False}
    raw = canonical(record)
    require(reservation.get("sha256") == sha(raw), "Exact original recovery reservation body")
    reservation_file = component({"repository":REPO, "commit":reservation["commit"],
                                  "path":reservation["path"], "sha256":reservation["sha256"],
                                  "bytes":len(raw), "blob_sha":reservation["blob_sha"]})
    require(read_bounded(reservation_file) == raw, "Immutable reservation record readback")
    back = api("GET", "/git/ref/" + reservation["ref"][len("refs/"):])
    require(back.get("ref") == reservation["ref"] and back.get("object", {}).get("sha") == reservation["commit"],
            "Existing recovery reservation remains exact; never recreate it")
    events = []
    for index, file in enumerate(sorted((old / "events").glob("*.json")), 1):
        e = canonical_data(file)
        require(file.name == "%04d.json" % index and e.get("sequence") == index and
                e.get("schema") == "p196-hosted-v18-first-physical9-recovery-event-v1",
                "Every original recovery event is retained in contiguous order")
        events.append(e)
    starts = [e for e in events if e.get("status") == "CHILD_STARTING" and
              e.get("physical_run_command") is True]
    exits = [e for e in events if e.get("status") == "CHILD_EXIT_COLLECTED" and
             e.get("exit_record", {}).get("physical_run_command") is True]
    reservations = [e for e in events if e.get("status") == "RECOVERY_RESERVATION_BOUND_BEFORE_FIRST_PHYSICAL9"]
    require(len(starts) == len(exits) == len(reservations) == 1 and
            starts[0].get("name") == tag and exits[0].get("exit_record") == exit_record and
            reservations[0].get("reservation") == reservation and
            reservations[0]["sequence"] < starts[0]["sequence"] < exits[0]["sequence"] and
            events[-1].get("status") == "FIRST_PHYSICAL9_RECOVERY_STOPPED_AT_COMPLETE_BOUNDARY" and
            events[-1].get("ordinal") == 9 and events[-1].get("stop_reasons") == [] and
            exits[0]["sequence"] < events[-1]["sequence"],
            "Exactly one reserved physical9 start and authentic collected exit precede the clean stop")
    boundary = canonical_data(old / "boundary_000009.stdout")
    require(boundary.get("schema") == "p196-hosted-v18-serial-boundary-inspection-v1" and
            boundary.get("status") == "COMPLETED_PREDECESSOR_DATA_BOUND" and
            boundary.get("ordinal") == 9 and boundary.get("offset") == 0 and
            boundary.get("stop_reasons") == [] and
            boundary.get("source_evaluations") == boundary.get("models_created") ==
            boundary.get("store_writes") == 0,
            "Exact original complete recovered frontier is eligible for separately authorized continuation")
    return boundary


def capture_capacity_before_intent():
    count, total = 0, 0
    for file in ROOT.rglob("*"):
        relative = file.relative_to(ROOT)
        require(not file.is_symlink(), "No symlink in the preserved journal")
        if file.is_file():
            size = file.stat().st_size
            require(0 <= size <= MAX_SINGLE_FILE, "Current complete file remains within capture bounds")
            count += 1
            total += size
    return {"files":count, "bytes":total,
            "reserved_additional_files":MIN_CAPTURE_FILE_RESERVE,
            "reserved_additional_bytes":MIN_CAPTURE_BYTE_RESERVE,
            "fits":count + MIN_CAPTURE_FILE_RESERVE <= MAX_CAPTURE_FILES and
                   total + MIN_CAPTURE_BYTE_RESERVE <= MAX_CAPTURE_BYTES}


def serial_seed_scope(invocation, manifest):
    n = invocation["first_completed_ordinal"]
    count = manifest.get("run_commands_started")
    require(manifest.get("schema") == "p196-hosted-v18-serial-result-preservation-v1" and
            manifest.get("status") == "BOUNDED_SERIAL_STOPPED_COMPLETE_BOUNDARIES" and
            manifest.get("stage") == "final" and manifest.get("boundary") is None and
            manifest.get("failure") is None and manifest.get("github_run_attempt") == 1 and
            manifest.get("capture_restored") is True and
            manifest.get("journal_checkpoint_rewritten") is False and
            manifest.get("controls_rerun") == manifest.get("raw_queries") == 0 and
            manifest.get("automatic_retry") is False and
            manifest.get("publication_or_checkpoint_promotion_performed") is False and
            type(count) is int and 1 <= count <= MAX_ADDITIONAL_BATCHES and
            manifest.get("run_commands_exited") == count and
            manifest.get("remote_claim_attempted") is True and manifest.get("current_ordinal") == n,
            "Only a complete final serial capture with every physical exit collected")
    require(type(manifest.get("github_run_id")) is int and manifest["github_run_id"] > 0 and
            manifest["github_run_id"] != int(RUN_ID) and
            SHA40.fullmatch(manifest.get("source_head", "")), "Distinct authentic predecessor job")
    seed_invocation = manifest.get("invocation", {})
    base = seed_invocation.get("first_completed_ordinal")
    limit = seed_invocation.get("maximum_additional_batches")
    require(seed_invocation.get("schema") in ("p196-hosted-v18-serial-invocation-v1",
                                             "p196-hosted-v18-serial-invocation-v2",
                                             "p196-hosted-v18-serial-invocation-v3") and
            seed_invocation.get("status") == "FROZEN_REVIEWED_FOR_ONE_SERIAL_JOB" and
            type(base) is int and base >= 1 and type(limit) is int and
            1 <= count <= limit <= MAX_ADDITIONAL_BATCHES and n == base + count and
            seed_invocation.get("offset") == invocation["offset"] and
            seed_invocation.get("first_native_intent") == invocation["first_native_intent"] and
            seed_invocation.get("authority") == invocation["authority"] and
            seed_invocation.get("serial_authority") == invocation["seed_serial_authority"] and
            seed_invocation.get("transport_source_hashes") == invocation["seed_transport_source_hashes"] and
            seed_invocation.get("executor_sha256") in (RETAINED_EXECUTOR_SHA, EXECUTOR_SHA) and
            seed_invocation.get("adapter_sha256") == ADAPTER_SHA and
            seed_invocation.get("runner_sha256") == RUNNER_SHA and
            seed_invocation.get("factory_sha256") == FACTORY_SHA,
            "Exact root-accepted serial predecessor scope and unchanged computational sources")
    if seed_invocation["executor_sha256"] == RETAINED_EXECUTOR_SHA:
        require("runner_budget_profile" not in seed_invocation and
                1 <= seed_invocation["budget"]["milliseconds"] <= 55000,
                "Exact original 55000ms executor seed remains historical")
    else:
        require(seed_invocation.get("runner_budget_profile") == RUNNER_BUDGET_PROFILE and
                1 <= seed_invocation["budget"]["milliseconds"] <= 300000,
                "Exact same guard-only budget successor seed")
    pins = invocation["seed_transport_source_hashes"]
    require(isinstance(pins, dict) and set(pins) == {
        "hosted_serial.py", "serial_boundary.cjs", "v18_production_batch_once.cjs",
        "native_adapter_sequential_keys.cjs"} and all(SHA64.fullmatch(pin) for pin in pins.values()) and
        pins["v18_production_batch_once.cjs"] == seed_invocation["executor_sha256"] and
        pins["native_adapter_sequential_keys.cjs"] == ADAPTER_SHA,
        "Complete reviewed predecessor source identities")
    publications = manifest.get("prior_published_boundaries", [])
    require(isinstance(publications, list) and len(publications) == count + 1,
            "Every original completed boundary publication retained")
    for index, publication in enumerate(publications):
        require(publication.get("status") == "COMPLETED_BOUNDARY_PENDING_ROOT_PROMOTION" and
                publication.get("ordinal") == base + index and
                publication.get("run_commands_started") == index and
                publication.get("run_commands_exited") == index and
                publication.get("automatic_retry") is False,
                "Contiguous actually completed predecessor publications")
        validate_reference(publication["manifest"])
        validate_reference(publication["collected_exit"])
    claims = manifest.get("remote_claims", [])
    require(isinstance(claims, list) and len(claims) == 2 * count,
            "Both permanent external claims retained for every completed predecessor batch")
    for index, claim in enumerate(claims):
        require(claim.get("ordinal") == base + 1 + index // 2 and
                claim.get("kind") == ("frontier" if index % 2 == 0 else "ordinal") and
                SHA40.fullmatch(claim.get("commit", "")) and
                SHA40.fullmatch(claim.get("blob_sha", "")) and SHA64.fullmatch(claim.get("sha256", "")),
                "Exact paired claim identity and global ordinal")
    return base, count


def verify_serial_seed_records(invocation, manifest):
    base, count = serial_seed_scope(invocation, manifest)
    n, run_id = invocation["first_completed_ordinal"], manifest["github_run_id"]
    old = ROOT / "hosted_serial" / str(run_id)
    require(json_data(old / "INVOCATION.json") == manifest["invocation"],
            "Original job invocation remains exact")
    require(file_sha(old / "SERIAL_AUTHORITY.json") == invocation["seed_serial_authority"]["sha256"],
            "Exact original serial authority retained")
    for name, pin in invocation["seed_transport_source_hashes"].items():
        require(file_sha(old / "sources" / name) == pin, "Exact restored predecessor transport source")
    stop = canonical_data(old / "SERIAL_STOP.json")
    require(stop.get("schema") == "p196-hosted-v18-serial-stop-v1" and
            stop.get("status") == "BOUNDED_COMPLETE_BOUNDARY_STOP" and
            stop.get("reason") in ("ADDITIONAL_BATCH_LIMIT_REACHED",
                                  "BOUNDED_JOB_WINDOW_REACHED_BEFORE_NEXT_INTENT",
                                  "CAPTURE_RESERVE_REACHED_BEFORE_NEXT_INTENT") and
            stop.get("last_completed_ordinal") == n and stop.get("additional_batches_completed") == count and
            stop.get("run_commands_started") == stop.get("run_commands_exited") == count and
            stop.get("last_complete_capture") == manifest["prior_published_boundaries"][-1] and
            stop.get("root_metadata_handoff") == manifest["invocation"]["root_metadata_handoff"] and
            stop.get("journal_checkpoint_rewritten") is False and stop.get("automatic_retry") is False,
            "Authentic clean final stop; partial, candidate, exhausted or unchanged boundaries cannot resume")
    for ordinal in range(base + 1, n + 1):
        tag = "batch_%06d_run" % ordinal
        exit_record = canonical_data(old / (tag + ".exit.json"))
        stdout, stderr = old / (tag + ".stdout"), old / (tag + ".stderr")
        outcome_file = ROOT / "native_journal" / "runs" / ("v18_production_batch_%d.outcome.json" % ordinal)
        claim_file = ROOT / "native_journal" / "runs" / ("v18_production_batch_%d.claim.json" % ordinal)
        outcome = json_data(outcome_file)
        require(exit_record.get("schema") == "p196-hosted-v18-collected-child-exit-v1" and
                exit_record.get("status") == "PROCESS_EXIT_COLLECTED" and exit_record.get("name") == tag and
                exit_record.get("physical_run_command") is True and exit_record.get("exit_code") == 0 and
                exit_record.get("timed_out") is False and
                type(exit_record.get("process_id")) is int and exit_record["process_id"] > 0 and
                type(exit_record.get("session_id")) is int and exit_record["session_id"] > 0 and
                file_sha(stdout) == exit_record.get("stdout_sha256") == file_sha(outcome_file) and
                file_sha(stderr) == exit_record.get("stderr_sha256") and
                outcome.get("status") == "COMPLETED" and outcome.get("ordinal") == ordinal and
                outcome.get("offset") == invocation["offset"] and
                outcome.get("claim_sha256") == file_sha(claim_file),
                "Every predecessor physical process has its authentic zero exit and exact completed outcome")
        for index, label in enumerate(("FRONTIER", "ORDINAL")):
            claim = canonical_data(old / ("batch_%06d_REMOTE_%s_CLAIM.json" % (ordinal, label)))
            require(claim == manifest["remote_claims"][2 * (ordinal - base - 1) + index],
                    "Original paired external claim record remains exact")
    boundary = canonical_data(old / ("boundary_%06d.stdout" % n))
    require(boundary.get("schema") == "p196-hosted-v18-serial-boundary-inspection-v1" and
            boundary.get("status") == "COMPLETED_PREDECESSOR_DATA_BOUND" and
            boundary.get("ordinal") == n and boundary.get("offset") == invocation["offset"] and
            boundary.get("stop_reasons") == [] and
            boundary.get("source_evaluations") == boundary.get("models_created") == boundary.get("store_writes") == 0,
            "Exact original completed frontier is eligible for a new bounded job")
    return boundary


def restore_capture(invocation, manifest):
    global capture_restored
    predecessor_seed_scope(invocation, manifest)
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
            file_sha(ROOT / "v18_production_batch_once.cjs") == RETAINED_EXECUTOR_SHA,
            "Original bootstrap, adapter and historical executor remain byte-exact")
    capture_restored = True
    save_new(H / "RESTORE_RECEIPT.json", canonical({
        "schema":"p196-hosted-v18-exact-capture-restore-v1", "status":"EXACT_CAPTURE_RESTORED_DATA_ONLY",
        "seed_capture":invocation["seed_capture"], "files":receipt,
        "total_bytes":total, "models_created":0, "stored_source_evaluations":0,
        "controls_repeated":0, "original_native_directory_capture_claimed":False,
        "journal_checkpoint_rewritten":False}))
    event("EXACT_ORIGINAL_CAPTURE_RESTORED_NO_NEW_RUNNER", files=len(receipt), bytes=total)

def create_capture_tree(entries, prefix, stage):
    """Create a distinct isolated evidence tree using bounded immediate-child updates."""
    require(entries and len(entries) <= 32768 and
            prefix.startswith("research/checkpoints/13b-hosted-v18-production/actual/") and
            prefix.endswith("/") and re.fullmatch(r"[A-Za-z0-9_]+",stage),
            "Bounded capture-only tree scope")
    root, seen = {}, set()
    for entry in entries:
        path = entry.get("path")
        require(isinstance(path,str) and path.startswith(prefix) and path not in seen and
                entry.get("mode") == "100644" and entry.get("type") == "blob" and
                SHA40.fullmatch(entry.get("sha","")), "Unique fully verified capture blob entry")
        parts = path.split("/")
        require(1 <= len(parts) <= 128 and
                all(part not in ("",".","..") and "\0" not in part and "\\" not in part and
                    len(part.encode("utf-8")) <= 255 for part in parts),
                "Safe bounded Git path components")
        node = root
        for part in parts[:-1]:
            existing = node.setdefault(part,{})
            require(isinstance(existing,dict), "No file/directory collision in capture tree")
            node = existing
        require(parts[-1] not in node, "No duplicate or directory/file collision")
        node[parts[-1]] = ("100644","blob",entry["sha"])
        seen.add(path)

    def tree_identity(rows):
        ordered = sorted(rows,key=lambda row:(row["path"]+("/" if row["type"]=="tree" else "")).encode("utf-8"))
        raw = b"".join((("40000" if row["type"]=="tree" else "100644")+" "+row["path"]).encode("utf-8")+
                       b"\0"+bytes.fromhex(row["sha"]) for row in ordered)
        return hashlib.sha1(b"tree "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()

    def checked_tree(value, expected_oid, expected_rows):
        require(isinstance(value,dict) and value.get("sha") == expected_oid and
                value.get("truncated") is False and isinstance(value.get("tree"),list),
                "Exact complete immediate Git tree readback")
        observed = [{key:row.get(key) for key in ("path","mode","type","sha")} for row in value["tree"]]
        require(len(observed) == len(expected_rows) and
                sorted(observed,key=lambda row:row["path"]) == sorted(expected_rows,key=lambda row:row["path"]),
                "Every immediate tree entry equals its independently constructed identity")

    def read_returned_tree(expected_oid, expected_rows):
        require(SHA40.fullmatch(expected_oid) and
                immutable_tree_attempts.get(expected_oid) in
                ("RETAINED_RETURNED_EXPECTED_ID","RETURNED_EXPECTED_ID_DURABLE","VERIFIED"),
                "Readiness GETs require a retained or durably saved expected POST identity")
        for attempt in range(12):
            value = api("GET","/git/trees/"+expected_oid,allow404=True)
            if value is not None:
                checked_tree(value,expected_oid,expected_rows)
                return value
            if attempt == 11:
                raise RuntimeError("Returned exact tree remained404 after twelve GET-only readiness attempts; no POST retry")
            print(json.dumps({"status":"RETURNED_TREE_GET404_READINESS_RETRY",
                              "expected_tree_sha1":expected_oid,
                              "failed_attempt":attempt+1,"maximum_attempts":12,
                              "next_delay_seconds":min(2**attempt,8)},separators=(",",":")),flush=True)
            time.sleep(min(2**attempt,8))
        raise RuntimeError("Unreachable bounded tree-readiness state")

    def emit(node, directory):
        rows = []
        for name,value in sorted(node.items()):
            if isinstance(value,dict):
                child_oid = emit(value,directory+[name])
                rows.append({"path":name,"mode":"040000","type":"tree","sha":child_oid})
            else:
                rows.append({"path":name,"mode":value[0],"type":value[1],"sha":value[2]})
        require(rows, "Capture tree contains no invented empty directory")
        complete, previous = [], None
        for start in range(0,len(rows),TREE_BATCH_ENTRIES):
            page = rows[start:start+TREE_BATCH_ENTRIES]
            complete.extend(page)
            expected_oid = tree_identity(complete)
            body = {"tree":page}
            if previous is not None:
                body["base_tree"] = previous
            require(len(page) <= TREE_BATCH_ENTRIES and len(canonical(body)) <= TREE_REQUEST_BYTES,
                    "At most128 immediate entries and128KiB per tree mutation")
            sequence = len(tree_publication_records)+1
            request_record = {
                "schema":"p196-fresh13-bounded-tree-request-v1","stage":stage,"sequence":sequence,
                "directory":"/".join(directory),"expected_tree_sha1":expected_oid,
                "complete_immediate_entries":len(complete),"request":body,
                "request_sha256":sha(canonical(body)),"automatic_post_retry":False}
            save_new(CONTROL_ROOT/"tree_publication"/stage/("%05d.request.json"%sequence),
                     canonical(request_record))
            posted = False
            post_response_receipt = None
            post_response_record = None
            try:
                if expected_oid in immutable_tree_attempts:
                    existing = read_returned_tree(expected_oid,complete)
                else:
                    existing = api("GET","/git/trees/"+expected_oid,allow404=True)
                if existing is None:
                    require(expected_oid not in RETAINED_RETURNED_TREE_OIDS and
                            expected_oid not in immutable_tree_attempts,
                            "A retained or unconfirmed tree mutation is never repeated")
                    immutable_tree_attempts[expected_oid] = "ATTEMPTED_ONCE"
                    posted = True
                    result = api("POST","/git/trees",body)
                    post_response_record = {
                        "schema":"p196-fresh13-tree-post-response-v1","stage":stage,"sequence":sequence,
                        "expected_tree_sha1":expected_oid,
                        "returned_tree_sha1":result.get("sha") if isinstance(result,dict) else None,
                        "request_sha256":request_record["request_sha256"],
                        "response_representation":"CANONICAL_PARSED_JSON_NOT_HTTP_WIRE_BYTES",
                        "parsed_response_sha256":sha(canonical(result)),
                        "parsed_response":result,"automatic_post_retry":False}
                    response_raw = canonical(post_response_record)
                    response_file = CONTROL_ROOT/"tree_publication"/stage/("%05d.post_response.json"%sequence)
                    save_new(response_file,response_raw)
                    post_response_receipt = {
                        "root":"CONTROL_ROOT","path":response_file.relative_to(CONTROL_ROOT).as_posix(),
                        "sha256":sha(response_raw),"bytes":len(response_raw)}
                    require(isinstance(result,dict) and result.get("sha") == expected_oid,
                            "Created tree equals the independently computed Git identity")
                    immutable_tree_attempts[expected_oid] = "RETURNED_EXPECTED_ID_DURABLE"
                    existing = read_returned_tree(expected_oid,complete)
                    immutable_tree_attempts[expected_oid] = "VERIFIED"
                else:
                    checked_tree(existing,expected_oid,complete)
            except BaseException as error:
                failure_record = {**request_record,"status":"FAILED_OR_UNKNOWN_NO_POST_RETRY",
                                  "posted_once":posted,"post_response_receipt":post_response_receipt,
                                  "returned_post_response":post_response_record,
                                  "error_type":type(error).__name__,"error":str(error)}
                save_new(CONTROL_ROOT/"tree_publication"/stage/("%05d.failure.json"%sequence),
                         canonical(failure_record))
                tree_publication_records.append(failure_record)
                if (posted or expected_oid in immutable_tree_attempts) and not mutation_blocked.is_set():
                    note_mutation_failure("TREE_POST_UNVERIFIED" if posted else "RETAINED_RETURNED_TREE_UNVERIFIED",
                        {"tree_sha":expected_oid,"request_sha256":request_record["request_sha256"],
                         "post_response_receipt":post_response_receipt,
                         "error_type":type(error).__name__,"error":str(error)})
                raise
            record = {"schema":"p196-fresh13-bounded-tree-result-v1","stage":stage,"sequence":sequence,
                      "directory":"/".join(directory),"tree_sha1":expected_oid,
                      "complete_immediate_entries":len(complete),"posted_once":posted,
                      "existing_exact_tree_reused":not posted,
                      "retained_original_returned_tree":expected_oid in RETAINED_RETURNED_TREE_OIDS,
                      "post_response_receipt":post_response_receipt,
                      "request_sha256":request_record["request_sha256"],
                      "automatic_post_retry":False,"status":"EXACT_TREE_READBACK"}
            save_new(CONTROL_ROOT/"tree_publication"/stage/("%05d.result.json"%sequence),canonical(record))
            tree_publication_records.append(record)
            previous = expected_oid
        return previous
    return emit(root,[])


def publish_capture(stage,invocation,failure,boundary=None):
    """Fsync a local snapshot; ordinary Actions artifacts precede all result publication."""
    require(capture_restored and len(original_index)==5112 and stage in ("boundary_000015","final"),
            "Only one fresh15 boundary or final evidence snapshot")
    require(isinstance(invocation,dict) and RUN_ID.isdigit(),"Exact source invocation and run")
    files=[]
    changed=[]
    added=[]
    for file in sorted(ROOT.rglob("*")):
        require(not file.is_symlink(),"No symlink in preserved original or new files")
        if not file.is_file():
            continue
        name=file.relative_to(ROOT).as_posix()
        size,digest=file.stat().st_size,file_sha(file)
        require(0<=size<=MAX_SINGLE_FILE,"Unchanged single-file limit")
        row={"path":name,"bytes":size,"sha256":digest}
        prior=original_index.get(name)
        if prior==row:
            row["storage"]="ORIGINAL14_ZIP_MEMBER"
        else:
            if prior is not None:
                require(name in original_mutable_paths,"Only four original active value files may change")
                changed.append(name)
            else:
                added.append(name)
            row["storage"]="NEW_OR_CHANGED_LOCAL_FILE"
        files.append(row)
    names={row["path"] for row in files}
    require(set(original_index)<=names and len(names)==len(files),"Every original path retained exactly once")
    total=sum(row["bytes"] for row in files)
    require(len(files)<=MAX_CAPTURE_FILES and total<=MAX_CAPTURE_BYTES,"Unchanged complete capture bounds")
    by_name={row["path"]:row for row in files}
    for name,expected in FORBIDDEN_ORIGINAL_MEMBERS.items():
        row=by_name[name]
        require(row["storage"]=="ORIGINAL14_ZIP_MEMBER" and row["bytes"]==expected["bytes"] and
                row["sha256"]==expected["sha256"],"Every original forbidden member remains ZIP-backed")
    snapshot={"schema":"p196-fresh15-local-artifact-capture-v2",
              "status":"EXACT_LOCAL_SNAPSHOT_PENDING_ACTIONS_ARTIFACT","stage":stage,
              "github_run_id":int(RUN_ID),"source_head":os.environ["GITHUB_SHA"],
              "invocation_sha256":file_sha(H/"INVOCATION.json"),
              "original14_capture":invocation["seed_capture"],
              "original14_acceptance":invocation["seed_capture_root_acceptance"],
              "original14_collector_packet":invocation["original14_collector_packet"],
              "original14_member_index":invocation["original_member_index"],
              "original_zip_sha256":EXPECTED_ZIP_SHA,"original_files":5112,
              "original_expanded_bytes":630327667,"files":files,
              "file_count":len(files),"total_bytes":total,"changed_original_paths":changed,"new_paths":added,
              "current_ordinal":current_ordinal,"boundary":boundary,"failure":failure,
              "publication_network_state":controller_publication_state(failure),
              "run_commands_started":run_commands_started,"run_commands_exited":run_commands_exited,
              "remote_claims":remote_claims,"original14_replayed":False,
              "result_tree_or_blob_posts":0,"result_commit_or_ref_mutations":0,
              "legacy_successful_capture_metadata_manufactured":False,
              "forbidden_original_blob_oids":sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS),
              "forbidden_original_tree_oids":sorted(RETAINED_RETURNED_TREE_OIDS),
              "external_unknown_tree_lineage":EXTERNAL_UNKNOWN_TREE_LINEAGE}
    raw=canonical(snapshot)
    target=CONTROL_ROOT/("CAPTURE_FINAL.json" if stage=="final" else "CAPTURE_BOUNDARY_000015.json")
    save_new(target,raw)
    return {"stage":stage,"ordinal":current_ordinal,"local_snapshot":str(target),
            "sha256":sha(raw),"bytes":len(raw),"commit":None,
            "status":"LOCAL_ONLY_REQUIRE_ACTIONS_ARTIFACT_BEFORE_RESULT_BUNDLE",
            "result_remote_mutations":0,"automatic_retry":False}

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

def claim_frontier(invocation, native_intent, intent_reference, ordinal):
    global remote_claim_attempted
    full = native_intent["input_bindings"]["full"]["json_sha256"]
    require(SHA64.fullmatch(full), "Exact completed physical frontier")
    record = {"schema":"p196-hosted-v18-permanent-invocation-claim-v1", "status":"CLAIMED_NEVER_AUTO_RETRY",
              "offset":invocation["offset"], "ordinal":ordinal, "physical_full_sha256":full,
              "runner_sha256":RUNNER_SHA, "runner_budget_profile":RUNNER_BUDGET_PROFILE,
              "factory_sha256":FACTORY_SHA, "executor_sha256":EXECUTOR_SHA,
              "external_intent":intent_reference, "authority":invocation["authority"],
              "serial_authority":invocation["serial_authority"], "seed_capture":invocation["seed_capture"],
              "github_run_id":int(RUN_ID), "github_run_attempt":1,
              "source_head":os.environ["GITHUB_SHA"], "node_version":NODE_VERSION,
              "native_last_metadata_save_outcome":"UNKNOWN_PRESERVED",
              "native_and_cloud_execution_forbidden":True, "automatic_retry":False}
    frontier = "refs/heads/p196-hosted-v18-frontier-%s-%s" % (invocation["offset"], full)
    ordinal_ref = "refs/heads/p196-hosted-v18-ordinal-%s-%s" % (invocation["authority"]["sha256"], ordinal)
    remote_claim_attempted = True
    event("REMOTE_CLAIM_SEQUENCE_STARTING_NO_RUNNER", ordinal=ordinal, frontier=frontier, ordinal_ref=ordinal_ref)
    per_batch = []
    for label, ref in (("frontier", frontier), ("ordinal", ordinal_ref)):
        file_path = "research/checkpoints/13b-hosted-v18-production/claims/" + label + "-" + full + "-" + str(ordinal) + ".json"
        receipt = create_ref_record(ref, file_path, record, latest_boundary["manifest"]["commit"])
        bound = {"ordinal":ordinal, "kind":label, **receipt}
        per_batch.append(bound)
        remote_claims.append(bound)
        save_new(H / ("batch_%06d_REMOTE_%s_CLAIM.json" % (ordinal, label.upper())), canonical(bound))
    require(len(per_batch) == 2, "Both permanent external claims before unchanged executor run")
    event("REMOTE_CLAIMS_BOUND_NO_RUNNER_YET", ordinal=ordinal, claims=per_batch)
    return per_batch

def external_intent(invocation, ordinal, intent_file):
    raw = read_bounded(intent_file)
    intent = canonical_data(intent_file)
    require(intent.get("ordinal") == ordinal and intent.get("offset") == invocation["offset"], "Exact next intent scope")
    ref = "refs/heads/p196-hosted-v18-serial-intent-" + RUN_ID + "-" + str(ordinal)
    file_path = "research/checkpoints/13b-hosted-v18-production/serial-intents/run" + RUN_ID + "/ordinal" + str(ordinal) + ".json"
    receipt = create_ref_record(ref, file_path, intent, latest_boundary["manifest"]["commit"])
    require(receipt["sha256"] == sha(raw), "Externally saved canonical bare intent")
    reference = reference_from(receipt, raw)
    save_new(H / ("batch_%06d_EXTERNAL_INTENT.json" % ordinal), canonical(reference))
    return intent, reference

def run_original14_restorer(invocation, plan_file):
    """One data-only restore child before any new native intent or model."""
    require(not ROOT.exists() and not ROOT.is_symlink() and
            not RESTORE_TRANSPORT.exists() and not RESTORE_TRANSPORT.is_symlink(),
            "No surviving original capture or restore workspace may be replaced")
    timeout = 900
    require(time.monotonic() - STARTED + timeout + MIN_BOUNDARY_RESERVE < WORK_SECONDS,
            "Restoration and original preservation need a bounded work window")
    out_file, err_file = CONTROL_ROOT / "RESTORE_CALL.stdout", CONTROL_ROOT / "RESTORE_CALL.stderr"
    argv = [sys.executable, "-B", str(SOURCE_DIR / "restore_original14.py"),
            str(plan_file), invocation["restore_plan_sha256"]]
    environment = {key:os.environ[key] for key in (
        "PATH", "HOME", "LANG", "LC_ALL", "TZ", "GITHUB_TOKEN", "GITHUB_REPOSITORY",
        "GITHUB_EVENT_NAME", "GITHUB_RUN_ATTEMPT", "GITHUB_RUN_ID", "GITHUB_REF",
        "GITHUB_SHA", "GITHUB_EVENT_PATH") if key in os.environ}
    timed_out = False
    with open(out_file, "xb", buffering=0) as out, open(err_file, "xb", buffering=0) as err:
        process = subprocess.Popen(argv, cwd=SOURCE_DIR, stdout=out, stderr=err,
                                   env=environment, start_new_session=True)
        session_id = os.getsid(process.pid)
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
    record = {"schema":"p196-original14-data-restore-collected-exit-v2",
              "status":"PROCESS_EXIT_COLLECTED", "physical_run_command":False,
              "process_id":process.pid, "session_id":session_id,
              "exit_code":code, "timed_out":timed_out,
              "stdout_sha256":file_sha(out_file), "stderr_sha256":file_sha(err_file),
              "restorer_sha256":RESTORER_SHA, "restore_plan_sha256":invocation["restore_plan_sha256"],
              "models":0, "controls":0, "production":0, "automatic_retry":False}
    save_new(CONTROL_ROOT / "RESTORE_CALL.exit.json", canonical(record))
    require(code == 0 and not timed_out, "Data-only restore child failed; no automatic restore or production retry")
    receipt_file = RESTORE_TRANSPORT / "RESTORE_RECEIPT.json"
    receipt = canonical_data(receipt_file)
    require(read_bounded(out_file) == read_bounded(receipt_file),
            "Collected data-only stdout is the exact original restore receipt")
    require(receipt.get("schema") == "p196-original14-zip-backed-data-restore-receipt-v2" and
            receipt.get("status") == "COMPLETE_EXACT_ORIGINAL_CAPTURE_RESTORED_DATA_ONLY" and
            receipt.get("plan_sha256") == invocation["restore_plan_sha256"] and
            receipt.get("capture") == invocation["seed_capture"] and
            receipt.get("root_acceptance") == invocation["seed_capture_root_acceptance"] and
            receipt.get("root_metadata_handoff") == invocation["restoration_metadata_handoff"] and
            receipt.get("restored_files") == 5112 and receipt.get("restored_bytes") == 630327667 and
            receipt.get("last_completed_ordinal") == 14 and receipt.get("next_global_ordinal") == 15 and
            receipt.get("all_original_paths_restored") is True and
            receipt.get("original_files_filtered") is False and
            receipt.get("transport_cache_inside_capture") is False and
            receipt.get("normal_runtime_capture_schema_claimed") is False and
            receipt.get("ordinal14_replayed") is False and receipt.get("ordinal15_authorized") is False and
            all(receipt.get(key) == 0 for key in ("post_requests","artifact_endpoint_requests",
                "original_artifact_transfers","source_evaluations","compilers","models","controls","queries","production")),
            "Exact reviewed data-only restoration completed before new execution authority")
    require(receipt.get("progress_sha256") == file_sha(RESTORE_TRANSPORT / "RESTORE_PROGRESS.jsonl"),
            "Complete original data-restoration progress remains bound")
    return receipt

def accepted14_records(acceptance):
    """Bind final acceptance without changing either historical embedded record."""
    require(acceptance.get("schema") == "p196-native-v18-original14-accepted-outcome-v1" and
            acceptance.get("status") == "ACCEPTED_ORIGINAL14_CONTINUATION_DATA" and
            acceptance.get("ordinal") == acceptance.get("last_accepted_native_ordinal") == 14 and
            acceptance.get("next_fresh_native_ordinal") == 15 and
            acceptance.get("actual_run") == 51841389127 and
            acceptance.get("actual_source") == "1b88e38adb49bb1de430aab127feebfff7b0fd6e" and
            acceptance.get("actual_original_archive_sha256") == EXPECTED_ZIP_SHA and
            acceptance.get("physical_totals") == {"offset0":129860,"offset2":128223} and
            acceptance.get("new_decisions") == 206 and acceptance.get("result_status") == "UNKNOWN" and
            acceptance.get("right_witness_constructed") is False and
            acceptance.get("mathematical_exclusion") is False and
            acceptance.get("original14_replayed") is False and
            acceptance.get("original_archive_transfers") == 1 and
            acceptance.get("fresh15_invoked") is False,
            "Exact final accepted14 continuation data; no mathematical conclusion or successor invocation")
    records = []
    for key, digest, size in (
        ("root_data_binding","dc9f398fd36dee1c02b5f7a59de40bb6ffdf1612a0026a7cd9f6d32f8bde58b2",48100),
        ("independent_peer","467a736de515d1ee4cd24787d9045411fba1c00e34cb1ad4a8ee0efe99782935",6868)):
        item = acceptance.get(key,{})
        require(item.get("sha256") == digest and isinstance(item.get("record"),dict),
                "Exact final acceptance embedded record " + key)
        raw = (json.dumps(item["record"],ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")
        require(len(raw) == size and sha(raw) == digest,
                "Observed original embedded record formatting and digest " + key)
        records.append(item["record"])
    root, peer = records
    require(root.get("schema") == "p196-original14-data-outcome-binding-v1" and
            root.get("status") == "ROOT_ORIGINAL_DATA_BINDING_PASSED_INDEPENDENT_REVIEW_PENDING" and
            root.get("check_count") == 495 and len(root.get("checks",[])) == 495 and
            all(row.get("status") == "PASS" for row in root["checks"]) and
            root.get("native_ordinal") == 14 and root.get("next_fresh_ordinal") == 15 and
            root.get("physical_original_run") == 51841389127 and
            root.get("physical_original_head") == acceptance["actual_source"] and
            root.get("capture_sha256") == EXPECTED_CAPTURE_SHA and
            root.get("archive_members") == 5112 and
            root.get("original_archive_sha256") == EXPECTED_ZIP_SHA and
            root.get("original_archive_parts") == 19 and root.get("original_transfer_count") == 1 and
            root.get("total_decisions") == acceptance["physical_totals"] and
            root.get("new_decisions") == 206 and root.get("result_status") == "UNKNOWN" and
            root.get("progress_entries") == 211 and root.get("store_commits") == 210 and
            root.get("last_cursor_sequence") == 208 and root.get("tail_sequence") == 211,
            "The original root binding remains byte-exact, including its historical pending label")
    require(peer.get("schema") == "p196-original14-independent-data-acceptance-peer-v1" and
            peer.get("status") == "PASS_EXACT_ORIGINAL14_NATIVE_OUTCOME_DATA_BINDING" and
            peer.get("check_count") == 72 and
            peer.get("root_original_binding",{}).get("sha256") == acceptance["root_data_binding"]["sha256"] and
            peer.get("actual",{}).get("completed_ordinal") == 14 and
            peer["actual"].get("next_fresh_ordinal") == 15 and
            peer["actual"].get("process_id") == 2255 and peer["actual"].get("exit_code") == 0 and
            peer["actual"].get("timed_out") is False and peer["actual"].get("candidate_present") is False and
            peer["actual"].get("result_status") == "UNKNOWN" and
            peer["actual"].get("full_sha256") == "e293e8bc3f3fa8c158028ef9cd41b270f39c8650e6c7a13893623341e7ac1f14" and
            peer["actual"].get("cursor_sha256") == "6df30c6496741dab241eb2fde430796df40244e5ac9bb5bd26957db86c7c86da",
            "Exact independently accepted original14 outcome and full/cursor distinction")
    require(root["actual_output_bindings"] == acceptance["output_bindings"] and
            root["actual_collected_exit"] == acceptance["actual_collected_exit"] and
            root["actual_boundary"] == acceptance["actual_boundary"] and
            peer["boundary"] == acceptance["actual_boundary"] and
            peer["collected_exit"] == acceptance["actual_collected_exit"],
            "Final acceptance binds the same original boundary, collected exit and output envelopes")
    return root, peer


def bind_zip_ancestor(invocation,capture,acceptance,index):
    global original_index,original_mutable_paths
    accepted14_records(acceptance)
    require(capture.get("schema") == "p196-original-production14-zip-indexed-capture-v1" and
            capture.get("status") == "COMPLETE_ORIGINAL_BYTES_PRESERVED_ACTUAL_OUTCOME_BINDING_PENDING" and
            capture.get("collector_run_id") == 51847976264 and
            capture.get("original_member_count") == 5112 and
            capture.get("original_total_uncompressed_bytes") == 630327667 and
            capture.get("original_forbidden_blob_ids") == sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS) and
            capture.get("normal_runtime_capture_schema_claimed") is False and
            capture.get("transfer_accounting",{}).get("total_original_transfers") == 1,
            "Exact Collector19 history remains pending-labelled; separate final acceptance controls continuation")
    require(index.get("schema") == "p196-complete-original-zip-member-index-v1" and
            index.get("original_zip_sha256") == EXPECTED_ZIP_SHA and
            index.get("member_count") == 5112 and index.get("total_uncompressed_bytes") == 630327667,
            "Exact complete original14 ZIP index")
    rows=index.get("members")
    require(isinstance(rows,list) and len(rows)==5112,"All original14 members")
    names=[row.get("name") for row in rows]
    require(names==sorted(names) and len(set(names))==5112,"Unique sorted original paths")
    original_index={}
    for row in rows:
        name,size,digest=row.get("name"),row.get("bytes"),row.get("sha256")
        relative_path(name)
        require(type(size) is int and 0<=size<=MAX_SINGLE_FILE and SHA64.fullmatch(digest or ""),
                "Bounded original file identity")
        original_index[name]={"path":name,"bytes":size,"sha256":digest}
    require(sum(row["bytes"] for row in original_index.values())==630327667,
            "Exact original expanded byte count")
    mutable_keys={CHECKPOINT,PREFIX+"state0",PREFIX+"compact0",PREFIX+"result0"}
    original_mutable_paths={row["name"] for row in ORIGINAL_VALUE_RECORDS if row["key"] in mutable_keys}
    require(len(original_mutable_paths)==4 and len(ORIGINAL_VALUE_RECORDS)==7,
            "Only the same four selected-offset active envelopes may change")
    selected={row["name"]:row for row in capture["selected_original_members"]}
    for row in ORIGINAL_VALUE_RECORDS:
        require(row["name"]=="native_journal/values/"+sha(row["key"].encode("utf-8"))+".json" and
                original_index.get(row["name"])=={"path":row["name"],"bytes":row["bytes"],"sha256":row["sha256"]},
                "Original key and index identity")
        require(selected[row["name"]]["bytes"]==row["bytes"] and selected[row["name"]]["sha256"]==row["sha256"],
                "Seven selected envelopes match the authentic Collector19 selected map")
    for name,expected in FORBIDDEN_ORIGINAL_MEMBERS.items():
        require(original_index.get(name)=={"path":name,"bytes":expected["bytes"],"sha256":expected["sha256"]},
                "All four ZIP-backed no-POST members remain unchanged")
    require(not any("v18_production_batch_15." in name or "batch_000015_" in name for name in original_index),
            "No successor15 claim or run is present in the predecessor")
    return original_index


def seed_boundary_references(invocation,boundary):
    packet_file=component(invocation["original14_collector_packet"])
    packet=json_data(packet_file)
    require(packet.get("schema")=="p196-collector19-first-original-text-packet-v1" and
            packet.get("status")=="COMPLETE_ZIP_INDEXED_BYTES_PRESERVED_ROOT_ACTUAL_OUTCOME_PENDING" and
            packet.get("original_artifact_transfers")==1 and packet.get("archive_member_passes")==1,
            "Exact actual Collector19 packet, with its original historical labels")
    rows=packet.get("files")
    require(isinstance(rows,list) and len(rows)==8 and len({row.get("path") for row in rows})==8,
            "All eight already-published collector text records")
    for row in rows:
        require(isinstance(row.get("content"),str),"Exact preserved text body")
        raw=row["content"].encode("utf-8")
        require(len(raw)==row.get("bytes") and sha(raw)==row.get("sha256"),"Exact original packet text")
    capture=next(row for row in rows if row["path"]=="ORIGINAL_ZIP_INDEXED_MANIFEST.json")
    require(capture["bytes"]==64128 and capture["sha256"]==ORIGINAL_CAPTURE_SHA and
            sha(capture["content"].encode("utf-8"))==file_sha(component(invocation["seed_capture"])),
            "Real external seed packet contains the exact full original14 capture manifest")
    exit_file=component(invocation["original14_collected_exit"])
    require(file_sha(exit_file)=="a43bf15b575248ed43bf4b92676a9493606562ab951533bdf7beaae397dda0dc" and
            json_data(exit_file)==boundary["native_collected_exit"] and
            read_bounded(exit_file)==read_bounded(relative_path("hosted_serial/51841389127/boundary_000014.collected_exit.json")),
            "Actual immutable original14 collected exit; no synthesized legacy publication receipt")
    save_new(H/"ORIGINAL14_COLLECTOR_PACKET.record",read_bounded(packet_file))
    save_new(H/"ORIGINAL14_PUBLISHED_COLLECTED_EXIT.json",read_bounded(exit_file))
    return {"stage":"ACCEPTED_ORIGINAL14_SEED","ordinal":14,
            "manifest":invocation["original14_collector_packet"],
            "collected_exit":invocation["original14_collected_exit"],
            "original14_replayed":False,"new_result_publication_performed":False,
            "legacy_successful_capture_metadata_manufactured":False}


def bind_predecessor_capture(invocation, manifest, acceptance):
    """Authenticate the clean ordinal11 capture without executing its sources."""
    global predecessor_index
    require(invocation["predecessor_capture"]["sha256"] == PREDECESSOR_CAPTURE_SHA and
            invocation["predecessor_capture"]["bytes"] == 1305225,
            "Exact root-selected complete ordinal11 manifest")
    require(manifest.get("schema") == "p196-hosted-v18-zip-ancestor-result-preservation-v1" and
            manifest.get("status") == "BOUNDED_ZIP_ANCESTOR_SUCCESSOR_STOPPED_COMPLETE_BOUNDARIES" and
            manifest.get("stage") == "final" and manifest.get("github_run_id") == 51791188462 and
            manifest.get("github_run_attempt") == 1 and
            manifest.get("source_head") == "d0a62445df2f5e59e5cb70ea7b140009b3b0042a" and
            manifest.get("node_version") == NODE_VERSION and
            manifest.get("current_ordinal") == 11 and manifest.get("failure") is None and
            manifest.get("run_commands_started") == manifest.get("run_commands_exited") == 1 and
            manifest.get("capture_restored") is True and manifest.get("automatic_retry") is False and
            manifest.get("controls_rerun") == manifest.get("raw_queries") == 0 and
            manifest.get("normal_runtime_capture_schema_claimed") is False and
            manifest.get("journal_checkpoint_rewritten") is False,
            "Actual completed ordinal11, not a partial or relabelled predecessor")
    require(manifest.get("original_zip_ancestor") == invocation["seed_capture"] and
            manifest.get("original_member_index") == invocation["original_member_index"] and
            manifest.get("original_root_acceptance") == invocation["seed_capture_root_acceptance"] and
            manifest.get("root_metadata_handoff") == invocation["restoration_metadata_handoff"] and
            manifest.get("forbidden_original_blob_oids") == sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS) and
            manifest.get("forbidden_original_blob_reposts") == 0,
            "Unchanged original10 ZIP ancestry, CP11 restoration metadata and unknown POST boundary")
    require(manifest.get("invocation",{}).get("transport_source_hashes") == PREDECESSOR_SOURCE_HASHES and
            manifest["invocation"].get("first_completed_ordinal") == 10 and
            manifest["invocation"].get("next_global_ordinal") == 11 and
            manifest["invocation"].get("maximum_additional_batches") == 1 and
            manifest["invocation"].get("budget") == {"milliseconds":300000,"max_decisions":10000},
            "Exact reviewed predecessor source closure and single completed physical11")
    claims = manifest.get("remote_claims")
    require(isinstance(claims,list) and len(claims) == 2 and
            {claim.get("kind") for claim in claims} == {"frontier","ordinal"} and
            all(claim.get("ordinal") == 11 for claim in claims) and
            manifest.get("remote_claim_attempted") is True,
            "Both original ordinal11 claims remain inherited; neither is recreated")
    require(invocation["predecessor_root_acceptance"]["sha256"] == PREDECESSOR_ACCEPTANCE_SHA and
            acceptance.get("schema") == "p196-root-actual-zip-ancestor-native11-acceptance-v1" and
            acceptance.get("status") == "ORIGINAL_NATIVE11_COMPLETE_ROOT_ACCEPTED_NO_WITNESS_OR_EXCLUSION" and
            acceptance.get("capture") == invocation["predecessor_capture"] and
            acceptance.get("original_run_id") == 51791188462 and
            acceptance.get("original_job_id") == 160112698131 and
            acceptance.get("original_head") == "d0a62445df2f5e59e5cb70ea7b140009b3b0042a" and
            acceptance.get("original_job_conclusion") == "SUCCESS" and
            acceptance.get("last_completed_ordinal") == 11 and acceptance.get("next_global_ordinal") == 12 and
            acceptance.get("physical_totals") == [129260,128223] and
            acceptance.get("new_physical_starts_in_original_job") == acceptance.get("new_physical_exits_in_original_job") == 1 and
            acceptance.get("actual_exit_code") == 0 and acceptance.get("checks_passed") == 52 and
            acceptance.get("original10_native_replayed") is False and
            acceptance.get("original_claims_recreated") is False and
            acceptance.get("original_unknown_blob_ids") == sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS) and
            acceptance.get("original_unknown_blob_reposts") == 0,
            "Exact actual11 root acceptance and preserved original10 uncertainty")
    actual = acceptance.get("actual_boundary",{})
    collected = acceptance.get("actual_collected_exit",{})
    require(actual.get("status") == "COMPLETED_PREDECESSOR_DATA_BOUND" and
            actual.get("ordinal") == 11 and actual.get("offset") == 0 and
            actual.get("stop_reasons") == [] and actual.get("total_decisions") == 129260 and
            actual.get("new_decisions") == 205 and
            collected.get("schema") == "p196-hosted-v18-collected-child-exit-v1" and
            collected.get("status") == "PROCESS_EXIT_COLLECTED" and collected.get("name") == "batch_000011_run" and
            collected.get("physical_run_command") is True and collected.get("exit_code") == 0 and
            collected.get("timed_out") is False and collected.get("process_id") == collected.get("session_id") == 2506 and
            actual.get("native_collected_exit",{}).get("provenance") == {
                "kind":"ACTUAL_WAIT_COLLECTED_IN_THIS_SERIAL_JOB","github_run_id":51791188462,
                "source_head":"d0a62445df2f5e59e5cb70ea7b140009b3b0042a","child_name":"batch_000011_run"},
            "Accepted actual11 boundary and original wait-collected process provenance")
    entries = manifest.get("complete_files")
    require(isinstance(entries,list) and len(entries) == 3668 and
            manifest.get("total_current_bytes") == 445036597,
            "Full predecessor file set and byte count")
    names = [entry.get("path") for entry in entries]
    require(all(isinstance(name,str) for name in names) and names == sorted(names) and
            len(set(names)) == 3668 and set(original_index) <= set(names),
            "Every unique original and ordinal11 path is retained")
    inherited, replaced, added, exact = 0, [], [], []
    prefix = "research/checkpoints/13b-hosted-v18-production/actual/zip_successor51791188462/final/delta/"
    for entry in entries:
        name, size, digest = entry["path"], entry.get("bytes"), entry.get("sha256")
        relative_path(name)
        require(type(size) is int and 0 <= size <= MAX_SINGLE_FILE and
                SHA64.fullmatch(digest or ""), "Exact bounded predecessor file identity")
        prior = original_index.get(name)
        storage = entry.get("storage",{})
        if storage.get("kind") == "original_zip_member":
            require(prior == {"path":name,"bytes":size,"sha256":digest} and
                    storage == {"kind":"original_zip_member","member_name":name} and
                    "parts" not in entry, "Exact unchanged ZIP-inherited predecessor member")
            inherited += 1
        else:
            require(storage == {"kind":"exact_git_parts"}, "Existing ZIP+exact-parts schema only")
            parts = entry.get("parts")
            require(isinstance(parts,list) and 1 <= len(parts) <= MAX_SINGLE_FILE // CHUNK + 1 and
                    [part.get("index") for part in parts] == list(range(len(parts))) and
                    len(parts) == max(1,(size + CHUNK - 1) // CHUNK) and
                    all(part.get("bytes") == min(CHUNK,max(0,size - CHUNK*i))
                        for i,part in enumerate(parts)) and
                    sum(part.get("bytes",-1) for part in parts) == size,
                    "Complete contiguous predecessor Git parts")
            for part in parts:
                require(part.get("path") == prefix + name + ".part" + str(part["index"]).zfill(4) and
                        SHA40.fullmatch(part.get("blob_sha","")) and SHA64.fullmatch(part.get("sha256","")) and
                        type(part.get("bytes")) is int and 0 <= part["bytes"] <= CHUNK and
                        (part["bytes"] > 0 or size == 0 and len(parts) == 1) and
                        part["blob_sha"] not in FORBIDDEN_ORIGINAL_BLOB_OIDS,
                        "Exact existing part location, bounds and permanent unknown-POST exclusion")
            if prior is not None:
                require(name in original_mutable_paths and entry.get("preserved_ancestor_original") == prior,
                        "Only four active values replace original10 bytes, which remain in the ZIP ancestor")
                replaced.append(name)
            else:
                require("preserved_ancestor_original" not in entry, "New predecessor path is not mislabelled as an ancestor replacement")
                added.append(name)
            exact.append(entry)
    require(inherited == 3174 and set(replaced) == original_mutable_paths and len(added) == 490 and
            len(exact) == 494 and sum(len(entry["parts"]) for entry in exact) == 502 and
            sum(entry["bytes"] for entry in entries) == 445036597 and
            manifest.get("unchanged_original_members_inherited") == inherited and
            manifest.get("changed_original_members") == replaced and manifest.get("new_members") == added and
            manifest.get("all_original_paths_retained") is True and manifest.get("original_member_count") == 3178,
            "Exact 3178-member ancestor plus four replacements and 490 added predecessor paths")
    require(not any(name.startswith("native_journal/runs/v18_production_batch_12.") or
                    name.startswith(H.relative_to(ROOT).as_posix()+"/") for name in names),
            "No ordinal12 native record or collision with the new hosted run")
    predecessor_index = {entry["path"]:entry for entry in entries}
    require(predecessor_index[UNKNOWN_ORIGINAL_PATH]["storage"]["kind"] == "original_zip_member" and
            predecessor_index[UNKNOWN_ORIGINAL_PATH]["sha256"] == UNKNOWN_ORIGINAL_SHA,
            "Original unconfirmed POST member remains ZIP-inherited and is never posted")
    return exact


def restore_predecessor_overlay(invocation, manifest, exact_entries):
    """GET-only, fully verified predecessor overlay; no source is evaluated."""
    global predecessor_overlay_restored
    require(len(original_index) == 3178 and len(predecessor_index) == 3668 and
            len(exact_entries) == 494 and not predecessor_overlay_restored,
            "One exact data-only overlay after the original ZIP restoration")
    require(time.monotonic() - STARTED + MIN_BOUNDARY_RESERVE < WORK_SECONDS,
            "Bounded overlay work before any fresh intent")
    staging = CONTROL_ROOT/"predecessor_overlay"
    require(not staging.exists() and not staging.is_symlink(), "No repeated or overwritten overlay workspace")
    staging.mkdir(parents=True,mode=0o700)
    progress_file = CONTROL_ROOT/"PREDECESSOR_OVERLAY_PROGRESS.jsonl"
    with open(progress_file,"xb",buffering=0) as progress:
        def progress_record(record):
            progress.write(canonical(record))
            os.fsync(progress.fileno())
        prefetch_capture_blobs(exact_entries)
        progress_record({"status":"ALL_PREDECESSOR_PARTS_AUTHENTICATED_AND_JOINED",
                         "part_files":494,"parts":502,"post_requests":0,"physical_invocations":0})
        prepared = []
        for entry in exact_entries:
            name = entry["path"]
            target = staging/pathlib.PurePosixPath(name)
            target.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
            digest, total = hashlib.sha256(), 0
            with open(target,"xb",buffering=0) as output:
                for part in entry["parts"]:
                    require(part_cache.get(part["sha256"]) == (part["blob_sha"],part["bytes"]),
                            "Only independently authenticated existing parts may restore a file")
                    file = component({"kind":"git_blob","repository":REPO,"blob_sha":part["blob_sha"],
                                      "sha256":part["sha256"],"bytes":part["bytes"]})
                    raw = read_bounded(file,CHUNK)
                    require(len(raw) == part["bytes"] and sha(raw) == part["sha256"],
                            "Original part bytes remain exact during streamed assembly")
                    output.write(raw)
                    digest.update(raw)
                    total += len(raw)
                os.fsync(output.fileno())
            require(total == entry["bytes"] and digest.hexdigest() == entry["sha256"] and
                    target.stat().st_size == total and file_sha(target) == entry["sha256"],
                    "Every complete predecessor overlay file is exact before any replacement")
            sync_dir(target.parent)
            prepared.append((entry,target))
            progress_record({"status":"COMPLETE_OVERLAY_FILE_ASSEMBLED","path":name,
                             "bytes":total,"sha256":entry["sha256"]})
        require(len(prepared) == 494, "All overlay files verified before applying any of them")
        for entry, prepared_file in prepared:
            name, target = entry["path"], relative_path(entry["path"])
            if name in original_index:
                prior = original_index[name]
                require(name in original_mutable_paths and target.is_file() and not target.is_symlink() and
                        target.stat().st_size == prior["bytes"] and file_sha(target) == prior["sha256"],
                        "An active-value replacement starts from the exact original10 bytes")
            else:
                require(not target.exists() and not target.is_symlink(), "No predecessor new path may overwrite another file")
            target.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
            os.replace(prepared_file,target)
            sync_dir(target.parent)
            require(target.stat().st_size == entry["bytes"] and file_sha(target) == entry["sha256"],
                    "Applied predecessor bytes remain exact")
            progress_record({"status":"EXACT_OVERLAY_FILE_APPLIED","path":name,
                             "bytes":entry["bytes"],"sha256":entry["sha256"]})
        observed = {}
        for file in sorted(ROOT.rglob("*")):
            require(not file.is_symlink(), "No restored predecessor symlink")
            if file.is_file():
                name = file.relative_to(ROOT).as_posix()
                observed[name] = {"bytes":file.stat().st_size,"sha256":file_sha(file)}
        require(set(observed) == set(predecessor_index) and len(observed) == 3668 and
                sum(row["bytes"] for row in observed.values()) == 445036597 and
                all(observed[name] == {"bytes":row["bytes"],"sha256":row["sha256"]}
                    for name,row in predecessor_index.items()),
                "All 3668 predecessor files verified exactly before any new native intent")
        progress_record({"status":"COMPLETE_PREDECESSOR_OVERLAY_VERIFIED","files":3668,
                         "bytes":445036597,"original_paths_retained":3178,
                         "post_requests":0,"source_evaluations":0,"physical_invocations":0})
    receipt = {"schema":"p196-zip-ancestor-predecessor-overlay-receipt-v1",
               "status":"COMPLETE_EXACT_PREDECESSOR_RESTORED_DATA_ONLY",
               "predecessor_capture":invocation["predecessor_capture"],
               "predecessor_root_acceptance":invocation["predecessor_root_acceptance"],
               "original_zip_ancestor":invocation["seed_capture"],
               "restored_files":3668,"restored_bytes":445036597,
               "overlay_files":494,"old_active_value_replacements":4,"added_paths":490,
               "all_original_paths_retained":True,"all_predecessor_paths_retained":True,
               "part_cache_seeded_from_authenticated_existing_blobs":True,
               "transport_cache_inside_capture":False,"original_unknown_blob_reposts":0,
               "last_completed_ordinal":11,"next_global_ordinal":12,
               "original10_replayed":False,"original11_replayed":False,
               "models":0,"controls":0,"queries":0,"production":0,"post_requests":0,
               "progress_sha256":file_sha(progress_file),"automatic_retry":False}
    save_new(CONTROL_ROOT/"PREDECESSOR_OVERLAY_RECEIPT.json",canonical(receipt))
    predecessor_overlay_restored = True
    return receipt


def verify_predecessor_original_boundary(acceptance):
    prefix="hosted_serial/51841389127/"
    paths={"child_exit":prefix+"batch_000014_run.exit.json",
           "stdout":prefix+"batch_000014_run.stdout","stderr":prefix+"batch_000014_run.stderr"}
    selected=[*paths.values(),prefix+"boundary_000014.stdout",prefix+"boundary_000014.collected_exit.json",
              prefix+"ZIP_SUCCESSOR_FAILURE.json",prefix+"PRESERVATION_FAILURE.json",
              "native_journal/runs/v18_production_batch_14.claim.json",
              "native_journal/runs/v18_production_batch_14.outcome.json"]
    for name in selected:
        row,file=original_index[name],relative_path(name)
        require(file.stat().st_size==row["bytes"] and file_sha(file)==row["sha256"],
                "Exact original14 exit, boundary, claim, outcome and failed publication remain unchanged")
    wrapper=acceptance["actual_collected_exit"]["record"]
    original_exit=wrapper["original_collected_exit"]
    raw_exit=canonical_data(relative_path(paths["child_exit"]))
    require(original_exit["path"]==paths["child_exit"] and
            original_exit["sha256"]==file_sha(relative_path(paths["child_exit"])) and
            raw_exit.get("physical_run_command") is True and raw_exit.get("exit_code")==0 and
            raw_exit.get("timed_out") is False and raw_exit.get("process_id")==raw_exit.get("session_id")==2255 and
            raw_exit.get("stdout_sha256")=="45d3f6772dbe32cd06e9e036710d694ebd3ad9fb43710a7d4063e68eb7e3d50e",
            "One actual wait-collected original14 exit; workflow publication remains failed")
    saved=canonical_data(relative_path(prefix+"boundary_000014.stdout"))
    require(file_sha(relative_path(prefix+"boundary_000014.stdout"))==
            "8727fed373caea4705b7f0578b48018b2ef3a5c2a6309368de0ed63c266cb4ea" and
            saved.get("schema")=="p196-hosted-v18-serial-boundary-inspection-v1" and
            saved.get("status")=="COMPLETED_PREDECESSOR_DATA_BOUND" and
            saved.get("ordinal")==14 and saved.get("offset")==0 and
            saved.get("native_collected_exit")==wrapper and
            saved.get("actual_output_bindings")==acceptance["output_bindings"] and
            saved.get("total_decisions")==129860 and saved.get("new_decisions")==206 and
            saved.get("result_status")=="UNKNOWN" and saved.get("stop_reasons")==[],
            "The saved original14 boundary matches final acceptance exactly")
    failure=canonical_data(relative_path(prefix+"PRESERVATION_FAILURE.json"))
    require(failure.get("status")=="EXACT_RESTORED_JOURNAL_AND_NEW_PROGRESS_RETAINED_REQUIRE_ORIGINAL_ARTIFACT_INTAKE" and
            failure.get("current_ordinal")==14 and
            failure.get("run_commands_started")==failure.get("run_commands_exited")==1 and
            failure.get("automatic_retry") is False,
            "Original publication failure retained without relabelling or repeat")
    return paths


def main(invocation_file, invocation_pin):
    global owned_root, owned_control, capture_restored, current_ordinal, latest_boundary
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and RUN_ID.isdigit() and
            SHA40.fullmatch(os.environ.get("GITHUB_SHA","")),
            "One first-attempt hosted source head")
    require(not ROOT.exists() and not ROOT.is_symlink() and
            not CONTROL_ROOT.exists() and not CONTROL_ROOT.is_symlink() and
            not RESTORE_TRANSPORT.exists() and not RESTORE_TRANSPORT.is_symlink(),
            "Fresh isolated restoration/control directories; no existing journal may be replaced")
    raw = read_bounded(invocation_file, 2 * 1024 * 1024)
    require(sha(raw) == invocation_pin, "Exact independently reviewed fresh15 revision02 invocation")
    invocation = json.loads(raw)
    require(invocation.get("schema") == "p196-hosted-v18-complete14-zip-successor-invocation-v2" and
            invocation.get("status") == "FROZEN_REVIEWED_FOR_ONE_FRESH15_JOB" and
            invocation.get("seed_kind") == "ROOT_ACCEPTED_NATIVE14_FROM_COMPLETE_ORIGINAL_ZIP",
            "Unbound restoration/source/actual-authority holds cannot run")
    require(invocation.get("offset") == 0 and invocation.get("first_completed_ordinal") == 14 and
            invocation.get("next_global_ordinal") == 15 and invocation.get("maximum_additional_batches") == 1,
            "Exactly the first fresh physical ordinal15 from completed ordinal14")
    budget = invocation.get("budget")
    require(budget == {"milliseconds":300000,"max_decisions":10000} and
            invocation.get("runner_budget_profile") == RUNNER_BUDGET_PROFILE,
            "Unchanged reviewed guard-only production profile and exact original limits")
    require(invocation.get("limits") == {
        "work_seconds":WORK_SECONDS, "hard_seconds":HARD_SECONDS,
        "physical_child_timeout_seconds":PHYSICAL_TIMEOUT,
        "minimum_boundary_reserve_seconds":MIN_BOUNDARY_RESERVE},
        "Unchanged controller and preservation bounds")
    require(invocation.get("capture_budget") == {
        "maximum_bytes":MAX_CAPTURE_BYTES, "maximum_files":MAX_CAPTURE_FILES,
        "minimum_byte_reserve":MIN_CAPTURE_BYTE_RESERVE, "minimum_file_reserve":MIN_CAPTURE_FILE_RESERVE,
        "this_job_maximum_new_batches":1},
        "Reviewed 768 MiB transport ceiling, unchanged file/single-file/reserve limits and one fresh batch")
    require(invocation.get("artifact_publication_profile") == ARTIFACT_PUBLICATION_PROFILE and
            invocation.get("source_recovery_predecessor_sha256") ==
            "0ddba9f3555e41aae335eaf182fbf5e9768861df6045eda7757db20dfd045550",
            "Separately reviewed revision02 artifact-first publication; lost prior source is not claimed recovered")
    require(invocation.get("runner_sha256") == RUNNER_SHA and invocation.get("factory_sha256") == FACTORY_SHA and
            invocation.get("executor_sha256") == EXECUTOR_SHA and invocation.get("adapter_sha256") == ADAPTER_SHA and
            invocation.get("helper_sha256") == HELPER_SHA and invocation.get("restorer_sha256") == RESTORER_SHA,
            "Unchanged original model, executor, helper and adapter; separately reviewed direct14 data-only restorer")
    require(invocation.get("branch") and
            os.environ.get("GITHUB_REF") == "refs/heads/" + invocation["branch"], "Exact reviewed new branch")
    event_value = json.loads(read_bounded(os.environ["GITHUB_EVENT_PATH"], 2 * 1024 * 1024))
    require(event_value.get("created") is True and event_value.get("deleted") is False and
            event_value.get("before") == "0"*40 and
            event_value.get("after") == os.environ["GITHUB_SHA"], "One exact branch-creation event")
    expected = invocation.get("transport_source_hashes",{})
    require(set(expected) == {"hosted_fresh15.py","restore_original14.py","publish_artifact_bundle.py","serial_boundary.cjs",
                             "v18_production_batch_once.cjs","native_adapter_sequential_keys.cjs"},
            "All six exact source bodies must be frozen")
    for name, pin in expected.items():
        require(SHA64.fullmatch(pin) and file_sha(SOURCE_DIR/name) == pin, "Exact checked-out source " + name)
    require(expected["restore_original14.py"] == RESTORER_SHA and
            expected["serial_boundary.cjs"] == HELPER_SHA and
            expected["v18_production_batch_once.cjs"] == EXECUTOR_SHA and
            expected["native_adapter_sequential_keys.cjs"] == ADAPTER_SHA, "Exact reused source identities")
    require(invocation.get("restore_plan_file") == "RESTORE_PLAN.json" and
            SHA64.fullmatch(invocation.get("restore_plan_sha256","")), "Fixed reviewed local restoration plan")
    plan_file = SOURCE_DIR/"RESTORE_PLAN.json"
    plan_raw = read_bounded(plan_file)
    require(sha(plan_raw) == invocation["restore_plan_sha256"], "Exact plan bound before data-only restore")
    plan = json.loads(plan_raw)
    require(plan.get("schema") == "p196-original14-zip-data-restore-plan-v2" and
            plan.get("status") == "FROZEN_REVIEWED_DATA_ONLY_RESTORATION" and
            plan.get("mode") == "RESTORE_DATA_ONLY" and
            plan.get("source_sha256") == RESTORER_SHA and plan.get("branch") == invocation["branch"] and
            plan.get("root_review") == invocation["restorer_source_review"] and
            plan.get("capture") == invocation["seed_capture"] and
            plan.get("root_acceptance") == invocation["seed_capture_root_acceptance"] and
            plan.get("root_metadata_handoff") == invocation["restoration_metadata_handoff"] and
            plan.get("physical_execution_authorized") is False and plan.get("future_ordinal15_authority") is None,
            "Complete original14 restoration is data-only inside this one fresh15 job")
    require(invocation["seed_capture"]["sha256"] == ORIGINAL_CAPTURE_SHA and
            invocation["seed_capture_root_acceptance"]["sha256"] == ORIGINAL_ACCEPTANCE_SHA and
            invocation["original_member_index"]["sha256"] == ORIGINAL_INDEX_SHA and
            invocation["restoration_metadata_handoff"]["sha256"] == ROOT_METADATA_SHA and
            invocation["root_metadata_handoff"]["sha256"] == ROOT_METADATA_SHA and
            invocation["first_native_intent"]["sha256"] == FIRST_INTENT_SHA,
            "Exact complete14 capture, final accepted14 frontier, unchanged journal and complete CP16 metadata")
    CONTROL_ROOT.mkdir(parents=True,mode=0o700)
    owned_control = True
    save_new(CONTROL_ROOT/"INVOCATION.json",raw)
    save_new(CONTROL_ROOT/"RESTORE_PLAN.json",plan_raw)
    authority_file = component(invocation["authority"])
    authority = json_data(authority_file)
    require(authority.get("schema") == "p196-hosted-v18-exclusive-authority-v1" and
            authority.get("status") == "HOSTED_ONLY_NATIVE_AND_CLOUD_BLOCKED" and
            authority.get("native_and_cloud_execution_forbidden") is True and
            authority.get("root_serializes_all_invocations") is True and
            authority.get("native_last_metadata_save_outcome") == "UNKNOWN_PRESERVED",
            "Original exclusive authority and native uncertainty remain unchanged")
    serial_file = component(invocation["serial_authority"])
    serial = json_data(serial_file)
    require(serial.get("schema") == "p196-hosted-v18-complete14-zip-successor-authority-v2" and
            serial.get("status") == "ROOT_ACCEPTED_NATIVE14_AND_REVIEWED_FRESH15_ONLY" and
            serial.get("completed_predecessor_capture_accepted_by_root") is True and
            serial.get("root_serializes_all_invocations") is True and
            serial.get("native_and_cloud_execution_forbidden") is True and
            serial.get("original_ordinal10_replay_forbidden") is True and
            serial.get("original_ordinal11_replay_forbidden") is True and
            serial.get("original_ordinal12_replay_forbidden") is True and
            serial.get("original_ordinal13_replay_forbidden") is True and
            serial.get("original_ordinal14_replay_forbidden") is True and
            serial.get("automatic_retry") is False, "Concrete root authority for exactly one fresh physical15")
    bound_fields = ("authority","seed_capture","seed_capture_root_acceptance","original_member_index",
        "first_native_intent","root_metadata_handoff","seed_kind","offset","first_completed_ordinal",
        "next_global_ordinal","maximum_additional_batches","budget","runner_budget_profile","limits",
        "capture_budget","transport_source_hashes","restorer_source_review","restore_plan_file",
        "restore_plan_sha256","branch","runner_source_key","publisher_source_key",
        "restoration_metadata_handoff","artifact_publication_profile",
        "publisher_source_review","original14_collector_packet","original14_collected_exit",
        "original14_boundary","prior_native14_publication_failure","source_recovery_predecessor_sha256",
        "forbidden_original_blob_oids",
        "prior_native13_publication_failure","external_unknown_tree_lineage","forbidden_original_tree_oids")
    for field in bound_fields:
        require(serial.get(field) == invocation.get(field), "Exact reviewed authority field " + field)
    require(serial.get("journal_checkpoint_rewrite") is False and
            serial.get("metadata_handoff_mode") == "PRESERVE_EXTERNAL_FOR_ROOT_PROMOTION" and
            serial.get("forbidden_original_blob_oids") == sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS) and
            serial.get("forbidden_original_tree_oids") == sorted(RETAINED_RETURNED_TREE_OIDS) and
            serial.get("prior_native13_publication_failure") == PRIOR_NATIVE13_PUBLICATION_FAILURE and
            serial.get("external_unknown_tree_lineage") == EXTERNAL_UNKNOWN_TREE_LINEAGE and
            serial.get("prior_native14_publication_failure") == PRIOR_NATIVE14_PUBLICATION_FAILURE,
            "Complete external metadata and permanent original POST boundary retained")
    review_file = component(serial["source_review"])
    review = json_data(review_file)
    require(review.get("schema") == "p196-hosted-v18-original14-fresh15-source-review-v2" and
            review.get("status") == "PASS_SOURCE_ONLY_PENDING_ACTUAL_FRESH15" and
            review.get("transport_source_hashes") == expected and
            review.get("original_ordinal10_replay_forbidden") is True and
            review.get("original_ordinal11_replay_forbidden") is True and
            review.get("original_ordinal12_replay_forbidden") is True and
            review.get("original_ordinal13_replay_forbidden") is True and
            review.get("original_ordinal14_replay_forbidden") is True,
            "Independent integrated source review binds every reused and new body")
    publisher_review_file = component(invocation["publisher_source_review"])
    publisher_review = json_data(publisher_review_file)
    require(publisher_review.get("schema") == "p196-fresh15-artifact-bundle-source-review-v2" and
            publisher_review.get("status") == "PASS_SOURCE_ONLY_PENDING_FRESH15_ARTIFACTS" and
            publisher_review.get("source_sha256") == expected["publish_artifact_bundle.py"] and
            publisher_review.get("artifact_publication_profile") == ARTIFACT_PUBLICATION_PROFILE and
            publisher_review.get("forbidden_original_blob_oids") == sorted(FORBIDDEN_ORIGINAL_BLOB_OIDS) and
            publisher_review.get("forbidden_original_tree_oids") == sorted(RETAINED_RETURNED_TREE_OIDS),
            "Independent artifact-first publication and global no-rePOST source peer")
    acceptance_file = component(invocation["seed_capture_root_acceptance"])
    acceptance = json_data(acceptance_file)
    capture_file = component(invocation["seed_capture"])
    capture = json_data(capture_file)
    index_file = component(invocation["original_member_index"])
    index = json_data(index_file)
    index_record = capture.get("complete_member_index",{})
    require(index_record.get("sha256") == ORIGINAL_INDEX_SHA and index_record.get("bytes") == 2132944 and
            len(index_record.get("parts",[])) == 1 and
            index_record["parts"][0].get("git_blob_sha1") == invocation["original_member_index"].get("blob_sha"),
            "The separate index is exactly the original anchored manifest referent")
    bind_zip_ancestor(invocation,capture,acceptance,index)
    template_file = component(invocation["first_native_intent"])
    canonical_data(template_file)
    handoff_file = component(invocation["root_metadata_handoff"])
    resources()
    restore_receipt = run_original14_restorer(invocation,plan_file)
    require(not H.exists(), "Original ZIP cannot collide with this new hosted run path")
    restored_names = set()
    for file in ROOT.rglob("*"):
        require(not file.is_symlink(), "No symlink after the collected data-only restore")
        if file.is_file():
            name = file.relative_to(ROOT).as_posix()
            expected_original = original_index.get(name)
            require(expected_original is not None and file.stat().st_size == expected_original["bytes"] and
                    file_sha(file) == expected_original["sha256"], "Every original byte verified before successor metadata")
            restored_names.add(name)
    require(restored_names == set(original_index) and len(restored_names) == 5112,
            "The complete5112-file original14 capture is restored before any successor write")
    H.mkdir(parents=True,mode=0o700)
    owned_root = True
    capture_restored = True
    save_new(H/"INVOCATION.json",raw)
    for name in expected:
        save_new(H/"sources"/name,read_bounded(SOURCE_DIR/name))
    for source,name in (
        (authority_file,"ORIGINAL_AUTHORITY.json"),(serial_file,"SERIAL_AUTHORITY.json"),
        (review_file,"INTEGRATED_SOURCE_REVIEW.json"),(publisher_review_file,"ARTIFACT_PUBLICATION_SOURCE_REVIEW.json"),
        (acceptance_file,"ROOT_ORIGINAL14_ACCEPTANCE.json"),
        (capture_file,"ORIGINAL_ZIP_CAPTURE_MANIFEST.json"),(index_file,"ORIGINAL_ZIP_MEMBER_INDEX.json"),
        (template_file,"FIRST_NATIVE_INTENT.json"),(handoff_file,"ROOT_PROMOTION_METADATA.json")):
        save_new(H/name,read_bounded(source))
    for name in ("PLAN.json","RESTORE_RECEIPT.json","RESTORE_PROGRESS.jsonl"):
        save_new(H/"restore"/name,read_bounded(RESTORE_TRANSPORT/name))
    for name in ("RESTORE_CALL.stdout","RESTORE_CALL.stderr","RESTORE_CALL.exit.json"):
        save_new(H/"restore"/name,read_bounded(CONTROL_ROOT/name))
    require(file_sha(ROOT/"bootstrap_store.json") == BOOTSTRAP_SHA and
            file_sha(ROOT/"native_adapter_sequential_keys.cjs") == ADAPTER_SHA and
            file_sha(ROOT/"v18_production_batch_once.cjs") == RETAINED_EXECUTOR_SHA,
            "Original root sources retained; guard-only executor is separately pinned")
    require(subprocess.check_output(["node","--version"],text=True).strip() == NODE_VERSION,
            "Same qualified pinned Node runtime")
    event("EXACT_ORIGINAL14_RESTORED_DATA_ONLY",
          original_capture=invocation["seed_capture"],files=5112,bytes=630327667,
          original10_replayed=False,original11_replayed=False,original12_replayed=False,original13_replayed=False,original14_replayed=False,
          restoration_child_exit=restore_receipt["status"],obsolete10_11_overlay_invoked=False)
    current_ordinal = 14
    original_paths = verify_predecessor_original_boundary(acceptance)
    boundary,boundary_file = collect_boundary(invocation,14,"seed",
        acceptance["actual_collected_exit"]["record"]["provenance"],original_paths)
    require(boundary == canonical_data(relative_path("hosted_serial/51841389127/boundary_000014.stdout")),
            "Fresh data-only binding exactly recovers the accepted original14 boundary without replay")
    latest_boundary = seed_boundary_references(invocation,boundary)
    boundaries.append(latest_boundary)
    stop = "ONE_FRESH15_BATCH_LIMIT_REACHED"
    node = ["node","--max-old-space-size=6144"]
    for ordinal in range(invocation["first_completed_ordinal"] + 1,
                         invocation["first_completed_ordinal"] + invocation["maximum_additional_batches"] + 1):
        if boundary["stop_reasons"]:
            stop = "COMPLETED_PREDECESSOR_REQUIRES_STOP:" + ",".join(boundary["stop_reasons"])
            break
        if time.monotonic() - STARTED + PHYSICAL_TIMEOUT + MIN_BOUNDARY_RESERVE + 275 >= WORK_SECONDS:
            stop = "BOUNDED_JOB_WINDOW_REACHED_BEFORE_NEXT_INTENT"
            break
        capacity = capture_capacity_before_intent()
        if not capacity["fits"]:
            stop = "CAPTURE_RESERVE_REACHED_BEFORE_NEXT_INTENT"
            event("COMPLETE_CAPTURE_RESERVE_STOP_BEFORE_NEXT_INTENT", **capacity)
            break
        resources()
        current_ordinal = ordinal
        tag = "batch_%06d" % ordinal
        options = ["--offset", str(invocation["offset"]), "--ordinal", str(ordinal),
                   "--executor-sha256", EXECUTOR_SHA, "--runner-key", invocation["runner_source_key"],
                   "--publisher-key", invocation["publisher_source_key"]]
        inspection_file = child(tag + "_inspect",
            node + [str(H / "sources" / "v18_production_batch_once.cjs"), "inspect"] + options)
        inspection = canonical_data(inspection_file)
        require(inspection.get("status") == "DATA_ONLY_READY_INPUT_SNAPSHOT_NO_INTENT_OR_CLAIM" and
                inspection.get("source_evaluations") == inspection.get("model_instances") == inspection.get("store_writes") == 0,
                "Actual fresh original inspection before each batch")
        intent_file = data_helper("intent_%06d" % ordinal, "intent", {
            "schema":"p196-hosted-v18-serial-intent-config-v1",
            "first_completed_ordinal":invocation["first_completed_ordinal"],
            "maximum_additional_batches":invocation["maximum_additional_batches"],
            "offset":invocation["offset"], "budget":budget,
            "boundary":local_pin(boundary_file), "inspection":local_pin(inspection_file),
            "template":local_pin(H / "FIRST_NATIVE_INTENT.json"),
            "inspection_exit_sha256":file_sha(H / (tag + "_inspect.exit.json")),
            "collected_exit_reference":latest_boundary["collected_exit"],
            "boundary_manifest_reference":latest_boundary["manifest"],
            "serial_authority":invocation["serial_authority"]})
        intent, intent_reference = external_intent(invocation, ordinal, intent_file)
        full_options = options + ["--intent-file", str(intent_file),
            "--intent-sha256", intent_reference["sha256"],
            "--intent-commit", intent_reference["commit"], "--intent-path", intent_reference["path"]]
        child(tag + "_save_intent",
            node + [str(H / "sources" / "v18_production_batch_once.cjs"), "save-intent"] + full_options)
        event("PRECLAIM_RESOURCE_CHECK", ordinal=ordinal, resources=resources())
        require(time.monotonic() - STARTED + PHYSICAL_TIMEOUT + MIN_BOUNDARY_RESERVE < WORK_SECONDS,
                "Time reserve still required before either permanent claim")
        claim_frontier(invocation, intent, intent_reference, ordinal)
        child(tag + "_run", node + [str(H / "sources" / "v18_production_batch_once.cjs"), "run"] + full_options,
              timeout=PHYSICAL_TIMEOUT, physical=True)
        boundary, boundary_file = collect_boundary(invocation, ordinal, tag + "_run", {
            "kind":"ACTUAL_WAIT_COLLECTED_IN_THIS_SERIAL_JOB", "github_run_id":int(RUN_ID),
            "source_head":os.environ["GITHUB_SHA"], "child_name":tag + "_run"})
        latest_boundary = publish_capture("boundary_%06d" % ordinal, invocation, None, boundary)
        boundaries.append(latest_boundary)
    if boundary["stop_reasons"]:
        stop = "COMPLETED_PREDECESSOR_REQUIRES_STOP:" + ",".join(boundary["stop_reasons"])
    require(run_commands_started == run_commands_exited and run_commands_started <= 1 and
            boundary["ordinal"] in (14,15), "At most one collected fresh physical15; all prior ordinals remain completed and never execute")
    save_new(H/"ZIP_SUCCESSOR_STOP.json",canonical({
        "schema":"p196-hosted-v18-zip-successor-stop-v1","status":"BOUNDED_COMPLETE_BOUNDARY_STOP",
        "reason":stop,"last_completed_ordinal":boundary["ordinal"],
        "additional_batches_completed":len(boundaries)-1,
        "run_commands_started":run_commands_started,"run_commands_exited":run_commands_exited,
        "last_complete_capture":latest_boundary,"root_metadata_handoff":invocation["root_metadata_handoff"],
        "original10_replayed":False,"original11_replayed":False,"original12_replayed":False,"original13_replayed":False,"original14_replayed":False,
        "journal_checkpoint_rewritten":False,"automatic_retry":False}))
    event("ZIP_SUCCESSOR_STOPPED_AT_COMPLETE_BOUNDARY",reason=stop,ordinal=boundary["ordinal"])
    return invocation

if __name__ == "__main__":
    invocation, failure = None, None
    try:
        require(len(sys.argv) == 3 and SHA64.fullmatch(sys.argv[2]), "Exact invocation file and pinned digest")
        invocation = main(sys.argv[1],sys.argv[2])
    except BaseException as error:
        failure = {"schema":"p196-hosted-v18-zip-successor-failure-v1",
                   "status":"STOPPED_PARTIAL_OR_UNKNOWN_NO_AUTOMATIC_RETRY",
                   "error_type":type(error).__name__,"error":str(error),
                   "current_ordinal":current_ordinal,"capture_restored":capture_restored,
                   "run_commands_started":run_commands_started,"run_commands_exited":run_commands_exited,
                   "remote_claim_attempted":remote_claim_attempted,"remote_claims":remote_claims,
                   "latest_complete_boundary":latest_boundary,"automatic_retry":False,
                   "mutation_failure_records":mutation_failure_records,"original10_replayed":False,"original11_replayed":False,"original12_replayed":False,"original13_replayed":False,"original14_replayed":False}
        failure["publication_network_state"] = controller_publication_state(failure)
        if owned_control:
            save_new(CONTROL_ROOT/"FRESH15_FAILURE.json",canonical(failure))
        if owned_root:
            save_new(H/"ZIP_SUCCESSOR_FAILURE.json",canonical(failure))
        print(json.dumps(failure,separators=(",",":")),file=sys.stderr,flush=True)
    finally:
        if owned_root and capture_restored:
            try:
                if invocation is None and (H/"INVOCATION.json").is_file():
                    invocation = json_data(H/"INVOCATION.json")
                publish_capture("final",invocation,failure)
            except BaseException as error:
                preservation = {"schema":"p196-hosted-v18-zip-successor-preservation-failure-v1",
                                "status":"EXACT_RESTORED_JOURNAL_AND_NEW_PROGRESS_RETAINED_REQUIRE_ORIGINAL_ARTIFACT_INTAKE",
                                "error_type":type(error).__name__,"error":str(error),
                                "current_ordinal":current_ordinal,
                                "run_commands_started":run_commands_started,"run_commands_exited":run_commands_exited,
                                "mutation_failure_records":mutation_failure_records,
                                "automatic_retry":False,"original10_replayed":False,"original11_replayed":False,"original12_replayed":False,"original13_replayed":False,"original14_replayed":False}
                preservation["publication_network_state"] = controller_publication_state(preservation)
                try:
                    save_new(H/"PRESERVATION_FAILURE.json",canonical(preservation))
                    save_new(CONTROL_ROOT/"PRESERVATION_FAILURE.json",canonical(preservation))
                except BaseException as local_error:
                    preservation["local_record_error"] = type(local_error).__name__ + ": " + str(local_error)
                print(json.dumps(preservation,separators=(",",":")),file=sys.stderr,flush=True)
                if failure is None:
                    failure = preservation
    sys.exit(1 if failure is not None else 0)
